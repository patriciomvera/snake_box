import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34289 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 11879686285) (lf 7379517380278345973806) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132620) (lf 1157554859760517188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7305658340891777351716) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 3391869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424767508519) (lf 9371873833230728282170) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 8560036922513145774088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041811574325428) (lf 127556905664586) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10330573028833030774792) (lf 9371765728147973521432) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516153) (lf 9298276037806919712880) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 8707754992490189996044) (lf 6241820701) (lf 6241820701)) (lf 1144052860663316666)) (node (node (lf 125906229502117) (lf 7527046293573482151976) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 1056788) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 16778215444) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211535))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 8855364992568851546158) (lf 11879702695) (lf 11879702695)) (node (lf 131405666967755) (lf 1157560357721391178) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788341966) (lf 8560199067492894195748) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113809185431687) (lf 9297861653864642740240) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 9150548940839411433544) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 8707754990291166740488) (lf 14564384967) (lf 14564384967)) (node (lf 140204444672231) (lf 135255903092846) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 102265185861787) (lf 7822176177757792567324) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105529) (lf 10805641224) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 9002704740385986658318) (lf 8523604047) (lf 8523604047)) (lf 9445872513900345000124)) (node (node (lf 127005875364007) (lf 8043618178033072422952) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 1157554856941944858) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 1062977062656868372) (lf 66527500509225) (lf 66527500509225)) (lf 3359007))) (node (node (node (lf 92918464454789) (lf 3211631) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719377) (lf 9371765743541136310324) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 1157562559697469558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107185) (lf 130853024677926) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 82209907429036952849072140) (lf 9371765723749927010320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074925) (lf 9150666036628746534988) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 891789696731086860) (lf 8120901705) (lf 8120901705)) (lf 113643749955258445950812216)) (node (node (lf 1302559) (lf 8043699236229295472668) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1157515273583230988) (lf 125907571875973) (lf 125907571875973)) (node (lf 761937) (lf 8560181040999756775438) (lf 761937) (lf 761937)) (lf 9445881521099733975230)) (node (node (lf 97318121824421) (lf 9150512894450206359592) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188972619) (lf 11141390374) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9150666052579047833768) (lf 8781397861293667696666) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457321))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9150512902146787754038) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 1098953083653881864) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415253) (lf 9224443984833743274022) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004497941) (lf 9298239956233342550032) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 9372062995410194464846) (lf 4228309023) (lf 4228309023)) (node (lf 67626072629275) (lf 7305658327697637818380) (lf 67626072629275) (lf 67626072629275)) (lf 69827377979451)) (node (node (lf 1319071) (lf 7379508364282998194206) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 1157516373229092878) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 1071946878649925652) (lf 1712289) (lf 1712289)) (lf 3350935)) (node (node (lf 8560081976655523119240) (lf 9372062974519473537064) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082829) (lf 13557309514) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 8560181047596826542106) (lf 68726792233005) (lf 68726792233005)) (lf 3195205)))) (node (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 15906218149) (lf 9371765740242601426990) (lf 15906218149) (lf 15906218149)) (node (lf 44535523139655) (lf 1157562556342026308) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 107763145932836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819292327) (lf 9298239979323086733370) (lf 12819292327) (lf 12819292327)) (node (lf 16443482325) (lf 107761266884616) (lf 16443482325) (lf 16443482325)) (node (lf 66528440377399) (lf 135253487173706) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 14564139161) (lf 9371864807339775852568) (lf 14564139161) (lf 14564139161)) (node (lf 96718788214909369626001440) (lf 141296371245064) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 693632409685622798) (lf 14832853197) (lf 14832853197)) (lf 68727732084845)) (node (node (lf 1026915284316102788) (lf 7895990182247599030312) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877768) (lf 141303082745876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 909835981346619412) (lf 15638257831) (lf 15638257831)) (lf 3440913))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221927) (lf 8855392014166615818286) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 1157559260223012968) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144045712428351662) (lf 9224281854147646013476) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113811198697607) (lf 8855148803294062952464) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622745) (lf 9298276015816687157320) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 9224281838754483224584) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 137455463252086) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 9371720694350722990108) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 1157533965012746248) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 107761669537806) (lf 14967070927) (lf 14967070927)) (lf 69827243729007)) (node (node (lf 1035923583082487942) (lf 9371783751342576058408) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769540) (lf 11007172644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 1126029657402867732) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195173))) (node (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703085) (lf 9298086853637220974644) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 639585915219591176) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 7453376409769309945894) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114908697059469) (lf 9150485859658302554128) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 9372062994310682837068) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 6125012663782550487052) (lf 14564384969) (lf 14564384969)) (lf 136905775554777)) (node (node (lf 10551960982613844549658) (lf 8855392004271011168284) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125908377182341) (lf 1157532865769537548) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827033) (lf 8560199055398266290190) (lf 1827033) (lf 1827033)) (lf 1056895)) (node (node (lf 97318121824393) (lf 9150539916047970631720) (lf 97318121824393) (lf 97318121824393)) (node (lf 13826097355) (lf 1157536166049300518) (lf 13826097355) (lf 13826097355)) (node (lf 7315742795) (lf 111061009776666) (lf 7315742795) (lf 7315742795)) (lf 3391789))) (node (node (node (lf 1207006483456327693) (lf 3408249) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11363716799950966136868) (lf 9298113876334496874550) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 84671522357256) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 129755526299716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224793) (lf 7379400274593406222360) (lf 12282224793) (lf 12282224793)) (node (lf 8523341855) (lf 9372062998708729348180) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 9224119711366920847372) (lf 121510733373595) (lf 121510733373595)) (lf 69827243696219)) (node (node (lf 1351717) (lf 9150485867354883948574) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 1157532865903755278) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 1044926379994693652) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 12550791341) (lf 7600959372857044434988) (lf 12550791341) (lf 12550791341)) (node (lf 130306960629963) (lf 15839010924) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788191944845393964) (lf 9224281848650087874586) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342661)))) (node (node (node (node (lf 882795696314450053) (lf 3473749) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130304007577765) (lf 9298059828740921819182) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197556295) (lf 1157555959406379078) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503521126143666798638) (lf 129753378816036) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655849) (lf 9298077857433082495048) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269854716100) (lf 129751499767816) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69826975260759) (lf 134155988795496) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 50029859676187) (lf 6862900449926877265948) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 1157502079175065608) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1062927584632930318) (lf 16980353237) (lf 16980353237)) (lf 114852675792886373586534460)) (node (node (lf 30239724216359) (lf 9371729708147047514152) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 1157515274522755098) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1098987168514752532) (lf 16577781959) (lf 16577781959)) (lf 3408153))) (node (node (node (lf 1188972293469110281) (lf 3342691) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12819226767) (lf 9150548926545760272430) (lf 12819226767) (lf 12819226767)) (node (lf 122609439694991) (lf 1157559260491448428) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946225) (lf 9076897052742051069988) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927837190414786694) (lf 8855193839290336739344) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622809) (lf 9150512914241415659596) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 9224434961141814099976) (lf 16577716439) (lf 16577716439)) (node (lf 1144050661371723990) (lf 9224471022924181962820) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 85837127663781805736280084) (lf 9297969746852769595420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125984563269) (lf 1157554855733985288) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 129751902421006) (lf 17114587351) (lf 17114587351)) (lf 115457138711704186097745982)) (node (node (lf 26940786663461) (lf 8855337967672552390696) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 1157536165915082788) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 1126035154961088532) (lf 136904835915945) (lf 136904835915945)) (lf 3326245))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 9372026952319524274228) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 738665108095533064) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 9224263840848648126502) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252850312) (lf 9298077826646756917264) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091067) (lf 9150548944137946316878) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 8559982881516640485388) (lf 16711885013) (lf 16711885013)) (lf 136905641107641)) (node (node (lf 12819095695) (lf 9372080982320913285148) (lf 12819095695) (lf 12819095695)) (node (lf 1026937276696404100) (lf 1157554856002420748) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1810649) (lf 9224443971639603740686) (lf 1810649) (lf 1810649)) (lf 2105599)) (node (node (lf 128104447402121) (lf 8855419032465845207080) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 1157559255793827878) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 134150754304026) (lf 1941613) (lf 1941613)) (lf 3424565))) (node (node (node (lf 95117487743109) (lf 3506553) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460773) (lf 9298239977124063477814) (lf 134702859460773) (lf 134702859460773)) (node (lf 14631485652) (lf 8707556831907562078216) (lf 14631485652) (lf 14631485652)) (node (lf 136905641205973) (lf 137452107808836) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429708423) (lf 7600770210677578252312) (lf 14429708423) (lf 14429708423)) (node (lf 17114325179) (lf 9372026971011221946454) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 127552744914956) (lf 122610245001371) (lf 122610245001371)) (lf 114248139091603013227069530)) (node (node (lf 160532187676709) (lf 8855364983772758523934) (lf 160532187676709) (lf 160532187676709)) (node (lf 963883583378350214) (lf 1157554856136638478) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638241477) (lf 13153894420) (lf 15638241477) (lf 15638241477)) (lf 3211529)) (node (node (lf 1523884) (lf 9298077842039919706156) (lf 1523884) (lf 1523884)) (node (lf 114912724033677) (lf 17248977012) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 9003074042152501477402) (lf 132507057627309) (lf 132507057627309)) (lf 3293511)))) (node (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 9298077843139431333934) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 1157552661139882058) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735759) (lf 137449960325156) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1216014782356914191) (lf 7379382255796850196496) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639541) (lf 9298086864632337252424) (lf 8120639541) (lf 8120639541)) (node (lf 1540295950055702615) (lf 137448081276936) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 13798732086666477846614) (lf 134156257230956) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 6107389979) (lf 7822131141761518780444) (lf 6107389979) (lf 6107389979)) (node (lf 1548449) (lf 738678858701897736) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 84671925010446) (lf 16980353181) (lf 16980353181)) (lf 139105067180221)) (node (node (lf 100617059377319) (lf 9150404808059149271080) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 17248239642) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 1062960569982205972) (lf 1908841) (lf 1908841)) (lf 3522841))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384938639) (lf 9372026949020989390894) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 1157560360137310318) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 108862791794726) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9346855575561) (lf 8855220860888101011472) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325083) (lf 8855401037858544992332) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 78074720927756) (lf 8120901719) (lf 8120901719)) (node (lf 1144050110474928310) (lf 9224444004624952574026) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 846764701413228684) (lf 7600959364060951412764) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907840344261) (lf 1157562552315494408) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 137448483930126) (lf 17114587295) (lf 17114587295)) (lf 140204578824415)) (node (node (lf 57727112241161) (lf 9298077839840896450600) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519692063703115) (lf 1157559255659610148) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9150666052579048063176) (lf 91269800181786) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309863))) (node (node (node (lf 7379454317793767399558) (lf 3178869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686313) (lf 9371846809433940754486) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 891787497707831304) (lf 7583965201) (lf 7583965201)) (node (lf 8255365235) (lf 8707908129171172032550) (lf 8255365235) (lf 8255365235))) (node (node (lf 3556974613) (lf 9298086833846011674640) (lf 3556974613) (lf 3556974613)) (node (lf 16980091053) (lf 9150666037728258162766) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 90169349013516) (lf 16711884953) (lf 16711884953)) (lf 2056315)) (node (node (lf 270367) (lf 8855193846986918133790) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 1157562552583929868) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 747687700647411732) (lf 1777873) (lf 1777873)) (lf 3187075)) (node (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 17248583748) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930564993069) (lf 8781532969282489057306) (lf 59930564993069) (lf 59930564993069)) (lf 3440961))) (node (node (node (lf 95118293049477) (lf 3244411) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152768102564) (lf 8855337977568157040698) (lf 134152768102564) (lf 134152768102564)) (node (lf 1744981) (lf 7453223270889304653832) (lf 1744981) (lf 1744981)) (node (lf 1135043461982748884) (lf 130855172161606) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117659959279768) (lf 7600842268271616311320) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819226783) (lf 9298239996915272777818) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 135249326424076) (lf 138003407790235) (lf 138003407790235)) (lf 139105067032763)) (node (node (lf 99517145063557) (lf 9298239963929923944478) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 91270269943828) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 15838576660) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 59926403915789) (lf 9298239971626505338924) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 17249026170) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399366828) (lf 9224443978236673507354) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490121))))) (node (node (node (node (node (lf 1097860) (lf 3293515) (lf 1097860) (lf 1097860)) (node (lf 15906250925) (lf 7600878309163263246382) (lf 15906250925) (lf 15906250925)) (node (lf 8707854107422429315212) (lf 1157555959272161348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 8560036937906308562980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416639143) (lf 8855419042361449857082) (lf 12416639143) (lf 12416639143)) (node (lf 14564368581) (lf 8707610875103090622472) (lf 14564368581) (lf 14564368581)) (node (lf 9298276040562678857908) (lf 129755928952906) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84628054252200188107194376) (lf 7822320290746845429784) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 9372063014101892137072) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 9002902897670079692812) (lf 8389369933) (lf 8389369933)) (lf 138555311210682)) (node (node (lf 125905692565637) (lf 7379481348182792060968) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 2105364) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1062957271447273492) (lf 16040927463) (lf 16040927463)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 11879702671) (lf 9150512897748741242926) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 1157562556744679498) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788341934) (lf 8707773020082839044132) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 113810124972175) (lf 9371648630159615164432) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639129) (lf 8855419050058031251528) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 8560199052099731406856) (lf 16577667287) (lf 16577667287)) (node (lf 140204444672215) (lf 137454926381166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119857371906203) (lf 9297915703657241051164) (lf 119857371906203) (lf 119857371906203)) (node (lf 1450145) (lf 9127862280) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 9224065669270903930894) (lf 6375989279) (lf 6375989279)) (lf 9445872513899808129212)) (node (node (lf 127005338427527) (lf 8855274917277769089064) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502109321) (lf 1157555956453589018) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098120) (lf 1099005860212703252) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408159))) (node (node (node (lf 110510650499205) (lf 3244399) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703087) (lf 9150485879449511854132) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 76974940848136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 134151559610406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907429036952849072136) (lf 7600959357463881646096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 9298239989218691383372) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 1044912086343385100) (lf 5973286937) (lf 5973286937)) (lf 113643749955258445145505848)) (node (node (lf 52228882915343) (lf 9371864809538799108124) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377247941) (lf 1157516373094875148) (lf 125908377247941) (lf 125908377247941)) (node (lf 729169) (lf 8707754993589701623822) (lf 729169) (lf 729169)) (lf 9445881521099197104318)) (node (node (lf 101716168335525) (lf 9298086847040151207976) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 17248337958) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052578913616040) (lf 9224119719063502241818) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506473))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 9298086854736732602422) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1107960283042840584) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 108864805060676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 9372026932528314974224) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 9372081009808703979598) (lf 8523341879) (lf 8523341879)) (node (lf 14832853195) (lf 8560036924712169029644) (lf 14832853195) (lf 14832853195)) (lf 68727732068443)) (node (node (lf 1319069) (lf 7379517371482252951582) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 10805690382) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445732885817342951584) (lf 11140382740) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3416479)) (node (node (lf 8560118005452542083208) (lf 9372080988917983051816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793849541) (lf 13557047370) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408012) (lf 8781541976481743814682) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227973)))) (node (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 7600959373956556062766) (lf 12684992653) (lf 12684992653)) (node (lf 61028331806795) (lf 1157536168196784198) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856700463) (lf 108862657576996) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7527046286980976582788) (lf 3539325) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135802505322663) (lf 9298276008120105762874) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416773) (lf 108860778528776) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511255) (lf 137452510462026) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 972878685320454280) (lf 9298239960631389061144) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 141302814277665) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 9529622542) (lf 16980353243) (lf 16980353243)) (lf 114852675792889672658419804)) (node (node (lf 1026919682362613892) (lf 8855220874082240544808) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485861384) (lf 141303216979988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 1044943972181000212) (lf 16577847527) (lf 16577847527)) (lf 3457297))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226791) (lf 9298113871936450363438) (lf 12819226791) (lf 12819226791)) (node (lf 131405532717255) (lf 1157560359734657128) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 8781713118765142343716) (lf 1974385) (lf 1974385))) (node (node (lf 113811198828687) (lf 6641584550441164013584) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 9372062992111659581512) (lf 16711622837) (lf 16711622837)) (node (lf 16577650887) (lf 8781713103371979554824) (lf 16577650887) (lf 16577650887)) (node (lf 140204310323415) (lf 9076843027138708570180) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15944730714125) (lf 7379481341585722294300) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1157536164036034568) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 108861181181966) (lf 17114587355) (lf 17114587355)) (lf 69827243663455)) (node (node (lf 1035927981128999046) (lf 7600959370658021179432) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7969930299079227113608) (lf 17248321572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 1126030756914511892) (lf 136905372803303) (lf 136905372803303)) (lf 3227941))) (node (node (node (lf 92919001391241) (lf 3375473) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670225) (lf 8855392017465150701620) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 5682236760618164142088) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 8560181054193896308774) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697059465) (lf 9298059812248247402512) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107381) (lf 9372081008709192351820) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 84671790792716) (lf 16711885015) (lf 16711885015)) (lf 136905775456473)) (node (node (lf 10551960982613844549646) (lf 9371909845535072895004) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1026937276964864197) (lf 1157533965281181708) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827025) (lf 9224281842053018107918) (lf 1827025) (lf 1827025)) (lf 1056893)) (node (node (lf 128104984289447) (lf 9298113868637915480104) (lf 128104984289447) (lf 128104984289447)) (node (lf 14631403723) (lf 1157552658723962918) (lf 14631403723) (lf 14631403723)) (node (lf 8255299691) (lf 127553684439066) (lf 8255299691) (lf 8255299691)) (lf 3457325))) (node (node (node (lf 1207006484530069517) (lf 3424633) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11363716799950966136852) (lf 9371900852629469298742) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027399313) (lf 7231817306008113594376) (lf 14027399313) (lf 14027399313)) (node (lf 13724936103172250681396) (lf 130855037943876) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429708441) (lf 9297861658262689251352) (lf 14429708441) (lf 14429708441)) (node (lf 12819325111) (lf 9372081013107238862932) (lf 12819325111) (lf 12819325111)) (node (lf 14967070923) (lf 107761535320076) (lf 14967070923) (lf 14967070923)) (lf 69827243696187)) (node (node (lf 29140078370853) (lf 9298059819944828796958) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 1157533965415399438) (lf 127007083520135) (lf 127007083520135)) (node (lf 1884388) (lf 1062940778772611092) (lf 1884388) (lf 1884388)) (lf 3547567)) (node (node (lf 12483674284) (lf 8043699245025388494892) (lf 12483674284) (lf 12483674284)) (node (lf 121509793849485) (lf 17248911468) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823917) (lf 8707908122574102265882) (lf 132507057823917) (lf 132507057823917)) (lf 3162439)))) (node (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 7600977388355065577518) (lf 130304812884133) (lf 130304812884133)) (node (lf 43435743043599) (lf 1157559257941311558) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503584176538449985582) (lf 130852890460196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 43433863553039) (lf 5829855753602429288464) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 9371864833728054919240) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 130851011411976) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 135255500439656) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3959660571) (lf 7379409283991684235292) (lf 3959660571) (lf 3959660571)) (node (lf 2105535) (lf 1157503178686709768) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1125977980355641358) (lf 14832803997) (lf 14832803997)) (lf 139105067245805)) (node (node (lf 161631296618535) (lf 7379508369780556333096) (lf 161631296618535) (lf 161631296618535)) (node (lf 110514274869385) (lf 10335035418) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1107994367903711252) (lf 16577781927) (lf 16577781927)) (lf 3424537))) (node (node (node (lf 1188989886728896521) (lf 3178857) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16040583343) (lf 9371909855430677545006) (lf 16040583343) (lf 16040583343)) (node (lf 131405532717199) (lf 1157560360003092588) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184976) (lf 9224471005331995918372) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 927837191354318991) (lf 9297915697060171284496) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 9298086866831360507980) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 9224443968341068857352) (lf 16577650887) (lf 16577650887)) (node (lf 1144050661371723958) (lf 9224480030123436720196) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85837127663781805736280076) (lf 8855256896282189807644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521434181) (lf 1157555955245629448) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 130851414065166) (lf 14967038111) (lf 14967038111)) (lf 140204578889967)) (node (node (lf 31338833174565) (lf 9298059825442386935848) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 1157552658589745188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 90170288537626) (lf 128108608430249) (lf 128108608430249)) (lf 3162407))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702697) (lf 9372080995515052818484) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 747672307484491784) (lf 5436448785) (lf 5436448785)) (node (lf 9445818463007429755056) (lf 8707773021182350671910) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058221) (lf 9371909873022863589454) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 8781343810401557757964) (lf 14564368537) (lf 14564368537)) (lf 9445854497302812229816)) (node (node (lf 14966579343) (lf 6420223629252828135454) (lf 14966579343) (lf 14966579343)) (node (lf 1026937276964839556) (lf 1157555955514064908) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810641) (lf 10334978068) (lf 1810641) (lf 1810641)) (lf 2105597)) (node (node (lf 97318121808009) (lf 9150566937645734903848) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 1157560355305472038) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 135250265948186) (lf 68727060930667) (lf 68727060930667)) (lf 3506485))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 103366442524836) (lf 9372026953419035902006) (lf 103366442524836) (lf 103366442524836)) (node (lf 1753300) (lf 8781343808202534502408) (lf 1753300) (lf 1753300)) (node (lf 136905641074869) (lf 111063962566726) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14429905055) (lf 9297870665461944008728) (lf 14429905055) (lf 14429905055)) (node (lf 12819292335) (lf 9372062999808240975958) (lf 12819292335) (lf 12819292335)) (node (lf 16846119115) (lf 129751768203276) (lf 16846119115) (lf 16846119115)) (lf 114248065300118170422165562)) (node (node (lf 99517413531813) (lf 9150512888952648220702) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 1157555955648282638) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638241445) (lf 13288128532) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 1523886) (lf 9371864818334892130348) (lf 1523886) (lf 1523886)) (node (lf 130306155323533) (lf 17248993398) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 9076861018447473901594) (lf 130307497500845) (lf 130307497500845)) (lf 3342663)))) (node (node (node (node (lf 1171591) (lf 3408225) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 9371864819434403758126) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1157554860163170378) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507191861423) (lf 7453376408669798318116) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1216014783430656015) (lf 7600743184681767469072) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639529) (lf 9371873840927309676616) (lf 8120639529) (lf 8120639529)) (node (lf 14564384967) (lf 8707745983091911983112) (lf 14564384967) (lf 14564384967)) (node (lf 13798732086666477846582) (lf 135255768875116) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 102815008792731) (lf 8855148809891132719132) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105533) (lf 1157515273314795528) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 7231817309306648477710) (lf 6376087639) (lf 6376087639)) (lf 139104664527069)) (node (node (lf 96218610196615) (lf 9297978760649094119464) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 882794047985975322) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 1098989367538040852) (lf 66528037642313) (lf 66528037642313)) (lf 3391773))) (node (node (node (lf 92919001325703) (lf 3178861) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959783715618958) (lf 9298276001523035996206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491791) (lf 1157562559160598638) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279994892218925104) (lf 111061815083046) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 26939175854093) (lf 7379508356586416799760) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845889723) (lf 9298122895628379537484) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 7305550241306580729868) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 8781713156148537688168) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224602) (lf 7822320292945868685340) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 112713432342661) (lf 141296639574028) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 8560172033800502018062) (lf 778333) (lf 778333)) (lf 140204578824383)) (node (node (lf 57727112224777) (lf 9371864816135868874792) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360290627659) (lf 1157560355171254308) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052579048063144) (lf 7231871359099246788634) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326247))) (node (node (node (lf 7379454317793767399556) (lf 3277173) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686289) (lf 9371864823832450269238) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 909801896485748744) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 9224416963235979001894) (lf 2007157) (lf 2007157))) (node (node (lf 3557007381) (lf 9371873810140984098832) (lf 3557007381) (lf 3557007381)) (node (lf 16980091037) (lf 9298239990318203011150) (lf 16980091037) (lf 16980091037)) (node (lf 9150562459341049888920) (lf 8707601870102859120652) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 69827377979507)) (node (node (lf 270365) (lf 9297915704756752678942) (lf 270365) (lf 270365)) (node (lf 179225630408775) (lf 141296773791758) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 11006148628) (lf 2105561) (lf 2105561)) (lf 3219847)) (node (node (lf 128105521160329) (lf 9298239969427482083368) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114897932) (lf 13288874054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 9002893898167406329882) (lf 68727060930637) (lf 68727060930637)) (lf 3522881))) (node (node (node (lf 112710479093893) (lf 3277179) (lf 112710479093893) (lf 112710479093893)) (node (lf 134153036538020) (lf 9150485882748046737466) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327672045637) (lf 91268592222216) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748852) (lf 134153707094086) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 117659959230598) (lf 9297942723055982067736) (lf 117659959230598) (lf 117659959230598)) (node (lf 17114325167) (lf 9298276025712291807322) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 137448349712396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204578660539)) (node (node (lf 125906229469349) (lf 9372026940224896368670) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 141298384551956) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 15972810772) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 11068532865974057410572) (lf 9372026947921477763116) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854109071898132676) (lf 1157533969039278148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994217999302828) (lf 9224470999834437779482) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3539273))))) (node (node (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 7896026214343152943150) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898083468) (lf 1157559257807093828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929871) (lf 8707610890496253411364) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669479) (lf 9150566947541339553850) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449557) (lf 8781397851398063046664) (lf 16443449557) (lf 16443449557)) (node (lf 2023543) (lf 130855440597066) (lf 2023543) (lf 2023543))) (node (node (lf 12416393353) (lf 8043681219631762702360) (lf 12416393353) (lf 12416393353)) (node (lf 499769) (lf 9372081028500401651824) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 9003074034455920082956) (lf 8389369885) (lf 8389369885)) (lf 139654822838458)) (node (node (lf 810742502202318980) (lf 7600842277067709333544) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259970569) (lf 141300800765972) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1071964470836232212) (lf 16577798375) (lf 16577798375)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 16040468655) (lf 9298086850338686091310) (lf 16040468655) (lf 16040468655)) (node (lf 114912858267791) (lf 1157554862176436328) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317645164718) (lf 8781559996377811468324) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 113811198713999) (lf 6198817656675055681552) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 9298239987019668127816) (lf 16711622839) (lf 16711622839)) (node (lf 14967038151) (lf 8707773004689676255240) (lf 14967038151) (lf 14967038151)) (node (lf 136905775440087) (lf 135256305746036) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 119859250954395) (lf 7379472334386467536924) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105521) (lf 17248092168) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 90169483231246) (lf 8523603999) (lf 8523603999)) (lf 9445872510601273245884)) (node (node (lf 819750800968704134) (lf 9150422822457658785832) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595131529) (lf 1157562553523453978) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098088) (lf 1126027458379579412) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3440927))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288703017) (lf 8855355988668131672116) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 7453115184498247565320) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074417) (lf 135251071254566) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 82209907429036952849055752) (lf 7822320286348798918672) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 9372026965513663807564) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 1062926485121302540) (lf 8120901657) (lf 8120901657)) (lf 113643749955257345633878072)) (node (node (lf 10551816850933027127310) (lf 7822347314543632957468) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 117111747289221) (lf 10805673996) (lf 117111747289221) (lf 117111747289221)) (node (lf 106390194915959185433296928) (lf 8781541969884674048014) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9445881518900173848766)) (node (node (lf 92919941079177) (lf 9371873823335123632168) (lf 92919941079177) (lf 92919941079177)) (node (lf 119860593524939) (lf 1157532867514368038) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449976939) (lf 107762474844186) (lf 7449976939) (lf 7449976939)) (lf 3522857))) (node (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9371873831031705026614) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 1125974681820758024) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 111063828348996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 9298275985030361579536) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 9298239993616737894484) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 8707610877302113878028) (lf 16846135515) (lf 16846135515)) (lf 68727732068411)) (node (node (lf 1319065) (lf 9371765731446508404766) (lf 1319065) (lf 1319065)) (node (lf 113812943986823) (lf 17248141326) (lf 113812943986823) (lf 113812943986823)) (node (lf 942187) (lf 882796790993436692) (lf 942187) (lf 942187)) (lf 3449251)) (node (node (lf 8560118009301034123400) (lf 9297969755648862617644) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871749) (lf 17248632906) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314407980) (lf 9002902905366661087258) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260741)))) (node (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 15906349229) (lf 8855337970971087274030) (lf 15906349229) (lf 15906349229)) (node (lf 44535523106831) (lf 1157552660871446598) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438094895) (lf 111061680865316) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 9372062984415078187066) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771141) (lf 111059801817096) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511223) (lf 129757942218856) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 9372026936926361485336) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 141303082745889) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 891790796242714638) (lf 14832853149) (lf 14832853149)) (lf 114852675792889672658288700)) (node (node (lf 1026919682631049348) (lf 9150368779262130241576) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 141303619682324) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1062958370958917652) (lf 16040911047) (lf 16040911047)) (lf 3490065))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745419407) (lf 9371900848231422787630) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 1157562558757945448) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 9224434976534976888868) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 783713206245908614) (lf 7379454313390888255504) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416524441) (lf 9372081006510169096264) (lf 12416524441) (lf 12416524441)) (node (lf 1761479) (lf 9003074032256896827400) (lf 1761479) (lf 1761479)) (node (lf 140204310192311) (lf 8781713136357328388164) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537051025421) (lf 7822203199355556839452) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 1157552656710696968) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 111060204470286) (lf 14967070879) (lf 14967070879)) (lf 69826975227967)) (node (node (lf 1035927981531652230) (lf 7896107275837910876200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560226109437932765320) (lf 882795697723179044) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 1108019656671526932) (lf 132506789404873) (lf 132506789404873)) (lf 3260709))) (node (node (node (lf 110511187435657) (lf 3408241) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703081) (lf 9150539922645040398388) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 78074452492296) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014896) (lf 8707755006783841157158) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6493974569610265067656) (lf 9371846788543219826704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107373) (lf 8855392031758801862734) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 7305604284502109274124) (lf 14564384921) (lf 14564384921)) (lf 136905641238745)) (node (node (lf 10671579279) (lf 9298239962830412316700) (lf 10671579279) (lf 10671579279)) (node (lf 954875284611965060) (lf 1157536164304470028) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105567) (lf 8707908115977032499214) (lf 2105567) (lf 2105567)) (lf 1056889)) (node (node (lf 101716168335497) (lf 8855401018067335692328) (lf 101716168335497) (lf 101716168335497)) (node (lf 14631420107) (lf 1157554857747251238) (lf 14631420107) (lf 14631420107)) (node (lf 7449960523) (lf 129752707727386) (lf 7449960523) (lf 7449960523)) (lf 3506477))) (node (node (node (lf 1207006484530167821) (lf 3449251) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 93091568025198314593222676) (lf 9371909859828724056118) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 7305604282303086018568) (lf 16174948497) (lf 16174948497)) (node (lf 13724918087124272185396) (lf 134153572876356) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14429659271) (lf 6420178589958019465240) (lf 14429659271) (lf 14429659271)) (node (lf 12819325103) (lf 9150666042126304673878) (lf 12819325103) (lf 12819325103)) (node (lf 16846151899) (lf 108861046964236) (lf 16846151899) (lf 16846151899)) (lf 69827243630683)) (node (node (lf 160531650773029) (lf 9298077834343338311710) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023109831) (lf 1157536164438687758) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 1071947978161569812) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 12483674284) (lf 8855355984270085161004) (lf 12483674284) (lf 12483674284)) (node (lf 130305886871693) (lf 17248927854) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 9224416956638909235226) (lf 139104396091597) (lf 139104396091597)) (lf 3211591)))) (node (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 8855355985369596788782) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330891) (lf 1157560357452955718) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203907735783) (lf 134151425392676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863667727) (lf 6420151563962208682000) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 8855365006862502707272) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 134149546344456) (lf 65426915254343) (lf 65426915254343)) (node (lf 65428660084791) (lf 137454523727976) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6107144219) (lf 7526983236581629083676) (lf 6107144219) (lf 6107144219)) (node (lf 1548473) (lf 141296371138568) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 6051225688587089690638) (lf 16980353229) (lf 16980353229)) (lf 139105067245789)) (node (node (lf 161631833489447) (lf 7379517376979811090472) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614601) (lf 10805788698) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1126008766681628692) (lf 15503777959) (lf 15503777959)) (lf 3473689))) (node (node (node (lf 1188989886728962057) (lf 3211625) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16040452239) (lf 9150666020136072118318) (lf 16040452239) (lf 16040452239)) (node (lf 131406606491847) (lf 1157562559026380908) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991999184944) (lf 9224480012531250675748) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 927837191354310790) (lf 7379472327789397770256) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685107355) (lf 8855392030659290234956) (lf 12685107355) (lf 12685107355)) (node (lf 5973401685) (lf 9224479997138087886856) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371592886) (lf 8781713139655863271498) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 85837127663781805736230924) (lf 9297978754052024352796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178126521466949) (lf 1157559253780561928) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 134149948997646) (lf 17114587343) (lf 17114587343)) (lf 140204578889951)) (node (node (lf 22542605918217) (lf 9371846801737359360040) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1157554857613033508) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 7305649328194964455450) (lf 136904835899561) (lf 136904835899561)) (lf 3211559))) (node (node (node (lf 7379454313395251101828) (lf 3506545) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702673) (lf 8855337975369133785142) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 9126969352) (lf 7583965257) (lf 7583965257)) (node (lf 7986913395) (lf 8781559997477323096102) (lf 7986913395) (lf 7986913395))) (node (node (lf 221205) (lf 8855364976076177129488) (lf 221205) (lf 221205)) (node (lf 16980091061) (lf 9298140911126400680014) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 9224065668171392303116) (lf 16711885001) (lf 16711885001)) (lf 9445854497302006923448)) (node (node (lf 122608365592719) (lf 7379454321087469649950) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 1157559254048997388) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1062934181702746132) (lf 2105565) (lf 2105565)) (lf 2105593)) (node (node (lf 128104984289445) (lf 9298140890235679752232) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710733) (lf 1157562554328760358) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 137449289236506) (lf 68726792478797) (lf 68726792478797)) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925860) (lf 9372062982216054931510) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1786068) (lf 9224065665972369047560) (lf 1786068) (lf 1786068)) (node (lf 139104664330421) (lf 127556637229126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100066162573446) (lf 8855193843688383250456) (lf 100066162573446) (lf 100066162573446)) (node (lf 12819292319) (lf 9372081014206750490710) (lf 12819292319) (lf 12819292319)) (node (lf 14698504347) (lf 130851279847436) (lf 14698504347) (lf 14698504347)) (lf 114248139087094465260372026)) (node (node (lf 95119098552453) (lf 9371873817837565493278) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575462789254) (lf 1157559254183215118) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443613413) (lf 13556596756) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 1417261) (lf 8855392013067104190508) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 16778215457) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 9224434971037418749978) (lf 139104127393965) (lf 139104127393965)) (lf 3424585)))) (node (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 7822347324439237607470) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1157555959674814538) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452495) (lf 8781541981979301953572) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1216014783430770703) (lf 7379400270195359711248) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639513) (lf 9298113886230101524552) (lf 8120639513) (lf 8120639513)) (node (lf 16577667287) (lf 9076680864566774104072) (lf 16577667287) (lf 16577667287)) (node (lf 13798705064518622036022) (lf 137454792163436) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 120409073885339) (lf 7379454319987958022172) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 1157516372826439688) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 8559982882616152113166) (lf 6376087583) (lf 6376087583)) (lf 139104664527037)) (node (node (lf 127005338443943) (lf 9371765736944066543656) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 1157536165243994138) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 1107996566926999572) (lf 66528037642281) (lf 66528037642281)) (lf 3440925))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 9372062977818008420398) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1157560360539963508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 127554489745446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854089) (lf 9297969740255699828752) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845856923) (lf 8855419052257054507084) (lf 16845856923) (lf 16845856923)) (node (lf 8120901717) (lf 9395404812) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 9224444023316650246252) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117414157133615939724) (lf 9298059818845317169180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 1157509776025010188) (lf 125908377215173) (lf 125908377215173)) (node (lf 778329) (lf 8707745986390446866446) (lf 778329) (lf 778329)) (lf 9445881521099734106334)) (node (node (lf 89464347826477860678582280) (lf 7822347321140702724136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246156383649867) (lf 1125990077601628196) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8855486620552901755048) (lf 7305658335394219212826) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408169))) (node (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 7896134305132256542774) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 1044909887320129544) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867123) (lf 8781713119864653971494) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5704491029) (lf 8855391997673941401616) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 9372026966613175435342) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 91268860657676) (lf 1794139) (lf 1794139)) (lf 69827377979499)) (node (node (lf 270361) (lf 7527046288075924013086) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 738678859104550926) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 882795691481792532) (lf 1777825) (lf 1777825)) (lf 3252619)) (node (node (lf 6789194545579406164104) (lf 9372026945722454507560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082885) (lf 17248600134) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 9076680874462378754074) (lf 68727060930605) (lf 68727060930605)) (lf 3547567))) (node (node (node (lf 112711552835717) (lf 3309947) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675520925860) (lf 8043708259921224646714) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 7305658325498614562824) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982617780) (lf 135253218738246) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117659959279750) (lf 7379508360984463310872) (lf 117659959279750) (lf 117659959279750)) (node (lf 17114325151) (lf 9372063002007264231514) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 8707745985290935238668) (lf 6241820749) (lf 6241820749)) (lf 139654890217690)) (node (node (lf 125905424130181) (lf 9372080983420424912926) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166964805) (lf 270356) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 16375513108) (lf 16443547813) (lf 16443547813)) (lf 3293453)) (node (node (lf 90673421238059478307602444) (lf 9372080991117006307372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 1157536168062566468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399170220) (lf 9224480007033692536858) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3162443))))) (node (node (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 9150404811357684154414) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1157560357318737988) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 9224119724561060380708) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828892453732493) (lf 3473789) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16577405111) (lf 9150666026733141884986) (lf 16577405111) (lf 16577405111)) (node (lf 14832804037) (lf 9224119709167897591816) (lf 14832804037) (lf 14832804037)) (node (lf 69827109511283) (lf 134153975529546) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14563877001) (lf 8855337958876459368472) (lf 14563877001) (lf 14563877001)) (node (lf 466993) (lf 9372081032898448162936) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 9076870017950147264524) (lf 14832853205) (lf 14832853205)) (lf 2072701)) (node (node (lf 1026919682631073957) (lf 7822203205952626606120) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877828) (lf 141302814277652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1126007667169984532) (lf 15638257863) (lf 15638257863)) (lf 3408145))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 9371873826633658515502) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1157555961688080488) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788145326) (lf 9076707901557701165092) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113810124955783) (lf 7379409277394614468624) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622761) (lf 9372026963314640552008) (lf 12416622761) (lf 12416622761)) (node (lf 16577716439) (lf 8781559980984648679432) (lf 16577716439) (lf 16577716439)) (node (lf 136905775440055) (lf 137455329034356) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 119859250970779) (lf 7527046286976412385308) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105505) (lf 1157532865501102088) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 91268994875406) (lf 14967070935) (lf 14967070935)) (lf 2089087)) (node (node (lf 1035927981531660455) (lf 9297996775047603634216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035209) (lf 1157516374705487908) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551554600) (lf 1071986461069115412) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178789))) (node (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288702993) (lf 9371864822732938641460) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 9224002615577585745928) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856721) (lf 137450094542886) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 8043681215233716191248) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 9298276018015710412876) (lf 8389107757) (lf 8389107757)) (node (lf 14564384981) (lf 1125976880844013580) (lf 14564384981) (lf 14564384981)) (lf 136905775554793)) (node (node (lf 10551960966121102983182) (lf 8855364982673246896156) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 125907840311429) (lf 882794047046451212) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827037) (lf 9224263827654508593166) (lf 1827037) (lf 1827037)) (lf 2105473)) (node (node (lf 128104447402149) (lf 8855392010868080934952) (lf 128104447402149) (lf 128104447402149)) (node (lf 119860593524939) (lf 1157533967026012198) (lf 119860593524939) (lf 119860593524939)) (node (lf 8255283307) (lf 108861986488346) (lf 8255283307) (lf 8255283307)) (lf 3375405))) (node (node (node (lf 1206988891270283277) (lf 3375481) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 64324987297813) (lf 8855392018564662329398) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 6125012661583527231496) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 127556503011396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 9372080975723843518480) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 9372026969911710318676) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 9076545758776975998988) (lf 14832853147) (lf 14832853147)) (lf 68727731871803)) (node (node (lf 1319057) (lf 7600959365160463040542) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 882794047180668942) (lf 127008023060679) (lf 127008023060679)) (node (lf 23757471850) (lf 891803990382395412) (lf 23757471850) (lf 23757471850)) (lf 3482023)) (node (node (lf 8560118009301034107016) (lf 9371765739143089799212) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 112713566560397) (lf 17248878696) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749316948012) (lf 9224263834251578359834) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3293509)))) (node (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 9150485876150976970798) (lf 15906218125) (lf 15906218125)) (node (lf 52232104534087) (lf 1157554859894734918) (lf 52232104534087) (lf 52232104534087)) (node (lf 13503584177088541573166) (lf 127554355527716) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287311014) (lf 8855355999663247949896) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206597) (lf 127552476479496) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 130857453863016) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080612379) (lf 9372080980121890029592) (lf 2080612379) (lf 2080612379)) (node (lf 1564849) (lf 141303619682337) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1044913185855012878) (lf 14832804045) (lf 14832804045)) (lf 114852675792889672121417788)) (node (node (lf 1368103) (lf 9297942731852075089960) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 738678859909857306) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1071965570347876372) (lf 16040911015) (lf 16040911015)) (lf 3522833))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452263) (lf 8855401021365870575662) (lf 16040452263) (lf 16040452263)) (node (lf 131406606491851) (lf 1157555961956515948) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946257) (lf 9224443983734231646244) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394321764486) (lf 7600815242275805528080) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622825) (lf 8855365009061525962828) (lf 16711622825) (lf 16711622825)) (node (lf 2023639) (lf 9076861008551869251592) (lf 2023639) (lf 2023639)) (node (lf 135805189939383) (lf 9076897070334237114436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129237069837) (lf 9297942725255005323292) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 1062924286098153480) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 127552879132686) (lf 14967038159) (lf 14967038159)) (lf 115457138711704186634616894)) (node (node (lf 1384489) (lf 8043681228427855724584) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 1157532867380150308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 1126034055449444372) (lf 136904835915977) (lf 136904835915977)) (lf 3309861))) (node (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703057) (lf 9298239976024551850036) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 8559928836122088685576) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107209818288) (lf 8781541983078813581350) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7674638256168252850316) (lf 8043699229632225706000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 8855401038958056620110) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 7453178237092054122508) (lf 14564368585) (lf 14564368585)) (lf 136905641238713)) (node (node (lf 122606218076303) (lf 9372026939125384740892) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026932878649892996) (lf 1157552656979132428) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1826977) (lf 8781713106670514438158) (lf 1826977) (lf 1826977)) (lf 1056881)) (node (node (lf 128105521160359) (lf 9150548923247225389096) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 1157555957258895398) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 130852219371546) (lf 8255266891) (lf 8255266891)) (lf 3391797))) (node (node (node (lf 86321394720901) (lf 3473785) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025317) (lf 9150666024534118629430) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602709) (lf 8559982879317617229832) (lf 14698602709) (lf 14698602709)) (node (lf 13724936101522781667380) (lf 135253084520516) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14429905049) (lf 7379409281792660979736) (lf 14429905049) (lf 14429905049)) (node (lf 12819325087) (lf 9298239994716249522262) (lf 12819325087) (lf 12819325087)) (node (lf 14967070875) (lf 111060070252556) (lf 14967070875) (lf 14967070875)) (lf 69827243499579)) (node (node (lf 160532187643941) (lf 9371864810638310735902) (lf 160532187643941) (lf 160532187643941)) (node (lf 1035945575865450695) (lf 1157552657113350158) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443580645) (lf 1125991174495322132) (lf 16443580645) (lf 16443580645)) (lf 3178761)) (node (node (lf 1425580) (lf 9150503889449974857772) (lf 1425580) (lf 1425580)) (node (lf 130306155323589) (lf 16375513121) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 8781713113267584204826) (lf 139104396091565) (lf 139104396091565)) (lf 3227975)))) (node (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 9150503890549486485550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197556239) (lf 1157562556476244038) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058031) (lf 135250937036836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997190170869775) (lf 6715299469142098378768) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825639449) (lf 9150512912042392404040) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907527) (lf 135249057988616) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975031351) (lf 130857722298476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6107160603) (lf 7600770212876601507868) (lf 6107160603) (lf 6107160603)) (node (lf 1548465) (lf 725164211529007112) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 6125012664882062114830) (lf 14832738461) (lf 14832738461)) (lf 139105067180253)) (node (node (lf 161631833538599) (lf 8855256902879259574312) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906183) (lf 10335821850) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 1044946171204288532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746023) (lf 9298239972726016966702) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439662223) (lf 1157559260625666158) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991998988336) (lf 107763280150566) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1187857) (lf 9371720687753653223440) (lf 1187857) (lf 1187857)) (node (lf 16845873339) (lf 9371900864724097204300) (lf 16845873339) (lf 16845873339)) (node (lf 5973401673) (lf 5682236762817187397644) (lf 5973401673) (lf 5973401673)) (node (lf 1117028512710705334) (lf 9224434997425697816650) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572230797) (lf 9371765730346996776988) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 1157560353292206088) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 135249460641806) (lf 14966972575) (lf 14966972575)) (lf 140204578889919)) (node (node (lf 57727112241189) (lf 8855355982071061905448) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174317131) (lf 1157555957124677668) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108474212521) (lf 8560027925209495666714) (lf 128108474212521) (lf 128108474212521)) (lf 3227943))) (node (node (node (lf 7379454317793297612932) (lf 3539313) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686383) (lf 9150485880549023481910) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 882780298318872584) (lf 5436416017) (lf 5436416017)) (node (lf 8255348851) (lf 9224281855247157641254) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946361877) (lf 9150512881256066826256) (lf 1946361877) (lf 1946361877)) (node (lf 12684992669) (lf 9371927887421373104206) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 6125057699778824273932) (lf 14564270233) (lf 14564270233)) (lf 9445854496202495295672)) (node (node (lf 8191210140627843104910) (lf 7822176178857304195102) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 1157560353560641548) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 1125984577425457172) (lf 1810593) (lf 1810593)) (lf 2105585)) (node (node (lf 101716168319113) (lf 9371927866530652176424) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 13154656324) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 8707745992987516633114) (lf 68726792478765) (lf 68726792478765)) (lf 3408193))) (node (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 134153036562613) (lf 9372080996614564446262) (lf 134153036562613) (lf 134153036562613)) (node (lf 1786070) (lf 90169080578056) (lf 1786070) (lf 1786070)) (node (lf 134705544077493) (lf 129755660517446) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117658348617862) (lf 9297915701458217795608) (lf 117658348617862) (lf 117658348617862)) (node (lf 17114325175) (lf 9150666044325327929434) (lf 17114325175) (lf 17114325175)) (node (lf 16846119067) (lf 134149814779916) (lf 16846119067) (lf 16846119067)) (lf 140204713140411)) (node (node (lf 125905692598437) (lf 8855392005370522796062) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442438) (lf 88521021014036) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676933) (lf 15570108436) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 59927477723173) (lf 9150666019036560490540) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886822541) (lf 16778535034) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399366860) (lf 9003083049351756234778) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3457353)))) (node (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585039) (lf 7896134300734210031662) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858300615) (lf 1157559258209747018) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407143362735) (lf 9224263839749136498724) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96216999387271) (lf 8855139796094808195088) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 8855401035659521736776) (lf 12416639157) (lf 12416639157)) (node (lf 1777879) (lf 8560181037701221892104) (lf 1777879) (lf 1777879)) (node (lf 13798732086116386258998) (lf 134156391448686) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 120409073901723) (lf 7600815248872875294748) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515681) (lf 9127075848) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 8781343811501069385742) (lf 8523604055) (lf 8523604055)) (lf 9445872513900345131196)) (node (node (lf 127004935774343) (lf 7379535391378320605224) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455598217) (lf 1157552657918656538) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 1126010965704917012) (lf 62129453998121) (lf 62129453998121)) (lf 3490077))) (node (node (node (lf 84122371432581) (lf 3162479) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719401) (lf 9372080992216517935150) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 1157562559563251828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 129753513033766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82208726765350394861289480) (lf 7379517363785671557136) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1126004373065261210) (lf 9298140910026889052236) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 882782497342128140) (lf 5973385241) (lf 5973385241)) (lf 113643749955258445950943288)) (node (node (lf 990895282853224588) (lf 7600977378459460927516) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111478853765) (lf 738678858970333196) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 8781532962685419290638) (lf 761945) (lf 761945)) (lf 9445881521099734106302)) (node (node (lf 89464347826477860678565896) (lf 8855364989270316662824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188956235) (lf 1157562554194542628) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9150634525732254580904) (lf 8707610884998695272474) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424553))) (node (node (node (lf 24740957921293) (lf 3342709) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 8855364996966898057270) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1062924286098046984) (lf 16174948559) (lf 16174948559)) (node (lf 66528306159669) (lf 9224434977634488516646) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5704687637) (lf 9298113855443775946768) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 9298276019115222040654) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978123) (lf 7231871351402665394188) (lf 67626206978123) (lf 67626206978123)) (lf 69827377979483)) (node (node (lf 270353) (lf 8855220868584682405918) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 1157515273717448718) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 1044925280483049492) (lf 2105553) (lf 2105553)) (lf 3318163)) (node (node (lf 8560118009301034123428) (lf 9298275998224501112872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323595) (lf 13556596769) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 9224254827052323602458) (lf 62129722466349) (lf 62129722466349)) (lf 3178821))) (node (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 9298086856935755857978) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230484) (lf 7453232278088559411208) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1117027413064843444) (lf 137452242026566) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10330573028833030774804) (lf 7600869289869380583448) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 516157) (lf 9372081016405773746266) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 9002893890470824935436) (lf 8389369941) (lf 8389369941)) (lf 139654890217658)) (node (node (lf 99517413499013) (lf 7379472340983537303592) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1318932) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 16509747220) (lf 15369543845) (lf 15369543845)) (lf 3326221)) (node (node (lf 11879686309) (lf 7379508373079091216430) (lf 11879686309) (lf 11879686309)) (node (lf 8707800064226900869260) (lf 1157552660737228868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 91270471270436) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p34289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101403b88c1049e3e1e22c80c48f631d443aa8a750ea629dc2ad85551f0e1ec42bb856d0aea30a4331849114d5400e12784590c75400616187109fff24dc03f813e9ffb0b2428286c50e223fd64348fcb910622023d8c7570ea617dc2fc8f870ba21d443aa8a7514e629dc3a38555064e0c6c3d8899d053609347e58ff50d8a21a443587630eca2204427863b0a82116438888c1059201dc7f14ff59fea05a43ab87530bee1d443aa8a750ab6155425e84c114d6296419b8ffb9dba12427facfcb0ea21d5c53987b1133a09343aa8a7505363e1c2e887470ab60c9c1908ff50d8a150c262863b1202213c0858765004e1efc0df4fcb8ea61d443aa8a7514ee0c8418d865b0cca3f2a7fccff3118200a47fbc10b12013fce2af8327064a3fca7fac7510eae29cc126875514ea0a6c3a985f70bf23e1c2e887470abe0c9c192886b10de1d943b3884f0f8218ec0df8459004e23047f9c07701a53e4e33184bd09fe1b1423f8f9310d13fb67f683349fe31d643d381709fdf0cbc7f6c7e91fbb3d0c0b847b18eae1d4c2fc875506420c6c3d88fdd0cf53fae7b081949fcf1ebc7f0c8190fcd1ec63a887570ea617e4190831b1fc23f9c52047618f621d8419a4fe18ea21d5453a87531fa629da7ebc5b30ad53e1e3a8875514ea1d5c53987530abe156c2cc859d0b36267452c8f870aea17e42fb86791fc20cdc1d44fd58b2a15aa7c3c7510eaa29d43a98a770eae29cc2ce899d06423f5c2fc8f871fa93f5e3a8875514ea1d4c53b8321063615e47eb4fe990da22127f3c17304f93f963b587989fc704fc49b4fe18eaa1d4c19283210ad619ec2ca817303bd3f7e19b86789fbb05cc1394fdb807a3f6602480029faf09f47eaca411fa719945f84fd186623f3e2b387df1f9b21d44134fcb84ee29027e4c55b064e0c8400a810a9f8f162c3104fc58b1a0dda7e1c14d02453c2e1e98f0a930316744c04fc18abe156c006800507653efe0c980330f661dbe43a876e9f7b1554193831b024601bc09f4fbb8ea61d447dcc6fd09ee3cb27abc7bb1eae0d727dbc4ad06ed3ed613381709f671e9c3ef81710cd20cd27d8c7570ea617da7d7c7510a6a158a7d6c25902e6077216fc4b90e9a0a5416f868f06121b0c7cb87d89f4f118c7d34f9b8a9a1d447cd4fab862615340ab4fa982c60b3c175832891db024c04888ec9f4f0cdc1d543c388ba14a47d38f9f0ac60f0c26783529693066c0ee4b47968e2d2419446538eae194a7d3c5070a120d4a47cc3c3087d23c6478808f11f13e963eb83089f4718b43084f9f88ba3e7c2b14fa18b1206b27cfc38f087d3e761b280029f37188c2224f998ed620927cbc76510d53e560b1851700fe04f27c9c883101920863b488210a8920262a4843e8f9b140c2f081fd07b61f344118808911b223c4464f9191061f3a7c7c1e5004a0ec27c6c4d50da92eb65d78bad06513e2e2b88350968309641698173167f2d0459f8328977b2ef45df83289f1304d4136879d10da1f427c3c17305a609d27c2c56d0ad53e0e169825906513e062bc857f07f52dee19b83b296f32de45bd83289eff009400147818f0221dc3ff487d903221f279cc5671e72064a7bec7830fdd3dee76387fe9ef3162c2b5478390c61e0a7bbc7330b161ae27bac8830f353dce3a5874f0bc93dc6441884c9edf218c43c4f6d840e02027b5c57d0ad520ee43a883a94371d5c3a98751147e28e42ed8a1a9ed3157c2aa80150006002400284049ecf0c9418d800f001a085a4d1c55f064e0c9403b80ce933f1d5c3aa89a5133e166c4d14f499e920d6a7b2c8190fe13d8e0c9816f1ec33c843d94aed8eae1d5457647618ec21fa27afc3c11ebb3bd41ad4f5b8ec21eea7acc7bb06be3d5e3b087f29eab21dc3c04f53802a01527a8c55f0a9a13cc21f8f4f895a008c07e4f4d800e06227a5c7570eaa16e42dd8379035e0d6c0c98f498fe220643dc4f478012000a537c7570eaa167c2d08a6e95db167c2d08aec9e8b002476a4f0f9e1e159a400c86310013d0e3b087b09e831d5c3a98f369e7b1d5c3a98f3c94bf18343048a5e9e7f00540014f3d841217e279dc5671e731ed443b88289e6f0f942fb4f35843a065a799c37f06b53cc600680029e5f1d543a88ede9e5b2e64795c0d517053ca61ea8f1e9e4f15a43ab87550abe156c2c383ab0b853c962ad8555001e1242791c48b0cf13c8643a87a69dbb1d543a98321063609cc33d4ba39dba2e8a3bbc8750eed3c7e2e48f1d8ebe0efa78dcec910013c6601c80d09e2f031c00980b09e2b161461c4f138d2e28f2788c68f15c13c3e4178f0707813c361e88f0b877e3c2677683309e0f20644014f05976206dc60c4f03975e06dc5ff475f9006159c3af882e9e031d643ef83329dff1d5c3aa875113c22764304898c9dfb007c0014efb88223be61e08ef786be3bd676687fe9de70f44778c3bf1ddf0cd4776c7fd1dd721d43ef4ee98eaa1d44773c4ab0d613b962ad83270642008c256837501f6000c771c04702153b8613f81969dbf12bc3584edd81aa2e2a76dc01b00053b660fc83d51daf04ac0364ed58026000a769c3d106693b462b3835f1d9f20a4766c8770fd91d763ae882b9056159a765c4ad08ed3b26431882a9d8f21dc3da4ec58eae1d4411786229d870dfc6014ec188aa09342cf86389d7f157c2ad83610751) (ReplayFast.packedGroup 6 0x2594480836914b2009c0158ff31181259619687b112ca00ec2ad855509223f247b3800292cb0cb401d87510eae29cc3aa8a7506d229642cd87b10ea629dc2ad8555064e0c8418d89e70bba309461886651482124413e810b0ae2002431ac1d903110cb63a8875714e61d5453a836914b2166c26084550f621d4c53b87470ab60c9c190865b065a279c12485dd058e18ec426884f0ec61d94440886b0e221b14281829d0c6a296a196c32d0ade1d543a9875706d216e433d85890b86196c3d88751064a0c8418d8fad02e6009c10b8005126e1a0c480493780ba1d443ab8a730eaa29d41b48a590b36130422a8747053a1b14435876512ca05743c4893700e6230412780c492cb01743a8875714e61d5453a836914b2166c260875314ee1d1c7fe89650bb6230403b8a5a8d073f24001432d8ea21d5c539875314ee1ec43aa8a7506d229642cd8c250bb6296c2ee89e70cb613042ad832706420cb402e807700fe230449b8965053a18d2196c7510eae29cc3aa8a7506d229642cd8b870ea629dc3d88c250bb6296c2ee89e70ab61554193832506420c6c10b813f126e0cb431ac9011ed2042a196c1690ea21d5c539875514ea0da452c859b09821d1c14e80e10d8a290443781730ece26743e0824d005e06fa01dc7510eae29cc3aa8a7506d229642cd87b10ea629dc535866300760cb47b38bf113ce1a0c2ee8c24865b0d447c5857b185100ee3a9875114ee1d5453a8a6b0cc61d5c539836914b2166c3d8855f0aaa0c841968a5b080a017431a8683186217744f3807700fa01fc46089371ffe0a6c14e8299133a24045208003007600847d646358aaa157c3d887510ea629dc3ab8a7306d229641968a5b080a01743aa8a750b360c941908c250bba279c03b807d00fe230449b8fff05360a7414c899d120229040b981e70076000a196c5db065a30021b4c7b10ea21d5453a875714e61d4c53b855f0ab618d4013836914b6176c5048a6b0cc630c4532900d076529963aa87530af619e2504c7510eae29cc1b48a5b08a21d4c53b85db0a0618d401387470abe156c2aa832706363f5c1958ff9076216648058a091182093c31d884d0ec6201c1ed805d00c23f8a504c7510eae29cc3a98a7706d2296c2ed8635004e1ec42af8327064a034404f80a114122994313860b185d402e7eb833f00053fe67eb833f1efd3fde10380849faf18d4013855b0abe0eac01183270642042c536c4ad01f50da631a80270eae1d542af855b0aaa0da4536833707663c9c2dd856f092129b63a8875714e60da44ce8635004e1d4c53b855b064e0c8453685dd1ff2279a7bfc023000529b63a9875114ee1d5453a8a6b0cc61d5c5398369133a16743d88c2518621a0e2b7868286d318d4013855f0ab60c9419083690b320ecc1d881e506763dfa341c7550ea619e21b4c7b106d230942db8fd686d318d401387b10ea21d5453a875714e61d4c53b855f0ab6155419085dd1fee279c7f988c10d0610141d983ab00ba01f403f8599126e0da44b2866514823dfc7d643698ea21d5453a84b914da0da400149658ea61d4453b82c90a0a1d5c5398459049e057c3aa8a750e8e0c9c4b24fff8ea61d4453b82c90a0a1d5c5398459049e057c3aa8a750e8e0c9c33184bd12cb1b14434886b0ec61d943cd8789103a04cc0608545021a050c0468fab12c91a0e3a8875714e61d4c53b85dd13ce3fdc31a80270eaa29d43a3855b0aaa0c9c190831b06560cdc5358663097a13fc34185990d8a21a43b1880d0902042c48080e31ffd1a0e3a9875114ee0cdc535875514ea198c19c875714e618d401385dd13ce157c2ad832506420ec40f381e5004a05cc2ca81ad0d0630a4316822f186d18d63d887510eaa29d43ab8a730ea629dc2af855b064a0c8431a85990b3a26748058b310766079c2ee85db0afe279c52d8173066e290434186651669402e3a8875714e61d5453a86350b3a3f6c4ce5007818a40163c487650f0f1e4c08046358f621d443aa8a750eae29cc3a98a770abe155431a85dd0bb6279c52d8ff72016401c202805d00ee01fc460893702be093c28282c91f0e1e1c3b1879b026604d480284c512023da48044ff78ea21d5453a855b064e0c8414e900f1fed402e3a8875514ea29ac3a98a770cc6402c5968b35201b15bc33c500b8ea21d5453a8a6b097a1d4c53b86630e8e1b1443787670f8221ac3b287890eae29cc31a85db14b617744f387b10abe1554192831b20163e1c202821706720e940b48c29037e1a0c0b9899c9f0f017403b88c102be3e1a31ac7b10ea21d5453a875714e61d4c53b8747166230941cd83a5201618d4427876510d6403c8068a6b0cc612f4362500d8ea21d5453a87b11662403c612839b074a3004607837908f2403425c901586ba404e19990119dd61faa807c29b053a26740288900a01b1ec45988c2507360e943a8875714e6402c31a884f0eca21ac3aa8a750e8e156c2aa86c50cb6124231ac7b10ea21d5c53987470abe15542a6863b0c6a114422584590c02296c53288c1080a031c222500b849a093c4ce804f118140262ad83270642042a803c7b10ea21d5c539875314ee0cdc52d85db16620e946125005821a1ec43a8875514ea1d5c539875314ee1d1c2af855b0aaa0c9c18d84910276196c49b86c51ffa04ac43585dd0bb61d944f38a5b0f12)) (q (ReplayFast.packedGroup 6 0x250c33285dd1ff909a60a389e70eaa1d445648757158a0c9418d8269042e1f1c4dd859d0f963f04002807115262cb401688d28f971d543a88ac90eae2b143e389bb0b3a051c5d9800300422f2c0da801516591f260148b2c8f8f051c4f382690f830c6c19282170f7f0c840f381df0edb005c3adc005000509a60a389e70ea21d54564875315961d5c5628325064227cc2ee8c250b36167454989bb007a087e7ec81e6828f279c3a8875515921d4c5658757158a087c00581471376167413489f3031217742b98c2484d3081c10f41fd9d9e159a0a3c21f00ba05a43a8875515921d4c5658757158a1d1c0a38a93098211542cd81fd13e605cc523866505860a6436288690ec61f3c13446bf8eaa1d4c33d41fd8492177416381fd0c7609b67b887c8828f1d440a3804f04da234a0a3c21f00161d443aa8ac90ea62b2c2af8327064a051c3328a4702e6021400182df803603420a3c21f001601740b487550ea22b243a98acb0ab60c9c190826d11a6051c4a180890a0a0b240b98a4705320b7c070890085bf056c7c441478abe0c9419380d1011a087c02e816913ce1d443a98acb0eae2b143a38555063601cc4f982490bba0b1c58681fd0f8e1f2c3b687670f42221c09d8711021a14ec0a3814d12dd09b605b821f00163fda10fc16913ce1d543a88ac90ea62b2c3ab8ac50abe156c2aa8327064a0c8418d821f0b32166c2ce8a9313760b7c469875b02be1afc0b98a47058604fc4a1826d07620794085859512123b140708b8b0c5a2e22136c299004e014448484c501c2040c1368f910f2100f62af855b064a0c8401e8f8e8f7b00940f246bf8ea21d545648757158a087c2cd8a930b3a26ec16f88d313ce1d4c5658555064e0c6c4f985dd16a2017c35f475b8ea21d545648757158a087c2cd8a930b3a26ec16f88d313ce1d4c5658555064e0c6c3328a4702e605e44f9808b81161afa16fc55f064e0c9402780d2843f1d442aa83270636087c16f86bf827e250a10fc6bf17ce1d444f3875515921d4c56587570abe156c2aa8327064a0c844dd85c3043e198c55b8491074a034c08588d3121200a45988fbb0e122ce23acc7530ea22fac3848fb917f1087e5f387570ae61d542dd85830ea22b244dd829b0b8614fc0b4821e8d7f2f9c29f87510ae605a43aa8ac90eae1554193831b0cb604fc4a182df1376170c2dd85830536087e3a8875315960c6c2aa8327027e250c164850502b6156c19086bf11a6087c0138a5a843f1d5c3a88ac508b209343a98acb0e8e0c9418981bf0f7a1efc3b1876511021e243ec884f0e22030c1848639011a087c11d8a1a8d7f1d5c3a88ac5049a1d5456487470abe0c9c19280d3004e01340df89090f8213143b385d390de1b1216fc75105be291c5f389e70ea62b2c3ab8ac50abe0c9c192817302f207644f980d30116234a29fc5730eae1d542c481c70b750b7e5f3857313ce1d543a88ac90ea62b2c132866505be19ec61842df8eaa1d4c1328be70ae619ec3a88757158a1d4c56585d30eaa2b2414c82c30cca09945f3857302d21d1c13487cf0fa21d8c3b28869110a1b1435f853f097a13043868ab7152619647928567031616cc414875b0fda1ed441387590fbe1d543a88ac90ea62b2c3328b0f05862f9c2b98757158a157c19383250b7616e40d781d9038e0de40698bd111a6064c0ca824f06620b7c602835d0722304a53ac4b90d8929ce2b38f1b0779279e4f38a418aea3ec24f3c9e704ca1d4c3ab85fd03ea1d443aa8ac915962b142af855b1482198c5398fb10ad215b42bb8a750d7a166c54983a91dd2301c7f78bba94eb2ecc7f68bfe94e71d4c3ab82090bf929ae4698a5b80522402520c9e70ea61d5c2fe87510eaa2b245628a41030217da4f3c7530eae17f43a8875515922b2c5628a4713ce19941048a4094b300740014a418ea61d5c2fe81f517723ec42b68577185230142cd859d14130cc47f3816c93cf1d543a985750cf526763aa875115921d4c56583210636196c332896584fa291a441c79b11061e4249bc76710a1240608589089183196c13e4129864a0c6c001817f000a085a045c12903ea177402f808b16a1170e2e185690b811fde5948b2706fe2cb23fac6c5071621bc3d8c8530fed0da6192832103be0794196c0071da900ee3ab87550ea61d443a3855b0aaa29dc5398a7506d2296422a84c10b3600ec196893713ce09242ee863b109e1d943fa87b114120e2a3d8c7b100ba1d444b2890106d229642af8327064a009c01580d311811ec63a8875714e60da452c84550eaa29d42cd875314ee24dc4f385dd0e8e092431d884d0ec61f2419687b11862199452082c706420c6c0fe816904f924de3a8832d0eae29cc3aa8a7506d229642cd87b10ea629dc190831b126e1994520899d14b6176c612827d0eae1d540c081730b8528261958490933b1d443aa8a7512ca240414e815d06d22964260875714e628244ce80771182093c8028f86933b28243a8875514ea1d4c53b89370cca29044b28901053a1d5c539836914b2166c26084550f62157c2aa83250636101410b832b02d205cc1c5899d0ff609340df8a658ed61f1249bc7510eaa29d44b28901053a0cb43ab8a7306d229642cd84c108aa1ec43a98a770e8e157c2aa8c310d8a176c4378a5b0ece1fdc504838b126e0cac2024a098ea2) (ReplayFast.packedGroup 6 0x3be3a887570abe0c9419380bf01a6238c2ad8321162200ac076c10b121902f63a887570abe0c9419380bf01a6238c05d87630f361d4c58282c90a0a056c05e8337028e01847958132817b14fc2af855b0756156c19383210046042c256899d01f502ee3a987510eae2c14164815b017e1d5458187470abe156c2aa8327064a1e4443480bb14a202f448684c5053a040407f802701c6034c57388e3005200ac4ee8aa701de05a40b989fb00be05141d980ed09210516123832b066e051c22987cc81df1d1c1928321063609f40f380ed8cb6166436240bd8ea21d543ab8b03017a0a6c07689dc817b1d443ab80bb14a202f457887510eae1d1c4348755160612e42ad832706420c6c0858683000e204c13e865b0d8903b619383210ab6042c0228682817b1d443ab87d70ea62c14164815b0eaa2c0c3a380eb01de03b44bd803b052a0b8418487510eae1e8c0ad80bf0eaa2c0c2af855b064e0c94190810b017a1f64471804b019e2b742e1808d170e2d3c09581448fb31d5c3a8824b13ba0c0e0228002817b1d5c3a8804d00a2238c12589dc81771f5c3d187910ea61d443ab8b050592056c05f875516061d1c2af8327064a0a643ec890d147214f425c8af101d603bc4bd803b05c20c240a5808d019e238c05e87570ea20c0c05d814b01d625ea05ec7510eae1d545818a3909822a9c25c8af10a7a1e443ec890d05321f5c3d18753160a0b240ad80bf0e8e03ac077897b00760b84184814b049602f44ee805116212b76025804d136928e63a887550eae2c0c14c8753160a19943a388690d8a1e443ec890d0ab60c9c190810b0d06204e023804513691f6614c815b098a038407f410382ba040a3c5c7550ea63c8a3c3c86d0f2502fe05f8b890eae1d443a98b050eaa2c0c19283210636000c005800504e629443328bf10d7e15bc7e081e712111d965868c1288af1f6418444198ae216e2120c7570ea2163431140bf817e006c2af8327064a005406840bf802a02fc3a8875711c62e24486855f064a0c840118419154e00ac22b801b0eca1d9c0f287f70336067c7cd82408ecf1d5c3aa8751064a0c842c185b90ae62d24311476596262ca43ab87510abe15342228b33083a2b7220cc01b0eae02fc011855b0abe0eac01e85b30002153419283211dce090421f8f9b07ce066c042820703b9090605f87510eae238c3aa8b0317122434262815d00ba1d4c582874715ba113451c8627012609045b98b6b01821064208878b16da1d9c1f3881f028e140c2a2444d8eae1d4419283130336188411d40bf8ea21d5c4718001171224340ae805d13ba00a4125801512121e1c3b28789018a02fc226808d15ba3e74773478780521d443aa875716060a74262815d0f0d1da63b488129dcf1d443ab855f064a0c9c06888e30ab61534226845708a62b745538147087e0f9c1d54b899f92000c5b8c55b064e0c84002810a9673090c31d4b0d966a0e0460249f38b3e27ca584cc0d183210446134ac9859204d2562c6652001250e14c86c48fef250c3fb8bfb07062ffa52dc7570eaa06bc2ce85c3185126d63ab8751136a166c52d49b58eae1d444da8aa68f9316743e44ab78f2621b440e488f8ece1e2a425c84b0f43223c3d0480f9fd2203a549c4ad08e5040e08188830269218643b886094ef15f433d499d8eaa1d441908313051e164477349438fee0e144a147d18eae1d4c3a887d1133a2c124b2c3250636085c3e8896494d73f9c1994a5b8b422772523c57d031524064f1859b1201286e60383d1184126d62ce89b493e700b459649e78ea61d443aa8b070eae2c142af855b07662ab42cd802b165926ee2a286c51f2e20724cec5df13f925be51f860b15c525963a987510eae2c142af8327064a0c6c069821711ce27f403185df16a11f463ab87510fa1250e1c08c0c92131d5c3aa85c30ea22c0c48689dd154e1684480c02f16591f462ed85e113f509a63ab87550abe156c192832103ba0eac2c485b8828f09a43e8856f028e3b72469c2bf03e51f463a887531596051c3aa8ac906420c6c13a8fd3148d1f3e01080028f970e941a747c7866a1dae7f3816e82371d5c3aa858903a216ea045c11b028e279c3a8875315961d5c5628555064e0c9418d821713e61dac04588d28ed70c9408d855f064e034c76a80ce823709a40a389e70ea21d4c5658757158a1d542aa8327064a0c6c08d876b042e27cc2ee8b51166204fc4a1805f11a6010402185c28ed7046c1348599028e279c3aa875115921d4c5658757158a1d1c2ad832706420174002899d16622c2408585dd121227cc262829d00e21b144698873049e1164062876b0f1d046e1348599028e279c3aa875115921d4c5658757158a1d1c2ad832706420c6c013811b02162424262829d0f8e234c038806f13e6250c2ee8b891ffa038432d89648f8f1d441938321004e156c085890904d20c940a387c7137607742c4802b152616dc2b5411b804e0c8419281470ea21f1c4dd81dd0002279c3a98acb0eae2b142af8555064e0c6c10b80d313e6234c2ee8b5100be02e44a18b71027a08b40f5811b01591f1e01387510abe156c193832506421f1c0698a6a8f8f1d543a88ac9053606bc01382690b32051c3a98acb0eae2b143a3855b064e0c8418d800d02163c9c48485bb098a00a42b788d304fa01c40378a4713e6))) (q (q (ReplayFast.packedGroup 6 0x4fc4a8817911ce093c22c86bf0fea023400f801d0182030c02f8061005600a44fe8acb155a278c7d68fa70cf91fd604587510ea604a40bc88e7049e1d1c3aa8b070cb63f24487829d05be166426286c510d621b442784590c7218042af854d064a0c4c0118021088a08ec4b747c98c1628fa3cfc15d02011afe00a812882f30c9c2af832501a6004c0674129800605e401382df0b321e7c32d87530ea21d54583808b0eae1d1c19385550636001435f813f12a2056c3e48aad0b86115426080450082243c473829d049e1b14435886d0f12213c062900300be174409489fc8f931d4c3a8831b0aaa0c9c002813f12a2056c003802705be166432d8755160e022c3a38325008e010c48788e7053a131412784590d8a21ac4368789109e0314801805f0ba2085c4fe41798f3e157c2ad8321063605e43c586bf0756201c001800b04e50c0e3aa87510b0a1ac20bcc7530eaa0c8416f879f0eae0c942e185b90b1219ec0bc81dc85bf1d4c3a88755160e022c193855b0aaa0c8418d8303027e0b7c3e4810b121e1fd4556859b165a00ac473806f00051fd619382df06361554181813f0fb33f0400147c985be0c6c2aa832706061d6c09f42df802a1d443a98fc9121e1d54583808b064e157c2ad832505be2ab401e83b113c6007c3e480d111cd0c0e3a987510eaa2c1c04583270abe0c941818fc9121e1fd416f87d9155a034c01e88e70f92278a3fac01506051f663a8875306063f244878001064e157c2ad83250fb20b7c55683b11212007c068808285bf1d443a98fc9121e1f641958755160e0a7432d808b0e8e0c9c2af83250fea00ac16f88e68fb31d4c3a883270abe156c19283b313ce2ab447387f7003e0342181c7510ea61f645298755160e022c193855f0ab60c94190878b0606042c1d9890f155a166c596802f13c6079c0bcc17900050c0e3c587510ea625440ad8755160e022c2af855b004e0c0c14e84c511c6166c2ce8aad13c60ea4027880711ce01741278459200d238e3a987510eaa2c1c18184c5053a009c47189508fa30f642028aca8607009c3c587530ea225440ad865b0eaa2c1c04587470abe156c487830307520134028880711ce278c02e824f08b2167414d80c50f1a12b44118af510e229d2181c7510ea61f64529865b0eaa2c1c0458747155a11542cd84c10606278c126829b0d8a21ac436884f0c76174409487d11ed22b2a181c7510ea60c0c48749098f3e1d543a98fde92030a6c14e89e300a2243a471c15b0cb61d1c362887110461e5c08047f588aa166c26087f48fb31e7c3aa875304ca19ea3cfc57d0ade1e7c48088e300051e7e2bd87530ea20c9c2aa831b0fb21e7c09f89fd1596114c032895092031d4c3a88755160e022c19283211f822dc40028aad121e079c48048e380461d4c3a8856f0af6157c2ad83a9155a00543fb48c18ade22de2c2856a9147022c3a987510abe156c192832103ce0ec44f1888193e62ab2403c8071e5a1d442af8555064e0c9418d813f1102051c22980bf019e034c0a680030ea202fc01f8889895a03da440c8810f3d114e3ab875308a6051a440c7550ea60c8418d8003068a003c139867c8f3f157c2aa87d708091e2e2bd878a82631414164871102622224411879e90d3157c2ad881386ee0dc42c383b2901b1d5c3aa8812900f1f64403880d0005204e2c385ba901b05fc35f48079dba1f66192831b0afa15d410b47d78eae1d4c3e6c5750bf11e6e1c980548f23022c3aa8751151a16744d447638af615aa240c4e115ad02fe05f88a300ca22da05fc06100c624a2045c7570ea21554193831b017e022c09f894e88a717f43e88b5081df3ec410b40ed973a0f5459e40bb8fbe0cd2045c7530ea21d5c58282c90a0a1d54581874706420c6c05d87631102022c07685d1158a1c444608a5081db114c05d8763017e1d5c3a8855f0aaa10142408f6901da03bc5738337154d12063a88757017e0c6c192808b042e27ec2af8453064e017c4718f6901a5114e04580bf0eae1d44192831b028e114c10b89fb0fa201945a84453811602ec3b188810ea61d443ab8b050a0a1d54581874706420c6c2e88a41158a09f452843db8afe0d42045c08b028b001c79f40bd800e000a045c0bb0ec61d4c3a88757160a1d5458184810cb6199452883db028a02fc3a887570abe0c9419380d311c61d4c582850502b602ec3b1879b0902196c3aa8b030cca29441ed8ac900c2022c0768ae70ab602f45bd43db8eae1d440768ae70abe0c9419380bf01a6238c4038753160a14142ad855506421e440858491121a0cac19b814700c2114c3e683da89031d5c3a880bb0ec603b4573855f064a0c9c05f80d311c622043cd8753160a0b2428287470ab60c8438885d10902042c48680e114a21e4405e83b3066e051c03087cd8fa22c440b9802913b91e463a88757064e0c842ad810b121a0384528855f064a02fc06988e3154e2424077817300be27ea240c7510eae157c1928327017e034c4718753160a14140ad8555159201840458405066e051655387510eae157c1928327017e034c471855b0642042c58a802b121903b63a887570abe0c9419380bf01a6238c440880d0f361d4c58282c90a0a056c3aa8b030e8e155433184bd0e2217440768ac9090201841958405011503b63ab87510ab60c9c19080e301d9) (ReplayFast.packedGroup 6 0x1d54583808b0ab615541928321063609f40948a530b3a278c0f3839300a22e0c248890f0207039457540c5817a1d4c3a88755160e022c556859b018a040c094c0a118522ecc3a9875106420c6c14c410381161d4c3a88aad08aa1d5458384c100960d542cd83890ff2208c43880bd01421d5c3a383210636161c2dc857104fa0b7c4a18a52818b1d4c3a88aad064e157c192802701a2239c05c80c4820315e479e40bd82521d4c3a883270abe0c9408088e7017a0342080c103000e04020dfcc070337164477441038252040c0a1c00b000503163a88753064e0c842ad810b121e02843aa8b07011600ac0628b3508f62c52081c7510ea60c9c190855b0216243c0b4804b0142022c2aa831b027e066c4a880e301c22bac52984910afe040c02f806113fa2b2c0b9833713c62034440410386561d4c3a88755160e022c1908313162203140148aad13c60cdc5a08452809704a40258002809f160c2dd404b82061d443a9855f064a0c9c02580d111ce156c2aa83210636042c09f890f12a2050c007804f03372cec58a80b916b5040e02581290206000a062c4c508b2093c0af859b005603141c581798f1e1f743fd41438ea21d4c19383210ab6042c48780a10abe15541d58491155a2bac01580e31629040e05087530ea2157c2ad800d00160eac16f87651559012e3a8875301161d54583804b0b362ab42ce89e3009204060948002809f02843a98751064e1554190831b027e09f44a880e114a5012e3a987510eaa2c1c02589010096050c08083a5009e1d443a9810311ce057c013819b10461e3406180c5037e215c3ee87c510a2214c4378755160e1d1c0bc89e300a2076448784c505be1b120dfc05d01161d4c3a887470abe155431c863b0a3a17443e88bfa82f306bc02e87570eaa1d4c3a8855f0aaa0c9418d81bd037e063c0b481790b0616ec2b68405042e2b2c03189fc83371d443a9810311ce012c08083a5009e050c0138755160e022c3a387c310aa18e43008179031e07444f1829b0379040e025812900eb010c001404f804e02843a987510eaa2c1c04583270abe156c2aa83250a86150422c845111ce2b2c067804f009a01dc03a805d13c6243c4fe895105360b1408180e303350406025814301161d4c3a88747064e157c2ad854d064a2dbc1d48c0d0a3a040431c8459089611444738ae31596033c1f3843e8203012c0508c290286009c3a987510eaa2c1c190831b10a2215c42987dd0f8a0404487805113c60a6c0df816905332e1c13e826714a504063ca8b0b0ea61d443aa8b07053a1314080414381161d4c3a8824d049e278c02788e68097009c05087530ea21d54583808b0e8e2ab422a84c10286243c14c8c2916de30345c3847b07161fe441188550a3a18e4760824f13c6012c473451d8ea61d442af854d0c0210742228ae288f702843a987510ab61554195847d03350a663a887530286243c3aa8b07155a1304045845501421d5c3a383210636170c0e881d9009609f44738a53049e0a640bc86010b0618e42dc88510ae2214c16f85d282f3157c2a68325062605e20a1c7530ea21d545838aad0982022c22a80270eae1d1c0ae829d02021e5c3cc88230fba21c43fd86c507160cac0a185c303b20b7e05087530ea21d54583855b0aaa0c8418d827d0922294c3338aea82871d4c3a88755160e1d1c14e8aad0982009c0ae81010f2e208c04584550f321f743fd8389104a2154193855f0a9a0c4c5b782df0a8a050c20d897d15c6055c21f844509ea18041e586330ba23da20a1cb6f0ea61d442af854d0a4614740a18ae315fe2e7c27a843e85bf022c3a98751155a11540138755160e13040ae829d02021e643ee87fb07160cac3a38797104621c436280a10ab6155423d819a82530054094419b89222baa0bcc44504760b7a094c02301161d4c3a88755160e04a4556859b0abe15340bc8b6f181a16cc60c843f08262b8a0bcc7510ea6157c192832701a2239c09487570eaa153418985c302f2111416f819b04750b7e3a9875115c6022c51f860b05bd16ce3a887530abe0c9419380d111ce022c3aa8b0702522ab42cd800116de2cb445187f7017215fc1a783e7169d05e63ab87550ece170a094c7570ea61d442af855b0a9a05e44738129080e0d9421f867d002a0ec42c18f9b043205e43ab87550abe156c192832107620eac2b885bb033607742d986bf0f923d2c58e80b916851f2659480b916951afe000820707ce02122d9cb6b1e962d82094c7510ea605e447387570abe156c192831315c604a400a802300420ec416f823b0b06188216fc7530ea22b8c3ab8a3f0c4e024c5b94179864e157c1928f1882531d4c3a8808b064a0c4c300860b147e008411d40a18ea61d443aa8b0701161d1c32d82df0b3204a47e4890f02ba0a7426286c510d621b43c4884f02f20174050803911ce093c22c8639018a18040158029155a278c2d9867d15c611343e4467d8abe15341b2844480731d5c3aa83270abe0c940688039006e170a050c17900ba1d4c3a88755160e196c0948fc9121e0a7416f85990e8e1314362886b10da213c3c4815d0116023406088e7013e028451f8ae30486112c30586388183093c22c80c082f31d4c3a88755160e196c0948fc9121e0a7416f85990e8e1314362886b10da1e240ae808b064e156c2aa83210636)) (q (ReplayFast.packedGroup 6 0x26760cb85950b1e157c2a6831b06262d94116801d03e6000c15f814d110202b44ce843c906303dc41880ac935b01c410b4869936a2a842ce89ac8f4f05c419fc5671f9a1e9a0cbc7530ea23ee40cb85910aaa15341908313051e2d9400f8003095a11cc23b833f06e210b448684fa867f15a42ad855506c60cfc43480071ff524260a68909015d275e3aa875101162bf42ce89d694631d5c3a9808b15f21b8454141978ea61d447dc8196945f17144164a1f86be1844507ca050fdd283633189c6941715a43ab8753064e157c2aa854d064a0c6c21e80b100e2034c10b800907fa17da3c4c7570ea21e223acc7590fdd2816431884293cf172c32c87290eb9252e1ab894a93a33b1c3f049a98bb6051a4cfcfcf06691bb6376856692f7173c27083c090f3168456c475d8dea12063ae8878832f2d940cb848092df172c768483196e20c9c2af832512dd1b963ab875515462bdc2d089d0832f1d543a881970dca279a377c7570eaa26a2372c58b0abe15343578999029a10f44bd41978b0a162c3aa875106360c4c15f81f3043212bc35a827f17da2fe45e185cb032e1eec3ea883117ce1b943774995836e05b2377c75506d21bbc4cf89cf0b3e167453d448196ca2814240490d80362652240c59706260c841478481064e156c190801b029a000c07a890d008a042a486c7570eaa0c9c2ad83211dc6170a240cbdd06260c841478569064e156c2aa8481003603ec00184730216001c0048ffa8903124c486821917462fcc2408407140f0d7c5fc87ef0b961ca43acc8631086184a240c75117f22e6437585cb0e52012c3ac83cd17ca1044240475986360c4c15f81f103ea15a43aa87530aaa153427d846f079219e41e78bf10eb20f940808bd917563ecc7e68566921b0c4c190828f063607cc48682be940b0c4c5b2831b046a07cc15f831306420a3c48649fd95c2288c4fdc60915b1228e3ab87511146287a4f3c4af0d69278652e868d15a126d63ab89b493bb23e45f349cf91f21d5c3aa87fb0dc2267c54385a114f11fee3ab87550ea61fea4e6cf6506bd26d64e68aed153d23e63aa8751011626d447c859f155526263ab8755131127062ce859f141d26a651a898b0b4228324cec4f51f79266627a8476921b053400d890d020526560a680fc8fcf20641bf87e70661262651889890b3a28ba4bec58917cd20b6416856692f70c9c2af8325003603dc00180af16e225be01f80d292bf1d5c3aa895f14de29542ce8a5692cb2eac0038b2492bf1d5c3aa89971332166c4ca49518b1a160c4a7c55f0ab6250e1d483b11253002479f490f9e760652486c00312130c9c2ad832101ea00fc0854901937e27042cd89aa91f31d543a889b513c10ebe3aa8751075d239e3ab8755144628842cd8a0a91c7086444048a395a6182456743af875e228c346868b1409228e3a88755075e00ec3478a329103006c0a680b4908321dc420486b8b36273a429cf3b032d21464188566909f20a42b3482588ee201e249835e8ff72c044ed85a115491bbe2af855b07523d141d846eb8cb22fca373c6ef0dce012a372c5670dd61b9402547f78f962b5c3708ad48feb30bc2088c0e8fa3001479f47cb8ea61d4453e8a810dbe29fa3e2c607117202444af47c38abe15342c78595087903b61da80ed09c21e5a3ccc37f066103b60768ba08f2f2d641ea8c348c1b1834305808a8f2b064c32c8f3a8f272afc55e85dd13d51e3e2b3878d9d9e0d6a3c4ca0b1536182454a405b8aaa156c2488321063609f43aa8b85183230845fe8bb1183e099c23e86bd1499016602d800100b11d9e16b813e8ecb1d3c126859f0c751c3e12d80ce8d7f173430883bd1e0e211a341c52b0e890ebe5038f1314610eb61d68559075d19f622d88f88c73118c28485628c671d3c31c45d388d6033a2d9c6750a221c8209fc163027d150e07e80f9002a0aa4085454185921c3a28ec56d0a720bf445b874488f700242b887ca88a715dc1a744518aee0d4a20cc5470a96100216fc4c90a5e11742b14103803602b205ec2671ae502862a28ab701fd012e18d83210aaa156c19387510ea602842288419017a243c248810300962bac09f895101ce294c13e80070d0502f605e804b80961064009845101422e34001800705bd02f622880a10ea61d44193855b0aaa0c6c24881030179106622880a10ea61d443aa8b07064e157c2ad8555064a0c6c08180d311ce057c804890f053a131420c886d0f2603fc24880bd827e02f220cc7510ea6157c19283270206034c473845113ce16640458459049e057c025808d0e8e156c2aa8789109e030c801802b0052174455689e3080a0eac5658453003e25940ba80028207106422880050016040a229c7510ea62b2c4fe806308a5114620c80a10ea61d443aa8b07064e157c2ad8555064a0c8418d8009001a003c09f80d304fa042c4a888e714a6243c0708b8d162a199c0158aeb067e2ab220ccedb00950b167ab819482533f6c1d840c5845a07ca05ecaeb01c62542025c7530ea21d54583808b064a0c8402580bd018a04a414c8b6f0b36167455689e30726079a14cc7570eaa161c1c88418825302f406280a105be2dd2062c0bd00960314094839b0722040e05087530ea20c9c2ad855506420c6c13e810b05be1244529890f02062e32094c0c5017a012c05087530ea2) (q (ReplayFast.packedGroup 6 0xdb601c87570eaa157c2ad8325064207741d585c086d70c9419081971ed207720d0c65917961d5c3aa8753064a0c842bd857f0aee2f440ef8bcd0d7a1c242e38b0113be159c2cf878c833f157c2ad833d0751065e01c87570eaa157c2ad85c10b7615b42b88f69075503be2af855b06720ea201cc3250642068401c85870b2a293201cc54d0abe065c04680390b1e11140d0819d033e16242b48555064a0c8418d81ef03e60dac4d7800302ea079c004800507fa03ba1b5c54d0abe065c04680390b1e11140d0819d033e1d5c3aa832706360c4c7d5897d057e29f43e180030dda0dac47388d50f6900e60cb808d0abe153446b844500721f0c4d78f2c8073065c0468313064a235c11d81f303de15342af8445034215a42ad8555064221ac79689af057a2f741b68039023e11dc23a80f1000605d476e86e486db16140cb808d06260c9411d81a1035e1d4c3a888a90f122f4c6108c41144e28940c985cb0dbe1eec1e087d5100900e60cb831306421614147808d064a08ec0d081af0eae1d543a883270abe0db401d835f0fe220643dc803903b20344346403986260c842c2828f032e0234192823b06da06840d787570eaa1d440ee80390d1b21a43da868d14be06545e740398342065c04680390082000a46bc58310d721ac0d048d591ae023c461859b11a9235e4b8859b12cd22a65e9821d187121a64ba808f11b51ed64b9808f11ad1b960ee8009092100ee3aa87510dca3c4401d46e58d161a5c530436b864e157c19280d1000a033a0d0c36b0b1206845f341a3857a1bfa0d0c36b0b2a15342af8197011a163c22285930342305461c841d0dda1aba0d0c36b0f6a068c0d085950a9a157c0cb808d0b1e11143aa832706360c4c43488f90d5e257c3e1868d079229f44d782bf1f5607c400189a314de1b944548c110e52305a454c41d1d8521a6376836a8f8b30443168c0e8f6b0dac3768327032e02341b585950a9a157c2c784450d5e1f0c4d78fab07921d5c0f786ef1346024c04a88a9114e167c45246ed8b2a16242af855b07520ec430fc0171e8d0dae0cb808d06260c941b5823b0b162fcc0cb808d06260c941b5823b0b062f9c0cb808d06260c941b5823b0b160c841478fbb0b1a160c30f87550ea60c9c18d86ed13ba1abc4af868d17f22f742098be5079226bc15f8fab03e2273c4d186e50b3e26744d246ed832e0234189832506d6254411d469d8d7a1a72372c96901222322357c75712021abc2d0859d15291abe3ab875515b2167c54b436b832e02343ab87550ea20c9c0f7836b0d5e16342c3859117a630ac61c821d0dde0d8c52e841718420f244d789a31f561f1452b46af86d6065c046855f0a9a1abc3728bd30b16161422289c114ba2f2a372c6af06d6065c04687570eaa1d4c3a8855f0a9a3eec79686e5088a26bc3e18a2714ba289451086ed0b0a170c3c48c15188230841bc86030dbe3d7a376c1970f863eec3aa87510b2e30346138c2d1832180c36f83c10ffe21dc3f687b506be3cd4249827f0d691b962c1858b147e30aa357c36b032e157c2ad86af17a6162c2c2894314651abe1b581f303de065c046855f0a9a08743c48f2d0dca165c2228c270dda1abc4a789990f8621a2376c5971e5a253c4e946e59e5a065c10e87891f7602343ab87510abe153419083130b16189c6158c1518820a3c203843f0dd629d427a849306be253c3f689dd12be21dc0c888290dda1b923c4c5831e290ebe0dc819486d70dac3c483af0d0a0c84189828e875f12b41d7478986d61a140cb808d0abe15341908313051e3cb43c48583088a0db43e189af89ea0f323c4c94f0dde2f9a1b6ca030eaa1d44513868d14450dae1b58bc30b0629fa1b5c68503e6065c046832706420c4c4d7858d051e2a045e78bcb0c1a0db452a8789057a0dac1b38fab01f90db61b18a5306d92a062c68a7f832e08745f649af8d0a065c04687570ea2157c2a685970c4e10fc4d78bc294fb1d4c3a88a7989e61bf253ac31b062611dc4cc84f3057d26be342831306420a3c7dd8f2d09ea253c4ee8be70eae1d543a9895f03221a344ef89d9135e1b7c5fc4865908a219243dc84510f529be2b48f411ecd29763ab8755130a288c2ce8a2094af022c51e859d132129563aa87510c1a08745e58bd317aa1ca40458ae10b3a2712529c32106262f2c5e988f90d2e0a3c4af4a5189f23cb2526c1df03ca263600388798032000a3c4c7890eae1d5443c88f890d32634480436d832e02342ca8313064a163411d85910b0e0c841b1836d10d22f2c6138c2b043a0a3c1d74a3f929e1bba51cc017000521e6480887911cd27864f08ad28ddf1d543774a33811a0c4c192823b0a9a157c22287570eaa2f3c5e589c10f1223e448088798c1221e24e9c54d0abe065c046858b088a161410e8c2712be064448087c3012602541e483cd1346047c45249018eae1d5448046e58eaa1b924e0cbc7083a2f3a4c6c1b9036e2ccc0a28bb68f8728cc3e18c108ddf1bbc4e0898d0b36260a372c6e5135f274c2cd89ae90d70c9419081df028a0792434c75510d621a2519c417083a302a505c709182526d61e88f1e933b1b844ef486b8eaa26d4576886a8f87104c60e419796ca1d443a9899d0dfa065c2ca858f064e157c192822d003a07bc00184f30f86282c0588007040e034a022c04501f5) (ReplayFast.packedGroup 6 0xfdc3e187c911b501f62a6855f0342067c222803b01de0c6c189836b135e0f2415f81f300fa06640cb407d81de00ec1b5854d0abe06840cf844507920c9429f88a306360c4c4d782bf03e2085c1f3807d03e600e41b6844d00050db607780390eae1d542af855b0b8206ac00b83aa84d314fc01c87570eaa16ec08d826886d700ec0d0819f06d61bac4af836d09261b923e5c5cd07790db6077855b0aaa0db42b8856f0e03124423946eb8a9a157c0d0844501de1d4c2aa8c3b183a2dcc3e1836d0ada15c42b783fb185e300c61b83d10e122aca1b6c021000603bc29f80390eae1d54192831b0b7216ec08d82690e0206640068fb112cd0dae01c803b004203bc0d581d1033e06841b5849306da257c372c80317f10db60cf81a118762dcc37587cb0f863b421b5c3270ab60c8408580fa833f00ec077801d000600e43ef822d033e03cc473403b80762f72054c56d0ade282c607403b8342157c2a6832506360c4c01d80a9088a08ec4d788d2815300ec077803906360c4c05489af07920afc0f8801b032e15ac001817506d502a61898321051e00ec0778039064a0c6c1b684f5057e07cc0f880a90156000c07a8b710ad615cc2b6821686db00ec07780390eae1d54372403b834200ec5b287c317f21f2c37589010342157c2a6843d06260c8401d828f16ca1f0c5fc80ef064a08ec484855509f607cc08f803910622f4c45480fd1e9600542b9857106d9242637587cb12e500ee2af81a10a9a10f42aa832106260a3c01d890909f5238e147890c8f8b1ca4611403b8abe06842a6843d12860c4c190828f06362fe45f98be5082200ec3e28a0711c60afa484c01b1212000a4e0c35b133b3b343d4497d8ea61d4437e4967842e07ba473c0390eae1d54193855f064a07bc081807101a6010402185c0914700e43ab87550abe156c2b683e50b72046c1d546e58796006c0cb80030e021b942dc47018abe156c7ed870081df03bc5ee487d856607d40f84827904e159a077c0390eaa1d4476f80ee905308b400e80b482530f3408f80b481df1d4c3a880ef14f204a45fc419f845a07cc18d831310520afa077c12901de068401c87530ea2157c2a6843d1786250c4b3895f17f215ac37e8bf3033e124c26e8be50b9a3be20cfc473033e2f9c41887570eaa1abc43e81991146239c34589fa92eb1d7c1e084dd12e7240423b49678072259c2b549718b9a3c3a4b4c0090761259e01c8325064208b400e80b103de06a40bb80030082079a4a8c6fd129f1374787483180761d543a889e08253068401c855f0a9a0c9418d83130db2250c094894f106121f63aa875101162b842cd8a9a906303bc2af855b064a0c845e58bd30e52022c3168bcd0202077c47c83a90deb15dc7a04129928603bc0d0855f0a9a10f44a886f51062257c43e854d0dea157c0d0843d128603bc4a8883112be04a45f346f581de250c2af81a10a9a10f44a886d906360c4c15f87f712be1bd443ec49310071bac4b746f58342250c077855f0a9a10f44a886d906360c4c15f87f712be0acc37585cb02523064615872908ee13741e086f510fa200a094c6eb0b9604a439488d7184104a63aa87510abe156c0458ae10b3a166c4e281291535259610781f092bf1f0c2088b6c92a31d543a8855f0ab62f2c5e98bc90e5210440458ae10d7a166c5e88a9b0f160ea24a7c94f057e07cc0f8822d088a0f24010856b0006060c2f9807d042d253e0d080390abe15341928321135e1114116801d0fbe20a40f781a9000603cc0ba8868928706845f6490189263b4246bc75f0782235626e847690d740441ae486983ce0104056483180720c9c2af8325045a007405881eb0352000c038804101a520a6116801d029a20c400148259dea0f023fbc22d11011fc601080fc8fbf08b400e81ac81df03bc3ddcfbb17f11ed615e81f281df00e43da80391e5e1eec79684f501dd02ee3f5887501750da6809835a81df1eec3c6818f0342157c2a683cd079611d423b8407088a0f3c07784790686124c1b4835f0fd621d43ef833517fe301c601872911f11fb680883308f7700e43dd87b59e5e30340d08c110db21e340c7855f0ab60c941908c150f6a1ca4080857703be0ea447c47bb8dda3cb40d087cb0dd6159c41488770fda063c1898321051e157c2a6843d064a1eec1af835b092600ec1bc890d187230ac11d8b65043a239a3ddc55f0342153421e87c316122d9447187ba8f97172c2e78c1c8f8b1f2c37387530ea21fda3ddcf39036e06e400d896500051ed66088c15181a305c3e2872901151e3601c856a8f13053409347858172026a380c33b075506860d086ed80723cba0d0cf2d0abe1d4401c87570c4215343118235087e3b140d084f5079615ac372c57306d715b41b541a180721d443ab8623046a3b143728bc717a63cb42af86210a9a10fc203875309ea0f2c1e7882503421bf45ea41a180721fac43a87df0ad62f2c0d08475178a11e41bf832e8dcb3cb42af875100721d5c310854d0c4608d421f8219080e3b143728bdd00723d2c2b9856d09ea0dac1e546e597ba157c3a880390eae18842a68623046a10fc79686ed0dca124c4cc46ed8ea61d4415e8a510e011b9601c87510eae188c10c8621080e0d7c5f387ed0fe22fe443b88190dd620a43dc85670326171c0db8beb02022eaa346c8190f09))))) (q (q (q (ReplayFast.packedGroup 6 0x105c5b749858eae1d444c8898b0c0e2612596c3250642077c2af855b07661bbc60c8bcb165a2dbc5d981b5082e2612620c6551667066c620480d807609040d78b3310193d2e0a680ac9e83010c0694f3f824201bc0564a379f9e0cca51aca290d3d27f651a87570eaa1d444fe4a2d8c0e28da514c865105928763ab8751145a28a43038a1c9e7b00e45714f3b985a1ca46154f2f8c06159a613c02503b920364068c269e573fac0b64f27909e200c2d44f238822173478fcf5d07793c6e00e8f30947b07147884a358c1a1d5c3aa8751146a181c51e4f1990021b6c41546e38dc61ba40254b3380722cca5e7c6fd18752cce0db81bb035e2f3c7888b329e2b0dfc5044f1387da0f22788c01703513c26377860d0d5d1fb61bf87ec9df340441ad47ed8fda0d6a774c5790ad52c767748b2d036e2c72774c1b503762f2a3dfc3250f7d20362b6880c9dcf0a9436a4ee389a613342394edf8a260b3c09e4edd8a0e13ea768c1f3079202ac7614ecf801e0d3a764c2570c9d3b1601281ac9d870be40ab405180a20ab40854ec1899e131c1b74b698c5a2b642f34b6796ce2da42b14d5d8d7a169266fc3790b7930e605a80af182f09540694c15816e01aa609c411077930463bf8804981f13340854c0d8e1a3f2c7d24c0b89262fee23c847297bb160c2b54bd1892611e42384bc789ee11da5e1c53702ad2eae18b831d04ed2bd61e88af4973b13dc7654b9985a609441944b8d8b1a0dca5c4c6bd0b5119ae35e866a970b11943294b8387aa0f446754b7b87aa0f4466f4b4b8b122d2a5b9cd29070231325b6c3850b4d2dae20983bc96b70e046374b4b838e06a25a4c26f148d2d063fe8b399dd63b4a387c4670e1d2cd623e8ed29653201c2394b2589ba3b2a58ac379154d2c4626e8477092629e2540c3a515012c1e256873d06ea11745834b0d88f211d2583c37508ee0e5c56b4b058e061bfc17b86828e431c1437e82d10e412c0e15286d2906b104c41a835a95ff03546ae4afd895211da57cc3d115ef20ac2b388011fc22bd61df8af189ba11d4576c47906692bae2b88391069d2b9e27b847495c712b41ba4ae18af6122c1a94add892611da46ac49311a92b6641d882687170e2c3d8854495af1394276856295ab13242394ad3801a0d3a568c48708e92b3e2458472959316245644acb8ace104c4e64ac9839e0a0c0d54ac5882229ca55ec4650c9d2ade22f864e955b3d941ae4aa78c5a169a0e5c1cb03512a8e0918163026e158a550c56f0ad52a7e01081a8953700241c98350952f0e341b94a958b0e0e441b94a8d88c210f2543c1b502d92a0e0fe8a78950300247c54a7f88b60d3a530c58714c129e6208835e86b310441ac4a75880e2202537c4dd078129861c8837494bf07f41ae4a5788f20d4a529c3d114e529467e7811a949b132c3694a498ae215aa51fceed077928ce14782a301ed288e0dc8f38941706d479c485b86fe0d72398c85b0e61281e063805494070e0c1ae49fb870a31b24f0c6bd0cd927760b2816101ed274e2098ef7077927161bc835c92e705340814967880e29ca41ec57f1079257e1ea8a729287119c06849098a320b6c09f42298b1e08a40e081a887eb0fd41a948f187aa23b605c806a91cf099433f48d387020d72454c1bb02d9228e0d7816c88af090c22b4891847206a243bc2d90e4121d61e8886d9e120ef2431c7e3103617a242dc82111212166383862b0bc521162bf8352908715fc0078352907b003c0c64835877a0de41e7834e90670f541de483188260d7a417c9370a8914763a8851c8263056c09848238e963e4a40fc8ed11e11e6e004879a8a831d2c2a048198e9e2ce23fcc2a71f051b163a686c48d871d34361413382b604ca09ac15b02691cbe3a4872e8e631d2439846c18e9a1b0231dc74f0c7503fe0ae80fe8e1b1d2c38647118e961c42385c74b0e1518de3a786368fab208c3fc477f8faa1dfa3bac7d50ee91df640c877c8ee720643b9481790da205a40ec84510b5206e431883c8ef7218c3bd480390ee20d23b8c8770ee11f7643a88588fb721d44194567905e159a2a2c81f0a891f2640e85448f87206c2a247678eae00e43a886208ecb1ca42e58612829305640a440c382be030a0a5c15902951d1622a87648e8701e43b3467d8a5219f2341c7510d0516ce3a985b28e831d547c6470f82ce1c3a2e9c1670ba50f6e00783da8183057c060473f8e9e400a39ec0231f6d1c962678fa68e47002c7b640d382ce034a066c167019903460b380d08277058c09d40cf82ce033a09cc163027104f60b1813c8ca31d5c328464f8eae193a326c7570c99192e3ab864a8217059408547218ea61c9236bc7550dad1c7e3a887448dab1d5436a46d38eaa1b4a0abc16102ad1bae3a887428dcb1d443a045c18ea21cfa29fc7510e7911363a98722888f1d4c39044418ea61c7a120c24100750db616b8f9486d7163c7624309861215147cc87da864f0c243ee87da8607053405742698b1a10e400f83768343031c042419f836e06520cbc5671d92210a077c4470a96110201dc0ef007612bc181411b87a20cc2054c709149101260248ed480773eec01d407d8b9a171460d403b81de06843ab87530ea20c9c2af854d064a00ec0cf844500fa2dac6088c17182a1ca402580a9023609a4068878b18261c2460785f71e82) (ReplayFast.packedGroup 6 0xc6c18983fd0b362eb41c289a11635166e02483cf0ecd012613a879b02020a641928321130a0dac0ef8ae306f223e402487570eaa1d4c2fe869d03d2275c4e786e10b3e166c4d247678fae268c01d8767080e29cc2e7897d148629047dd8c0894871f5c7dd8c3e92fb26141b5879b00761d9c203804904321ecc3fe83bb09ba25f45a18bd4948309d43cd810105320c94190898506d6077c571831b06263c84775833508fa19a40b781b716f1268e13a879b02020a641928321130a0dac0ef8ae306f223e401d81a31e591e6e01d8767080e0a643cd8a430fae290457d8c288f3700ec3b3898508720a641b58bcb02020c9419081df1766101c02482190eae1d4c2bb8fb10bf20f3c4d18a890ffe3b1c0c98b1d00321e6a521c29914862ffa596c65717e1261601c8a31130a17342e78fbb1875261601d81010fae157c3b386f50a9a110c024822d165a26145a98f2c930b09d4192832106360c4c5d6838513092d4e01d87d704ea0de40808299064a0c842af87670dea15342218049045a077c59688f915c6068c10c8b5310a22f147ad8b4283471d4c3a886db03461a424c2c299064a0c840ef803904ea0de4024883f06ea1d9c2af86f50a9a110c0528407176e2c6c02a8005096626125a9c0490076157c3b386f50a9a110c1168299165a09d408083250642077c571837911f2101c3ab8753105620041de83c1079e0f4c36f85fd0d3a083c5ac4b43836e064a596c7d700761d9c203829917fe29046148a4315f72a145394ae386f21d543a987fb0b3e166c4ef476784ea0de402480390ece2aae41f837294bb07140c4478b801e000a14cc27506f200e43ab87550ada16e213aca5d04ea0a6401d433b84ce05ba13aca5d0f1609d4614803b14ba012401c8aab0ece20fc1b9833b00052aae13a8101176629742bb8fb10eae1d4c2fc81f5079e101c54487fd1e422a2e7da8b8695131bd460c83bd0776173c26e897d18592a1632a819b185529f66108c1f14f719542b34a5d8dea1d5c3a9855f0aaa29742b68a7b0bf129763eb827514ba30a23ebc6f50eae1d4c2af85550aea1f5c53dc5f7041e0ff252ec27517fe290c1988eeb14821bb46158655104d290e37a8c190eae1d4c1e783d30bfa083c5a74a418dea30642e78fbb185928c62bb856a84eb1bb413a4a219f9e0cba4ebc1f500920864080836b177e2f544eac1b702da3d840c947bb9eb620e213ac2750f75269e2ba856a80b715d402d480d857a2592373c80d0dcd09d613a85990dea01242af85550076269c4b2879106760ff452084ad0e010cee2bb833b1f611e467ce80030ece20fa373c7910dce275a4d3c03b0dea01243ab87530abe156c2aa81e90bfa17e419c83b307fa268600c875a901b1d5c3aa8753101a1b9c36f8a89151616744d3480d8ea628c4406859d13aa1b844d0480d8eaa1d4c57d86e115091bbe2e78a7284eb288440686570dea01243ab87550ea61d4413a8bfd18421af45548aab0dc21b7453d856703d23f8437785fc84eb288440686570b321d543a885cf04ea301c08086bd1556213c3948803180616a41b58f03178909d62e7880d0cae196c02487570eaa1d4c3a883210636040452e86bd15522aac2b386e11fc229ec0f485fd04ea0f3c5218669065d29763ab87530ace3f8419883cf07a617f41078b56944315dc3c646f58dea00ea4c8c37f0f1d1bd637a89911442300c53e8c090b96203432b8049107e08643c6856d14ba1ca40df4a5d97fe213c43088411322300c01c8613080e0ddc24981bf144f1af434c4a218092264441f880d0dea289c5104a5589ea3b2a513c03915c6196c1b087018ab615543804a2194fa20340248991107e00e41b983c9135e0de41e783311fc22fe45d18657132b172c2b3499180721d5c3a8842b0c4120364068bf093173d941ad4989835e238e0fa816c907f0c94189801f004a08ea406c5750f191bbe1e783308d3b01243ab87530ea217f40f486fe8be71ebc0b642418caa1a7203ac21d0325012602480390ad607bc2f983cb03e60c6c18984f309ea0afa024c24100721d5c3a9855f0aaa04042b585770aea180c1fe85fd03ea01245a98c1d18062edc61b83d3101a05b43d78fe1066a11f45c54049807600e42b5856d0202090403a8321064a00e401281a903ce00e401281a90abe15343778443007212b402483748ddf00e47ec83728c07083c0f740758c06040401d80390ad615b4192832103be15dc120855f0a9a01d42218f2d0f6a066c52a8b6480eb00e43aa875106420c4c03a86b111c63cb2348cc41187d01d603a801f1e7901d600f855f0ab60ecc1b080750161180e01d80390ad615d42bb856d020209042af83250c06007c0f781f50be6083c348840701620dcc03a80d28d230c9419081df0eaa1d4c3488c1917fe30a45a785cd07a629cc50c865d142d1a4601c87550ea21bbc52e837906c21ac44c489850d2230845e48c1f0d7a06dc77f46918d223c844c5899517891a462e6883f104e184c3488bf293173c84775816d066206dc1e98b42930b0c94190831b06262eb45d88bb9167e2eec2e683d30caa29ca301c3250642077c01c855f0a9a110c596801906e60de43018bb116be2ecc20b8a5c8c0726144fe87570ea61d444c58a5d144e28945108bff1852180c331865d146d262e4c581b71792105c5b0498b9832)) (q (ReplayFast.packedGroup 6 0xf04400882b082b19545f9440b8ea61d4461487091f7230b219ec57b0ae20b1c01d827500921c045f6807d0ea61d4431685db183230a43848a85185a1bf426e8a8e858f00ec13a8bed0072101c2cd8417058e15c4205833d0c5a26a45b783390d390cf61638407007600e419e801f06e60d04001433d88160b1c2bd857117da166c20b8407007606043ab875516be2dbc5ba89c9067a0e4c4fa8b1288170b1c5f6860d080e00ec01c8a2d107e0dcc1a08790865f3cc45a742c797da1c0402487570ea6157c2aa83fb065e051c163860715850cbe197855f0aaa2fb42cd8417080e00ec13a855b0a9a0c94190831b06260f441ea8b6717fe2d1c00f87d913910b1e5f682750abe1c042aa804907f626a40458181065e16042cd84170c1a101c01d807d00721d5c3aa832506420c6c18989b71582285441f837306f2102c1638bad06623f842b386870dda2eea163c55f0e02155402483fb0eae1d54560808b0ab615340db816b066228345b3416b8536196c3f18fe11036159c2f386db0d0e0b1c0b58a450cee2ad427f84bd0e1a3fd4360440b8abe1c042aa804907f61d5c3aa8ac101162ffc1988fe10ace1a1c3768c2a865f157c380855500920fec2cd803b04ea06045f687570eaa16642b785c307360de451489a90abe1c042aa804907f6105c20584150c1a101c03e832506420c6c189832f175a2ee41e886ae865f157c380855500920fec03e8757065e26ec4db89c707a21982197c08b0abe1c042aa804907f61d5c3aa8a1d07a22b04357832e943b00e43a987510abe156c2aa854d180a2d9c384801f18120ddc23786fc93771d5c2af855b0aaa15344dd8ab5143a0f4451049bb8eae1d543a384ff0cc20f445608afb053612f458789ba8cc3301457d86610cd217843d34a29882e183420387570ea6157c2ad85550a9a012c516860713b62b0c1e88baf14432d9c59381b5141b08b45e24a078e022ff401d804917da01f423c833303363f8453e49f78e0215c41c98c1903762caa4fac1bb141a27624e4c03906e620fc78449a98c0e26a2396c6550e591fd642888271e863bac0b8866906651abe3ab875515820cc432e8fce8b371c045f241978eca19640cb42998f3606a213ac04917d5091632c8a290b350606380857f0ae60604122827508f22a4a13acbed0afe15f40c080490ae61c041228c31134201f413a8299104e01242bf8f0118010a662bf857d1e4a06040248573184a1c041228c01070a21e4598427597da15fc2be8181009215cc6128701048a09d414c8c31134230043aa875115d22724797859f0b473f84199429980920a646184275830201242be8c310e0215fc2b98245184a09d414cc6bd053109d60c080490afe30043808c1b17da01f42af85551f0215f46188573184a27dc1e98b51001609144d0854d104e1f6c2d18379070a09d459884430032281a122c049184a306c2af855b0a9a10f41d487f50d5d060638085730afa15fc5f68245183218b40c08c19183e1d5c3aa87530abe156c58087fb0d7a0ea4396c19b18410606380857f17fa012403e855f0aaa3e042be8c1f0ae6306431689f707b22d343ab87550ea61d442f0870918461bf439687010ae630642be8c1f00721d5c3aa87510d7a19943318c210d6211bc525818113e927de3ab87550b3a2b044db865d0cc6168451042458abe1c042aa8f810ae615f42bf8bed0eae1d543a98751048a30a45ff83d1028e27dc542819b18561ca461686fd15622b0c5608afb0d1611bc55c4ab18ea21d4c37e84dd00921c0403e8607151f1d7c1dc49f78abe1c042aa8f81028e15cc2be8c29009201f43ab87550ea6153421e8b0915660ef45588aaf1e0e197479742458afa15fc38087570eaa1d4c316824507a2301401d89f716021af40cd8a1a93ef0c84192831307a215fc18d83d5168e15f460287010eae1d542f0819b14361af4396c20713ed0916316808b0abe1c042aa8f810ae615f42bf804900fa00e43ab87550ea21d1c2ad859d158226dc14d85a1151e0ea458d8b0f065e2ad425e84ff048a30f436086b110e23afc557852108162082122c29b0e521cb43438b69058e0914606432f980a11e4197819b1fc230f4343856696371d5c3aa8ac10d7a1974331882703363bac1978c0695f71d5c3aa8ac10cc62ad22cec7570eaa1d4c56189b90b3a2b1a571c325064200646134ad983ea2aae56c85e89513167c0b64a5d8cca3fc2521c1f107960acc26e86f2945b012c3ab8753145a2892520c81b0bcd27f62e2882716d220ec61585e90ade1c2461e49d7985a15bc61f40bb81760d7a4e7c4f507951c0601c87010e7a00ea4d2c3e707911c0638084ad00751c0623989a300060d2423b80391346000c27a855f0ab6153418987010ade00ec216837502ae0ecc02380f69347008c01d49a18092195414c498588263c7a4bec02506e923e6103800b03111f5e01c855f0a9a00941ba83730926110c120827f0fbd1ef62e485c518391e6e2af854d06d608b42214057802e001c0e280568ecf001c52e46e180720c9419086e08deb308c1e88c088dc30dcc00c87bc8d3b007c1b9469980c623822cdc7290d310a660cd8c3284eb00e455589fc82030dac0ef405b8fba209a024c10100920a6437a80390dda15ac2bb805a809300e4518804902020c94190879b007609d437a855f0aaa) (ReplayFast.packedGroup 6 0x307c60c83d90c5a07da0bcc03b00961c0401c855f0a9a0c9419081ef107e0dcc221879b014a0304042800b03b9030600281a081171cb4413407d85d2022c2b9856f0ae21c0403e804b035e00e42af854d064a0c8401d8ae306e6110c046832f03de086411680a503ba009c5f680c1180a2f140df8f38818315bc5f8855f0e021554024857107f60f440f7821900760d542b9856f0b321d4c19c862f053203045d38f390cae3eec34840c1858e27c454888d103f21304060817907110cbe380808b0ae6012c01d8ae300720dcc20382e90ae215bc03e81af0ea61d44192832103ea0cf40ee832f186e2edc601816d07a21ebc3d58f0710360ee42f484dd0e122f3a19ec04906360c943ad8216865f00ec380856f035e1e6c5f885730ae20c94190831b06260cbc5d6816d1e4206fc413432f8abe1c042aa80490ae20fec3aa875307a2051c19c86091432285c32e832e8673157c3808555009215c41fd85730ade0c8418d827d03ed0cbe1e887550ea6286450b88270cc62ce2174c08b0ae615bc380807d009606bc0248bb518620ba40fa816d00763c844d0882685d3012c0458573009215bc618855f0e0201f40d780390a9a00ec57183731342110c0f78219045a3ce45e642c78cca198c3e3408b80960c94190808b0afa077c0c0829b809601243e042998eaa1d4c56385dd13dd09d61e98a728117012c045855f0e0205f42a6803b0dc23bf422141f78eae1d543a98ac315821994522408b97e2022c32a86ed17e5022e025870100fa022c01d86e1080e01245da832506420c6c1898a7307aa1efc59f408b80960c9419081df011607d40c0c04b0e0200ec370816b8f3607ba045c70100fa209c79088a3009501f602485c900fa30ba025c70100921d5c3aa8bed00fa060413a803b02d618b402585df0116170c5d98c1907a22ffc2bd8c29150a21447a18a8a811709d40b5804b17da18b401d808b07a207dc5ff83411efd07de2b8860c837f19540df408b86f209d40b5804b0bbe2fb4045862d058e00ec0c080490e0201f43aa8753176230642b8856f17fa307c3968a070ace21447f08f43066605c43338adf06c211ca025cbed02d609d4316803b00921c0403e87570eaa012c60c85710ade170c5fe8c1f06f20cc43968fce80972fb4045804b02d6182413a862d0c620b1c01d81810e0200e43aa87530ea21d1c2af854d05320cbc5598a1913722b1c221836101560a6c3588abb12da1a2c25c851f02b20ba45dd8c2b0d8615bc4338873111a0c9c39781f7165a27f2197c7010092157c2aa833907f50a66045804b17da05ac30482c700761c0402487570eaa1d4c2af85550a9a170c14c8adf158e277c51d8aa908860fec1a3883f014a01544f988e485331d5c3aa85c30116012c5f6816b0c1200ec38080490ea6157c2aa8299152228441fd8347107e000a14ccbed04ea05ac31681811616022c02586090c5e0b1c01d835500921c0403e874709820a643ea87b110e20cbc2bd8c29150a20ac5588801185a0ee439584df0a890cbe38080490ea6157c2aa83fb0b0226e432d829b0d890a6602487530abe15542a6838707120cac1fd8ab3143226e422180a5005a23420b5c08b058e00ec1aa82750e0200e43ab87550ea61d442af854d16022b6c4ed84430536007c0b586850d620d842e18aa50ff6130460c86c310de1ec4197829915850cbe22783d1070d05ae2af87010a9a1d4c3ab808b058e2b6c221804b007609d40c08bed009215540b5857b07f62b0c50d87291f761bd20b5c01f0e0201243ab8753064a0c6c14c8ac3065e05ac02e83d5042e2ec40fc89f8865f1d4c3aa87571602012c38080490b02286c2e1868b06c22bba0b5c01f0ea61d5c4ed87551602012c2b8816b07260d84577832f0d162eec0dd8b3682d715c400f816a85331c04024855f0aaa10041fd833900ba15c40b5c7fb065d022e163803b04ea06045f68701009200e43ab87550abe155419e83fb081605ac2c085c307361054045819b0b362b044db8aaf06c20d9455c868b17762cdc0da829917a5166e024870100fa0f4450d8c050e52195430386f4882b0de40cd85dd0bb6157c380855500920fec0a3807d0b42105461f8c090d221fd45df44158ea61d4437e84dd07722004415841517e105ae13a8bed0ade05ac3168be682d715bc0b586ed0ea21d4c37e84dd0816157c380855500920cf41fd82c704ea2fb403e859b0c1b0f445ec46078ea21d4c4a8459b81161d5c3aa8ac1136e0ee43fe88011dd620ac3438c2b0b36301a0b5c08b0ade102c2af87010aaa012419e83fb058e00ec13a818117da01f43ab875503363cec0b585a180921c0403e87290db61b7c50d8a8e82d7302437a8bbf158226dc0b5859b8b420cc2205c03b033609d45f687011842102c2b78c190c5a022c7dd87c488172fb4380818117620cf45fe803b04ea012403e87570eaa160460f8a7d0b861cb47f083790fea1784198433d80760604024870117da01f43ab87550ae215ec19e840b1762306460f872d0336308435e89d9105a3c144fb88650fae2f22205c57b17e22fb40c0827500760b1c2b8857b067a102c024870100fa1d5c2af854d0e12166c6208bbf1056209c50287db1f46181c00c8025003e2c7422189be8c0f086401c81a917aa06dc6ae8b328b370124380807d0ea21d4c37e84dd0dda))) (q (q (ReplayFast.packedGroup 6 0x1e061c083308ef30ab407a476b802e07340d2475f8b2a3b12317c62f0b511d5e29784768db708b400e858f0db603123aac4f308ed1d4e0f982cd03dd1d462398edd08ed1d1e110825d03dd1cbe11781ee8e5b0744788472b8b1e18a2380c4c906251bd620b83c08dc3165401286e08ddf0a944d386d68ddb0834373c2b703e11b8e14282788dc306a436181f28dbf083c4b28087059e047409d46db83521b0e0f782eb05421aa2360c1f30d5207ba357c3c10f0202722edc22f0b1e176c17781ef004206b40d482830d53096416682788d3b11f41994697838e16242df4691834a1a2e17581f28cc70074331468782ce059400b8007038a014a33bc16702c2198e11680ac8cc317e42fd82d50cbb1454223464b88be186c12b86508c730dfc2d3863186b618be7b288368c1b16541b946098ad217fc303c5f90bbb119432845db845e07ca2dbc4c70b4314bc13d459d8b161ccc358406b80d600cc3b887788b3713cc1e5456387a20ef22afc25b1359156e7638ecd06ba1a3c0ca455585ae04ea2a6c0d304aa07ba2a2c6a91605130626586d48973160c55044b3895e11ca124c2490c6d105629882f70d5a1b92205c3e507910fee16c85f50899019626c82b1021501861fd806100ca22d21fdc92500c622721e1c26301a50ea644180fe8713136436b43878ae6061a1b5c4f308e90d961178602868f0fdc569434183de0bb40f8433d8b0618f431243398a12143c23a432f8c7a17ea194c1cf050a06aa01cc03917310c9601c8b06864300e4551431b80722b5a189c0390c710b7e01c82de85d300e41e142c780721fe214dc0391f510a6601c8f9e84f700e42b1427980720ca210fc27b062a09e20fbc6510c96095c0efc20303dd068e01c81ef035206b410182a10651066e34b861283033d0c0b7417b879e05e620383c882ef19bc7ee885e82d71dac1994147880e0d6a080c3e708f503b621683cc80fb0af40f8404b8372064a024c00f031100e601c878c807b19642b3403b89660a3a01cc70117ca268c01e836b007600e4190831300062dc40cd828f14d900e63a880490ea61bfc15e87510ea61bf42a68757007200f4311862106420c4c1b582350dda055c1478f5080930124080804b01da15f403e8ba1186a30c42e784e10cae3c7203ec04b0aaa1534380810109f601242af84010b9201f45fc816b00961d4401c8757007a188420386e314e501f607685730afa15fc2aa854d0e02040427d80490abe10043ab8751007200f4311817703d22fe4373807c81db012c2aa854d0e02040427d831b027a01242af84010eae1d4401c803d0c460c941908313042e03b40b58147177a2e945ac81f9046a249c0ab811112b9051e024831b064a085c0a3875309c21b7c5c889f103f22cf20b5c7570ea61e4a076c04906360c9410b804b0aaa1534380810109f604f42af84010eae1d4401c803d0c462d445d08c3509c227ac4a0805f046a033c467404b82021d4401c8757007a188420380490f2e03b402585cf078215fc2b8857b02d60f545da8c251862195c0bd416b96aa195c3af4101809205ac0808797009615ec0bc8c3107aa2d520bcc04b0ae2173c024865702f22ed4612817b8eae1d4401c803d0c460864024836b179a06dc79c4179809615ec38483d506260c6c1908325167e012410b87570ea609f459d826713ca177c527410180920c6c192816b042e1c042af855508021d4401c8757007a188420387550ea60c84189810102f230d45de8b590b9207e41de89f113de29743fe41798cae0602080c7010092157c2aa8401028e0c6c192816b042e1d5c3a88039007a188420387530202275c2e78179184a2ecc5a781f9077a3c644f8417980920c6c19282170e02157c2aa84010ea200e43ab803d0c42101c3aa85710ade30c45dc8c0516aa07e41de89ed13de1ff47908eeb02da0cc41bc8a5a8203012418d832502d6085c380855f0aaa100401e87570eaa0c841898599020205e461a8bbd16b207e41b589ed13de077c4c041018b320c9419081010b3905e62e787010092157c2aa8401028e1b6c0bd416b8e0201242af855508021d5c3a88039007a1884203857f0afa15cc025814702d605e46188c29187e17242ce86db14e505e60d18178837f20ec3fe41a382d61c04024855f0aaa10042bf804b0b3a051c2be875100721d5c01e8621080e00ec0d18181186a06862e48a7283031d4401c8757007a188420386ee82f315fc025857300921d4401c8757007a18842038c25185a172432b8a7282d700f41b5816a80970c94190831b0626012c1ea8179168d05ee3a880390eae00f44b3862082f30f44025416b82fa3b6c2b98325064207940be87010abe1d5c3a88039007a18842a68879087d01f60248753184a30a45ff8b9f0e120f442708abe8097012460083d316a100f6025807d0b6e00f42ad855f0afe0ecc0e283a900720c8418986ed051e3b9201ec07d009616dc01e83250642087a045c19901e901f602581af0e02012403e8c1b0f7a05ac0fa8177176200ec14d816d0ade3c84045416b80961c04024855f0aaa0c94190816b07f63e042b8818103bd05ae01d8701009201f460d87bd183a012c0d7803902f22d340bd8bb103f205b479081a115c605ac1b941a18e020c9419081df0ade022e0458c1e82f701243808c1b0afe15f42b9817b17fa) (ReplayFast.packedGroup 6 0x269a182c3e5060918de11586908a9b123c2a645638b92158a098c74b0261116622c8636902f161440b41e3803a231a0f0c1e3063a078218fc3a1063d149610485248db71b6c3de43298b0a0ca22edc1610bb51a5e2b986968e5708bc39545418a0a1502510c0211441272617889c881c3008c07047938b2a1e4a33ac2fd0ce925f62ca897c8ba71a1c2e9438985620e222a2c4cb0a890f0e23683c2868f15dc1a3494185e225021fdc51507f5014626b805094bb15fc7674a5b80422b223a1c5130e85293e1bf8a4b8ab616a2522c385066526860d581ad038607044d04a3f8c7a16ea138c57d04e2061a34fc6590d3d28a650287b69443164c14681ac93ff142c22346338c1618ca4eec31d062e09ca4e4c6fb132714ac37541fb80c607ea388c5050e2120be22c882f0e7d07b610481ec92c3209c3ee866e9257160c52441978b96065a48ec4af08ed244e31e85830c4518de12786368d3f1ca434f490587da0f2a481c48b08e9205e2b786c70b71183e420860e8f9306dc78a408b8b8e022a24cc7c9102e126247ec021035523be12882168a1b143409d45558a1a1552474c899139123361bf8a5e91970aa4464c4d30215231e11681a8891f096c069448d891a123c13d48bb87ca0f2a453c23503e522767e2870117191abe20b821d0d5d22661ba845d06ed175e2eb866e91130b4c13948138796116c1e647a58e261c0a3d1c00906991e7628484008d8b0e140dd88a90b4e200c3d446ad88be194233ac5390dc919ce118822304f10fd600683f48b6f19e415586808aaf15242a588128a4b15e443843a9871e0d42191c45b067211dc2db8474863f120c7c543198b8a209a188c0051da90c16205852907950c062c28a4885ff20ac5028fa2853b07e40b6414984321d9201dc31f02c20c440b2802301ea00ec07b41358b963ce2099c7331f8d04462c7822f0c49039e00d80ae80530e0401440e182c20594444408f8d8e19ea045c7090cae2aaa014c55d02ce05840b1855702ca00045108b4500160014014889d1132229c04580e301c2231445d84910ce619d432d88c911960a7426282c90a0a27742378123118e04440998b9b162e2e3c3ce8a291f2e06ec362408b82ce058401488a702ca22640b1889d00020c444ee808b08de231428084bf01ea023c09a82ff02922ddc292812101ce233217fc16702c2229c0b1810f113904d63d187a51eea1e1c09a830501fd039e3568940811f0bfc18083a88117059c0b088a702c6227409188c702222dda014cb7f168a00a4000800b02ca0584477816311d2022c091890502222e52045c16502c623a418f8161063203dc237890301ce09cc47e402994422f5c0008b450016001404580291641022e4b0831f02c2058c1918165145224740ee808b02c605844898167015a24ac0478b6292c30c7c0b3816102c60c8c0b28b19005203d44b08913123a07740cc80ad148a24aa4b0c16502c22c6407a8029063e059c19180e1147e264c4b081dd033202b44ff8a45811e2d7251fc31f063209ca1d4c3a9026928ee3c380fe945b3bac790833301ca05ba514c0e301c205aa510c00d16892876153829f035527ce1c286bd066627cc2d44a1b829a1e24090850d027d28662b68bdc942f10747994a158b9a304a506c08f05ca052a503c2a104a606640f249fd802a03f24fcc2ef02ae12a44fbc52d08ed27d626784c706e9084e2a3855308850846109821104f116ce16a85b293e73f8441b460d885a0f2212bc2570c961efc3064891803a163c44849f18b1216f24f7c5930ad527b621983c893d7008414481ac93bf11ac06849d9879611844ebc5290889174e0e28007002e15cc2c48b4b03161d9c0d582f3053e00e2201c57f0315014e00b800700a60aa415184030315015e10381f080a7014c2e9805693930ecc1ba487990f226ee4dd8417083a39ca4ddce85082639e24dcc2fd0a72055a4dbc50b08991b8e17b86e30b8126b623080d293531134340479783fe1e5a1c3c22103d20e1a4d1c1f103e608140ff89a1845609e243ccd331a5610446964797840a16240e3857303d22d2c0d3800105d6062c14f8278870f071c2b981ef03e21e5c1c3822b053e21e24aec20712b9260622f864b03de07fc104865292db08242bc85fa92cf15cc45b495d83de07c41a087fa924b145449249518a8e10124a0c52b0df61b92493c2fb05e207ca345c2f30d1520fe007857f107d24961fd844d11f30b440f848e585e21b92422c8450791234631482570ca5233e293827b0992131c1ed48b585be14bc1ed84c704f52116007857f108a0f2c76784cf0a52141c22e827a86e70f241e6837306ee1c062938700914718b42f3488d841215e42ff48838a663b0a3fdc00b040e23e43e387fb031921e6165827890e708640f74871800220fe0f881ef031206343ec82cb107d1fee16587fa90df0f4c51f833490cf0af4092483f85da1fee12982788ff3145c09f47f58a2604fa3ecc18d054e06223ebc00703ae06223eac38506611f1e103800b11f20a9c0c6460d804a18323e2c0b900651f061e485f907be19423dfc4690ca11e6e00381c50f351ef600e858f047206b23d8ce750702399a3cdc18905a6062a3cbc1c70b12062400081aa8f2700941bb4791840a07c2201c56903550ffe201855307fd1ace35986b909961b5a3c6c5350dd5)) (q (ReplayFast.packedGroup 6 0x307610e8784905f057c41742478046091a5a6c575185d2b4e1da8b4c84a3005c1284053863a014a513c655144d023e2b7808e8db715bc60e444b8b1e2b4a121c44b048518ce2b68632872f161c1cb439b8b0e0e6a33bc6db003a19da66fc005018e004c02a49898172086404d40c19312030266ac22f0b1e06a2667c9810c45313e11282788083010459b4c418e261bf261fc9d1148930f61c281bb0f8930ee0db8f2a8d87007433b86c2839f16240e741d983b230de003818a986b1c4c2ff4c338c7a16e2618cfa3141e0d6a38fc2670e3d30be389820f0bfd30b62fb86150df930ae38986089853082438985f897db3b34763835b17da064a0e7c677045a03140f181ef0576073c3544b4f86fe306c7b28fe1169d309e3838c268ed70a0c3b54c2783ea17fa612ce1d0b9a386a611c4790d010b161bf81b70589193e23282610c9d30866a885cd1a95168e1bf85a31835307e2e28e60983b1b1c33c46f38b8e1bca55acab51209306e3d787b9169530667ad8b4a9827384c2e58e18981b391c2e58e4098131c4c2fb4c079c52172c7124c058e521bc25a6cb4d0b9e37e2601c5cd0b9e3a8a600c20d17ff0ad40f84bfd8a6214fa5fcc7130f4a1bfc304830f0d052fce31e85bc97e30b442fc4bed835e337a38fc47d118d0bf617e871e97d7083c1f685fa8d0f172c3434bbd8e262ef43d24be78e261a025f2c3d319c92f6672f85cb1cb92f56104872e97a7142c2fb4bcf979e173c2e68ebc979f3adc2e58eb4979b333c2e78cd4969b17342e58de8960f09945a6867e89d30fa427483ca91c73f8452247a38f4605b20f5c8e303d5239e2e28eb890cb0994583469f8d76239a343c82d10ca1a7a128c68704a11b8611786e097971b1c33f4bc984320acc0f94a3d8d8e1ac2128c79b147a07143b381ab031609441798a1d04f12f1632c8e94977f34e432b8d34977b1bf45ddc2f10e3d2ee628a8404976f1a0433c8bb5855613025d9c37906e12ec670b86591c312ebe69b86591a712eb672386591c892e9e6e98ba58cb237525d1cea10cb23a8a5d0c5c91de52e7e13388c691a30f640fc88d09683087404e43f9859609da1f9c3f307f11d362e2874c8ac72d042b14b9b8b9a21425ccce7b0ade39d25b3c5c916cd2e4621b842504f52e3e2e68566971713e41e54b4b836e2d2a5c3cd450c5a35025bcc4170d7d2dde6c8856f1b152dd6741856d1d012dc61ea8ed918220efa5b7c2a50dad2da61338d74904b104c41288308e9b18b451445a58e9e1d342d24b678b8a39525b2cb650aea15b47484b659d1a15bc74c4b618af615d467e4807880e201a5afc3d903f201b25aece670afe383a5acc2671d312cfe59f86b896a707e47da4a6596a6209a09cc139059e0b5e16b81f0890312043794129914e08d4219812890af097432941bd837a299442b4b5787b21e625aac1e503092d4e775879882ef11f413381768bc311f413386570bc12cee1c08b3a960f1c1c5834179879e05e41ad4b5186fe1fcc3f48b4f86b605ec3cc4b4d8d7616a25a5c16d10e62d0a5a3c1ad054206a259fc7270c252cf60db8aa68d8715a411687df03c61b0c0624b3b9df21e0259cc22d14412cde0d481ad0542079a599ce0f037237fa598cb310b8a172c7164b319c56171c7174b2d836e0cea595c22d0c05175e0dd85d696070e041ad4a09870a06ec50448d18ace20ac4138fe110363c8446883308f472c0c2f343a387461e8a593c3810d392c767a1833a9637151c2a9843c948329043f14a8987020da2514c61114522d0a468ca890bcd04ce2b4873311a204ca040c081010a145c09d43f987f209ea58cc5291db92c5e0db81b5189d2c4e1f0827b083e0f224a1c08112860222541c5cd15052ad61f68ab51e252c3e0b1816701012c2e2638490956b14a41b28ab50aa61112584c2d3059607c2379c7090de52c1e0b885e91607206c3d543eb85d609e21f0c3e107d510a621484a50aad2c06571832095eb15a457a4afb859e04ea577c6f915dd2bd624d89f508e52bbe168844694a317241c08a50958b17141e88ac495d3138478e45a1879a204c2d0477980420a0c3bc81aa95c7154c2ac849095bf1ccc37e45e18b8e1782560c473158211da56bcab109212b4e11781ac959317142b34ac784aa0342561c16f15272a4c69a4ac18a0e124255fc49108e92aee25786b6957308bc3a94ab58a520d9436f84610889227621583cd113a0f223f2c4ad0fc9235e24988d695670e04199439780460e5c250c4a106e92ac6283850f07952abe3ba8838955310841f083c89547127c2394a9384ce342a548c1b5150e064c439c1f510e52a3e279859b06470c8c1e646ef8dde2a2e2688472950b141c13d439b80320e6c1ba47e580460dd22ecc2190c05175e0b786670b5117562e48af482ef17840bb83350fd21f947a1881d0bae05c20bbc5d90baa05da2f0c82d10a2267c40e8f430cde17840b84a7d8b922be2536c5c907a2267a52fc37f146d294e69683d11a6128fe68985c71a2105ae1c081b502d51b9e10586e687d70fac13d4201840208940f742ff8b8a0bfa122c5cb048920be3a7882e8d5f173435749e18b8a2da23fdc0011e7d0c962e48a52848f161c19241fb848e07ea029c1c500a51d7e17687fa8dc31b843af466b8caa19aa463c65513c118ce2c18a3e8487090c31946918b16) (q (ReplayFast.packedGroup 6 0x5762728ad08143057428080e301410b8626483611a9506f63a2802d0b3e06f2121c243012a0b94425414b85c2148c0a5402b80560a4c261879e9f0714a42214f81857e0bb40f748f988820b6447c4f7585f61b927b8c0d51ac525a61a9896906953db6264827a9ed30b4413c4f678aca274a388c2af04f1155e15d8278886f0b2438840ff9fca03fa1d5c3ab086e155a7b0c4ad08e13d7e29681569ebb042c13d82a30a5e03f27abc50f1ea3118c13d4f3b88ce2d123a7c4d905621b4a22bc74f08ad1a8e3518a4c9e671294765852d01ed3cae16582ed04f13c762e681f907aa18b43d1444b845e07cc2c7844b05d6068a781c63d0c413afe205857711760ba47994eb9890609ea6afc4f9057a1c0a6accebd04f20ae445a4d4b88ba0ec2589c48b162533f606a8d5a98a705440a680ab03e61d4c15f4bf38b0615b45f94c4f89aa30e622e827a9097212c0a54c35829a03d2599cb33036a30c60dd8e3c985f35640dc8d5e97ef32241bf8c8a97d306dc6294be18f623224645837f191d1ec63d88bdb87060e147314ad5899e2b525ebc3f706a529ae29384748f1b29ac0b842f585ea055a30cc6190f192d666bb82671d2128ee5ac8d788ef339a41e98e82898b131451d46a9845e176c2c781f303de06a44f587790d512f06294855694ff16543c988990a5209ea269c5290a0e120c542827b05d229fa1bac0f701fa134c1ba4ba98036053407b4b2180362c821cbc58700461cf476584ad048e0e5c2948b191132139c13d42d7856a0b5a307c5cb082e3afc1e041cd8c5a183c42741c98392073413c4b95992a099c62a4b1988e62c6423b4b91891600a6014847296ff3d640c94701837227ca014c0290e012d8e0148c4e8b4300a42d04b29805233f2589c0291d710c8e0148322951f00a46a543eb80520faa1f9c02907e51b8601486e092bb00a44ae4a8580522e424d1c029151d0f8601483e0934300a4589448d80521232467c029134122d601489a2842300a4108452580521492339c0290ce51b8e01486e28f2f00a43cb438780520e1a360c0290d811aa601486a8913b00a44674871805221c23afc0290ebd211601488b4907f00a441f437380520dca3dfc0291089068e01481a2807300a401c42478052091a18dc02906350c4e014831285bf00a416f45438052150a174c02905d11b5e0148fae858f00a4163429980520a6213dc02904f509e601482788ce311e45944389804600a42b483770a5222642398af515090a1e33884d107121b5c14380fa8b6b15a4010828d03561adc2da82af0ce2134436b445187ba0f221c8c02907ca15dc228834b00020e441c7838d060a227445d827b0a1617dc2ff825d0f7d2d1603b848e829f053c61c486f8aca21ba590c14d121a0e4e07b83758546042a059c2f301650d8e0148009072612b41b883750ad20d8c1a88ecb0672116c2418c2e86c715a41b1834e961f08ec0f940498afe0122419c5c70acd1bce2c38a488c6b10444bd45618cae1bca2aec0070c69043e2ba8c34812f186c2fd40698fc21f8c7aa877b012e043c034454f8132043c033416784123c0a0b2c5c51861058e2e4883282c317245e740e7843a065a070cf21067500ee0da816e80533cec78e80e7168a00a43e88b208053039c5a2816702c603845ed802901060f3c5f0803b16c6104c587820f17d217241de87fd1e421c8c5d481f5150e3cac5e04029968a00140068b2100522f5a01dc16702c200ea073c16702c205945b1803b8cc600ec07341659e7613745f0854f02ce05840b1856102ca02345bf8b9502420af40708bf717b610fc2e784130aba0f0407c80f70ffe09fc01080151d9a3b1c5e08b21032a02e47a8835a96ff04345bf40e78a9e059c0b0856101ce040c11a843c9ea300bc44d4f3f8aee17fa2aec49301c220945ed40298aba15841aa83ab00513cf62c485730ad53cee5bf816102c6048a799c3e508a50d161a284749e5f16245244f2d891612ca795cb7f004205940b080f70926059c33181630246048426e82bd09ea03845b18bf717c22f6c2e788248ec33ed423e876081cf059c0b080e69e4b0de44f84f1d89ea2dfe5bf80d5172907662b981d89e3315c42df4afb8a262bea545c3d31de1130636a84c115153c460e482271e213c5622089b70912113231ac5730c690bd617a80fa9e130b542234f0588b60ff41ff85150bf13c0e2bc81889e0315a42fb476988ca0ff2131c46d04c512f60ff81d3031112262448474852b06dc1bf87ed06b60da43f587f309fa3c843ed8f5b02de16a40ca82c1052a12f433380df04d61f4c3b4847e87d70a7c1f54237846e27aa47ec28d11f93bfe2b8839d0b793be60da8f62989f08cc6274ef38b1e1d1c3114ee5961611d2201c00f0805168655885a09db3142427d4ecf8af217e2762c58b0c493afe3ff88410ec90b5e16b81208c5318a431385830ca5146600e81a4827b146409e426384c6033a75ec1ff044207ba516c76f036a28b401a4eb988e600042bd87009d6f1a0433c84d505561b52619c56d18653ad62b6863d1c5717ec2fb82d91bd314442234d518b3a3de47bb82a50ae21b5a191c3230795168626385a09a97141c263852704f51c0638083509a8b0f4c1df4d418da2136407d80f705ea0a3a67ec8131f5e0f32672c29f054a19ea380c3530e0211d2617c52904f5) (ReplayFast.packedGroup 6 0x33e233825b168a01dc067827b04f2055411ec0130169057e54c8a63144a23640de8ada82b31c0c29586fe823b0b4c15585b117f103ae50c85468143116c7d586d7188100ae2ba87130cf2085436686db0b3217dc5f383eb05a60aac2e8865b0db211cc2b58a190b1216bc28f854702be1bfc620824f023a150c224846702b203ac1778279047a00ac21b89cb13c626cc4cd892311ee1d2425d82931386148405044378d4a10dc490402b910a221c3c389370c7626c447a88b10056265a0afc5990ba21b6428e82fb0a6209ec573844908ce0db40acc1590a76057c4268fcb0e16270c291895a82bf057c29188af0e7e26fa0afc9591032254a0acc159123e26ac45789bf137a270c28284bb105d05660af815913b6263c121895a82bf255c0af898682b30564352861510fe12ec3d0895513062834456415f8486271a0acc15902be229228fcb0505d60a3a127c2ed0071085638985750bee2f9c33c82ab09661b545da8eb70eaa2f9c1f582d30aea1c4c33c82ab0d920854350411d823a0db20dec24f03790a5e28f8297185d1a9627f870a8c2b1d2c27f86148d4315442ac83fc8c9309743284215842a09ca30ac7c31f961c2a2a3c5470a122ef217dc2fb007108461088888837b0a440c881bc8a871424293827a87d715d438985f90cf20fac2d58f8487d7043c30a8c410a122f9c38985750bf2119433c82ab0c920fac36a827b0d4e1a942968542812b207c44d8893012a22521f5c5750e2619e4324810f0c2a2f9c37f83eb00021a82364c3db04e51a8636484cb021e15d438985f908ca07dc2c78d4087d7132c16585f9055609cc0c48ff304c2163c1f5827903ca0bbc4fe46498c2a2f9c38986ff059615d433c82ab17f1185608785750e2617e4232867917ce1924284852b04f61b3436486150ad5192608785750e2617e423282ab0f4a0b2c17882790c92190439a86a117791cd62a487349fe711940fb4bf99ed609ca350c6a10ad518562ba87130bf2250430a8bf892df10744b748598db6216440b436f8b2212ac1b748a39fae13bc13d489d8b8a228a422c7bf07ba0f8c44e884507990a2e0118898850b0a2c14282789fe3001477e4fef89e60f12602c659180936a62e285cb1b5105e61bf81789fd7074c0c2475f8af225943af86029e770e0c4c5803c98a308d40f78f3b01612e3600f8b8c835300942ca81a8941f283c3b247cd8e261f325f4c6e90c252d6606a8cca91e3166c27983cf079a101c3f648158af62e4239cc1f911e10a5e0da81bb1ad103fe0dd8b5881cb039414b847f01fe205239ac7350e721b5418e86508a3f31745f48c5085eb0bd407b44d989b20ac436a42e78e920b9c28f830897572eac0c34fe98df226da77bcef70775217e13388c7036e2c7442f4fe78ffe3b3453c4fe5884a007c1c6837095fb09ec18d8afc9f230f7413d469d86fe1a725f3c57517cd3dde0db8f908a8b16743488f790a8a3dda7f1c0010a5214b405a4f0380020a347db46ef8b063c0a228c41f08a115162b685690a8a1bba7efc4f31d953f7625680231fb30dd42394fd788ee11d47e9c4a50aab121c13d405b8caa016c46340838106155404249dd93ba0faa7e6c5690cfd3f2622e846b015d12c636386b7094612c413d49cd959210744e64f8986fe3e2442d436380320d8a1a2c57b09160d2c1a283509f83127c08380fa9f7b172441247899f861e247ddc2cf027d3ee600d8f309f6f03ec03286b69f67143c13d40a588c20292419c6571065352e2c98ee89287149c27d41219e560be409041a78b26070c14281a682cb17246a5413b883a0592040c20703de0204001409f88ce17ea040c07d0dce020404f8255128603442a9813a941f283c1af48098ab2202237ac5cd0de93b0e2968ec29f6300047d7c59109563eb623b847306ef0ddc44c85290a0e27d413d480f8cb22652386c70d101e11fa1f5c2cb07d53eae294845b04f53ea60ff892704f13e9e26a86d2947b161451e42e58b160b927d2c37f1f47104c1ad44818b8e195c2404beb8c062fac3258f129f3f11d423984e3093a09ea299c4f507ce0f741f1848304f63c9c29989989e4f049c09182cf0ff12b1e1ec8780814b0294563442b8caa1af479343738b1a10ac1b94f9d882e17341e983bc95d3173c5744f9b96c61ed25adc7d916c607ba4e0c383138222a2436c3d310d927ee4fd837f16b527ee4fd8de09f330f644cf4f9788ee11cc26e847917413e567c58566824b104c4ba40f1824a03c40014f938b923e3e2578f8f09652aee2b48aba9f233fac0b74f8f87a23e3623c847709ba3bc27c5cf651fc20d747c4c49317f60cca078cbc709ee0af407881268e87104c3f6412595ce13dc03e82bd0e8604924efc1f103de0ae415a89de9f0f17241e88a649a970f444c24b8f96ae3bac18c4aad8822262c5c74867850609e20bdcf651fc20d6c0bd833089f313e44334179909e2994766817881271dc4766838301260d6a2d0c4f50b4211da2dac4af0b6a12ca064c0c901050e2625683888343104c0d049df844209e2336c05b0cd921ae1bf886b0f31212e2b383831559168627a85a08f3f0dfc4358b568e8b096c066467d8326024e049803287130e2423b443f8a52000433e834d08ba10fc23984e305bd16862d084748b3f0f5404544c384aa277a1b0c2cb05d60afa172c7330c45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226e2718ad08a5f121c236827b0a5e11da1d1c4830745225e1e483cb084211b21c7c02306ea14b4765434d89060e3c1a5834d00022bd21c9c39301f9225600d837491270c6c23842ab91121b5418a82ab135122267e688890cf10c0e00d83028a1314242878470911f00641b847bb8c5a1eea445c48308d9222616a844c910f000453043f9907a1f641fc488587ce3c9a43fc4c70aa9219636081ef0ea60c3c10b43c58936129440c83c50936107c7e9846d08e90f16228846d0789218e13d8ab11f3d21762bd8bb70a16240a1fac00d0af6122c57083f51ea20d421fac48707e91eee02587bb0e2921660fc89d4909b1c0c29d86fc905f0e341a8834b0002116c54b481f9032121c7f78c39069d20661f18f9090231c9428e83c9083e11b2405ce710e5239aa3f8c5871f091f161c88451151e22ea297c5270a5e0f12229c34b08ba0f221cfc3ef073e002422942559db6220405782551e811f0e104883c8f43122c015478788fa25823a5c00900511d2625984af1f191cfe7f38a148bbf20142ef473b959210744c542fb8b2a11cc17d84768e6f32642e38c908e6b0f64398ca4106611cb62b9895c88db13ac236472587d20f7c13d437380460dca38fc47d133d03fe07f8b948e2b06e42d347118b122a7a0e0c1c1038609e236dc24b10ca1b6a2f4c3d10bd11c3e168868080d702e4035470d84b21c42385c3890ad5135e02384d7076505860b08bcf0b8e239a2c0c7170e2a1602375c0430a991b7629a86e48daf001c0ff8fea839b196439481cc8d7b33cc353c6a70ad23ba466c42fb804a0bea353c389092d19ae3ed8f21070a06ec2eb89f28c9f19642e788508c5f06ec4f9460589d6138c75c84728ab710dc4ce8a02892f19ac67b855b0c0a33e2184c49706111816353860519da0dfc7c5885d0e3e32f2305c1bb070618bc501455b8b6a3374302855b036e182c68085751a06193c0ca466783be09e2327c1b70f663c8419d8cc08c1718142ad819f0f723d947f08f890c0a156c0cf87b31e4206dc327833b198a15dc65f455b8c0a3374353866b04fe06dc67b8ced06fe156c3d487e102de0ccc333862f1f11156e76381930432200c766856906fe216c1ad85a90b4e124c20386bb0ab618ac30586b70c4a341a353cceb0aee33ca352c00714711a1e7718ac08d0711e480a466b8aea33ca329c7f31f11193e5b08d050aee33fa31dc5c91da60f44431461589262712308cacf1206124c26e88248c0b33cc2b68cf08beb00b404d45eb8f5e1ee454845df8fd217522d7c2ed1ed116ae00d80b48417082c0f8407780ee1c3a2a3c2d90bea23ba2a0c9c91d8a25020ccc2a103310cbe2b6832e8a7b0e143e245398e8e194a291c01b016114860f787530bd6097442b8aa9042d04ce2bd8571026615646a8451d90260f2c1f4827a886310c413d44a1871e1282283c42f04f507362e281cc8a0b210430845019e86306227fcf35043a09fc59f44bf924e1baa25ec5bf0c9e16e225dc1b900e912c618e8315042e11fe7c081f088db138c13d445587a23b4c198847906f2216217bc6c7147a1adc17b8992889719ec34084d11dcd106610e8b7887570e0c0dc880314950cde284841909f507ee2ef81fa8333094c0cc81dc846f08dc19b8725003e0eaa224c28d0fe10bee28389f505f510de0dd816e82430c3c09043ab8a960eaa1f5c58509610df62e68efa86db172478640e5897e03921a0c2051f5102060058080864f2f6c5fb414f8a96053a183c5cb18090bf655c844a85f7009453f42e380463cca169c0151f810b262bb8f3682c30ed40b0422184423bca148c5831865094600384bc839f00740e7424d800e0942125c56f1795090e21c8b8c84830b447f4423f8a123eaa11bc4cf1ead08562858aee8423162439641bd8b1e08da0afc53905f9056e32c868682b3195412088c70d7a35743358a270b52115427f82e309760d7c41386050a421b7439841558d8e15bc33c82d51795052e11081de823b149400140eb899609ea071c1f9150d033e12a83410475030e1be8820817b09cc33f409f88da027a048c0af08760242050ce7b017a382a04ac31b08ed0246213827a80572f9c1f582d30aea1c4c33c82ab0056097413c82bb0aea1c4c37f87370e7602442d5856a812319442ac86d480572f9c1f582d30aea1c4c33c82ab0ba2196c36c85f7042a166436d86cd01d6028408e802b0ad628642c485af0a3e084438186ff02b2147417d868304f6033c16e844915ce0db40de815502b60244071824b012a052c11f8541060e0a4444380c3112d052e0af88f3121610dc47d40918a020b240af824308fe202c40887a1126e09344bc8a710296024447042438a7a12ec4b58aa504862842164c50102b608fc164854105221c3443f853d09761e8445f8963141a2802125c2d3055609cc032817f1ea508fe3a582c90a82221c4458937064e093411f824b117110de29182428187223c49b80c3049a00b4483424f8a5a0bbc08f815684232f9c2ba87130cf20aac1f582bb04210556282854110fe221c3d08937049a05520dec24f086e24f4450894d125e06f449a453b8a622eea282ca9d15ca29a446f81bd14550556566897714ce055446e44378e161a9429d8949128a24b41218918849f21fc44387a1126e093c126c24d0c75093e4a389331236227c0aac0910295) (ReplayFast.packedGroup 6 0x1b724a9c21d0ec9235e00c88d70b0a374a46bcdc90032161c2c18dc711ae373c3ac875112a525566e887a11b99235e6e480190b06161c6e388d71b9e25546e2495b87022c0c51687ea92ab10442b2825718d2005400180050dba332a46bcdc90032160c2c38dc71b9e1d662e685f28ea3122c4c947478d2a1a4c3ac46dd90de11e44c943f387e6377212bc3810b39006600c894904ad0886010822f037a2cdc3a382210dba044229cc0f302a61d42172c733045e1cac172845f0a7106866e38d191b9637342e481a107aa213c6658ecd001a3e8c51c838318d1095e12b8763044e235a144c1e30fbe08b414182890d81235e6e4801904ae1c2c2b588d70d8617244c18d1891af28c46e64873845607223a1c5af0d4f18f42fc422792a6374a0e5c01d044e072a0f5c1af13ce209c1598f2103d5095e12b89490031197e3f18801142917f66e68a191b9d160620988d712dd0dbe7668b0284af374c6e28dc904ae16044c588730e162e941b740418cc608b40f1825f0082000a2c0cdc51b92006443982570e1616042e78ad31bda379c1b28677179a1d0c69145819b92372c5d285808347008411689eb0ea6068a2c0c5671eca371c1bf8a651f460f4c68c8b2b1995095e12b8dd2892f06ec3d788370cbe10da12bc8730032372412b856b0d861c2c6e28dcd1b9634644918dc686df37341b78dc687e719546ed425790e600646e48dc50ad6095c2e6870b1b96371c36185d11a32373c20983650fda0f4c3534257934e254c2b586c30ba2095c2b38f6507e6256c4b58497000600144aa43f39b6e36d47d28d1484af269c4a9856b0ba2009417d8af5094a25ac35e8365041e180c4b283f304ae17f42c08215157d256e00b895593f6213c42885671f1628dc4018f431bc237942eb8c6c8f03334c3c08c7290e725546e945f38822159c7878f651621006600c8db88b3b0d6c1b487ef08f2200453784748a5b15ec7bc4287952231a20cfcdcd0c5a373a00cc5f30032256c439819f096612bc243848308ee14b427d419f90e6256c2f9859d1b66372c25984af002a15ac1438abb04fe067c3d98f21132d167600c895b10e61c2c2f98dc9146236cc25984af0b3a372c0db8dc70c63373c63486311b9926a65898f46894f15ec1a28903094e2b3a439c95b1e5a00623c0c3111a3d14b6295852c8c630e0c31847078b3a11ca318c4110c622a9a253c4a7093a0ec42a984fa8be70064180895a803300646e2454590a23d0c0da8a8710e63ce200ccdc9003226a44ad436f87a2159c4b58f871fc23c1c668878116d60dbc63744ab9ba2195c6ea43b3870228b200ccf8500310dde0db85f2803317442a2895b1b92269c2b580191b6637542e783770cae37421bbcdc70ace25ac7c584970fa227ea1b7c3111a390066255847708e62c6476e837706de3b042a58019076503060608cde8a8b37146e4895b0e0e36cc385854513533e4c6e64545935212bc2a249a99b92372c4cecdcf036e371c2f9c37f08223e2c14a85f292af10443f6470792b63e146e68dc51f26372236dc411167500ee1c08957007518ee1e885c90db611e431d8fed0e0e0994047495b92b636e24cdc8511e86265e6e58dd1165a354a1a2c48b068a2b3c1a585271db1250e2458acf120621744a1495b9ba6265c6d9895b1b92266c51889531ba2372c0db8dcd0b92214458e8d5293371d8c4ad49979492256a4c9c47508e61374249837c8937126c567498f98ce345c188896b1991262e2e785c91be9261e2e78dd49307213c7668dc70826235c418426384c60162072c0e5006925e64018dcb1b8e06dc527497787a61e623a1c3d30e8525ae1e98af692b7374c385895b1b71258e1e783d3169a332a4adcdc512aa36cc6e38dcb12b30dfc7c58c1a92af3e2c3d749559b8a37247c28aa112aa17246e6495592a6209c2b38eeb1e0e17546e649538caa3742441c0f5110603ea47ec851104e28dc7a187db08f22c1c0b747ad8b2623f2337c08b0e120f3c52b866e82b305bc3d487ad1e423b344018861103a05624a6c41d043a2dfa19fc33f01c50ff628a83fc9293164c2da856a928f3f3c593469f801e2e42305c60b0d3e156a125c15504e6092a1d3c3a70c86170a24dc4ab094a126c2bd848b10ba20bc13d4945987e0eba4a0ca4513a2012a32fc65f0b5124f60118fac926f142c27d49358afa2572499c47909ba3d823acca7908221d62099c577026504ee10e813a925f1214452492d89ca1222491c37f02c9248620b8324826b087409a459d8b161ccc2ce84d10a59247e1e588131771246e20284010916120c59487209233116c7d9490b83e2093c1e640eb8a4e03aa483c5271ed923ee208827491ef3d640ca48f5893e09ea479cdc911cf03546ba48e199fa36ca46fcdd511bb03546c048d987063d2402548c78b1e269a45fc0d51b0d1ae606a8d9e8aab3e0c23b452d8d622dbc35c438d804612b41b88ecb071a14b42aa8472917312b401183929163042c1518f4e886b10d47e24887910e2baa16dc2d9136e0f2a09ec2db0279192e2ff864b0bf922be18b823a914b3e7c27584748a0f108428348a188be102a325c56d0c950b7e2bd848b159e0b7c1a54089801a0222356c577059222ec35685fa886315dc7154423884610c22fbc5fb0bee1ab616c89fe8c9b1ab4205864c913f12a400d815306e9)) (q (ReplayFast.packedGroup 6 0x15b450c8541116e17346bf896b0056131632a8d7c823317ac2628fe10231245e1e88d788be7173436e85f2922b3d9458148d3848e268c3d2402b80561c4c23c8ef109ba213423b47cb8ef233ca3d2c9b700311c361e78c268b3b329c2e28ca4898b258c4694121991a0c446774039824200e225dc7b30325115e7da8d0a886f1e9429d8c40852716147c24035934600d410dc0f10031066e20b87ca8233124c5fd8ab2812710442e6859c8077008c76584ad09da11cc17a837511920c347af403581aa342c08c818f0076057406a82970336104c62a8d770706270446c8fa30436024c3f587f30f521dbc3ed8f5b086e00d42d385a9075e2df41608293098a115a0cdc0d518aa35dc6b9819b07771634385419b81aa35ec76584bb09ba26f201dc9b30232057406a819b0972286449583bb1ae20e0401d816514750eee62f8c57063717247cb83d10926274a0cdc9b302ba03540cd81b51af60a7603a894d0f72124c783847709ba1bd20cdc1190cd505764d188e68233268c38688e70336104c00a875b01aa32f46bb89c7036e35c40ae811907763bdc3fe84931e4211cc23b829d09060c6c1cf8d788233043426e8117022a046423b847513f23b7c254887f122e116c48a415d879e0f541d18d7902ba263a0cdc413002a1d6c06a8cbd138e35c4495847b060235ec1e78d7f0b9a28540cd87fe938f04341e989c509ba045c08a811908ee11d44fc8edf093e12a448a8919122d27161e98ef70776270e24987fd08e63bac57649bf81aa365a386c9a3136626dc765870b09ba163406a8d771af635d40db870d0de926f67bd86f4936f03546b949b381aa268c1cb8d72901308742e68f3882673de42968d51101204ca4d8c5c910a1066e10e84131d9a3b1c420883103363cd24cec577069524462b8834a8e1b3dec03a470597e61c34148413d866a3bb47ce4119821a137408c8117022a1c1438189b9027a24424cdc1b91f7d265e00989828e2b20dc38a407b9db601ec7e144db86620cd41bc847909b513e65c584f900fe01f24c5cb3b18ed260e00d89828a8f2e2c3da807d0a8e357a4c3c3830e29260e2198c5113d9077e37682790ce6077a189c399062514f60dc853c92f30e040bd49718c8e11124b1cf650bd52556186815691af101c10c8b7e91a333c442fccf9118233da3eec0d51aed1e8e05c838300651d2e06a8d708d2714c43904689870205ec2f5466b81aa3152318cc93143232422eac0d51a1515066bd8a191af1129e06781ee8857041c17a43b78b8a2142174c00d07ce26941e5857105d20d3a0afc3d902bd0a1e2e288d083431504313419587ca00420afc1f90c5a17143d140df846a07ba02dc41112e1006600c80df0b2636e402d815f0956006406f85911b8e37242c58dcf1b6626f446b8377076e37120afc01901be164c6dc80191b9226f406f858b1b66016c5698591104e3c844ce8dc511ae0edc4cb40df9ba6006406f85d51b92006446b805b137a36cc06f815f050e06845d3884f1d9a20ac40088270fba15a46e28943032a371c6348009005220d423c8ed5131506560dd81951b8d057e14381a1174e057a1acc37f0b3906862e78ad30b1e370a0cac383034210ac6fb415f904e15a41ac8dbd02be0e140dd866b1361057e4b5863081bf372402d89871b92235c02d89bd1b66057c0ca8ba701bd06566e28ba70329057e02d8ba71b66235c00c8dc9094e0cac2c6815e894f016c6e98ba5137a36cc6e480191b8a16344df43b79352129a06fc9431335016e00c80df0baa006406f89b71b92006406f8db3137a0edc4d9805b044e37142458b130ad2000c56780090926182c634405b9b92006446b8db3137a037c1db82870b2e15a402d41a187062ab202dcdd31b9e37142e68b9b1e86354c0d08dd104ce016c21b84790e9631a20d0c48b0f422b3c48181a1176e1be406243b7876e17562c78db8876f26dc2ea89b3044e373c1db89568bab0a1c2ea4631999a1db463645d59b9e371c2e68358850f16546dc40df9b92006446b8db3137a037c2c8858b133a37146e38dcf082206dc14389970f523b34763835b00ea0e0c68c8f4518d10a1e58987a10006002431840df937a372400c88d71b66037c2c682870baa089c2b48dd31b8a371c589848b0a021fcc23a86891eee30ec13281f50d021be40f846898d2a280c7a38c688bab2e5c5c98dd31b8a371c6a9885f12aa172426cc50110a10a1e00c8dc911ae36cc4de80df0b1a0a1c1138dd31b8e25e41bf87e106620ede1e884d8850f36cc06f858d032b06dc6e98dc712f20dfc3d487e1109e0cc40b683b70529037e06f815f044e373c32d81b70ad237144aa848b1e3a332c006850106a220e458a415f831e165c2b48dcf1b8a2e6c7a18f5b050e260c4cb40df831e165c4df8dd302be089c0db8f77032a1ee47f08f071aa6037c2ea833509b3258c6e6415f84fe1a4c34a86891e9e008c256815f01f6136457949bf836e373c2e68b9b12d63d0c7ad8ccb050e01d47f88d18937b235c6e549b78b2636e24d9cdb90b2a371a4d8c8fd1bc926ae0118ecb095a137423989939e1e11e42038bb3146d263e1cf8afc931734245cf8d2090bf099c0db815990be302c0ac478184fe30ea1acc37f0ace25ac52f8f6508f23e8c239849314060d643c0858f131d260e2458a9a92df120c57e46dd8822) (ReplayFast.packedGroup 6 0xd67bf803b006a3a141b3c5a106cd00d601a8a55006a0d9c7bf40359efe3ec401d8e891c1a10e42c385951d0200d471d81b71d1608742e5879486cf0c8c27584e3000212b417a8ee308da2684008841f098d0956249847084873e9c2dd4035807600d471d415d9132110c474403b931e05741dd8243072e063c12a84ad004624f41b38ecb178e11cc37084dd09da11e417a8ee3012a00ec1ca888f080e0f043fe8eeb1a623b4c6944255872e0ea42be869f04862ebc12a43a9872e00a44b7825584860eec12a89ab1a51042e2c684ad004610d40854243931e0eec250839702ba063c12183678af212b40118ecb178e13b417a8ee306ce24f456043678fe21c4c37f851f08950a2e2e485cd1d2d090e1dd84a102ba0e5c1da873d048612b4765847309ba11e41458e6b17423a5a121c57d001e2b84245824307b60ea4231836711251cf6250893d094212b40118ecb178e13b434382f48a6f3abc32b8eb289a719544e244a1931e0eec1cb815d0052300c2508ecb09ba0a2c5d189aa894339ac592828b843a1bd435787ff02823b1c7708f4e80530e2401184ad001e0d8c23b84d30051084e1b18023095a0a2c39e810b0942084c29b8f5d01ed2556104875f1e0a25b224dc20903dd0e5e0ae849b00560e5c692494d882e2d021cbc15d093600ac1cb893d1c110e5e0ae83bb09360e5c0158e0f1c2612b40118ecb0b9a087423984dd08f22a2c4a08cd90eb631da458c6551c291d362e6864f81aa36aa2c8c6571b6113662e485cf1c59126e4c7849a84ab0ed412a449b8b22126c69b8d390cb2173c25680231d962b3c23984dd132634a224dc3bb02ba1c2c2b4858711622554601815d036e13645d18417043a01d4514874d13aa1ee47ad862b0c9e07d4783894c8487090c24d459182ba1c2c2c685910b0e25bc60188511e86278c6978d25036e2b0a4f1c70b0b1a300c2c3859112de057445884d912ab385c70c89e31c25136626c815c91633a4c74a89e31d1d1f962e685cf1c5d09562e78c2082171cf43f28023095a0d8c250825505ea22c44aa810a93c7105c07349db9d3e195c75149d19d2a195c74849cb9c2a195c70c49c98b92173c74e45e98e1217a24e3c417100a21245f486f4938b19646d749bd895a11cc7658edd06c60e3a4dccce70cb233a247ec1bb070a23f24d9ce6f129f1964738415d891205742568bc712673dc46dc415d931e349c7238bad0b9e24cc4a7815c9267173c1da87e50e7a101c4998f0f1c6e138412a8db889a7134c241838d0725263e2c8870a929f3b2c20b894e8dc317242e68d4e8887152422145558b2a1cf4256828b0dc215524a6c94d0bf5193e74e864f1d3525be4b786570caa3aa24b7cea50cb23a9a4b1ce9d0cae3a62499c5671fc21f9439e8379080e0ccc4998f0e929b0f3c0cd493d895a0d8c5e3803a8dff12b47658f4f178e26e412786fe91c738dc1b18c7a87f315fc1fc481f8906207a297c4830a5d045600d811485ef161417b43458af60d1216dc3fb05b522262b4888888630f94218438f895a0e3a42ec48b10b91ab61f286ac88a70f7422946eb88d61baa442c4f5110908de267823691af149c5e048d38aea30a245cc3e51e7d00ae0b4802a8a3f0a7c28f48a38b263c0a121c5710b0e2c4c121482f8b9e17347304439895a10e21cbc3b5072d1a6e32a8e32894b228c2738fd684ab008c1b184a1117214dc12a4489895a0bea21cc28b0aaa1cf2173c4e709110a6625685871279095614c84e715a1090e5308a9509161294417844282bb16342ca8e4082330b9c34d40438b1a3bf421c8243046a007c31280b103de11a40218071091d030e1888c5880f333ac1888c888057030c01581b7006a268c03c801909ee2f1c573849304a901e603c80350036268c08c815d1cca3ee46774119806a046406a8cbd062231522b1c311191901e601a89a300ba234c01a801b00f200d44d188e702bb03540db8d711e8a140460d8c550fe61dcc1c1803306b602dc2038411016208d46bd407982ba25dc28087e88057030c015803513463a042b18cf11f720c447338d7700f21e922b1c035134601742b188d380321f4e27b812f15cd1e9606a80188187030c10d89a30e1612b42c68bc700321e8606a8d7a8437268c07887a48187268c061821a8a8b33b41888c8a8187158c2a2803501aa17346b984ad1d9611cc26e84790de635c454580c318aa238c2f546f39d9613942568fe512dd158e01587dc8a8b268c47380190a832e7473944c7872a0dc21b6c36d1cd5103e2e48eac881333c41888c8e86db3de473743218b9a1724655402b81e200aa135c14d17520b5c0828672815f3ee40974079978e124c5738479098e13dc00d814d1db63f0c254812f04aa01ec190807900de06d457180af021e101c2b18c9084ab006c0a68edb1f8604bc03780ad11ae02ba097cfc30a261e22096c3d319e504560a68254818732f47f88d728057268c00c8035005615c445b8f450de62f744db80d51aea35ec6bf8c551f7217342088cbd018635f432a854481871e844818acf1af2137424983d51ded00ae01589a30e960062015c8d31346006401a811911ce035462a80d5062232f45be8b8107a600ac6bc85c90bbe07e44b587490efe3d0c0b6817100da35fc0d98115025e04b432a826b138a0db43e9840f0812030a015c3d30ba2))) (q (q (ReplayFast.packedGroup 6 0x1e0c7aa87ef0ffe20d208ac12f029a3c9c3c4834b0aa62c6c08a43bb87ca166a170c2eb07ca102c45d86ad114211b4445899d07420b8423943b989ea240a1d7c41d043a283a1d1c41d12a50bae1f2889b05d50256241809487130e244b2439f96c6199a1cdcf130c060fb4107864a87331c9444b439587ca15dc004839f0a5e0d4a1c7cab112d10e3635688a103ed0e2678983ed0c0624141078371842a192a1a6c3a3112d0bee55482f3864624bc23642eb85be102a11bc37f046e2332171c3830f1d0a8e0bd856684db305c18142699c1a091e2d088e082770dfc09d4237981628da115c42304271c941e441fb883a039a0d4c3ab109d05760dd838511521f5401985a703f609b422c40ed8c7a057419740a38c563c92043cc2b0ad5011e13c822b13d500a63168418803f12b4014801f008e021c216860d06e208dc23940878146021c0768dc88147011c05140ed810e239a059c1e5030d013665385cb1951011e0598029095a007c7d7804706c60132059c4ad0052007c21680ed04261832051c1a90051021e051818f076a021c014801f1f5e12b413482470166300c1518acf12de3f74001800f003220ac40088dd15d225ec1e78407069a0e32151c24705f502ce014801f1f5e12b40a68edb17522434151828f061e0bcc17580b502061fec21280d2809b021c765847316323b741b8815305c63d3c082804d01660a3a123c029095a007c7d780a3031e0d8c1da82471da90d8e0a68edb17522434082803f051e0bcc0814247895a0e6c1b180870052007c765847316323b741b8854b09ae0b8a0d4c14d1fb9028e051832b05f600a47f880a3091212b41da847308f211dc26e8269003e3ebc04383bb151626e44d54047895a25f43c98029003e000c7ed8047035202ac07b40a3876a021c25680a3048e12844de42fb876a091e04384ad0052007c765847311ae3b740a68374820f2ea448682a30d160a3a051c0270912238a043c029003e12b41238fdf178e11cc23c86f3010e3724732810705f6028c5608ee301f609fc4df89451919028e05182fb820e00a400f82471fbe12b423986f3010e399423c847709ca121457e8a8506e20e5423580b1043232344a08e80820f3f7c25682fb1c76021e01484ad08e61bcc7ef8247003e09a41c4808702862b0457186a103ee25b41458087005212b423986f3003e050c7ef838915821a84134824715c607dc4b6810708f211dc26e8a8b1de20f4467940878712021c01581070052007c256847308f20bec1238faf014631dc70b8e0f1c2a2ccc4f94389810e041c014801f095a11cc23c847709ca13745e38fdf048e09a41c4848515fa2a141b88379072a11a423584630162302410c838f02860e642e685c90642250475d43999e16310c4a08cf0871f00ac199ccfd0031021e0838029003e12b423986f308f211dc26e82fb1fbe091c13480870666050c5608ae3099e1a840fb837112da101c1c784a51dde0ee2199c087005212b417d8247020e11cc23c801f1f5e028c6ff8e451c7a31ec3178e42810f00a425682fb048e041c134801f000611cc379847908ee139426e8bc70712121457e8a8506e20de41ca846908d6118c1998c090fd23d0c0438143094a3bc41c7c5cd0b923972043c4dd00221b9c286808703ea2e841c74107805212b423986f308ee137417d8bc71fbe091c00f8faf04d20e241cc8e37081e0cb45608ae31dc6133c0fb80fb06e2255413f8407075e0f0478787ff07e63b1c08380d50989103e01484ad05f611cc3798e3700562f1c7ef8aff00310e66014801f095a11cc379847709ca0bec12382690712121457e8a8506e20de41ca846908d6118c0588c0904320e6471b43af8b9a103a1ccce671cd632243dd8e68820f3aac1d78c9c814700a425684730de60bec00f8faf15820b4c083839901ee0dc40a880a3051e0a8402c44a596f62f92250c02908e63f9424184a4888716446d6443998d6035462b443581aa36ea214c6591d61107e32c869a87fb099c3c343db9ca6173472e43c58fca301a1ddc82f1caa172c72b439797b2171c60f438f9cb238144548c8286270cf47ba86ee85b72f1c27b8ae716161c5c42641d383a63d32143ce8319de3a041438e0c8077035468940358caa34d2014c029078a00a41b98035007612b4011838914aa3b2c4c6842909c60bd438580650b2a11cc77182991196204424882db0cf50a660f781f105da22bc7c0421386e213ac189403b934600a6014803b1a5902765e384f7086d00a601a80290139073606a8dc882bb0ff42fc409d8532263c04e803b1d11042e32c8e8a813b0eec085809d006a00ec7428e811d16087432c8135039a06bc0dc8e8302ce001c646410b80760d542a088f2813b0eec01a84ad0712027401d8e3a813b165412680250b2a05743c94035806a0f1401d8d2d006a0f1404e803b083e00d410983db013a00d401d8e21072e38a40858659026a06e41b18c788217042c712409d806a0f1404e42138b0e084a04ec03502160f6c0158035131e12b4011838906c62b3c4b784731d96121c2418375071e09ec0a0838d049e101c22f845b1c5605842b3868d013a08640f9441f931e389a109c10b04250f6e01a83db078b0f1422886051d950f6e01d85551c750ea632a8e86872f24f401a436781aa369201ac3bb00763dfc01a83671a59) (ReplayFast.packedGroup 6 0x34c78d805b192602b4735425f8cee02bc1da844a834719dc00f80af045a0ed4751806f0082034c1088f1b034508e673f86591cf9079e11c86591d2639bc0f38cf884733a5467d8e7103cf0f4c4ab41cb92de072c32c8c9701261d4473741cb8ea2068e64c80931ce1054e7478cf512ee39aa079c06f0083296405783b5003a0b1c02085390fbd034e33b81cb015e0ed41168211089600747d0801f01a615340a980f309f611da093c2a50ad504562088764815f079c2b181150346106400e84f7015e08e42c787bd029a097c5a38f11024d02be04e80ae834719dc08a81e7003e068c52c806f058d079e4d185a1051104862c7856a822b19dc08a81e70cb6007c0908e831d123a141d483191e422da426040af978e2b9c27b814d0fa612a424f80af160113061168171050f07d40f74115822a3a1c0f3c9a30a1904860168e1a822b04544d1801f03ce39cc74182870aca13047328677039e08b40f78e851d0207d41bf862d0d8a1cd4090456391ce00622a0c3810a532f1c2628ae6850f04544d18e830982399433b81cf0d863a1474082870b8a23f42b144c1891635d457387a483cf04544d1801f1c3619dc01641158cee0454260850d02c2079a085c10b1d11079e2c4801f03ce11e47398e891d02042c52f41e78ad211d423981e70a162eda0f3c56903cd1306550850d003e00743ef804100de14e2225c01f00dd0a962458473091615a442e8541055504562868e65003e04542c041e791120aac36884c083bf00b429441a584c23892062c1df045a031415d875316721b0c0e787130349077e11680c50576077c15287530d86073c3898ce50cf6079c28c4321864216720d2c01d039206944ee844a8b0f0dfc4bc81bb106e2e2224bcf65092d14a61308e1c837f22740df8a1481ff05b407f81708a0b22e432482c888b303546bc4455901639ba187c2611c5d053e294814e854b0abc1528518858f08b400e8589018a1d4c16342ef9e0e18d2144c22d003a29640f982890ea61624163c2bf061a0c3c31b82ef10d1097e448858f0472007459b825f1e950a6e282884e839716240e54243848616f213ec46f05ed034e2a98b1b01a602c2093c1270536048a130c6010879079e15381e7058e09f413087cc815702ac793443d805a0d8e00f8e0a84db15d44f74137803e111205bc26d1101026e26886b080df01bc0a6843d0a9900b670983330059015604183ca805b00b409b83631c32349402a8cd901361f4463b409b8b9a10441c08b0302ca1fbc7088801140a180c37a82190c261ba44ba40558b9a10447ce83d30ffe26144e987ed1eaa3b1c42083790702124c7078c7700aa37fc4a68f35028209fc4fe40558422074400b821901361d9405b8e17008a01521b1c3551c1a161c09bc02d08b210442e68e1908aa04dc6ff836319b20c443018c7704322c0c46c87ef1c1e281414987651c2d0d8e2e6841107a61fb478f873f1c1e0e04249829318ee0d8c4704137845a068c59c86030b12385c66c8e0f0cb204da22ace190b9a104470883d113160c4466c8163158a1ff44e586591dd620ec70b8b5708aa383a302c3810b230f4c791458d89c2016a21ec7f7029a04bc2948663019610f22aac17b101d11662aa8e0c82a3054415f402d805a0cce078833313463832016c02d1c1211644704581845a2c4c4948fb90a9a2b3c4a180f31f4111664e5848b096625bc1dc87510216389a016c58d005a382422c8333876a0cca22cc5cd08b234942c08e1888b30ed422c402d8b1a00b4704454d9052198c28fc4610a9901be0a68edb1052198c230806f087a13bc7e1402d876a147c19984110b22349470c89291c2e31dc6ff821d0746211c4248f650d1a3d6c7d1809b005a01d22c8c5cd0822187c70c80211e62164460084e51c2e31dc79d8e0e8b2338444af8cd88a3f0ed419985cd0822147c48081068a3f0ed428f411594b23c6c08a445986aa3d1422c84b28b1b38341aa85550b0f1114470455580f623821c6c2eb11760c141f2838d09c608ac24183a11339111627a89af10261d5c222454784f60e7411f834a8a83132c444452f8af6122c4818acf1136114c27588f48a3f00741aa8a591e620452286c01d018a08b414481ef0ea616842c482bf061a0c3c31b82ef03ce085c063866289f3300427242a387020a8a276c219057913960a58046819f241410783ed0c06033c36f445d87960f34409895108890af652d858913d61b0454f40e98dda0af44068a1a80b3054c074843d08ba0162023ca5b0b12011a26bc0c5045a0aec3b581de898723bc10b81f3061e0afa1a3c00d07ee0d1c107860309860212240c40b060a0f1e35688a108890c2e185831704761d4a194c48110fa022a16dc4f90a8d0456361822d022a1fdc0a681031fc62a32125c32904950a3604e82da815b0e047ca403f807e02b209bc3d314c901ee03d8136808b12bc14687ad008a0f1a267c4851545131e0a4821081270e04049443788ee11d421b884d0a222c2a224c4af144224747618448898b124c34144ad80421286008800280f713d403d8fc2878f12bc451413789ea04be097847480f701ec09b8999078e127c21141fd83fa2c0a244c655035108fe233823f060511ae32b875888b33b6c1a484831f7204542378b20884b164c010828d095e3eda20cc5891f09103e7be809a87e7)) (q (ReplayFast.packedGroup 6 0x326401e80e4824710fc01781cf00b60d54171824b05b6048c2d08e651376042c1c0891506d220dc23c81c90ade0552091c2db076e111420e8e6b084a048a16dc5a11919092e16d89a304950ee674185c51d090b6e16d8c8c85c700bc02d81cf05c60ee422585a109cb3a1c32b8e8a88970d541db8445080e26bc4dd444586aa159c7b28b03088a39921dccc95191a32446498c9909ea195c56e89cc876f05841db85cb0b8e3a5a1dbce711d3a112c75142e393463234125c5411cc900be0e7805b005e092c1718acf1206231c04e849309ba300c41242e3839e092c017805b159e122c481849315ce13744e48824849700bc2bd81cf00b62b3c2458b130772124c5738c8d0c163a042c4824b02160b8c7c28e8285c72c4c4e686a91d090b8674285cb1d1500be1db802f039e016c17084e502963004276843f12de104c601804705c61d6474744ed8b2628c2272cc951932195c3ac80210d52324a170c43f005e0edc0e782e109ca104c27683890eb23a5a276c0211e621d6467a44e5992a32642358c92876f03c402d42bd884a3a6a072c425192d00be02d81cf06aa03c4272802f01ca3a1c74586571d16052c600843f06aa26ec74285cb05c6011c740402f80b603c4272805b057a3a2c741843f1d0e195c0e7835513763a14077873b076e0e0c01744e580b60af4646402f9e86087c017409d8aea231c04e41558d8e19e40aa8f1489c332d42e38cae898b2b7c2888720895b3c3c46a8aca85c310944b7407f80b6073c170835500fe12b21b7c40706dd120627a8b0d15650dbe1b787e085c3016c15ec4f5026e0f2c2ed888481cb03942404221807a325a091cba30159045e209838110e901a62b685fb065e25c202dc1cf06aa016c68c8c69003201a4297813d1b8a372c15e81bb16a2373c3ba841d187a18e46658ab5033d01a60e7805b18d200640348dc51346375425584c1087e373a034cdd1039e00646348d1906aa268c1708dd5024623e410f8d531b9a332c1338709017207e445e874513c9016e2ea81cf00d2016c08b80d51aea104c62a8d710702024c6bd88c706b61fac775811b1af1045e58986a901aa35d43a88d7a80b701a40e7805b01aa045c21f8d7a822f03546ba8c55012635c202dc1cf01aa016c6ba8d7d1af6045c4a4858f12560882172cf070079045e2c784131e5e28c41728d790b9225d404cc6551afd016e0e780d518aa10746ba85cd1afa00844a48f311afe32f432a8a7b0172016c34681170131019674588331d0500be1bc8e811aea1624133833b035e00bc78c806511fd11860dd8c3d155e2e2207fc36b098a1d52072c58f1d7e102c35680010c8218f430d8b3680d3073c034865b0a5e04f407f82bd09da11241aa87b10f42268c20e84d706d21fac23c876f1dd611cc198849309fa11840dd80e50ab5118674985551d290af64d1846081ff073c1aa8c89191e0c9c478817b193211846498449101e325a034c1cf0cd603fc4d184fb0a1a13842768517087e073c1c083551d2e2ad40a5844919ea3a8405c85871d1e15b452d82bd09ca086410681f10b5e17fc1e780690661145e1c08355083a135c260897906d21fbc74e87af106e175c3c18ab51d2a33ec4c482bc89db268c1aa8e71004211243548e6f1cd6203c20e8f65032e13b406944e1934613840e7450d889225ba27dc9a31cda3a9c01084490d5225bc2608e9e89c303546b88d7d1b0200841c086570d521cec6bd40ff8cd60d5409182e101aa008465e8d790d5202e40fc80ff1af61df4346841d0a9d0b864d182e081ff1ebc0fc8f2f01fd135e20e8b0288c3163c1178ab90ad611840f944c192f22652230c2bf0a42249c311444b92f22b2217ec41312f5073e1b1801f039e0bf46b98e731a5639fc06a8dc700421aa40018e79137603bc0228e7d0cb2112c7988e631242065c2ec8e76889739fc01086a91cf239f439486590b9e34ac67682751cc624a464580b9071239dc600814b019a236c33a8bfd0dc603f217ec01f1ae603546e3807f05fa04da21fc0210d510e260b18c110e71048e00683e7134a3cc41e589cf087e222c230808280ff11144e784f50bb61cbc03f8122863313d440989cf088a10142ed851702450bf6010858f045e335417e8b4710c90b1e3b28e6e85772fac2ba8388854b172c2e68ca88513171c2e28cb284c326dc6e3425f801a15dc5eb421b801a205204ec9ef013907ae2c7876283c70f4c1e88cda839f007c10d41c99d023a147418e65191a18b40dd8b6c834709846b0413d8b122a82079c0f113460062062c3d3027902be4a4804080b311dc26284748083010405783b5003e007433b81cf045a29643a981ef03ea01640798e0b1cfa39e473a8c8b0b9a22a40dd87a90f563c84401881b104e195473d80c5125a39dc2af889d154e02c41e782df0f6103ce33b802d015e0ed40208059045a07bc0fa80f10032073c06a8d7b18aa35dc20889c080b308b40f982bb03de1d4c52c8677003e00740e4851909ae157c33180590161034e3d8835a80df39a40568c908083007c0208e7f1cfa19dc73c8e0b015e300c1da8a5900de196411683b500320b1c27081eb03c5010633b822d015e01045d180d306223d1410881e681a719dc0208ba3039602ba020c677003e02bc11683b5008208440794041834619dc0578c03076a097c00c804109c2) (q (ReplayFast.packedGroup 6 0x3a5c2e58e9c881f10bc48c43f9867a14d448943b981160ee44f08e9087ef3b544c143dd8afe28bc09a881d035e0b260c5818904ca07d416443b98b8e3a1474f87bf107e1c241e78ad8876f2d8c5ad81f3075307fc15c827886df173447d4365865612921a1c00f07f10cce2698442847f156411f431987523a22029c053002d0b8e0168e1c85b702bc00b40418082005a164c6570cdd0aae2b28746850b143c48d426d8ad20aaa093c57b125614b4093402f805e3492134c5c71f31048e1b983910f8a0f9421888870c9a048c18b8de882cb091c0b240898aee00341fb8965041e0d4c04485ff0a260b3c223426388263c3a123c42f0c7a15b43198bf309aa313c3928bd30a39079e58180b9081d05961e6831302a714ac37740eb85d603aa017c01f005e382a099c58b0ad604cc452855907ba225a099c4830686225a075c57b0916240c2b58453113622240758ace818b10bc1e6402f848e00ba02dc63d0d5900be0168165003e09a40a9802f018a14b4099805b092613747de8e10818b03140e8c5c91c2103160b2861103a100be0b2815304d200bc0624153866609a40a985cf1c31054e01685771ef2104c30881530959074670b813d1c2905961b1833303ce098c12381e703a20594460826c82cb059413441e783ce091c0e8802d0d2209b64e581251c19098e70c85c71c21092e19e8913085e249c37241d183ce0742108cf5b0089079e70c85cf04d107461348bb10249073e2e78124839722c470b41659c12383c4918e1082a7107c71a86571c6104f632a812482470b244508504818b18444e58124802f073c00b843f0059016e39984c508e901163f48652805f136471485c71c45005e4a480c5008a34e40e7802f00b634a40918d2d0b9e005c5d7876d0d5232e447d8d328247005c354813701a7175468c40c59292016c0228d29005e073c69b81531a66268c69681cb0b9a23ec1e9865512ae34d409e8d2e808b00bc00b86a90089028e4c88cf0808b034c0e7802f00b6011406285a101e20d5443c84f9011e1db409180a304da2e8c0f3810a814725bc60080a2824726447408cf111f63a3a069c1cf00b6011406285a101e239c473285cf0246231c06941239ce2173c091826d04950316062802f02a7005c35440c5839e059400c80d506aa21e4062804500b600bc3b68419035a0dfc1b4835b08f21fac3f784751dd6200426e8d750dea054a0b2c0c5008a00bc0e7876d1346112408b81651eca05ec50b8379035a16240e8856d027a27c42df874f04c506b63ee8dca82cb052c06a8dd5101e374a0a5cd81101e35fa08bc7a11b9d031602d82e08147052c2c98285002e06ac43981ac808b016c0e7802f002e0d540228e690eb633cc0518e830ef2104c3f68e8d03a2335474b873f18160312051c0170eb60c6422c8dcc808b00bc00b86a9022e0d940e7802f002e016c3ad82db05c60d5443c8a39002e0dbc0e8821104320114085896f17460f440b2856f01461afa1b7c56506de248c1e88e8f0e92079a08bc365039e00bc00b805b0eb60b6c17180f101e6035408b436f99de3a041ec87ec822f35d408b8923027a35da1b2c02f002e1aa4017805b039e0b6c00b875b05c601fc092882b19de35d43bd8f9901ba2d7a171ce6519d62e0c0fc81eb0ffa1ddc790806d02e2036c6b842db802e1d6c1aa86a913460c6422482e105c62e9c5d182db01aa0dfc6c085551afd0b8e146882b140a05e417180d502ee372c09e8dd085c736046bd8d7f1aee107426342e18e96371216dc2db12de04f474942db8d0a19644b7813d1d290a362e385c51d4507ae2098162806b00d469b41cb8eda32e208dccf70cae33ea08bcd7d08920262088c48709e61d54349881e81cb35d42e78d80813b3a1c2e78ea6811f300c170407f85160ee202dc61f005f016c0e7802f189a01fc04e80e516e634a42948d390b9e023c1b2822f0e5e32e40fa886d07a62824203833d1a5d023e69c85cf1a62046c3f187e91fc2206c7a1803d1a6e34c469c85cf15721cbc78a81f502e217a445482651a6a023c69740e5813a163c518802f1a6200bc0e7805b189a0274072807f0d521cbc58981f51a6a2efc4d88f4308ad03960f58121178e15c42498a930ab634ba04ec07f076a073c0178c4d06aa34cc43c85cd013a095c694409d80b601fc0178d33039e02743a88bbf0eb102762e68bc709ee124c4818a791a6a3d9453d84251a6d01fe017807f1a5900be21f81cf0222104c072802f00b6045c04e85411806095a04ec4131cd6027473585cd05c5048e7388e6b0b9a034e7368657024902761aa809d083239b43ac8e670f62125c0694117884a322464985cd0826325c1468c990396065c47d82190c06310a088c0e50ba200bc0e7805b022e231c16d812307020af4743836f1ef22dd40dd8f8b0f5e20dc2eb85a706d218ac203811086df231c15e8e8707023a242c7836519de11847c28e80822f016c072802f039e0d5408b812307020af44dd8e8509ae0da47b2847915ce0b84745803d0ace195c744826d1d0d0af6240836f135d048e2d08e64822f0b6c02d40e5805e073c02d81230826039408b8e69076e24542a08e9d007a0af21dbc0f11391045e0e7805b005e048c07285c9022e03c4171c425049739bc0e4c94f024903966448c9107a217245b587fd1e0e3bac769847915ce) (ReplayFast.packedGroup 6 0x3a1c67b8e6d07a6007c73d80f1013a0954104811d03de001c64a83810b22261474f82351a69095604e8e871cda007c73d8e99083e0c9405684130c960cb469a41eb805207ac12a8e65039a11f400f8e730a4a08242bc811d01e207bc00384e5043232344a38a891282023c2038e811ef214c212ac1eb0052007c12a826116b20d3c170847d07a60cd432f8116869f15e47bc8bdd05c211f41e9833501aa06b43f08dd306fe1c047668fa318d20cb468c42558052007c078825519da398c2ff8e7e84ab07ac10481ef0432047400380f1180215e4014834f06a6023c1de83cf07a622344b68e6b13fe111c31584110a22095450f43bd811e0b1c23e841f133d0b1e00f8e6b1ce232242088a151e461ffc3d8884105260b1a1a9c2190c0208d431c83530b9e39c464c8d3908fa104c544435386a60f3c1e9832f08850d4e38f8c891a52288c20983bd1cce1ffc2c1863d17d90d3e6758cfb0236310c2e7894683d7007c1a78261069e0f740f5828b00522d6433d844105c211f44378411022d0d3e1ee81eb051600a400f80f10c5e0d4c1ea8401051618bc1ea8641069e29cc196841108b239aa1eec0290a9a0db607881cc83d7007c1ee826107ba00a45ac867b0b9211041b681eb01a608d476d818303dd0db63008f7906da12020f5c1eb0ffa3bac20144418ace3f84201cb3505c10f76014801f01e2134c317835307aa0f74200ce7f0bd2398a1eec0f109a600a4317835307aa19041a78a73046a29d21a9c4d30ef239a44b1871e869f134c31783d50c8229cc2b384131fc219ba06dc0f1011a3b54325864d0ca500a6007811d003e00a473d8cf71d0e003c74c83d501b63a7c2088a151e461ffc7aa8ec71db634d4494821d00ea17d464a40db80523a1c06d80f10b0d036e2bf8f7912de3a642e4801f1cf6003c76d81251a6900a6007857f005208243e1834300a31f643c882768053007c06d80f104c2036c07881cd01b603c4028807f001e19ec1a780f116b20f541a980d5022e034c113802912ce06b21a9c00f1db5036e028807f001e007c06d8e7319da39fc73b83d50cae29cc1a8cedb10f1036e028807f001e15fc06d8e8319e63a5c2088edb1a6224a41f9821d0f0a324206dc05101b601fc007834f1d163a141ee8edb1a590d3e0928edb05ab1d6469940db80fe003c272811b12de258c4ed865707aa104439f8a1509261ffc76d8ec7108234e427f80290b0a2742028c00f0afe15ac02882090f860d0c3ec81ed04ee185c16a405180a203c400f82610afe3de402880f1069e199c06d434f8cf617240e640db8afe03c4007884f0ace3b3478381cd106a003c0788edb01a50146007811d0afe003c00f80511ce633b473f8e770b3e07d4438800280a3134c2bf8f7912de159c7b2800f00a211e41a8835306f2118c1ae840109261422028c4d30afe3de44b7800f00a23a0c0928edb1a610146269857f1ef225bc00780db0c1a099441e81f5040a187c220805081b73a2c0928edb1a710146007857f0c1a1c24045826501b2036c1e7840311d601441a741118afe0442342c6571b0112ae2d084aa8d07007c73c8f791cf919ee06a8dcc8ceb39ec7318d73166a39da337cd291a1634d459a8d308cd7137402c42d585aa17e2333c0d5044d198e73b8e7b166a398a329c5671fc219445288b271d31194676d8d288c97324464c8c950c963222326c96f12c63e3c28b464b87a217a2324c0d51b8d0db62308e6d0caa0db2320c41f0a2d18e64b78f7913b515366778e8b1aea13947328e870a9a3a0a317ccbd19f633dc6798ceb170617a20dfc3d5037d18a66ab85c71aa914c637783130cea14c42a483928c3f1fd43fc83528c27006c097814d08de3f62248c65b0921183632b87090b8e25822ffc3d30b9e17a623e8657133d177632b81ce8bb7185c0fb45d981aa31622ebc7750a7916fe06a8d948923195429b409b88de026c24845bd80163b6a2cecee508ed0dae76d8c48822320541dd811106d5162e2578fd88b0f03546e8458181aa37122b1c5831ed5156e73387b1133515561f287be8aa7003c40a454f88fa297a2a6c47d04d1150625782f68a7314e462a406d8efe01b217bc2f708ed14e606a8c688a6b03546ea45218a420f22278c4f1079914ae7e78ac68a5302dc23383028a430f7c05b44f189e20c4a28fc317059a2d5228bce710cae39b2289ccfb0b9e33ba287cab7157a0f2222cce971d0a2944649441f92de046c22c84e485130a2465885cb19550a36146841e8a1b377c2e38dd68a0b0f2431484650c4d103e4d789cf081e04da27bc41309ed13ee5698dc889f3325432b8c9889ef0f4c59d44ed9ce2171c73444d9857e2c3a1d4cb630751135e1028bfe89a7272474185c71d15131e33084c58ca217742a98f09111912b633983a8894b16ac28f8102875307cc1d481ee84230abc53b404b8422012a24bc35919e1120624086551d3e2f7474844819d422f74749446187a60dfc43588d51e1511661e98748810b007c731406f840e049422b83cf07a2021403780c71a61115e056812514ca323c1968d2e88a712bc383444b846e3a02224c3d30fda2cec6474445881234ba096c07f10f229cc192812c83cf10740f344439912288c733443187a20f4c35e43f1829a006c07a41d984ca07620ffc3f1019101960328e8683ab07fc0ea8baa883f))))) (q (q (q (ReplayFast.packedGroup 6 0x8d40fa8c15016106a67338e6f1912253c0d440b38afa2f747bc80b301b6061623081ac81b715f407882e7000621c410283b7089a09bc1088b4881673714737865101e20722028c0290afa33cc67585c917060354665874901e233e467d86590eb2115c5ee8cf48097302c4374037801e2054014c01f005201446b9804b040e07c40c780db12ba15cc10381f1001600dc0c2404b8ebe00a46bc8207001600a44ae857f0ae6000c0f782191aea35dc6b889230096342c0098c5480a301440148d728117166c279856b079a204c48f8703050a11c437e861d0d5614ea028c051005235f2028c145031e00a4028808b037e02ca0a5cd870b963612059cc551ae235e44bc80b3069e268c149814b1af506fe0a281be83ab094400381ef03e21f5c795818c837f01440458029197a31546b8897907b220cc59d8d81080e13cc1e6408b805235f42aa80291af21efc41f81f5079e00a4045800f02223602028c0291afa05140148d73005201446ba80290ae615fc2bc8cbd1ae235e46bb80578b921182028c02900a2015c6b9802903a9015e0148d7300ae01440148d7501be00a465e8c551ae213dc685405180ae0d0c41e800f00a1015e01481f5041206fc02b81eb1b32360c62f8cc51b4e18146c641eb805207546c48cc10b3e36540ecc0f104c107566ba8cbd1af631543028d70837f0824014800f00ae06fc6cc8c5f198a369c6c685cd08223b6c68883f3183906fe02b81bf005208246ba8d73197a35ec14583d5082222dc04c8a72837f08240fa80291af235d46b98cbd1af606fc6bb40578052082402b406b9db6343a02bcd751af235cc62a85c91ef235fc2448bdd1aed00a6035820703aa00a401b80db00ad0756014806b040e257402b818f001615cc06d8185862a2c2428f40db8b42268c7c040378286015c103800b16120b3c0c280370e4501ae00f806a814f07bc0f882ed0476094c5d5406b80d6029c06d412b855a061a053c029014e08241a781ef0156161a053c0291346029c014896712de39ec74c8ea70b8e0a8c0a28c9481b700a40c7812b016708240f881ef0af2268c05980ab01b611fc4c08bf0815702ac09b40b3934608242bc80c5073202cc2a889af1802111c4c085f8825701ac01480a71cf63a6474888f11d4e171c0bc80d50955029e0148e6d108a1efc040858680d701ac053857303aa00a410481ef031e07c4176834f047608642aa89a3025611f4055847f16120b440c3888d035e0f3c19a8eeb097502ae27a89cf015626ba095c07b05c1029e035812b014d04a64cb8128825711f40148967134625bc0958e771cfe09a4676412b8052259c4d1896f08fa04ac0f5825501aa07646e64255933e0f3c4e7867a83d711f41348f9901aa37540ecc2bd028a1cda095c3b919e633ec4bc860d03b2310a053c06b005207ac01489a30052259c4b780a70b0213b42b384f5139e09544098ab10809029e42287bf107e0f3c04081f50cf6022c29a406b80d600a4053812b1cea047400389a3031e274474a8c8f09820af40598e8e8257268c23e8cf11d1a27441348e94814f00a405385551ccd029e0148e671d1a003c3df883f02220f3c0fa808b1d2901ae0358029014e04ac23e8ced06d239dc104811d03de001c10c894119150da61ec85c50bd2268c73f412b88fa1804014818f11e21a741bf8fe106d2101c4d783c9079a04e4271812b01b70f342bc820903de07c414c821504461f02053c02903d601ac01480a70aaa082408e81ef1346001c10c85171ce232242e58a22814f268c30080a70b021efc41f83cf03ea035425589e11b99029e146810d026e13d44e789af09560cb47938407014e213c0018ecd001e0c9c1ad406b80d600a406d8e7908fa0dfc1b48407135e03546e740db80520ef423e8ced07ba39dc1ec83351346036a1eec579023a1a0c003870119150ef623e8029031e23c434e837f1fc20da420389af07920f3409c84e3025602ce2bc8209023a07bc23f8007044a0c5458480b282570f3c23e832b080a2b8c2318467127623141dc812b00be37540458dcc877333cc4198cfa86a7106c24c42ef9306001c1fb42559eca03546e284f5135e082e4038470818b13ac062406b805201ac0f5ce63001e1efc41f81110aaa0f3c0fa8e7f011639da035c02900d60ed4735800f0f7e20fc0888555079e07d44ed8ea307723a5a040c4f50a6611c2035c029028a260c0358555041233ac6448d2903de02e410c855a80d7260c4d1808100d606e62d082e080d71efc41f83cf03ea07ac0358c9101163262035c1b9070601aa0f5cd39011634c2040cceb19e6003c3df883f02220f3c0fa808b19f501be6468065800e0472014c01f00521d7c10381eb00de39cc732836d1d0e134c03284e51fc2251c34e8c8d0aba3a02037c01f00de1924014820b02860054040420b80de161c014800b00061d7c0f5806f09a6095410580150c9a251c325420b9cd239c47358dc505de20ca037c1eb00521d7c00f80f100de39ec73b866301b739fc7f0883280df00a40f5820b005207ac078875f09a6002c12a8207003e036c43c825706b2192c2ae89d100dd082e07885bd041509563af820700161cb40f78235041601bc4b189d112462efa105ce710a2e073c69441eb8052081c2bf883d06861f1c1058276805300a40f582550b0d0d3e2b98bdc84ab) (ReplayFast.packedGroup 6 0x2dc20eac569185907266b380d51b7906fe0da8c9e837310cc11e41a983de189c12e8504833f0f2c4eb83c88313003476d82e8830b269c0a7c48b08e6240c24f814f07de150a0a7c99d073a16b4483871b1e010526205830507760bac1c683c6819f14840a6840702921292052c60307360fb44828f130a161b7c06780c70149048e2288123060a12341c841419b86172c6e0413f9ada172c6b7413b914a1214431412f80520c3a061c0c31a1903064288f43133e28dc1e783790181047e16a8093812634ba08ec0d518c904561b38dec82230f9c1a640ff8e3a17b436482a70b85032e11584e30a390246173812f029a13bc267801304f6032c04840ed8a4e151a05fc537092210a2059cf45003604bc0a6814f09ce3f64237849f04f60244213823f1f920f0c2d5834b1eea15a43104039805600a40ef892b0a5a114a01bc4b3095e247444f8895029a3b72014c029126a00e4014818f016600da05bc2250e8502ce2be820903aa07c44d389a30b423e0418b831516121c741388a770b62079201bc01f006d00f66d485c71b5500de0a28039006e02dc05980291af232f46b98c551afe0e0456389790fc20eac6bb80ff0ac60a3401e8d80816f051401b80b3005215f47bc88c1065600e46bc8d7318aa35dc6bd87b112f202da059c039005202cc0dc8038816f18b438a408b8b8e37e202bc7710cf900de00f8039134600e42d082610116015c01480390ac61684146803711820b8433d80d5028a2e9c2958c68811700e42d08b5880df325c32c8c9880af00e4014857d006e022c01c80570b42098202bc03700ae00e4037845d09ea03541708117035a034c09d8dcc80df00a402b828d006e00e40c785a1016e0cb403781f501aa0b840d689fb017d036e1e483cb09c6108a037c1ef08fe088c03740bf9b9a067c39a40b7807233c46798cf519d60dfc316817b106e261c1968c42816b19cc05a40578072168402b82608167003c08880ea80af00e401482ef0afa3de44d1814500ad027e5e28e9280af00a401c852f0b42015c06a81ad01a6011463485d71995015e27681a8809703545d34039807235d402b875f0095015e00f804b007200a465e8d730412154c6b880b307a636042e780570fda3c7c6bb83810aba315202bc4130822342c06f8d7a809700e46ba809f007200dc6b880a3197a35e402b8d77005215f40258bdd1af5012e1e884110e7e012c56240a3803e35ca01cc01f0071027e49a8028807300a449a8038812728646984039807200dc6768e731cc6024c0ec8e7e81270f4c2e787491cfa196457b406f862a07941384051829a129201cc03906da00e40288e85006e023c0498e6519de00a4037809f039a08242ae8c8d134e39946778c0103de08640f38d2d0c2612b413786cf1f99027e2258e6480df149408582931d02011406a806f1b9234b4196814d0b15024e01c8e83006e00e47328cef00a2023c0498e81013e042c29581451919027e2a08028812733bc73283d90f3e1fb424980d510f211cc6e4832d0c25014601b803906da3994677802900a203b41048e8101be34b4022806f8eea14f403740518afa01446778e8309a614ac64681cd000e036a028cf79021500e60288039014600a401b80b3012602fc1e98525041204542ae809f0b221cfc1c080d5092631a423b8fd9023e07c204fc039006e014405180290166024c05f8115041215741e98c030ba215f431880d5070217f478f840710f20c0c04f80b6822b300c1e98a65023a3a3c19685910702323a05fcc03041200a432d8cf519f610444c88cf10aba310c58187ef140a07bc10c811510bd024e014818f017e0f4c6018209134e04fc2ae8293174628540498f070442326209fcc0307a61d242cb40bf980600a432d8cf519f6104432c835911a1028e0288037007200a410480df016603b405f80a3023b0f4c096811c81db08242be863d065e03b44aa854b08c6205c189411d9d2a34bc2e78985070204740038c8e825b0f4c3f68a650826043e2e78d38814732e467d84130b9e286405140bf8412037c087820901be00a42be8f79017e28645d784130891043e2b28cb90826286424b40bf8aca0f4c00380290afa3de450c8ed5175e104c3f68b6b1d2a0b947494051806e33ac01c802900a239ac208820901660b8408e8c0105ce07c40f78007027e0ae410c8c89058e23641e78e6712da0a4c1e184550b8202fa028c029006e00e43488e6f0412037c694805101670824469892d0ed2043a028ce71129e073a01cc0370052014406a80391cd21de46e680f11d3a134c0598e971e460e040a28c90816739a42be8f7917ba3a6c32c8456807300dc0288b83016603541ff8039000e04b41708117012631a2096c03707fe014406a8b83016600e400380010052172407882e702821d240c284d7025a21e4077813f10de037449f4185825e053426e8fd9136a124c39f8ba2828339ac39f849308e611dc7ec861309ba05043578d2880732e0c2e4803905c2045c2ef8edb0e922b1439f8f5b1a32374c34a8f3480732e0c01c835102c61ffc192886f1d9a19c201cc02905ce15f4735865108223b6c14e821d09ae03bc0d78a13027e291c5a48039031102ce2e480d5005215f45ee80b30002001c0df80f1030a0b820dfc0290afa2f747bc85c90352177c22b84490efe101c2098baf01be)) (q (ReplayFast.packedGroup 6 0x1742f5807f12f2268c45f4065800e010c02e85eb00fe25e44d180650b421432032c0431346226c0328629007a26bc4e78507093e0202032c0431346021c032807b80f604da043c04300fe14bc02685c700ba04cc00381b5134616841288dfb1bfa02746f6404d800e010c02e85eb00fe25e40da89a3009a022c032850d026624ac29780871be637ac6f8809d87561ea419d408b8086001c02e85eb00fe25e473480d5010f013403f8007008601742f58773036a268c013803d130624ac02a8a3f1b421e8c662407f803e39dc00f80431346171c02685bf1bcd00f66d4803d1b4d019604585cb0b8a37d202ac983155208041f3800d01a2015202ec0290086268c00380271662260c017404d8b42010e03f843f0086134c026804303d9013607881d28087134c014802b03a23832003c043000e02ac2694043800e01342e78043003e39fa021c1e718020174003804d0b9e39c40c6841302c201940438043005e02ac3e88cfb1b020f4c3f68e950b0615b455081e5013a07d43b041e782c20194003804d0b9e02ac46e8018831b01342e7816100ca010c0038d3880bb24a40b0404d80ba01340558e3a80bb017401480870c02010c01781610ba202ac0c681ef0432007c5f18bdf1a5a39cc7408b430f721ecc7b28f210fb607dc0db85a306fe05b414a81e710b612d427e85a7083610344108855049106360558029041e07d402e8043005e058400f8be317be34b47398e8119de06340fbc9291cc90636280883918363d9461d81b706fe168c3e4885b0b520d6c25a84fd07ae1a3c1a9405d8052021c003856d031a076c02e820d05a21a9a02ecb6300b9076e0f881f3041a2d8a0c6c007015600a4043816103b62fcc31986cf0ada0c540f281f5074a0de4021802f1cca02746ba826708fa1e320b0c0ab191a001c2e78c98809b02ac16d8161041215e43b38bd50099058600380ab087e058208ec2db0e5e08bc0f987970b1e333c39540ab800e02ac08e82db04ee081c39781f6823b02ac08e82890fa20632151cd6b0b8e35ba145cdc30b8e36fa144c0ab0ebe0294021806884ef3af45ea82090af207bc0f88387034e16bc0e1818704de131a0d3c5790412181c44640ab8156069c13b828597aa08fa13bc11d18f602ac06281a7073201940218276834f02ac062811d000e01240d385c71c8d069e08e8007015603140248e3e831b001c64185c7190d012611f858f0e5e08bc0f987970092249c1a081a70dc902ae08e8007031a02ac1cb81f78d4a001c14440ab823a063400382090af207bc0f880ab05da0afc58482d1030e223476783df03ee071c60641598c32170a08ec11d0b8e05646bc80d50b4237320acc0290086021c0ac80c5073209de2d0821080bb01740f941b9846615b41cf820d016e07c2034c37305763c4c1f6820f085e01a20acc029008600bc0dc81b7010e0dcc28088390b4a04742e3800704ee2cbc6508b4f193604cc0758c5f09c232b4133815884ef00a40438043005e06e413b8b4f018a0e642d08ad508720f94241899c84ef00a404383730b4209ce2ec8c6c837306e42d0826998de035462e41b98052021c08e85c70b42286463880d518bd0476003811d03720354134427180120c7c40c847a84d300a4021802f0372021c1b980070b42379c1288ded169e24a46ef42518aca160c4958a191542377c6fa81771bf508f658482728423005424f842a83d70e9c2364087810e03546bd808701aa172c0dcc0071b01063616d80071819031e06a813e810f031c2e58087008604dc6e740c7810e010c00381371ba902be6d48daa810f001c0474043800e0634021808e80bb244c17880868087037c11a8753114e010c0c682db000e006c0dc82b912e622040a6825b080e09e402e8217094a24a40828ba9186a124c20a827f122602bc2e78e0d1d0238ec73982c51cc902be70c8e7f1c8e3a540db88f680bb017406380ae83bf391c2e78e3a837306e40c680070a6a173c0e641b9831a001c072418d800e06340ef8129114e08d43a981510371022e0458dee83bf077c03d811683bf01ec2e5800711bd075e0168e1e831b001c0c685cb193106364c18c9282cf03546e040af800e02bc2e785c9188e180c65840af800e32a462285c70c063292043c56d1ef2077a026c007054a01342e78cb28093333c0d440079346021c02480af005209a400381d702ce08f42e48e3e810f01240578251010e06341088f9b03d608f60148e3a83d700a42e481eb03a5084601484d703a607b671d85c903d5074e6df85c91b91063610481ed16c61c6476786171dd1021e0578251009200a4108823d041215e43c880070aba074c0c6808704ed094605782b7044209a412886d70afa09da134c0af009200a463d4049815e3af40248255844222d2024c43f015e070c3528ebd064214941048579093607c40c38049070e28746a586090df210da110c2b70aad02be12a8221045609a40578e3a84d308ac00b8e3a845717341348017045600ba134c5cd015e3902110c2550056007c110425584aa00ac01782350f6a238212ac23f01e2094e7b88018847f19dc00b423d98fe1734642422b80563902110c02d184908465b383da823b168408e8c7480a7014c13b4095812a11ca0f5c0d51ad5079e3f38c1a83cb1a9c32e832e83bf0fe43728912837f06dc0df41d98b92) (q (ReplayFast.packedGroup 6 0x29f46a44051806600ee0188017024215fc69440318062349a019c007046d00c6014802b005d008e0e28c36800f008c003803b0052006406a803b0066173c0188d808067001c6ba803b005200ca01dc03b1ac600ec01180d51b7100ee028828500750146031805d000e014471d405d85b60174003808e80cb08b40f74051800e008c2e685cf00a2193c27d405180c608ac2e680630046014402ec03b0af2082429280231d7a07bc0f8822d04420a0c02e888280c701942e680670056018a033c065000e008c01485cf0e9a0062032c029000e008c6e481a5005601942e586b880cb001c74240638052384a024c56d03c9010e4ae82da8067001c01187a4806300a4015802311c1001e4d1803b0066010c003838d1d7d001e01989a30046019c03180d500ca001c09f814b006225e4024406780863dfa018c031000d018e03280070282018c018c0290bd600c2031c00700c6172c6f189791bb1018e0038ddf12f2379a021c063007600cc4d18065014a001c01380110246010a031c03b0066268c03280a5004615540314065807609dc16d4063800e009c0088029018e0502019c9a3004600ec0038027009a260c032868b018a0e640ab849f006600042c58a328067268c0338065006600ec0038027130600bc1b98023009a3afc13082e112f21ebc2f58c3100c500ce01d8007004e00cc149819904950196011806500d2001c013898300ce00bc1b989a3009a09844bc87af00c606bc0dd80331c7901960038027130600ec03280011d7e008c17040698046001c013898300ce00bc2f5897906e60982031c007004e260c033802f1346008c0b681f500c500ce01d82470066054c1e64063807607bc11281f11f020c540dc806280cb019c01d8007004e260c03483730046000c03281f303b6220c08482ad056218cc008857707ca102c210838f0a0d019601d80650006001c013898300d2019c03e842100fe0f2c12780f501fa1334236407f8076001c013819480fb07a41e483cd0be20682032c00300ce00ec0038027130601a40f780650021019e00380271306268c011803b0af2149410481ef03e208cc033807d1786242a03ec0f501fa01746074067807608242bc8007004e0d840c382a1016e281a02ec2a90255013e0108229037a09e4141804e80a3059c6b6404f8b1e06f40e081aa809336542e58d8e804716840114043829200ea019c03b0ada18f45f9804f048e1354109403183ae172c171402380fa012401d820f00a200ac289807f007601241018c0100fa001c02881b503ea2a1c3d48ec7032608640f982b9041e009c02380cd0bd61df43b9802b0086017408685d1010200c4019802306f21c140f080870cb6029c04b88ed1156019c1e780d7026226742d988b2810f001c0da8773006200ac10f80971155020601580070172029a011c07f007601241078007004e01f402881b503ea2a1c3d48ec7032608640f982b90bd61dcc600804300660de4382808100461282040c7b1000d01fe03e80510056023a028c03b008600bc02880e907890146024803b041e001c013823500a101f600380270086017407881de80bb10940204049808600ec0038c0105b601f40f781f10572012418e805d046a00bc031856d0c7a160c0f286a7065e1b3c2dd85b90a2a0f3c0d782a106f2118c1f5807f03be17ac3b98fe100660cc4045407f80760cbc1e7800703de086403e837309e2101c03f808701163efa03fc00706622cec7f085eb1c71018e0f78235005e180410c82db0076001c01381e116660204195809d00fe01a41b983ad0f6225fc03185eb1a4e02e466e4063800e3f844bc833100c633b203fc03b0ba2001c0ef8ef90bd6064c3b98fe10f663c843ed8a870582057403f409d8656001c04e81df0bd61dcc019838500fd027601d8007004e01a41b980cd075a1ec44564081800e07bc10c80871df217ac7b287730102022c018809706e60194731409781b20392045c1ef046a00ec00380270116029c05c8097068e144a04bce710b9e3992040c1ef046a086401d8007004e02047df808b012e0d1c04e80a7821e34b204ec00701723e8c67740979a523e8c732408b83de08d401d800700d2019469480b919d5021e0ef80651c6d02061aa80070f620e0c032807f9d2a173c7404065807615dc1f280970815017618e821900860b6c11d814d0036010c16d803b000e009c0478c0d182613a40528521036a108c203842d032604243db80f707e2281424984a304fe23dc73e8e7f019e39e2024c03b180207bc5b1807d0b42023a021c03b0086012410489de8093010c01d8029180208241d4807d1819010e02181c3009200ec014820900fa077a024c04305420ab4024803b07e2149410484e901ea03ec485849f0a0d012601d804305420ab41f881c3063a0c3411d849a808f22044d6897280870c5418e803b0af21494104849b00fa061c137829f0552198461a80f5008601245ea80470989012601481de808700ec104857904ee242c30d80a6807b10140cf403b8086268c01d8043051a012401e85a1051501361178ab9023a07cc49382be807b013402180d5007a01260628048809b00ec06a82a280770204032804d0b8e01fc003805d036a010c2f589a300760354057403b821a1dcc013898300aa24ac01d80d5022a1e8c663408180ca01342e380070086) (ReplayFast.packedGroup 6 0x3af412a404d85961c3a00bc20900ca005a01ec9a3024e023479e808512ba013413b8145038622d400f845d0482138c01e8559029e27bc7b586d5033a29dc0b981ee829f021409382e10166007c79e8066828b02140a2818b000218dc13b804d12ba1a94093808d1e7a007c22e8f5f09c600f42ac814f016615ac4f7826d08de0e4a0a7cf3d024e0b8400f806784c2019c0d64145828a05fc3e74145810a11fc5848186824f003c3e74085828a049c2bf8084824f15e44d1857f024e1b0c0a2804d029e15f428b86a506aa39a41938d290e7639aa0a7c1450ae605a45ae4145824e1a942be8573134604f40a28c8f13a202720a2c0670b6a25ba09ec01f04c1049e00f8127027a00a42b9814f1c9602740a28c80829f007c093813d0052019c0e4413d805215f472186571346391a093c57f005238da076c09b114901fe73a8e7b19da39f47318e73064e19541e9807e81d7071c38840e38eb238ea05ec92b0126390c693813d08a6391204cc425044e035404c8d7c816727bc4b7409785b6358a049c52f159e122c24f8a6b1e5a03ac19c80b3017a038c36c801f07ea09ec49483ef08b6240c2a983370a5201040498d271c76065404b8ce11c9a0e2463e40eb892602cc05e8f2d0af6122c00f890310860d2c26e8527008213240ec852f073a38ec13d84e704c20df472040b3817a3cb407186d909162c4c00f86a901d6049c71d825f029e02cc69381951c7102f656780e30db203b4093892b1e5a15ec2458bb710ba240c29380bd114e037c11a88e507f617bc16f8626817b06140768f2d125615ec2458bb71206149c4d4802901c61b64093871d10ba007c01781bf032609ec1f7863f133a0b7c2fd80bd03ea0c3437286270432275473a41938db215ec26484cb069619fc1fd826503de08647b1418581da3cb449589030a4e217407186d9024e06141f788f4830b03b4796892b0af6122c5db814f1206149c4d48029102a038c36c80eb024e1c7442e849304be007c4ce82df06f213241d886eb06ba18fc18187f3005e3d6c28080bd061a1b943138219032606d458b8195194502f63a080bc829f038c36c80eb12563cb44a140ed805215ec2458473095214bc0a780ed0b6e07720a7c18f03b2053c2458473093e12a401480e30db215ec173818504f622241ce86cf069624940eec23d0d0106160c781d9029e122c239849f0952240c49480290af60b9c13d839d0696119425e8eff0d9e077412c8317030a1b2434041d9829e122c23989031e5a038c36c857b176e3c5412082d903e1053e796801f134e053c2cb4185848207c2097c29302a903b607186d9126e240a071c0e3091612cc2a9804081c703b4071857b0916007c7288d6f096624a448184730436154c64384dd092633a4703860b1cb603ac71d81950ea2349c73080b31432370c0ec8e5e81db038c07640ff9dea02e2076c815001e268c2458ae70966010412940e3891600a40718ae700562382071c01f1cfe038c4d48c9881c7086c24580e30fe603b407f8acf0c2a267207fc48b025e03b407f847507de150c56740ff8af60e8436689110cf203fc33f40ed8916038c3f98475025e03ac239849306ba0de4488879d0ab204bc495848b0af6038c3f98475025e03ac00f847309260d741af837912220d1419c80ed10f104be01380290af6122c567849303c9038e0f389a9025e038c495852f19661d44654412f825e286409340e383ce3d0c67d80e3030a3a720f3cf431eb600a474a8b4b1c31079664c8e950c163862064c857170a0322060cf2101ad001e00380c083c3001c1fe41df800e2bda0edc00704c5075e003884a83a7001c29541d1800e11820e2c0070bd107060038358827b001c09e41bd800e095a0ddc0071595049600381248373001c14d41ab800e28d20d2c0071515067e0038f0a8333001c4e34195800e18420c6c0071f3105e60038a3682cf001c4b54161800e19b20aec007128d055e003833e82a7001c3a4414b800e1cc20a0c00716d504fe0038a0a8263001c6a2412d800e09d2095c0071e75048e003875c823b001c52f4115800e3c7a087c00714c904360038aaa8213001c4cf40fd800e290a07dc00714e503a60038f7281cb001c42840d9800e20b206bc007104d0346003882a819f001c2f340c7800e0efa05cc007078102de00385e2815f001c2f240ad800e1bc2055c00703f9029e00387a6813b001c0564097812e392420b8e4e812f10742098e54812700b4700408f800e243a045c0071e71021e003885280c71b4c34b40318afe018a00bc03104ee005a040c0070acd01fe0038fd080a7001c427402380461e6c02940698d4a005a033c00702f1018e00782c880bb034c00380310052349c02e8baf0042050c03183b50aa6007c6948d2b19720f4c0968af91a5e024c2e9887916e63c7a031c0291a4e15f46968121026d01762da80518b26017201dc031177d00d600386570a9d00c600f8d2b007634cc0188759134634b2018c03b134600c400f8d2d006a21e4003801704ae0d6462685d31a5d00d60288035007634cc3a88d2880a300c401d89a300a234ca02ec24d0849014669680171a963cf44f78d2f0afe34a452989568077268c01880170b1e2f5479e8f6b00760144697837f006a1c1c249835d0fd63bac529879880a300ec01880171e7a2f544d180511a9a)))) (q (q (ReplayFast.packedGroup 6 0x31646328c610bba316a006c0030052068c00b809300560224006806b1f72344c69a8d110cae2a4c06b860d1e4211e40b78a81036a0daa00bc017000600a40d1802b1af6360432b8d7d003e024c6b98d7106ee2d3c6ba4017800600a40d181b70116086406b8f21001f0a1c0b6400b84c2006406a8d7d1af635d40c98d808007002c02280bd1d7a0074001800f0042009420c801704121d7c0d3808d00461d9c3898909019a16544dd8553008e013c7408c8f1d1e39d467887b10b21013e1d680ef064e27a449c88c30182070402f8cec808f0eb47338e651cc633ac19380610229009600580bd0046257402285890b2a0084001801d0aa600947338e691cca398c7358b831e461a941934025808a008c2c48003017a154c005895d0b2a008400e8025008e3a147398cef1d022e3c741404794fa1f2c0ef4025808a008c05e800b12ba16540108047004a33cc74b85f31ced011e007801d1aea0db40854025800602f42a9800b12ba01142c485950042003c5c1802501e206b408b895704c100965d1823906361b6c4ab85f308120172011c0031ed602f2010c003017a01142c78f6a801f02f4022800b00a1000e00580bd008a014400180bd008a007418c8e87003e00840118e730f160252001c0bd008a00840a18045017a008c75e80030cee08b452c804701d6003c0d68099022e007c1938aad04c1000e02280bd0046008400e8003062a009452d804f00c601943c583ac80cb21e407d8081079e3d9452e806480c70114011800b016603c404c4003808a008400580bd0006162420c81c701d6090c66a8ec90ab211a40314003808a00840018023008a008405e801d001e049c354896f01023d9400f806590f201fc5f0835a8047002c05e80450eda0cb4011400b808a008400f8045017a15a40058065024d002e02280bd000605f40c181ef0432002c35486c300d215cc2bc857d0afe007407189df0192124c3d6896f00fe21e406081bb02d202ac06340e3808a05d405e40c98192011405e800303061b0c4ef82f513ee03da064c0bd0afa15fc34340c789f232242188273021e09a2060ce7310f23a2c6468e8102563a2205ec2db008902566468e6502ba35d2039c0c11f69011600f8e39008a38dc063802701c6007471d80bd01e601cc23a8477012a109c21d887e812b11d4243823501be229c1668093012a1bdc00d80030162314400783490abe07542b540958dfa189c2f7887680e724ac078823501be229c26e86fb012a124c07f840702960324039852281ff03fc1af40c9846a037c313814b04ba003410780c8812b1bec239809515f6041c213814a81e7024c7218e470cae03947a180811eca03447b780e3003a38ec06380bd01be07d445382b3046a009c49580f3070622a40eb849308ee13742b0812303861c9c0a3814b8c4e0f0c29140f383ea007471d8d691f6a380c103820919c6167c72c40c781c6007471d80c701e602f604980bd1c8503ce07980451ac903ce02280f31c86024c71b40f3803a38ec0718045018e349c05e85dd1c8e03c421a40bd9a4e02f42ee8e46818f31ec0228f451c6d025e0638330808b038c0cf8d27008a03cc2c18aa11c86037c0fa801d1c7628645ee81950ae6025c3b08dfe81e7011407185831542390c0cf8d27046a007471d814b0cae2f747238573031603ca0a5c0ab14a20574203833d1ad501160cf8d2701c6037c0fa801d037e101c02281b901c6067c69380df03ea08d4453801d1c760e0402c818519c6083c72c83d1029618ac0d04045833e349c07180df03ea007471d837f030a074c02280591e86137445481c90f32031e3f18801018d074e00e8e3b033e349c1bf818519ba0c4463d41c9803a38ec1e881c319ae08241b241c3840e083c70241bf833e349c07180df03ea007471d81bd038206e6640832d062238ec6718d691c060f4c09887610efe390c76b80910031067e00e8e3b024a007471d831b0826038c0e0801d033e03c40d6834f04a5067e7238bad0cae2d947bc419d8282270c7b340e381c639020cac3d106ca0c4464140e3803a38ec20880e31c86024c71b81bd0be631ec3e88cdc8327195c2c6418b81aa025a071ce4101c6195c72380f11265038e00e80e282cb03141f08896829f0f2c27589f91da1007600e85a11b7200747b84121890a19fc265847281db0f7c32385f7102502de4d181648087010c1e5408583e207bc1918043042a0f7c2ed85f880870f240f7837103e100f62a8859c8063138c2b4855901d9007616d801d04ee005c078803c803b0214090808505b6007479e8030803b15ac2c989a3031600745d74031829e0b6c04280430d4a3af40c5801d1346143c066813700ba23e469a80d7107634bc0188d4319762e1c6a38709015e1a6405b40319a62035c3ed80d9103a175465b8d1f1896348c0e9862d0706346c2d381af0061062e16d808d026e00f200ec2db1d7a00720a7cfd5010b0b6c2b4808500ca053a0bac56900cb0c54010818a803b007452c8065045a05d4102863710ce14620b4c1691a7500962ca8025062a062e14188ce82630f4c40287e915e204c20c3c5490421052600f81488073007c01c4107801a07fa027c04f047d01060208106830b19ac0cf417f8c5606e20b9c1971792279a0b4cd3d05fe34fa0a7cd59056a22d20a2c8c11cf5038607080d6824f) (ReplayFast.packedGroup 6 0x65c4008493043a18d402e8d28807b087430788d5075d00760018029087900060018029087a000c000801d003e011c4d18029031e00f42ba89a7064616842cb84eb01961b3424281210cf211cc584823d054e132423f85ef0b8500f62d080010292000c004801d1346011c4b7818f014a017c0fa81ef008611fc1188315051e012c1f483cd007a108a025c4eb0196000c0148edb05a60042023c0010292000400e8047064613ac06585590275011e000801d0526000c4d185a1064613ac25f80cb0ab2127401888a50ad6134404286b503ea083413f868b057e07cc61d821913a2021a00ec01f008e007400189a30012035409b811701a6374c0fd8dd4803b0074001818f061600044d18137064613ac149829913fe12fc101804b061a1a2c359804d0ab2127445284d10d69013619184eb0e4a218c1e4845f1e01012e001818f0616268c26c401d8006063c000804b03e207cc101823b061a1a2c17c801c80970bcc409824f0006063c18589a3026e0afc186868b003b12bc25989fd119203e2000c001003a007c023c13704c1011673f82390cae051200ec00100060024014843d003e000c00e8045004e06d400189a31cee39d473c8e7f0a02003441c8e7b167a024c1934045803a000c73b8c8b1cea39e42a28f45036e057c731401d803a16644d18e771916151473f8f4503f2398c2f08b991cf6230411c80d7014e3bac1328050803b000c4d181b51cfe003473d88c104720072006c65701c1000600080470b4200340048003005200b44d18045009a2304025406199f61964468404d81aa372a022c003169e1602002c003134600a4261847e8003011c2d08003005200b41aa89a3031e035c0728f210a020134185829903ea05c40228265035a15bc00189a30052130c09089a306463c54275868107c211bc0a78083000200141ba404d800600a401680d71e42002407285011dd6011c2d0800d009a05c413280d51b8a372c2b780519346048406d83cf124a308c19a404d811a000c014802d01ae3c840298ec71522002407285011dd6020402385a1001a268c0fa806b03de07c423f844500f20864111856f02f6022c2878379035e170c366804d08f20cd41e780da808f16840068003005200b44d18009008e014406b80531e423b1c548806100be0194035807900d205dc1888c9080d703540fc8dcc80d333ac67d85e119e5019674c8c9503f2018e1888cf680bf035c790805e80c300240018029005a268c0c7829903ea017e7da858680a300344d1896f0646161427184eb097e026c25940478006268c0238517169e2742023c003134603942808e911d2a399c2f08e8c808b000c0c784a700ee27641e44025800600a476d801b01ea0414008400d8126000c014802d0012003400b80d500f6374200bc0031346035425580d700a63c847638b5315220112006c0030052087c4d188f9001200b400b826701aa12ac06b80d100a603947908f6f1d8e14040b88a9103ea0034012804592523242012c1f10e12183407e80dd07ce0f8c7dd8930802f002406a85a11ba1003667d8e9502023262004cd7b00120144012800d003e005c0018029034600ac02280471b1636445bb8d931b120a4c0978d8d08f20f44769863b0fc607e44008cc10336030a023c0091afe005c0128d771afa000c00b802500a2002401481a3008a011c208802b0ade0bdc1498155092611e448b80ba808f00a40d1802b1b2e366c2a08d9c801300240238d7080bb010400c404780a2011c02e800d009f013c65e405d8cb2059c6ba404780a2003400480030052068c0158dab18ca361c6cf80030056007c6ca80471a260c442f98cc6808f007c6ca81250dba011a028c0030052068c015805d00a2360202ec02500ba35f44608d7e80bb005c6bb40518646028c26e8045002e35ec0018659010205ec0688f6f02e60c1c20383570792056c12283cf0502208c0844025803e35cc0128045801235c2012c025001a35ec62a80451aea0dbc3e88cbc808b0114006804f8fa23152022c0030052068c012808102f6005c6bb802b1b0235ec32d8cbd008a35e4149856d1afe168419180ed0e52354c09c84dd09d611b409181730a7e044c24f894a808f1f44663404581ae3c840fc83d9031a05c4334810c804b000c01481a3004700ac342400d800600a40d1802b001a1a14010401d827e035c10c8f21050e2a1a006c01f1ae60034004809d1ae100360018029034600ac6c080a3001235c432c80030052068c00b802b070201646be8d771afe15bc13e812e801335ec00180290346024c00e8009001a00ac1998c550043014c76380d71e422a44001400d8006007c00e8009001a024c00b8029034600ac01081490526365c6d28d8b08d6368a010c093000600ac1808da51b46330c62e8da10cae055a00ec929000600a40d1801d004215c40158093116e0cca010c0030ae2024c00f802b01a2281476d88b70042318c62c8c6507463122010c0531d8e035c79081b500ea2b0a00ec0930006005c01481a3005636946d1865701ae014c7908ec7003a3d145488c5c803b000c01481a3002e024c6d1801f0056369432b8d8b1a1e04946cb8137035900360498003002e00a40d1802b031e003400e8da51b46195c09a87d1052d00763e88003001a00a40d1802b031200740da80a3053a35d200ec093003e)) (q (ReplayFast.packedGroup 6 0x400182930d2234bc1bb8d328023101c007c88102a216aa002c011001e000c014802f000a00b40008e091e8a31dc02980811d9a3c1c009835b0706383c50c8e1102c63ee466c4013800600a4017802d046a101c44088e08023003c00180291c12024c4e580390395003e0018029005e00140168235001e2864301800119b20744707400f800600a4017800f062231dc0008003005200441e88e10802300141c0805909ba025c000400f800600a4017832b001e004476d400f800600a40178005005a037c11a8753042e096c00081e3002602c420380fb000600a401780050002078c01680df046a1d4c10b825b002602c420381f519b2356c708886f01ba01b42ef4005800600a41b14001800600a400e8027000200bc00d802c8003009c4d1800100ba03140078093000a005c138805b01ca00847a18c91192a31545a98c42802f000c07280210a02323c6bb8e9119e20e5400b40058b420012007c0010006039400780310a02399a018c00f004e000400e801f006a019a007c00100a202047f080d910f6009c02e80c50006268c00e80290b062a8400785a10646138c025817b06f200c44318165112e141c32184b1079e3f1c3128335043211e40458473035e1a8c2e1403180020144040801d004e017406c887b0b062a84007804b000605ec1bc8f7906463f844d1849d0d9600c477186b709b6249c13f83cf011e0f240d7815880970c8c26e8f79134639c47368e690e120ca405683cf0e4e00c444b400f8002014c76680270042017400d800300aa021c13f805f19120b4c007840f09ea012a02fc0270002008400e80350a72009c000801d006a003e001805100020154043827f004e01740728f430b062a8400781af00a63b344d1802905a61f4456b84b100961b4c0f5405580060074013800100ba031402880e51e86035c41d85831542003c0d981b100a63b3401089a3005208640c881ef03e61d4c0fa88e50352188c203862b0c8a0d7c1ad8217096e015401a837b02e20afc16e805f00c31f44648405f81ae20ec029886101d202bc06782c30a06017c5f783091d49017e16187090cca2fd408c8ea880ab39c473680551cd1003e001808b0432003a02ac709015d014602e8001004e000c4d18051052602dc12581af0432022a028c0270002000c00e80e50a02399c01a81ac800b044402a4001804e0004002802700a2168400189a3003a006c09985170d1213e40c38ad70965001601380511182024c2d08003003a017417d8691000a1d4c10c805f008e06b202fce6719d62164734405d8002009a028c02713460074028804700ba027c25c800080bb009c4d1896e80a3009c4d1896f004e268c04989b28097009c00e820b079900d60298ecd135e273c27a8407079e0d7c5e88108804f000c013802b003a00d4272810b012623040258e64806b009c0728003006a14047404035804e00d4741800300563a2c0288e65012635d47438267001a18340da847915023232028c027006a3a0c19580511d0e05dc6ba40518ade2f740034035803a00d40498e6500a200cc7408a19000d0146013803501263994001802b003a042c460804b808e3a02021c093000d00d600e8027000600ac27280431d163a1c6ba85d1006a078403981c516ea1c32021c003004e00ac7458e871cca35d400681b512523232013c0030052383200ec01d003e39ca00ec5a10279006e00189a30052037c4538235025210cc4c182cd00fa3c5c261401588261fcc402883111aa02e2003c00900060074015801f000e006c00a8ea31cf2011c747858505262a8474b85e11d3d006e003801d1cd6000c0158ba30002014c0728ec71e863a145488c930fa2059c67a40159cd6001e001801f003a00ac000801b000e39cc00a80430096011473a80270a8a14040984027800600ac01380368097000c02980e502ce3b1c7a18a910a8900560008e73000600ac73f82391cfa014c0728ec71e862a440b3854510f2039c6954007803a006c001801f005600040048029000e3a2c02887d100963a240858729101e03447b281cd140a00541d18d2d0082053424982d703560d7c13f8407004a02d2025c0030056012c7454051800600ac0008009191a0ecc4ad80d710f200dc08540078eb2000c00d8009003a10444ad8377003e00ac2f98007008601bc4b7865b0fa20182003c01b003a000c2f980090822256c1bb802b0812001c028806f0cb60c440304051800610444ad802b12de04b40288ea7009a073c69a405181023d941ad837901ca3d0c133847d00e6058419d81f50d7606bc0f785c3043205fa003c0030822006c004801d12b6007c015804311820a4c2f9804d00d2001c1888c98800f11f432b85e1000e3242026c0631929010e001802b0002002401480ef10f2010c6968d391a560ddc69788c1052623e4549821f1a6a02a46984043800600ac0218e8b1ce6012e0238e81116e23045ba85e11d0d011e4ac80028087000c10e802b008639fc0238e75036e14040cc8808808f011414983251ced010e001802b06ee256c092831b0be600fc460829312c500fe67887d1191d006e001801f003a00ac0008e631cca010c00d8d29024a0a7428b81b71182399a00dc003005612bc17080371db6006c5d4814d04d600fa021c0011cca007c7318411000600740158e71005239bc4d980d11506) (q (ReplayFast.packedGroup 5 0x34bc46084b9175e0b52006c01b0002049400d8001002a00347ad8f430016000c002802b001e39b44b783010a022742007c003000a00ac04989b311822d2c733400d803600041e8819c80130034004800d0006006c002802b0052037c11a88a70ea63b6c0078c53084e040c038855f091e28647a28d77008e35c2006c003005200041da80d50032003445382b9046a1d4c06f81f5000a002c0a68edb110225cc213807104b6157c247827914323d1404880250f023a42006c043000600a400083b501aa0064005801b000a3a7c208800d1cda256c2f9804c801b000c00d8005005600041da80291e8a00dc020896f09262a0a005c00300020ed4014800d00320354001802900020ed40068019000a006c015800b002202047838d8105fa342a008c00300460012005c005000600ac3428001000600a41da800d0032001432d802b003e020478383b5000600a40058d81046a229c4bd875300210036006801d0002059c002800d003a008400b847d009d005e0138005001a0074010832b0cb6006c001802b000204745368179021200fc1bc83cf002e15b40038bf30c7a3ad414882af0bee29342384017800600ac0308016804f0014006801d00420cac32d801b000212cc2578033024a059c23c8687007e29b45d482931a610076002865b0036000c01580010cae25bc6c0891d08fa099c26e816b034a13e43e8811a801b0074002865b0036000c0158001076a003428b86571b0224a41338037193200ec0da81810029003600e80050036000c0158001076a0084092800d125200dc626401d800a196c001801b00560004014801d12de014c7668929004231540138073008207d424980df14f2324a013c02b0cb625bc06b8f2101023c1c0298ecd18aa2c7c64c8b23192e313419d81db03763e8c0a081b70a36137c24a844f0715007632d8003000a00ac05f8005001b035c790865b000600ac7388d71001a01cc0db81b503ea399c64487d119d62d4c7348c010092001a00dc003000a00ac000801f003639fc73a81b71ae6003473d80931cc600743e88ced02ce0f4c0a98238803b006c00f8003000a00ac73f8e75036e35cc0068e7b0126398c00083b519160c9c51687b30ffa035c11c84b3123a00dc23c84dd1a5629143f080570171006e00d801f000600140158239000200740498e6302ce009a00ec01b003e000c002802b0472007473b8a190042322c4948006803b001400f80030002007423c847509ba3ca4013cced0fa20084645401d9cf600ac73f80290142183200dc5850526000c002802b003e2304524804501023f84000801f0ce9005e67b80691979004e00f8d2b000a) (ReplayFast.packedGroup 3 0x1c006800b01263a642bb8003000a00ac00086391252008464a400180060014015800b000e024c75380090036000414e803d036e3a941808e90800f001c005800f1cda003473480090036000c002802b00021a444d98124801f000400d80090826003400581bd001e04940e0819d16ca0f4c5ee803e801f006c0048001000a00547ad8413000606f4006800b005604940e0819d16ca0f4c01f88b7174601bc10e8f350fa20aac4684009801a002400580030036001401580011a6a024c6988d2900262ebc019811e801b000c000801b001200340058d35012600140158d29008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34289 : (runProg 6 (evenMask 217) (s34289,get4 s34289 0) p34289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h69 h74 h75 h85 h89 h105 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s34289 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1124 85),Z5522,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1974,Z6552,Z1974,Z1974⟩,⟨Z2787,Z7492,Z2787,Z2787⟩⟩,⟨⟨(R Z294 u69 69),Z3874,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1369,Z5731,Z1369,Z1369⟩,⟨Z2162,Z6812,Z2162,Z2162⟩,⟨(R Z2997 u121 121),(R (R Z7706 u25 25) u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z5001,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1628 32),Z5869,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z7004,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R Z3155 u117 117)⟩,⟨⟨Z927,Z5318,Z927,Z927⟩,⟨Z1822,(R (R (R Z6191 u25 25) u74 74) u89 89),Z1822,Z1822⟩,⟨Z2574,(R (R (R Z7247 u25 25) u74 74) u89 89),Z2574,Z2574⟩,Z3384⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3762,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1175 85),Z5562,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2006,Z6624,Z2006,Z2006⟩,⟨(R Z2834 u117 117),Z7540,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z333,Z4766,Z333,Z333⟩,⟨(R u96 Z1444 96),Z5776,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2224 75),Z6851,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3030,(R (R Z7728 u25 25) u89 89),Z3030,Z3030⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5081,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),(R (R Z5986 u25 25) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z7079,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3207⟩,⟨⟨Z980,Z5368,Z980,Z980⟩,⟨Z1858,Z6332,Z1858,Z1858⟩,⟨Z2648,(R Z7278 u74 74),Z2648,Z2648⟩,Z3460⟩⟩,⟨⟨⟨Z179,Z3820,Z179,Z179⟩,⟨(R u32 Z1209 32),Z5597,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z6712,Z2026,Z2026⟩,⟨Z2870,(R (R Z7584 u25 25) u89 89),Z2870,Z2870⟩⟩,⟨⟨Z377,Z4848,Z377,Z377⟩,⟨(R u32 Z1530 32),Z5811,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),(R Z6908 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3075⟩,⟨⟨Z724,Z5160,Z724,Z724⟩,⟨Z1754,Z6048,Z1754,Z1754⟩,⟨(R u48 Z2462 48),Z7139,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3260⟩,⟨⟨Z1016,Z5394,Z1016,Z1016⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6406 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2679,Z7419,Z2679,Z2679⟩,Z3512⟩⟩,⟨⟨⟨Z262,Z3852,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5684,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R Z6761 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2952,Z7629,Z2952,Z2952⟩⟩,⟨⟨Z471,Z4899,Z471,Z471⟩,⟨(R u32 Z1578 32),Z5836,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2315,Z6962,Z2315,Z2315⟩,Z3109⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5237,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z6120,Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R Z7211 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3328⟩,⟨⟨Z1038,Z5416,Z1038,Z1038⟩,⟨Z1954,(R (R Z6502 u25 25) u89 89),Z1954,Z1954⟩,⟨Z2754,Z7455,Z2754,Z2754⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1128 85),Z5531,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1978,Z6568,Z1978,Z1978⟩,⟨Z2796,(R (R Z7512 u25 25) u89 89),Z2796,Z2796⟩⟩,⟨⟨(R Z298 u69 69),Z3878,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u75 Z1403 75),Z5748,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 Z2168 105),(R (R Z6829 u25 25) u89 89),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3003,(R (R Z7710 u25 25) u89 89),Z3003,Z3003⟩⟩,⟨⟨(R u75 Z601 75),Z5028,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1642 32),Z5874,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R Z7038 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3163⟩,⟨⟨(R Z932 u81 81),Z5334,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1843,(R Z6216 u74 74),Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z7257 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3394⟩⟩,⟨⟨⟨Z158,Z3767,Z158,Z158⟩,⟨Z1181,Z5568,Z1181,Z1181⟩,⟨Z2014,Z6664,Z2014,Z2014⟩,⟨(R Z2839 u117 117),Z7545,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z345,Z4780,Z345,Z345⟩,⟨(R u96 Z1451 96),Z5786,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6862,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3035,(R (R Z7732 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z671,Z5101,Z671,Z671⟩,⟨(R u96 Z1658 96),Z5996,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R (R Z7118 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3222⟩,⟨⟨(R Z985 u81 81),Z5372,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1865,(R (R Z6358 u25 25) u89 89),Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7286 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3489⟩⟩,⟨⟨⟨Z183,Z3825,Z183,Z183⟩,⟨(R u32 Z1216 32),Z5630,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R Z6731 u74 74),Z2030,Z2030⟩,⟨Z2879,Z7597,Z2879,Z2879⟩⟩,⟨⟨Z383,Z4865,Z383,Z383⟩,⟨(R u32 Z1535 32),Z5815,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),Z6933,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3081⟩,⟨⟨(R Z747 u11 11),Z5174,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1758,Z6064,Z1758,Z1758⟩,⟨(R u112 Z2473 112),Z7146,(R u112 Z2473 112),(R u112 Z2473 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1021,Z5400,Z1021,Z1021⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6420,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2687 49),(R (R Z7436 u25 25) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3859,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1329 u25 25),Z5691,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2073 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,(R (R Z7692 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z544 75),Z4911,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1582 32),Z5851,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,Z6970,Z2330,Z2330⟩,Z3117⟩,⟨⟨Z883,Z5274,Z883,Z883⟩,⟨Z1800,Z6132,Z1800,Z1800⟩,⟨(R u113 Z2506 113),(R Z7221 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨(R u85 Z1070 85),Z5465,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1958,(R (R Z6514 u25 25) u89 89),Z1958,Z1958⟩,⟨(R Z2759 u50 50),Z7467,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3712,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1134,Z5549,Z1134,Z1134⟩,⟨Z1989,Z6588,Z1989,Z1989⟩,⟨(R Z2810 u51 51),(R (R Z7517 u25 25) u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u32 Z1418 32),Z5759,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2188 u74 74),(R (R Z6834 u25 25) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3011,(R (R Z7720 u25 25) u89 89),Z3011,Z3011⟩⟩,⟨⟨Z622,Z5062,Z622,Z622⟩,⟨(R u96 Z1646 96),Z5956,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R Z7048 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3184⟩,⟨⟨Z941,Z5339,Z941,Z941⟩,⟨Z1847,Z6296,Z1847,Z1847⟩,⟨(R u113 Z2615 113),(R Z7262 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3774,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1188 85),Z5574,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2018,Z6680,Z2018,Z2018⟩,⟨Z2844,Z7564,Z2844,Z2844⟩⟩,⟨⟨(R Z349 u69 69),Z4795,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1458 96),Z5793,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2234 75),Z6877,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3046 u121 121),Z7767,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z694,Z5125,Z694,Z694⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6012,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R Z7123 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3235⟩,⟨⟨Z990,Z5378,Z990,Z990⟩,⟨Z1869,Z6372,Z1869,Z1869⟩,⟨Z2663,(R Z7292 u74 74),Z2663,Z2663⟩,Z3496⟩⟩,⟨⟨⟨Z187,Z3829,Z187,Z187⟩,⟨(R u96 Z1229 96),Z5649,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R Z6750 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,Z7604,Z2891,Z2891⟩⟩,⟨⟨Z404,Z4874,Z404,Z404⟩,⟨(R u96 Z1549 96),Z5825,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2280 112),Z6940,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3094⟩,⟨⟨(R u75 Z767 75),Z5192,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1762 u97 97),Z6084,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2477 112),Z7169,(R u112 Z2477 112),(R u112 Z2477 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1025,Z5408,Z1025,Z1025⟩,⟨Z1930,Z6440,Z1930,Z1930⟩,⟨Z2734,(R (R Z7441 u25 25) u89 89),Z2734,Z2734⟩,Z3566⟩⟩,⟨⟨⟨Z285,Z3863,Z285,Z285⟩,⟨Z1351,Z5703,Z1351,Z1351⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6788,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z2986,(R (R Z7696 u25 25) u89 89),Z2986,Z2986⟩⟩,⟨⟨(R u75 Z556 75),Z4929,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1602 96),Z5859,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,(R (R Z6986 u25 25) u89 89),Z2336,Z2336⟩,Z3126⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5288,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1813 u97 97),Z6152,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2551 113),(R (R (R Z7238 u25 25) u74 74) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3352⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5479,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1963,(R (R Z6524 u25 25) u89 89),Z1963,Z1963⟩,⟨Z2776,Z7480,Z2776,Z2776⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5557,Z1148,Z1148⟩,⟨Z1994,Z6608,Z1994,Z1994⟩,⟨Z2821,(R (R Z7521 u25 25) u89 89),Z2821,Z2821⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4741,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5766,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z6838 u25 25) u89 89),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R Z3020 u51 51),(R (R Z7724 u25 25) u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u9 Z637 9),Z5066,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1650 96),Z5974,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R (R Z7071 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3193⟩,⟨⟨Z967,Z5360,Z967,Z967⟩,⟨Z1853,(R (R Z6308 u25 25) u89 89),Z1853,Z1853⟩,⟨Z2628,(R Z7267 u74 74),Z2628,Z2628⟩,Z3439⟩⟩,⟨⟨⟨Z174,Z3800,Z174,Z174⟩,⟨Z1193,Z5583,Z1193,Z1193⟩,⟨Z2022,Z6696,Z2022,Z2022⟩,⟨Z2865,(R (R Z7579 u25 25) u89 89),Z2865,Z2865⟩⟩,⟨⟨Z354,Z4822,Z354,Z354⟩,⟨(R u85 Z1506 85),Z5803,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2248 48),(R (R Z6890 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3051 u121 121),Z7814,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z5149,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1750,Z6028,Z1750,Z1750⟩,⟨(R u112 Z2437 112),(R (R Z7127 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3251⟩,⟨⟨Z999,Z5388,Z999,Z999⟩,⟨(R Z1892 u33 33),Z6392,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2675,(R (R Z7412 u25 25) u89 89),Z2675,Z2675⟩,Z3505⟩⟩,⟨⟨⟨Z192,Z3842,Z192,Z192⟩,⟨(R u96 Z1238 96),Z5671,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z6755 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2904 49),Z7618,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z462 9),Z4881,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1560 96),Z5832,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),(R (R Z6948 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3105⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5204,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6100,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7202 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3318⟩,⟨⟨Z1031,Z5412,Z1031,Z1031⟩,⟨Z1943,(R (R Z6496 u25 25) u89 89),Z1943,Z1943⟩,⟨Z2744,Z7449,Z2744,Z2744⟩,Z3616⟩⟩,⟨⟨⟨Z290,Z3869,Z290,Z290⟩,⟨(R (R Z1357 u74 74) u89 89),Z5713,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2136,Z6798,Z2136,Z2136⟩,⟨(R Z2993 u121 121),(R (R Z7701 u25 25) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4971,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1606 96),Z5864,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,(R (R Z6990 u25 25) u89 89),Z2341,Z2341⟩,Z3141⟩,⟨⟨Z923,Z5308,Z923,Z923⟩,⟨Z1818,(R Z6182 u74 74),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R (R Z7243 u25 25) u74 74) u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3373⟩,⟨⟨Z1114,Z5504,Z1114,Z1114⟩,⟨Z1970,(R (R Z6532 u25 25) u89 89),Z1970,Z1970⟩,⟨(R Z2782 u117 117),Z7485,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3668,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1125 85),Z5524,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1975,Z6556,Z1975,Z1975⟩,⟨Z2789,Z7495,Z2789,Z2789⟩⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u75 Z1394 75),Z5743,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 Z2164 105),Z6813,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z2998,(R (R Z7707 u25 25) u89 89),Z2998,Z2998⟩⟩,⟨⟨Z591,Z5014,Z591,Z591⟩,⟨(R u32 Z1629 32),Z5870,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z7006,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z928,Z5330,Z928,Z928⟩,⟨Z1828,(R (R (R Z6192 u25 25) u74 74) u89 89),Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z7252 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3763,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1177 85),Z5563,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2007,Z6628,Z2007,Z2007⟩,⟨(R Z2835 u117 117),Z7541,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z335,Z4767,Z335,Z335⟩,⟨(R u96 Z1445 96),Z5779,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2225 75),Z6857,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3031,(R (R Z7729 u25 25) u89 89),Z3031,Z3031⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5086,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),(R (R Z5987 u25 25) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z7081,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3208⟩,⟨⟨Z981,Z5369,Z981,Z981⟩,⟨Z1859,Z6336,Z1859,Z1859⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7280 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3462⟩⟩,⟨⟨⟨Z180,Z3821,Z180,Z180⟩,⟨(R u32 Z1210 32),Z5614,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,(R (R Z6720 u25 25) u89 89),Z2027,Z2027⟩,⟨Z2872,(R (R Z7585 u25 25) u89 89),Z2872,Z2872⟩⟩,⟨⟨Z378,Z4860,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5812,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2260 48),(R Z6911 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3077⟩,⟨⟨Z739,Z5164,Z739,Z739⟩,⟨Z1755,Z6052,Z1755,Z1755⟩,⟨(R u48 Z2465 48),Z7140,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3261⟩,⟨⟨Z1017,Z5395,Z1017,Z1017⟩,⟨Z1899,(R (R Z6408 u25 25) u89 89),Z1899,Z1899⟩,⟨Z2680,Z7422,Z2680,Z2680⟩,Z3514⟩⟩,⟨⟨⟨Z263,Z3854,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5685,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6762 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,(R (R Z7688 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z472,Z4900,Z472,Z472⟩,⟨(R u32 Z1579 32),Z5837,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2326 105),Z6965,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3111⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5248,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,(R (R Z6126 u25 25) u89 89),Z1797,Z1797⟩,⟨(R u112 Z2487 112),(R (R (R Z7216 u25 25) u74 74) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3331⟩,⟨⟨Z1039,Z5417,Z1039,Z1039⟩,⟨Z1955,(R (R Z6503 u25 25) u89 89),Z1955,Z1955⟩,⟨(R Z2755 u50 50),Z7457,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1129 85),Z5543,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1980,Z6572,Z1980,Z1980⟩,⟨Z2797,(R (R Z7513 u25 25) u89 89),Z2797,Z2797⟩⟩,⟨⟨Z299,Z3879,Z299,Z299⟩,⟨Z1404,Z5750,Z1404,Z1404⟩,⟨(R u105 Z2170 105),(R (R Z6830 u25 25) u89 89),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3005,(R (R Z7711 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z617 u74 74),Z5052,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1643 96),Z5930,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3179⟩,⟨⟨(R Z933 u81 81),Z5336,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1844,(R Z6220 u74 74),Z1844,Z1844⟩,⟨(R u113 Z2612 113),(R Z7259 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3395⟩⟩,⟨⟨⟨Z159,Z3769,Z159,Z159⟩,⟨(R u85 Z1185 85),Z5570,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2015,Z6668,Z2015,Z2015⟩,⟨Z2840,Z7557,Z2840,Z2840⟩⟩,⟨⟨Z346,Z4786,Z346,Z346⟩,⟨(R u96 Z1452 96),Z5787,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2229 105),Z6874,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3042,Z7757,Z3042,Z3042⟩⟩,⟨⟨Z676,Z5105,Z676,Z676⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3225⟩,⟨⟨(R Z986 u81 81),Z5374,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1866,(R (R Z6360 u25 25) u89 89),Z1866,Z1866⟩,⟨Z2659,(R Z7289 u74 74),Z2659,Z2659⟩,Z3491⟩⟩,⟨⟨⟨Z184,Z3826,Z184,Z184⟩,⟨(R u32 Z1218 32),Z5634,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z6733,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2887,Z7599,Z2887,Z2887⟩⟩,⟨⟨Z386,Z4866,Z386,Z386⟩,⟨(R u96 Z1546 96),Z5816,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2274 112),(R (R Z6935 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3086⟩,⟨⟨(R Z749 u11 11),Z5182,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1759 u97 97),Z6068,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2474 112),Z7151,(R u112 Z2474 112),(R u112 Z2474 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1022,Z5401,Z1022,Z1022⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6428,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2692 49),(R (R Z7438 u25 25) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3860,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1330 u25 25),Z5692,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2074 112),Z6783,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2968 u50 50),(R (R Z7693 u25 25) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z545 75),Z4919,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1599 96),Z5852,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2332 105),(R (R Z6982 u25 25) u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3118⟩,⟨⟨Z894,Z5275,Z894,Z894⟩,⟨Z1801,Z6136,Z1801,Z1801⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z7222 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3339⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5476,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1959,(R (R Z6516 u25 25) u89 89),Z1959,Z1959⟩,⟨Z2773,Z7474,Z2773,Z2773⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z5551,Z1139,Z1139⟩,⟨Z1990,Z6592,Z1990,Z1990⟩,⟨(R Z2813 u51 51),(R (R Z7518 u25 25) u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z310,Z4734,Z310,Z310⟩,⟨(R u32 Z1419 32),Z5760,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,(R (R Z6835 u25 25) u89 89),Z2189,Z2189⟩,⟨Z3012,(R (R Z7721 u25 25) u89 89),Z3012,Z3012⟩⟩,⟨⟨(R u9 Z624 9),Z5063,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1647 96),Z5960,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R Z7052 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3189⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5342,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,(R (R Z6305 u25 25) u89 89),Z1848,Z1848⟩,⟨(R u113 Z2616 113),(R Z7263 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3793,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1189 85),Z5576,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2019,Z6684,Z2019,Z2019⟩,⟨Z2861,Z7565,Z2861,Z2861⟩⟩,⟨⟨(R Z350 u69 69),Z4797,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1466,Z5794,Z1466,Z1466⟩,⟨(R u75 Z2235 75),Z6880,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3047 u121 121),Z7768,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z695,Z5134,Z695,Z695⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6016,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z7124 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3248⟩,⟨⟨Z991,Z5380,Z991,Z991⟩,⟨Z1870,Z6380,Z1870,Z1870⟩,⟨Z2664,(R (R Z7400 u25 25) u89 89),Z2664,Z2664⟩,Z3498⟩⟩,⟨⟨⟨Z188,Z3830,Z188,Z188⟩,⟨(R u96 Z1232 96),Z5652,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z6751 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2892,Z7607,Z2892,Z2892⟩⟩,⟨⟨Z405,Z4875,Z405,Z405⟩,⟨(R u96 Z1556 96),Z5827,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z6942,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3101⟩,⟨⟨(R u75 Z768 75),Z5194,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1763 u97 97),Z6088,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2478 112),(R (R (R Z7191 u25 25) u74 74) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1027,Z5409,Z1027,Z1027⟩,⟨Z1931,Z6444,Z1931,Z1931⟩,⟨Z2736,(R (R Z7442 u25 25) u89 89),Z2736,Z2736⟩,Z3569⟩⟩,⟨⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R (R Z1354 u74 74) u89 89),Z5704,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6789,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z2988,(R (R Z7697 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u75 Z557 75),Z4935,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1603 96),Z5861,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u105 Z2338 105),(R (R Z6987 u25 25) u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3130⟩,⟨⟨Z920,Z5289,Z920,Z920⟩,⟨(R Z1814 u97 97),Z6156,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2552 113),(R (R (R Z7239 u25 25) u74 74) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5480,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1966,(R (R Z6528 u25 25) u89 89),Z1966,Z1966⟩,⟨Z2779,Z7481,Z2779,Z2779⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3759,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1165,Z5558,Z1165,Z1165⟩,⟨Z1995,Z6612,Z1995,Z1995⟩,⟨Z2823,Z7531,Z2823,Z2823⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4743,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z5767,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2217 105),Z6843,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3021 u51 51),(R (R Z7725 u25 25) u89 89),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z647,Z5069,Z647,Z647⟩,⟨(R u96 Z1651 96),Z5976,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z7072,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3201⟩,⟨⟨Z968,Z5361,Z968,Z968⟩,⟨Z1854,Z6310,Z1854,Z1854⟩,⟨Z2645,(R Z7269 u74 74),Z2645,Z2645⟩,Z3452⟩⟩,⟨⟨⟨Z175,Z3810,Z175,Z175⟩,⟨Z1199,Z5584,Z1199,Z1199⟩,⟨Z2023,Z6700,Z2023,Z2023⟩,⟨Z2866,(R (R Z7580 u25 25) u89 89),Z2866,Z2866⟩⟩,⟨⟨Z356,Z4828,Z356,Z356⟩,⟨(R u85 Z1507 85),Z5805,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2253 48),Z6892,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z7833,Z3052,Z3052⟩⟩,⟨⟨(R Z720 u74 74),Z5150,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1751,(R Z6036 u74 74),Z1751,Z1751⟩,⟨(R u48 Z2456 48),Z7131,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3252⟩,⟨⟨Z1005,Z5389,Z1005,Z1005⟩,⟨(R (R Z1893 u5 5) u33 33),Z6396,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2676,Z7413,Z2676,Z2676⟩,Z3506⟩⟩,⟨⟨⟨Z193,Z3847,Z193,Z193⟩,⟨(R u96 Z1241 96),Z5679,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R Z6756 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z7622,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z465 9),Z4882,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1561 96),Z5833,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2292,Z6954,Z2292,Z2292⟩,Z3106⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5206,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6104 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R (R (R Z7204 u25 25) u74 74) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3320⟩,⟨⟨Z1035,Z5413,Z1035,Z1035⟩,⟨Z1950,(R (R Z6498 u25 25) u89 89),Z1950,Z1950⟩,⟨Z2748,Z7450,Z2748,Z2748⟩,Z3619⟩⟩,⟨⟨⟨Z291,Z3870,Z291,Z291⟩,⟨(R (R Z1358 u74 74) u89 89),Z5714,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2153,(R (R Z6807 u25 25) u89 89),Z2153,Z2153⟩,⟨(R Z2994 u121 121),(R (R Z7702 u25 25) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4977,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1607 96),Z5866,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,(R (R Z6991 u25 25) u89 89),Z2345,Z2345⟩,Z3147⟩,⟨⟨Z924,Z5309,Z924,Z924⟩,⟨Z1819,(R Z6184 u74 74),Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R (R Z7244 u25 25) u74 74) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3375⟩,⟨⟨(R Z1119 u21 21),Z5505,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1971,Z6536,Z1971,Z1971⟩,⟨(R Z2783 u117 117),Z7487,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1126 85),Z5526,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1976,Z6560,Z1976,Z1976⟩,⟨Z2790,Z7496,Z2790,Z2790⟩⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1395,Z5744,Z1395,Z1395⟩,⟨(R u105 Z2165 105),Z6814,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z2999,(R (R Z7708 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z599 75),Z5016,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1632 32),Z5871,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),Z7028,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R Z930 u81 81),Z5332,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1834,(R Z6204 u74 74),Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R Z7253 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1178 85),Z5564,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2010,Z6656,Z2010,Z2010⟩,⟨(R Z2836 u117 117),Z7542,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z336,Z4768,Z336,Z336⟩,⟨(R u96 Z1446 96),Z5784,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2226 105),Z6858,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3033,(R (R Z7730 u25 25) u89 89),Z3033,Z3033⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5092,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),(R (R Z5988 u25 25) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R (R Z7084 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3210⟩,⟨⟨(R Z983 u81 81),Z5370,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1860,Z6348,Z1860,Z1860⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7282 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3463⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,⟨(R u32 Z1212 32),Z5621,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z6723,Z2028,Z2028⟩,⟨Z2873,(R (R Z7586 u25 25) u89 89),Z2873,Z2873⟩⟩,⟨⟨Z379,Z4861,Z379,Z379⟩,⟨(R u32 Z1533 32),Z5813,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),(R Z6912 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3078⟩,⟨⟨(R Z745 u11 11),Z5165,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1756,(R (R Z6058 u25 25) u89 89),Z1756,Z1756⟩,⟨(R u48 Z2471 48),Z7141,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3262⟩,⟨⟨Z1018,Z5396,Z1018,Z1018⟩,⟨(R (R Z1918 u97 97) u117 117),Z6412,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2682 49),(R (R Z7434 u25 25) u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3515⟩⟩,⟨⟨⟨Z267,Z3855,Z267,Z267⟩,⟨Z1307,Z5686,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6763 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R (R Z7689 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z475,Z4901,Z475,Z475⟩,⟨(R u32 Z1580 32),Z5848,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2327 105),Z6966,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3112⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5257,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,(R (R Z6128 u25 25) u89 89),Z1798,Z1798⟩,⟨(R u49 Z2499 49),(R Z7217 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3333⟩,⟨⟨Z1040,Z5441,Z1040,Z1040⟩,⟨Z1956,(R (R Z6504 u25 25) u89 89),Z1956,Z1956⟩,⟨(R Z2756 u50 50),Z7458,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1130 85),Z5547,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1984,Z6580,Z1984,Z1984⟩,⟨Z2807,(R (R Z7514 u25 25) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R u75 Z1406 75),Z5751,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2176,(R (R Z6831 u25 25) u89 89),Z2176,Z2176⟩,⟨Z3006,(R (R Z7718 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z618,Z5053,Z618,Z618⟩,⟨(R u96 Z1644 96),Z5934,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R Z7044 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3181⟩,⟨⟨(R Z934 u81 81),Z5337,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1845,(R Z6224 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2613 113),(R Z7260 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3397⟩⟩,⟨⟨⟨Z160,Z3771,Z160,Z160⟩,⟨(R u85 Z1186 85),Z5571,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2016,Z6672,Z2016,Z2016⟩,⟨Z2841,Z7560,Z2841,Z2841⟩⟩,⟨⟨(R Z347 u69 69),Z4789,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1456 96),Z5788,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6875,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3044,Z7759,Z3044,Z3044⟩⟩,⟨⟨Z679,Z5108,Z679,Z679⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3229⟩,⟨⟨(R Z988 u81 81),Z5376,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1867,Z6362,Z1867,Z1867⟩,⟨Z2660,(R Z7290 u74 74),Z2660,Z2660⟩,Z3493⟩⟩,⟨⟨⟨Z185,Z3827,Z185,Z185⟩,⟨(R u32 Z1219 32),Z5635,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),(R (R Z6737 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2888,Z7600,Z2888,Z2888⟩⟩,⟨⟨Z400,Z4867,Z400,Z400⟩,⟨(R u96 Z1547 96),Z5819,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),Z6937,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3092⟩,⟨⟨(R u75 Z761 75),Z5188,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1760 u97 97),Z6072,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2475 112),Z7158,(R u112 Z2475 112),(R u112 Z2475 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1023,Z5404,Z1023,Z1023⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6432,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2693 49),(R (R Z7439 u25 25) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3861,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1333,Z5697,Z1333,Z1333⟩,⟨(R u112 Z2076 112),Z6784,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2970 u50 50),(R (R Z7694 u25 25) u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 Z547 75),Z4923,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1600 96),Z5857,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2333 105),(R (R Z6983 u25 25) u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3119⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5283,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1808,Z6140,Z1808,Z1808⟩,⟨(R u113 Z2549 113),(R Z7223 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3341⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5477,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1960,(R (R Z6520 u25 25) u89 89),Z1960,Z1960⟩,⟨Z2774,Z7478,Z2774,Z2774⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3715,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1140,Z5555,Z1140,Z1140⟩,⟨Z1991,Z6596,Z1991,Z1991⟩,⟨Z2818,(R (R Z7519 u25 25) u89 89),Z2818,Z2818⟩⟩,⟨⟨Z320,Z4737,Z320,Z320⟩,⟨(R u32 Z1420 32),Z5764,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,(R (R Z6836 u25 25) u89 89),Z2197,Z2197⟩,⟨Z3015,(R (R Z7722 u25 25) u89 89),Z3015,Z3015⟩⟩,⟨⟨(R u9 Z625 9),Z5064,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1648 96),(R Z5964 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z7068,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3190⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5353,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1851,(R (R Z6306 u25 25) u89 89),Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z7264 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3436⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3794,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1190 85),Z5581,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2020,Z6688,Z2020,Z2020⟩,⟨Z2862,Z7566,Z2862,Z2862⟩⟩,⟨⟨(R Z352 u69 69),Z4803,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1500 85),Z5798,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2243 48),Z6883,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3048 u121 121),Z7808,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z697,Z5136,Z697,Z697⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6020,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z7125 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3249⟩,⟨⟨Z992,Z5381,Z992,Z992⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨Z2669,Z7402,Z2669,Z2669⟩,Z3500⟩⟩,⟨⟨⟨Z190,Z3831,Z190,Z190⟩,⟨(R u96 Z1235 96),Z5668,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2895 49),Z7608,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4879,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1558 96),Z5830,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z6945,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3103⟩,⟨⟨Z770,Z5198,Z770,Z770⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R Z7197 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1028,Z5410,Z1028,Z1028⟩,⟨Z1934,Z6448,Z1934,Z1934⟩,⟨Z2742,(R (R Z7443 u25 25) u89 89),Z2742,Z2742⟩,Z3613⟩⟩,⟨⟨⟨Z288,Z3866,Z288,Z288⟩,⟨(R Z1355 u89 89),Z5706,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6792,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z2991,(R (R Z7699 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4948,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1604 96),Z5862,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2339 105),(R (R Z6988 u25 25) u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3131⟩,⟨⟨Z921,Z5291,Z921,Z921⟩,⟨(R Z1815 u97 97),Z6160,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2553 113),(R (R (R Z7240 u25 25) u74 74) u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3359⟩,⟨⟨Z1095,Z5490,Z1095,Z1095⟩,⟨Z1968,(R (R Z6529 u25 25) u89 89),Z1968,Z1968⟩,⟨Z2780,Z7482,Z2780,Z2780⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5559,Z1167,Z1167⟩,⟨Z1996,Z6616,Z1996,Z1996⟩,⟨Z2830,Z7535,Z2830,Z2830⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4758,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z5772,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2218 105),Z6846,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3023 u51 51),(R (R Z7726 u25 25) u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z654,Z5078,Z654,Z654⟩,⟨(R u96 Z1652 96),Z5980,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z7076,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3202⟩,⟨⟨Z969,Z5362,Z969,Z969⟩,⟨Z1856,Z6320,Z1856,Z1856⟩,⟨Z2646,(R Z7270 u74 74),Z2646,Z2646⟩,Z3454⟩⟩,⟨⟨⟨Z177,Z3813,Z177,Z177⟩,⟨Z1201,Z5585,Z1201,Z1201⟩,⟨Z2024,Z6704,Z2024,Z2024⟩,⟨Z2867,(R (R Z7582 u25 25) u89 89),Z2867,Z2867⟩⟩,⟨⟨Z359,Z4836,Z359,Z359⟩,⟨(R u85 Z1512 85),Z5807,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2254 48),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z7845,Z3054,Z3054⟩⟩,⟨⟨Z721,Z5155,Z721,Z721⟩,⟨Z1752,Z6044,Z1752,Z1752⟩,⟨(R u48 Z2457 48),Z7132,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3258⟩,⟨⟨Z1014,Z5390,Z1014,Z1014⟩,⟨(R (R Z1894 u5 5) u33 33),Z6398,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2677,Z7414,Z2677,Z2677⟩,Z3509⟩⟩,⟨⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R u96 Z1242 96),Z5681,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6758 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2947,Z7623,Z2947,Z2947⟩⟩,⟨⟨(R u9 Z466 9),Z4885,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1572,Z5834,Z1572,Z1572⟩,⟨Z2295,(R (R Z6960 u25 25) u89 89),Z2295,Z2295⟩,Z3107⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5213,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6114,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7205 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3322⟩,⟨⟨Z1036,Z5414,Z1036,Z1036⟩,⟨Z1951,(R (R Z6500 u25 25) u89 89),Z1951,Z1951⟩,⟨Z2749,Z7451,Z2749,Z2749⟩,Z3620⟩⟩,⟨⟨⟨Z292,Z3871,Z292,Z292⟩,⟨(R Z1359 u74 74),Z5727,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2156,Z6809,Z2156,Z2156⟩,⟨(R Z2995 u121 121),(R (R Z7703 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4981,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1608 96),Z5867,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z6996,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z925,Z5312,Z925,Z925⟩,⟨Z1820,(R (R (R Z6189 u25 25) u74 74) u89 89),Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R (R Z7245 u25 25) u74 74) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3378⟩,⟨⟨Z1121,Z5508,Z1121,Z1121⟩,⟨Z1972,Z6540,Z1972,Z1972⟩,⟨(R Z2784 u117 117),Z7488,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1127 85),Z5529,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1977,Z6564,Z1977,Z1977⟩,⟨Z2795,Z7500,Z2795,Z2795⟩⟩,⟨⟨(R Z297 u69 69),Z3877,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u75 Z1396 75),Z5747,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 Z2167 105),Z6817,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3000,(R (R Z7709 u25 25) u89 89),Z3000,Z3000⟩⟩,⟨⟨(R u75 Z600 75),Z5017,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1636 32),Z5872,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z7032,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3158⟩,⟨⟨(R Z931 u81 81),Z5333,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1839,(R Z6212 u74 74),Z1839,Z1839⟩,⟨(R u113 Z2604 113),(R Z7256 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3393⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z1180,Z5565,Z1180,Z1180⟩,⟨Z2013,Z6660,Z2013,Z2013⟩,⟨(R Z2837 u117 117),Z7544,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z344,Z4774,Z344,Z344⟩,⟨(R u96 Z1450 96),Z5785,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2227 105),Z6859,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3034,(R (R Z7731 u25 25) u89 89),Z3034,Z3034⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5093,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z5992,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R (R Z7096 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3211⟩,⟨⟨(R Z984 u81 81),Z5371,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7283 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3488⟩⟩,⟨⟨⟨Z182,Z3824,Z182,Z182⟩,⟨(R u32 Z1215 32),Z5624,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,Z6730,Z2029,Z2029⟩,⟨Z2878,(R (R Z7587 u25 25) u89 89),Z2878,Z2878⟩⟩,⟨⟨Z380,Z4863,Z380,Z380⟩,⟨(R u32 Z1534 32),Z5814,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2269 112),(R Z6916 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3080⟩,⟨⟨(R Z746 u11 11),Z5168,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1757,Z6062,Z1757,Z1757⟩,⟨(R u112 Z2472 112),Z7144,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3264⟩,⟨⟨Z1019,Z5399,Z1019,Z1019⟩,⟨(R (R Z1919 u69 69) u97 97),Z6416,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2686 49),(R (R Z7435 u25 25) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3858,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1327,Z5689,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z6780,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R (R Z7691 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z478,Z4903,Z478,Z478⟩,⟨(R u32 Z1581 32),Z5849,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2328 105),Z6969,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3115⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5269,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1799,Z6130,Z1799,Z1799⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7218 u74 74),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3335⟩,⟨⟨Z1041,Z5453,Z1041,Z1041⟩,⟨Z1957,(R (R Z6512 u25 25) u89 89),Z1957,Z1957⟩,⟨(R Z2757 u50 50),Z7460,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1131 85),Z5548,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1988,Z6584,Z1988,Z1988⟩,⟨(R Z2809 u51 51),(R (R Z7516 u25 25) u89 89),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z308,Z3881,Z308,Z308⟩,⟨(R Z1408 u89 89),Z5757,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2179,(R (R Z6833 u25 25) u89 89),Z2179,Z2179⟩,⟨Z3009,(R (R Z7719 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u9 Z619 9),Z5056,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1645 96),Z5942,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R Z7047 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3182⟩,⟨⟨Z936,Z5338,Z936,Z936⟩,⟨Z1846,Z6294,Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z7261 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3399⟩⟩,⟨⟨⟨Z161,Z3773,Z161,Z161⟩,⟨(R u85 Z1187 85),Z5573,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2017,Z6676,Z2017,Z2017⟩,⟨Z2843,Z7563,Z2843,Z2843⟩⟩,⟨⟨(R Z348 u69 69),Z4791,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1457 96),Z5792,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6876,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3045,Z7766,Z3045,Z3045⟩⟩,⟨⟨Z680,Z5113,Z680,Z680⟩,⟨(R (R Z1733 u33 33) u50 50),Z6009,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R Z7122 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3234⟩,⟨⟨Z989,Z5377,Z989,Z989⟩,⟨Z1868,Z6364,Z1868,Z1868⟩,⟨Z2662,(R Z7291 u74 74),Z2662,Z2662⟩,Z3495⟩⟩,⟨⟨⟨Z186,Z3828,Z186,Z186⟩,⟨(R u32 Z1221 32),Z5648,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6742,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2890,Z7601,Z2890,Z2890⟩⟩,⟨⟨Z403,Z4871,Z403,Z403⟩,⟨(R u96 Z1548 96),Z5824,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2279 112),Z6938,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3093⟩,⟨⟨Z765,Z5189,Z765,Z765⟩,⟨(R Z1761 u97 97),Z6080,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2476 112),Z7163,(R u112 Z2476 112),(R u112 Z2476 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1024,Z5405,Z1024,Z1024⟩,⟨Z1924,Z6436,Z1924,Z1924⟩,⟨(R u49 Z2698 49),(R (R Z7440 u25 25) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3564⟩⟩,⟨⟨⟨Z284,Z3862,Z284,Z284⟩,⟨Z1348,Z5702,Z1348,Z1348⟩,⟨(R u105 Z2110 105),Z6787,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z2971 u50 50),(R (R Z7695 u25 25) u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 Z548 75),Z4927,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1601 96),Z5858,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2334 105),(R (R Z6984 u25 25) u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3121⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5284,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u97 97),Z6148,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2550 113),(R Z7226 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3351⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5478,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1962,(R (R Z6521 u25 25) u89 89),Z1962,Z1962⟩,⟨Z2775,Z7479,Z2775,Z2775⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1147,Z5556,Z1147,Z1147⟩,⟨Z1993,Z6600,Z1993,Z1993⟩,⟨Z2820,(R (R Z7520 u25 25) u89 89),Z2820,Z2820⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4739,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5765,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2206,(R (R Z6837 u25 25) u89 89),Z2206,Z2206⟩,⟨Z3018,(R (R Z7723 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u9 Z631 9),Z5065,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1649 96),Z5970,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z7069,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3192⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5359,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R (R Z6307 u25 25) u89 89),Z1852,Z1852⟩,⟨Z2626,(R Z7266 u74 74),Z2626,Z2626⟩,Z3437⟩⟩,⟨⟨⟨Z173,Z3799,Z173,Z173⟩,⟨Z1192,Z5582,Z1192,Z1192⟩,⟨Z2021,Z6692,Z2021,Z2021⟩,⟨Z2864,(R (R Z7578 u25 25) u89 89),Z2864,Z2864⟩⟩,⟨⟨Z353,Z4812,Z353,Z353⟩,⟨(R u85 Z1501 85),Z5801,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2247 48),Z6886,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3049 u121 121),Z7811,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z706,Z5137,Z706,Z706⟩,⟨Z1749,Z6024,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R (R Z7126 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3250⟩,⟨⟨Z993,Z5386,Z993,Z993⟩,⟨Z1874,Z6388,Z1874,Z1874⟩,⟨Z2670,Z7405,Z2670,Z2670⟩,Z3501⟩⟩,⟨⟨⟨Z191,Z3832,Z191,Z191⟩,⟨(R u96 Z1236 96),Z5669,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R Z6754 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2898 49),Z7611,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 Z460 9),Z4880,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1559 96),Z5831,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z6946,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3104⟩,⟨⟨Z774,Z5201,Z774,Z774⟩,⟨Z1770,Z6096,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z7201 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1029,Z5411,Z1029,Z1029⟩,⟨Z1937,(R (R Z6494 u25 25) u89 89),Z1937,Z1937⟩,⟨Z2743,Z7448,Z2743,Z2743⟩,Z3615⟩⟩,⟨⟨⟨Z289,Z3868,Z289,Z289⟩,⟨(R (R Z1356 u74 74) u89 89),Z5707,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z6795 u25 25) u89 89),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z2992,(R (R Z7700 u25 25) u89 89),Z2992,Z2992⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4950,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1605 96),Z5863,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2340 105),(R (R Z6989 u25 25) u89 89),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3135⟩,⟨⟨Z922,Z5294,Z922,Z922⟩,⟨(R Z1817 u97 97),(R Z6174 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2554 113),(R (R (R Z7242 u25 25) u74 74) u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3372⟩,⟨⟨Z1113,Z5503,Z1113,Z1113⟩,⟨Z1969,(R (R Z6530 u25 25) u89 89),Z1969,Z1969⟩,⟨(R Z2781 u117 117),Z7483,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5560,Z1168,Z1168⟩,⟨Z2004,Z6620,Z2004,Z2004⟩,⟨Z2832,Z7538,Z2832,Z2832⟩⟩,⟨⟨Z332,Z4764,Z332,Z332⟩,⟨(R u96 Z1440 96),Z5775,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6850,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨(R Z3025 u51 51),(R (R Z7727 u25 25) u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z660,Z5080,Z660,Z660⟩,⟨(R u96 Z1653 96),(R (R Z5985 u25 25) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),Z7078,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3206⟩,⟨⟨Z972,Z5363,Z972,Z972⟩,⟨Z1857,Z6328,Z1857,Z1857⟩,⟨Z2647,(R Z7271 u74 74),Z2647,Z2647⟩,Z3456⟩⟩,⟨⟨⟨Z178,Z3818,Z178,Z178⟩,⟨(R u32 Z1206 32),Z5586,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,Z6708,Z2025,Z2025⟩,⟨Z2869,(R (R Z7583 u25 25) u89 89),Z2869,Z2869⟩⟩,⟨⟨Z374,Z4839,Z374,Z374⟩,⟨(R Z1515 u89 89),Z5809,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6907 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3074⟩,⟨⟨(R Z723 u74 74),Z5157,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1753,Z6046,Z1753,Z1753⟩,⟨(R u48 Z2461 48),Z7133,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3259⟩,⟨⟨Z1015,Z5393,Z1015,Z1015⟩,⟨(R (R Z1896 u5 5) u33 33),Z6400,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2678,Z7418,Z2678,Z2678⟩,Z3510⟩⟩,⟨⟨⟨Z261,Z3849,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5683,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R Z6759 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2950,Z7626,Z2950,Z2950⟩⟩,⟨⟨(R u9 Z469 9),Z4887,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1577 32),Z5835,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2303,Z6961,Z2303,Z2303⟩,Z3108⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5231,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6116,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z7209 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3326⟩,⟨⟨Z1037,Z5415,Z1037,Z1037⟩,⟨Z1953,(R (R Z6501 u25 25) u89 89),Z1953,Z1953⟩,⟨Z2750,Z7452,Z2750,Z2750⟩,Z3632⟩⟩,⟨⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z1360,Z5730,Z1360,Z1360⟩,⟨(R Z2159 u41 41),Z6810,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R Z2996 u121 121),(R (R Z7704 u25 25) u89 89),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z588 u11 11),Z4983,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1627 32),Z5868,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),Z6998,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z926,Z5317,Z926,Z926⟩,⟨Z1821,(R (R (R Z6190 u25 25) u74 74) u89 89),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R (R Z7246 u25 25) u74 74) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3380⟩,⟨⟨(R u85 Z1122 85),Z5511,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1973,Z6548,Z1973,Z1973⟩,⟨(R Z2785 u117 117),(R (R Z7490 u25 25) u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34289 ok34289)
