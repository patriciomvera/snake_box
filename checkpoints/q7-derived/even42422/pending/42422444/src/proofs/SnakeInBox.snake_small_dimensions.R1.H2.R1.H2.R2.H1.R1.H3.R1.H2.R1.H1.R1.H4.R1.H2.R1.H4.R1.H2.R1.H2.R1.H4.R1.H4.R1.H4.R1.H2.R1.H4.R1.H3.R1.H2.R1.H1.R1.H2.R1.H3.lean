import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s11873 : Store4 := (node (node (node (node (node (lf 57349) (lf 65426781003799) (lf 88520752545804) (lf 7382859814)) (node (lf 100066162573463) (lf 7852433461) (lf 738665110645800968) (lf 1098993765584830546)) (node (lf 3288719405) (lf 3309867) (lf 90167335747598) (lf 3288719405)) (node (lf 46734412128261) (lf 7895981161854204739600) (lf 1098960780235997206) (lf 46734412128261))) (node (node (lf 4764852231) (lf 6241869901) (lf 10804936718) (lf 137447141326898)) (node (lf 270361) (lf 139654890217658) (lf 882780301674709000) (lf 270361)) (node (lf 34638307680295) (lf 3457353) (lf 107759387836430) (lf 34638307680295)) (node (lf 13490495625) (lf 9371765730346996776988) (lf 90167872733220) (lf 13490495625))) (node (node (lf 109961364504713) (lf 2105565) (lf 141298250907684) (lf 1126007667170033732)) (node (lf 12081004709) (lf 3219847) (lf 90167201529868) (lf 12081004709)) (node (lf 4228341811) (lf 3244399) (lf 134148204101646) (lf 4228341811)) (node (lf 61028197556295) (lf 8043708253324154880046) (lf 945846087204814884) (lf 61028197556295))) (node (node (lf 9961593105863934074886) (lf 7584194637) (lf 17247879242) (lf 115456640434246)) (node (lf 3020201997) (lf 3293455) (lf 7248363532) (lf 3020201997)) (node (lf 2105535) (lf 3391869) (lf 82468070014998) (lf 2105535)) (node (lf 1522263958689046546) (lf 9372026965513663807564) (lf 7248166950) (lf 1522263958689046546)))) (node (node (node (lf 872488965) (lf 122060287959190) (lf 107762944606220) (lf 134148204118054)) (node (lf 1253401) (lf 138554908508340) (lf 9002749773083725561864) (lf 134148204118124)) (node (lf 11879686313) (lf 3277107) (lf 7248068622) (lf 11879686313)) (node (lf 13691846853) (lf 7600977371862391160848) (lf 90164919844900) (lf 13691846853))) (node (node (lf 1122313) (lf 14832853197) (lf 17247584270) (lf 1098993765584617522)) (node (lf 1319057) (lf 69827243729007) (lf 1098953083654324232) (lf 1319057)) (node (lf 65425170161703) (lf 3293515) (lf 1126007667169984526) (lf 65425170161703)) (node (lf 181425459019851) (lf 7527055302971760164908) (lf 7748515306650433257508) (lf 181425459019851))) (node (node (lf 24740152582149) (lf 2105553) (lf 115459526115378) (lf 1098986069003436100)) (node (lf 1324087979945549830) (lf 3318163) (lf 107756703236108) (lf 1324087979945549830)) (node (lf 8389107765) (lf 3408241) (lf 7919747086) (lf 8389107765)) (node (lf 61028197523471) (lf 9372080992216517935150) (lf 90167872929828) (lf 61028197523471))) (node (node (lf 936845490254913672) (lf 62129722466349) (lf 141304022384748) (lf 7919730758)) (node (lf 11812577444) (lf 3408159) (lf 134148204118028) (lf 11812577444)) (node (lf 1515681) (lf 3539327) (lf 882787995034877974) (lf 1515681)) (node (lf 14631469267) (lf 10805583886) (lf 107757106135078) (lf 14631469267)))) (node (node (node (lf 4630618117) (lf 8120901657) (lf 115459526115340) (lf 107759387836466)) (node (lf 1794205) (lf 2039929) (lf 882780298319020040) (lf 1794205)) (node (lf 1378131176279400466) (lf 3391803) (lf 4698030094) (lf 1378131176279400466)) (node (lf 1468220762757857351) (lf 7527046284777389129752) (lf 1098968476816818212) (lf 1468220762757857351))) (node (node (lf 40133852274697) (lf 6376087583) (lf 882794047717539862) (lf 107759387852868)) (node (lf 2751766533) (lf 1056895) (lf 90162369511436) (lf 2751766533)) (node (lf 12349530262) (lf 3277139) (lf 115454224449550) (lf 12349530262)) (node (lf 42336231399437) (lf 7600977387255553949740) (lf 9224254832549881741348) (lf 42336231399437))) (node (node (lf 42334217674757) (lf 892997) (lf 141300398391364) (lf 1126007667170328644)) (node (lf 10920724719606218129416) (lf 3449251) (lf 4698030092) (lf 10920724719606218129416)) (node (lf 16980091053) (lf 3277175) (lf 738672804811276310) (lf 16980091053)) (node (lf 1818831) (lf 9371864823832450269238) (lf 90167336337444) (lf 1818831))) (node (node (lf 14295670937) (lf 69826572574767) (lf 74771756859400) (lf 134148338384966)) (node (lf 4228243495) (lf 3227943) (lf 82470754238478) (lf 4228243495)) (node (lf 2105505) (lf 5829873768000938803216) (lf 9224254824853300346902) (lf 2105505)) (node (lf 119311307530437) (lf 738678858701897736) (lf 1126007667169984550) (lf 119311307530437)))) (node (node (node (lf 2617319431) (lf 67626072694859) (lf 10805493772) (lf 115454224416818)) (node (lf 10551960982613844549654) (lf 69827377979483) (lf 74774709846024) (lf 10551960982613844549654)) (node (lf 11363716799950966136868) (lf 3227975) (lf 134148203626510) (lf 11363716799950966136868)) (node (lf 1646665) (lf 7600833263271384809500) (lf 90164919943204) (lf 1646665))) (node (node (lf 79791760605864921497911300) (lf 1827037) (lf 1098966829831716886) (lf 945863679390859332)) (node (lf 10773132750418941878276) (lf 2105593) (lf 90163309215756) (lf 10773132750418941878276)) (node (lf 8120639541) (lf 3539291) (lf 115455969345550) (lf 8120639541)) (node (lf 14765654221) (lf 9372080991117006307372) (lf 90167336026148) (lf 14765654221))) (node (node (lf 43432789811215) (lf 565285) (lf 7919419425) (lf 7248363590)) (node (lf 19998818348) (lf 3178765) (lf 107760058925068) (lf 19998818348)) (node (lf 96718788214909369626001440) (lf 3473785) (lf 7748371183765775745046) (lf 96718788214909369626001440)) (node (lf 14027432081) (lf 9372062982216054931510) (lf 9224471005331995918372) (lf 14027432081))) (node (node (lf 14228553884) (lf 2007157) (lf 675614715594063880) (lf 134148204101706)) (node (lf 61026049777679) (lf 3424553) (lf 90164651393038) (lf 61026049777679)) (node (lf 5167980613) (lf 6346391609265000529936) (lf 1125982378402562070) (lf 5167980613)) (node (lf 16443416773) (lf 1157559253780561928) (lf 7248363558) (lf 16443416773))))) (node (node (node (node (lf 155653) (lf 65426780905495) (lf 90170758299660) (lf 134148204101670)) (node (lf 117658348617879) (lf 138555110105300) (lf 7748371176069194350600) (lf 1098993765584846930)) (node (lf 7583703085) (lf 3326251) (lf 1098968476816801806) (lf 7583703085)) (node (lf 5167947781) (lf 9371720687753653223440) (lf 90163309232164) (lf 5167947781))) (node (node (lf 2617434119) (lf 6241820749) (lf 107762944606222) (lf 7248363570)) (node (lf 1319071) (lf 68727732084845) (lf 9224254817156718952456) (lf 1319071)) (node (lf 30239992635415) (lf 3195211) (lf 107759522054158) (lf 30239992635415)) (node (lf 50033081294923) (lf 7600977378459460927516) (lf 1125990074983792676) (lf 50033081294923))) (node (node (lf 109962438312073) (lf 1810593) (lf 17247879206) (lf 945863681135755332)) (node (lf 30239724216359) (lf 3227907) (lf 90167335747596) (lf 30239724216359)) (node (lf 8254873651) (lf 3285391) (lf 7919730702) (lf 8254873651)) (node (lf 43435743043599) (lf 9298086850338686091310) (lf 90167201841188) (lf 43435743043599))) (node (node (lf 9961593105864873598982) (lf 7584194605) (lf 17247879276) (lf 1126015363751493702)) (node (lf 4094009357) (lf 3211543) (lf 134148203823116) (lf 4094009357)) (node (lf 1548465) (lf 3416479) (lf 82470620151830) (lf 1548465)) (node (lf 1522266157712302098) (lf 9372062994310682837068) (lf 7382384678) (lf 1522266157712302098)))) (node (node (node (lf 2483101701) (lf 5973401685) (lf 10805100556) (lf 7919747110)) (node (lf 84628054252200188107210760) (lf 1135043461982617780) (lf 738665113598590984) (lf 7919747180)) (node (lf 11879686289) (lf 3309875) (lf 7382286350) (lf 11879686289)) (node (lf 14228717765) (lf 7896125277042280857616) (lf 945846087204519972) (lf 14228717765))) (node (node (lf 22541129293829) (lf 16980353243) (lf 115459526115342) (lf 134148204101682)) (node (lf 1351717) (lf 115457138711704186634616894) (lf 945830695786921992) (lf 1351717)) (node (lf 65424633159703) (lf 3342667) (lf 7248330766) (lf 65424633159703)) (node (lf 1679437) (lf 7600842279266732589100) (lf 882795694166409252) (lf 1679437))) (node (node (lf 24740957921293) (lf 1712289) (lf 141303619682354) (lf 107760059252804)) (node (lf 1324087980348203014) (lf 3326211) (lf 4697931788) (lf 1324087980348203014)) (node (lf 8389107757) (lf 3441009) (lf 137447141654542) (lf 8389107757)) (node (lf 14899871951) (lf 9371765743541136310324) (lf 1125990074983989284) (lf 14899871951))) (node (node (lf 3422740499) (lf 7315497005) (lf 141303619698804) (lf 137447141638214)) (node (lf 12617908397) (lf 3522847) (lf 7919747084) (lf 12617908397)) (node (lf 2105529) (lf 5756068777307456864272) (lf 882787995303313430) (lf 2105529)) (node (lf 14631485651) (lf 17247862817) (lf 945863679390810150) (lf 14631485651)))) (node (node (node (lf 4630814725) (lf 14564384969) (lf 141301337702412) (lf 107759522054194)) (node (lf 1794235) (lf 13872528070710259286072) (lf 74771488620552) (lf 1794235)) (node (lf 1378133375302656018) (lf 3350935) (lf 4966465550) (lf 1378133375302656018)) (node (lf 1468216364308684806) (lf 9371765728147973521432) (lf 90167872634916) (lf 1468216364308684806))) (node (node (lf 40134926082057) (lf 8523603999) (lf 88520752971798) (lf 1098986069003124804)) (node (lf 3557138469) (lf 1056889) (lf 107756703039500) (lf 3557138469)) (node (lf 12752183446) (lf 3293523) (lf 7248363534) (lf 12752183446)) (node (lf 51132458688525) (lf 8855364991469339918380) (lf 90164920107044) (lf 51132458688525))) (node (node (lf 42334217805837) (lf 892965) (lf 10805133382) (lf 1098986069137719364)) (node (lf 11342749833) (lf 3482023) (lf 107756837699596) (lf 11342749833)) (node (lf 4228341791) (lf 3309943) (lf 7231862349700968775702) (lf 4228341791)) (node (lf 7583965261) (lf 9371900852629469298742) (lf 90167873208356) (lf 7583965261))) (node (node (lf 14295670941) (lf 1648379043718479918) (lf 74774038560776) (lf 137447141720134)) (node (lf 3154436111) (lf 3260711) (lf 90162503909390) (lf 3154436111)) (node (lf 9445588753034933305504) (lf 7600761199080276983824) (lf 945838390623387670) (lf 9445588753034933305504)) (node (lf 134704470319301) (lf 88519813251080) (lf 7248330790) (lf 134704470319301)))) (node (node (node (lf 4764803079) (lf 12765696389844770185298) (lf 141304022384652) (lf 7248330802)) (node (lf 10551960982613844549646) (lf 69827377979451) (lf 74771488718856) (lf 10551960982613844549646)) (node (lf 16443154597) (lf 3260743) (lf 107756837699598) (lf 16443154597)) (node (lf 40136939708425) (lf 7895981168451274506268) (lf 90167201644580) (lf 40136939708425))) (node (node (lf 110512261177481) (lf 1827025) (lf 90170758578212) (lf 107759387885636)) (node (lf 99517413531813) (lf 2105585) (lf 90164651393036) (lf 99517413531813)) (node (lf 8120639529) (lf 3318163) (lf 115456103563278) (lf 8120639529)) (node (lf 120960239378628) (lf 7600878309163263246382) (lf 1098968476817080356) (lf 120960239378628))) (node (node (lf 43433863553039) (lf 16711753897) (lf 8658010182) (lf 134148203823174)) (node (lf 19998916652) (lf 3293453) (lf 1126007667169984524) (lf 19998916652)) (node (lf 1564857) (lf 3187075) (lf 738672809508896790) (lf 1564857)) (node (lf 14027399313) (lf 9372080996614564446262) (lf 1125990074984349732) (lf 14027399313))) (node (node (lf 1237015) (lf 8389599349) (lf 738665108229881864) (lf 137447141638218)) (node (lf 1441967) (lf 3195179) (lf 90164919828494) (lf 1441967)) (node (lf 42336097181701) (lf 7526983229984559317008) (lf 82470620446742) (lf 42336097181701)) (node (lf 1761367) (lf 88519813808136) (lf 134148203823142) (lf 1761367))))) (node (node (node (node (lf 155655) (lf 999917878962176150) (lf 10804838412) (lf 7919730726)) (node (lf 117659959230615) (lf 138555110105268) (lf 738665112927502344) (lf 1098993765719113810)) (node (lf 7583703081) (lf 3195187) (lf 1125990074983677966) (lf 7583703081)) (node (lf 5704818693) (lf 7896026197850478526480) (lf 882795691481808932) (lf 5704818693))) (node (node (lf 4764917767) (lf 8389369941) (lf 10805100558) (lf 7382581298)) (node (lf 1319069) (lf 114852675792886373586534460) (lf 1125974681821167624) (lf 1319069)) (node (lf 65424633258023) (lf 3244363) (lf 1098986069003108366) (lf 65424633258023)) (node (lf 181424653697099) (lf 7527046288075924013086) (lf 882795691616272420) (lf 181424653697099))) (node (node (lf 900812294652559497) (lf 2105561) (lf 141303619682342) (lf 945863681806843972)) (node (lf 1324087980348211239) (lf 3260675) (lf 1098968476816801804) (lf 1324087980348211239)) (node (lf 11585104751533025091634) (lf 3309935) (lf 137447141638158) (lf 11585104751533025091634)) (node (lf 52232104534031) (lf 9371873826633658515502) (lf 90167336058916) (lf 52232104534031))) (node (node (lf 9346855575561) (lf 68727060930637) (lf 134151224066156) (lf 7382859846)) (node (lf 7315234829) (lf 3424537) (lf 115455969345548) (lf 7315234829)) (node (lf 1548449) (lf 3383707) (lf 1098960780235423766) (lf 1548449)) (node (lf 1522266157846519826) (lf 9372081008709192351820) (lf 7919255590) (lf 1522266157846519826)))) (node (node (node (lf 4630585349) (lf 8120901717) (lf 10805133324) (lf 1126034055449444390)) (node (lf 10330573028833030774792) (lf 1684412239320891446) (lf 9224110701968642834440) (lf 1126034055449444460)) (node (lf 32439284441139) (lf 3326259) (lf 134148203528206) (lf 32439284441139)) (node (lf 14228750533) (lf 6346382606463792283672) (lf 90167201546276) (lf 14228750533))) (node (node (lf 40133315338245) (lf 14832804045) (lf 17247862798) (lf 107757106151492)) (node (lf 3020234789) (lf 115457138711704186097745982) (lf 945830695921139720) (lf 3020234789)) (node (lf 12752191671) (lf 3195219) (lf 7382548494) (lf 12752191671)) (node (lf 51132458688581) (lf 8855220876281263800364) (lf 882795694300626980) (lf 51132458688581))) (node (node (lf 42333143965709) (lf 9445732885817342951584) (lf 107762944655428) (lf 1126007667170312260)) (node (lf 1384489) (lf 3350935) (lf 7248068620) (lf 1384489)) (node (lf 16980091061) (lf 3211639) (lf 134148338384910) (lf 16980091061)) (node (lf 1704143) (lf 9371864822732938641460) (lf 945846088949710884) (lf 1704143))) (node (node (lf 5570224147) (lf 68726792233005) (lf 74769340923912) (lf 134148204118086)) (node (lf 12617883812) (lf 3309861) (lf 738672804676943886) (lf 12617883812)) (node (lf 1450145) (lf 6346364587667236257808) (lf 882787997585014806) (lf 1450145)) (node (lf 1744981) (lf 88519812939784) (lf 107759387836454) (lf 1744981)))) (node (node (node (lf 1006706695) (lf 1794139) (lf 17247862796) (lf 1098986069003108402)) (node (lf 119859250970780) (lf 13872528070710125068344) (lf 74774038757384) (lf 119859250970780)) (node (lf 1378133375436873746) (lf 3375425) (lf 7248166926) (lf 1378133375436873746)) (node (lf 1468220762355195910) (lf 6346391615862070296604) (lf 1125990074983694372) (lf 1468220762355195910))) (node (node (lf 79790579942186610048679940) (lf 14967070935) (lf 88520753250326) (lf 107760058941508)) (node (lf 3020201989) (lf 2105599) (lf 7247872012) (lf 3020201989)) (node (lf 3825655861) (lf 3342675) (lf 134148203823118) (lf 3825655861)) (node (lf 59928551710733) (lf 9371873825534146887724) (lf 945846087204782116) (lf 59928551710733))) (node (node (lf 9887797121270329483268) (lf 958533) (lf 115459526115398) (lf 9224471022924181962820)) (node (lf 3959808045) (lf 3547567) (lf 107757106135052) (lf 3959808045)) (node (lf 8523341883) (lf 3408249) (lf 738672806958759958) (lf 8523341883)) (node (lf 7583965257) (lf 9371909859828724056118) (lf 1125990074984267812) (lf 7583965257))) (node (node (lf 12080873624) (lf 1648386740299874350) (lf 1098953083653832712) (lf 115455969345610)) (node (lf 7449468967) (lf 3309863) (lf 90163309215758) (lf 7449468967)) (node (lf 1613893) (lf 7895909104260166680592) (lf 1098960780235685910) (lf 1613893)) (node (lf 14295916741) (lf 945844441561317384) (lf 7382548518) (lf 14295916741)))) (node (node (node (lf 1543626759) (lf 138003676356819) (lf 88520752545806) (lf 7382548530)) (node (lf 1318945) (lf 1702428837122097210) (lf 882780298453483528) (lf 1318945)) (node (lf 1098981675520925860) (lf 3293511) (lf 107757106135054) (lf 1098981675520925860)) (node (lf 12101460473106039078920) (lf 9371720694350722990108) (lf 90167335862308) (lf 12101460473106039078920))) (node (node (lf 110512261243017) (lf 2105567) (lf 141298250596388) (lf 107759522103364)) (node (lf 11544101029) (lf 3162371) (lf 90164919828492) (lf 11544101029)) (node (lf 8120639513) (lf 3408225) (lf 1098993765584617486) (lf 8120639513)) (node (lf 44535523139599) (lf 7600896323561772761134) (lf 90167872897060) (lf 44535523139599))) (node (node (lf 9961448981879765196806) (lf 136355549610152) (lf 115459526115402) (lf 137447141359686)) (node (lf 19998916654) (lf 3211535) (lf 115454224416780) (lf 19998916654)) (node (lf 1564849) (lf 3219847) (lf 9002749780780306956310) (lf 1564849)) (node (lf 1728595) (lf 8855365009061525962828) (lf 107756703334438) (lf 1728595))) (node (node (lf 47830836387863) (lf 68727597867093) (lf 738665109035188232) (lf 134148204118090)) (node (lf 12752126127) (lf 3244331) (lf 945846087204503566) (lf 12752126127)) (node (lf 5704851525) (lf 7527046280379342618640) (lf 1098960780235718678) (lf 5704851525)) (node (lf 65426781003847) (lf 10804641804) (lf 115455969345574) (lf 65426781003847))))) (node (node (node (node (lf 141838207991812) (lf 999917878962176150) (lf 10804936716) (lf 137447141638182)) (node (lf 963870386419859607) (lf 136355885252788) (lf 738665113061720072) (lf 9224471030620763357266)) (node (lf 7583703057) (lf 3227955) (lf 107756703236110) (lf 7583703057)) (node (lf 117111747322053) (lf 9371765723749927010320) (lf 90164651409444) (lf 117111747322053))) (node (node (lf 4765048839) (lf 8389369885) (lf 10805133326) (lf 134148203823154)) (node (lf 1319065) (lf 1153060609606779068) (lf 74774039052296) (lf 1319065)) (node (lf 65424633258007) (lf 3260747) (lf 107760058925070) (lf 65424633258007)) (node (lf 181425459003467) (lf 9371765736944066543656) (lf 882795691884707876) (lf 181425459003467))) (node (node (lf 15944059559941) (lf 1777825) (lf 10805100594) (lf 9224317900536851087428)) (node (lf 1324083581899038726) (lf 3293443) (lf 1125990074983677964) (lf 1324083581899038726)) (node (lf 4094124077) (lf 3342703) (lf 134148204118030) (lf 4094124077)) (node (lf 61028197556239) (lf 9372026949020989390894) (lf 1098968476817113124) (lf 61028197556239))) (node (node (lf 114361021759633) (lf 68727060930605) (lf 141303619682412) (lf 134148204101702)) (node (lf 103365905588388) (lf 3359007) (lf 134148204101644) (lf 103365905588388)) (node (lf 2105533) (lf 3441023) (lf 82468070113302) (lf 2105533)) (node (lf 14363033811) (lf 9372081028500401651824) (lf 107756837699622) (lf 14363033811)))) (node (node (node (lf 2483134469) (lf 8120901705) (lf 17247584268) (lf 107756837699634)) (node (lf 10268893321) (lf 1684415537855774774) (lf 74770146443272) (lf 10268893321)) (node (lf 32439284424723) (lf 3391797) (lf 107756703334414) (lf 32439284424723)) (node (lf 47834058006599) (lf 7526974227183351070744) (lf 90167335764004) (lf 47834058006599))) (node (node (lf 40134925950981) (lf 16980353229) (lf 17247879182) (lf 945863679390826564)) (node (lf 3557105701) (lf 2105473) (lf 1098953083654602760) (lf 3557105701)) (node (lf 104465954168982) (lf 3227987) (lf 134148203790350) (lf 104465954168982)) (node (lf 59928551710789) (lf 9371765739143089799212) (lf 882795694837497892) (lf 59928551710789))) (node (node (lf 42334217707533) (lf 958573) (lf 107762944933956) (lf 1098986069003452484)) (node (lf 22542605918217) (lf 3416479) (lf 7382286348) (lf 22542605918217)) (node (lf 12684992669) (lf 3252619) (lf 1126034055449444366) (lf 12684992669)) (node (lf 14899871951) (lf 9371846809433940754486) (lf 945846089083928612) (lf 14899871951))) (node (node (lf 5570453523) (lf 69826572574799) (lf 882780298318807048) (lf 137447141654598)) (node (lf 103365905588388) (lf 3211559) (lf 882787994900283406) (lf 103365905588388)) (node (lf 2105521) (lf 7526956208386795044880) (lf 9002893895968383074326) (lf 2105521)) (node (lf 12544308438262711230532) (lf 88519812956168) (lf 107759522054182) (lf 12544308438262711230532)))) (node (node (node (lf 1543577607) (lf 52232909905995) (lf 17247879180) (lf 4966629426)) (node (lf 1302559) (lf 2056315) (lf 74774172975112) (lf 1302559)) (node (lf 1482805) (lf 3211591) (lf 7382384654) (lf 1482805)) (node (lf 1468220762757849094) (lf 7526983236581629083676) (lf 882795691481907236) (lf 1468220762757849094))) (node (node (lf 79791760533807327459983364) (lf 106390194915959185433296928) (lf 88520753266710) (lf 1126007667170000964)) (node (lf 3557072901) (lf 2105597) (lf 134148203331596) (lf 3557072901)) (node (lf 3825639465) (lf 3391829) (lf 7919452174) (lf 3825639465)) (node (lf 120960239378628) (lf 9372026947921477763116) (lf 90167201808420) (lf 120960239378628))) (node (node (lf 25840603766799) (lf 958501) (lf 17247862854) (lf 115454224449606)) (node (lf 163831125229612) (lf 3178761) (lf 107759522054156) (lf 163831125229612)) (node (lf 4228243487) (lf 3424633) (lf 738672807227195414) (lf 4228243487)) (node (lf 14027432137) (lf 9372026953419035902006) (lf 1098968476817408036) (lf 14027432137))) (node (node (lf 14228357272) (lf 13577380161132188794928) (lf 74774709649416) (lf 1098993765584617546)) (node (lf 7449468943) (lf 3326247) (lf 882795691481792526) (lf 7449468943)) (node (lf 46734412161093) (lf 9371648630159615164432) (lf 82471291502614) (lf 46734412161093)) (node (lf 16443416787) (lf 141296371859464) (lf 134148203790374) (lf 16443416787)))) (node (node (node (lf 2617368583) (lf 16846119123) (lf 17247289358) (lf 134148203790386)) (node (lf 270367) (lf 139654890217690) (lf 882780301137838088) (lf 270367)) (node (lf 1499191) (lf 3342663) (lf 945863679390810126) (lf 1499191)) (node (lf 14564270277) (lf 7896026204447548293148) (lf 1098968476816916516) (lf 14564270277))) (node (node (lf 92369178460297) (lf 1826977) (lf 90170758889508) (lf 1098986069003157572)) (node (lf 12080971941) (lf 3195139) (lf 945846087204503564) (lf 12080971941)) (node (lf 1531963) (lf 3211631) (lf 115456640434190) (lf 1531963)) (node (lf 52232104534087) (lf 9371864819434403758126) (lf 1125990074983956516) (lf 52232104534087))) (node (node (lf 9961593097067841052678) (lf 8389533805) (lf 17247862858) (lf 115455969345606)) (node (lf 1417261) (lf 3244303) (lf 7919419404) (lf 1417261)) (node (lf 1564833) (lf 3277179) (lf 882787994900414486) (lf 1564833)) (node (lf 1522266157846528083) (lf 9298086866831360507980) (lf 115454224252966) (lf 1522266157846528083))) (node (node (lf 84023517546404981246148614) (lf 68727597867061) (lf 7231862342004387381256) (lf 1126034055449444426)) (node (lf 1556655) (lf 3260715) (lf 90167201529870) (lf 1556655)) (node (lf 4899512325) (lf 7600833256674315042832) (lf 9002956946363166375958) (lf 4899512325)) (node (lf 47834326425623) (lf 17247092748) (lf 115456103563302) (lf 47834326425623))))))
set_option maxRecDepth 524288 in
private def p11873 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9c01e4167869e0d0413a416181c2036a0a5c1ff004a05260cb80fd800e0c5c1ae82be81cf0d7436f4093855209d2033c35d067d00f636180ca805305bc0a5816101fa00a415d82490482103c0bb846101ee039c0dc845f077e03941d6826f075500a60a582b7056a05bc0b0817701fa052401e80e7030e019c0b580f700520f141e182990781019e15a8167076900f60a5816f02e20924033814902c203f40bb82b70122024c073803d030e059c0b58029033a03dc1de419d81aa0a6c1e14167849209040dc82bb07620ecc1d5827102cd061e1248241037205bc0a5816101fa071c0c3816702d603cc1d44187838e110a0bbc249047a073a0a5c14b085105ae20b80e508c5059e20b81b508c5052e073816f02c203f4217842d0492090420f81b907fe03d407281b5075100a620d8249048206e423481b50051052615b82b50542024c14f402980520aec15b83dd04de0ec413383de827b018c00386a905bd042e0858066827309cc0d283290689047609281430196046634a80d6820f075c114824c820b08e411d81b88143026410d80a105d5040e0fb81e8807b0924120816f02ce03ac0dc803c81df0bdc06440d185aa0baa01ec029007a0342073c16702de03aa068c2b502de059c20a80eb01a20ddc029838281a30134027839c81430b5419c408d86ca0b9a045c35d0699021617986af022101ce047808480d3034c05f403d85760adc15a803d07ce09a41dc403d85760ad4132826d076d00c60fc818c80530aec15a83e1056e0f9412f8029088200f40c68030807b00a4220803100520ae415a83e3056e0f9401e83cd04fe07e4233403d82d6059c08e403b83420622018c25908a100a615a82b907c60adc1f2827b006200a42254031856a00c408d83cc80630ae415a83e3056e0f9408b827f00620a142334031856a0adc1f282bb04be0f82014c16b02c21114235812d024a0aec15c82b7056a0abc1ed83d707b200ec1e781d5041e00f41c980a1027a00c41d7810304ce09dc1a582d105ca00a40464031856a0ae41ec803b056e0f6c0b78167006209fc1e580e705760ae405d825c80630ad415c83d9007a0e4c09e806905760f5c01d83cf041e075415b83db055e09241208467052a09941ac83d105a60c84014819d02ea06ea014c2b5007a0e4c01d83cf005200c419e8386807b00f415a82b907b200ec1e7820f056e0f6c157816f02ce022c03980710796052409c829506aa03bc16780ab023101ce01e82b505720f6415b807307b5022e034803d056a0aec1eb82b907b20adc1ed83af04ce119c039c27f00e20f2a034c03d056a0aec1eb82b900760f3c0ea82b707b60abc13c828500d20ebc0818267029609dc1a482cf06c20a941138073074101a615c82b7057600ec142825d02de059c045403d8076062c15b82b507b60f4c15d83d700760f3c1248241020a09940bb845080770ad406883d1007600a4124817102de01a401e838681a303440c384670492090408382b9056e0a0a0c3c2b505720f6415b83db0492090413e83d3020f061c0db40d1849209040db82b5056e0f6c06882b907b20abc0ba818707a609f41068225052a0d54167833703dd00f615a82bb07ae0adc1ed826502de059c20a804f01d60eba01dc2b505760f5c15b83db0492090401d826507a200f436081ba81a30ad415d83d7056e0f6c13383af05720f640b78167027604e41d383cb011702ec077403d856a0ae41ec83d3056e0f6c13e803d05060fe201ec2b5056e0f6c15d83d7007609941e88249048206840dd403b856a0ae41ec82bb07ae0adc1ed82af07ee068401d810706960b441ab81d3007a0f4c13e820d052900f615a82b907b20fdc0e981a105760f5c01d810706960b4417c8451011608441c9803d074e096406841d3827604f41d3803d0725022e1fb81a1056a0aec1eb803b020e0d2c168835705ca0fac15c83d9056e0f6c1578295052609fc10483cb01160d6a083c2b505760f5c1578249048209dc0e9810583760f4201dc105020e0e9c01d8386841301ec15a8245047a115c104820307a91b0615a82bb07ae0adc1ed818707a209940d083f686b701c41c9433d849205c40b780688663001c198834305890b5e1ad82d685ef0bdc3608194861f08640f14237846e0cf40f74119861e046236fc31703291b760a181148db70b441ab433d867a0d8c19b42e386ba0b8a08ec1f902391b663118627849e189a36bc5d9049e175236ac34305fd0cbe192832e8da7018c368c6cd06311b3e03182f10d9b0d3c16f42c1862e0b0419181a48d9703641e4c6a705f50f1e08d80c0877f0aec15b82b507920f1c13283be8d7f1afc0c9431d86760c72364c1a90d4b1a9406e430381e60372166c2cd06051b1e18082c9800e0b1e16482c68d3b1a740c946c5859a0bda361c2f7032e1b06166831e85bb0d7416e42ef85de032a35fc31d06760bd235ec1970d770c5c1ae832c864b0d3c19246b9824a0452199c33b06651ade1a183308d6b009c06446b386660cec18546b1803e03e406542ef85de0b04182811485b30d6c16c46af86860c22356c1a70d57001c19286a9869e0b0a353c693018d1a96180832986760ca2351c1c10d4306a434fc1970d3b1a64191469b8602037234cc35d062d0bf61a782fc8d2f032c34ac2fb0d270d7417746918382065a347c0270195) (ReplayFast.packedGroup 6 0x9c11341df83be03720f7c43104a210d20edc25504a211920b1c24f0869042e12c8251087d03b60f78114808700fc02181db021503a6074816301d90ade01081c302910ad600f801509250ac60ff81e0846b018436683190325084e1098235038e072430b42358c4a070c30e422b8456086a109c5170a2207042894029846a00a20f2c21903c900a6109802884ef048c035816b019105460a8821a820f039409c827701b100a60148106849b00a412642af8042064a06bc0c501ad0a9607280d880af016402b826e8523048c01182ee83bf077c031428f83320a360e18021050f1a740d24285824a00f213dc6a5034903c606680f084df0a940d241b983720bfa135c14303a109a60a780ea84cf03f40c942638032008c23c426183820692124c0f5037f070413041bb838e062607b826082bb01bc0ae417782ee0c9417e81c701ee09a406c41298d8e036a045c08b04a2093c0dd808b0266093c094818903e605ce0c5811b02e506ee133864e831319b410f81eb0a8e07ec1414173817e096c1434129849e09440d581b509d209ec26b40c581be0a12045c133011603142ff824f0d0604dc06680d3025212b209bc11b017d032e209841102e5031604581bf018a04cc128824f0c9e032c06680d3093e04a600c80c705e20bf412440cb826e184a062c1bf0266098c06580cd018a031c17a82f105e60ca417e81bb01b2037413581a50c3a070c0fe81890252055414740cb826606fc13180bd01be036417d86990d26032c09481250c3a07f4050818884c7007c013852c837f093c09985f503fa18240df8249849203620dfc2fb0d32028428541af8d8e03620aec125022103160378125018a0bc417982fd0d5e03641378110826f01bc0928136827706d40d784c8826f02fc05e811701be04440ae80d88117022c2ff80f30a7503c608b80be81170abc0fe82b10a1603c40c4808b04a2184a045c1fd02660a5c0928251049e193c09b808b065a098a045c0270d321a4c0458197037e04ea131c12500de009c0fe81e103ca07b410b8263022e04441828693011604ea131c0bf050e033414880c9051a06ec179418983fa0ad4127835305ea009c0fe82970a2e151c09281370312098c09d81ab037e069215ac31d06660a9c0cc818b03da084428b42b181e600841418251035617bc0c485e2855f17d4079852c843b008410e42ad80460322139c1fd054d078e0f681e2833f0764085413981ca0152099c25304a204e42d281330382098407a85848273093c09c8253026609cc13081c1087610f40cf85ba854b0ab419542738266094c09c80f504e6093c2c38591038207cc0d281e7064607ec34c82a5031509ce12781ab04f61642134c1a504d209ca09cc253026604e42da829f8382098407a858a84c30abc130826b04e60364166834683df1abc0f7421d83860872122c0db02ba044a099c25304a2093c09985ad0bae07cc11ec21f03d1083e0d5818c8277009c34780c901e20a3c146820f047a04ec1224267843e040a0adc21f03d504ce12981390b9d04c6099815b026108761338192833f07cc0c5818d03d2067c10e8106813f08c404f4295842a07ec0f5427b83e6063213cc1c105821a42131c323064e022c35786b704f60a320efc1d30601068e19881e0827304e40ef8253041a03d40d18251055e071c27b41a383be04e4129820d01ea06bc131826b04c2036417d830100ce0ccc13981a304f20792131c1af03fa1692106c2510b59077e14f8139852a094c10682b103be04e41808329034a070415a413981ea036407282630272070425d41df81ea06ac135826101b20bec18080670666077c13942b183fa0ac415b830106520ad40d242b781ea07f415880d904c604e415ac1c709f10ace0d0818a856307f40d5818d049e07e42dd42af834a04e41958263055b0b3406c420d84a616e412785d7041a07f41418500852b094c2c78587038207f41278591041a069419183270d321adc0cb82a5000a0a540f0420d835600c20c8c1c1032104de092806f054e03bc18d86af0d6e06ec088821103ca0a3c1468137042e08f41068245848a1b6c1b342ab81e6007c06542a98d2e0362153c02703290a960cc81a1032a006c23d427b852209ea150c1f903150a7e12982510b090a6e04780428533066414ac1ed03150a4e07980d883bf068c0c681ed03bd0a1606680bc850700840e1869f034906260c4818d033207b40ca86bb042109fe164830b022109f6012819484f701bc108811103da045c143427980de165a13bc239060109c608980db04df045c06f80c084db023c03b4267834a09960cc825f83560622073c0e70449028601080a084bb06d40d2424981be0f1a050c1c3032d027e04f80a0848b0acc14a424185620aaa11ec2b10559089e189822684770c4c186423986760b6a114c3630621001e15e8006844f0b2c0034225857e001a04cc09f0131026e04f809a821702a4085421b856e0a9a0e8c11502ba036a0e6c2530ce9056618a815882bb1b5418440ff83a208ec0e640fb81f6057407f40ef804e03ba108c06f03c1082601086a083df0b1400341d780ca01820eac6cf0195074e19d82e0839f0b0c00341bb86860d420dcc34306bd06760cb869905f5061e01386bf0d1d059e0b3831882ef0d3c1a041718d5606a20b7c0cb02d7001c16382f4807b)) (q (ReplayFast.packedGroup 6 0x466037811880671a6400d8033054d01fe129852080671a4c171807f00660ab20b2c1b504321ab20b1c2530a11057e07a852282b308342e8415784b218ba0a5c2150d4505060d082b300d2034c0a04145862203dc0f482fa828301c4022413f8036066c0e08266826b046c03c412f81e60a4c00f83c8825b006c00482c882570494064408f840604ac1604081811e020208ac25104aa12ba089c485049e1222085c1c30311041e0a182448203095434440fd863a0ca410e405f802a019402f82248093012403040eb84520512071c0f501b103460e381b1034902a603281b5020d029e06f82f6814b047c16240a383ea08f204ec06d0295026e35581a4812b07dc0f3408d828618da023c1f1008d01d603a859e81070504119814301320344120407d819e002c0b5407781c2003c0d7407584aa165a02cc2590c21015e0378112802f07d400b4053811e020a027c1f3002d013612885cc8097007c07981de802f005c0f34029831a062c0d5828e802f005c0144047802e0932020c1c3007f008407e82ae803b181c127860c802f00fc0b180a5014e005c025807703da089c19a804105620104026803f002e012c00e8343044e0cac02381ab019610aa020c04b002e00fc164830b014e029403a81170146010410a8095027e044c223404d807e005c025801d0686089c19a80a7014a01dc0f6816308ba0ac4229404b803a0d0c0af404780a60ff40238425002e00fc0b1812d048e08fc215820500da07fc113832b014a03ac213808d0096069c027804d0735014e01f816300a6102c023841100da07fc15b840c80a700740968247047e092c07581cb021604bc02c804b06860812025c1630216012c03e80a9014a0d22025c0a9014e012c0298056811b005c01f816300da0b24185830107d2028c0528215012a04fc04e842701d6085c08581ef01b604040ab809b01c610840468159022604d408a415f82c601b40358448825f0294107833d009e01341cc4041803a058c020806d025d010600b803f044e0102097c34308a9010619a801d014a029c1a181e308a9005e00e8041002d032e0e181a4808f0d0c00e403f803a00fc023800f001201041f84047807e0074201800b00820fb201fc01d02d205940b6815f068600fc20380cb008e00740c581ed02c610641088404808f057c0b4801d068605940b6803f0196058c2058199014a029c0db8076807f00fc00e834300120fd41f98163025a091c11f816902be04bc10383fb0402049c05480a5073e011c1c241b783da0b6a00bc01702c500760db801c80a7014c1b6405781520294053804b071a013c1b5401d81d60074226840903b6042c054844f036a0df402b842283b70074144410b82160d32025c0a5014e0e3c05480a70722012c1b7410b8152028c052810b072e012c1bd410b8152028c0528053009e0dc200ec0eb03b60f1c0854017802e00741f7434d8152028c05283a5072a01341bc428981ca113a107c0a9014a0e241d8804b074507be164869a83af075c0e74163825a058c09681ee82c7058c21c81f9041e0a221a5c02105910a261a5812d05110d2e096840101ca10d20b1c12d02c500ae01580c682d7009c0b582c286930dd41c080530715090e1218302825b05a4051815f014e04b40404343814a029c0fa807686830704143433f819e031a020c0a9014e0684020433d815202941bf805306e5024e0e380f701250a26144843285ef0a4c121c695055503ae0b2816d01d506de1258243036d0aee07982c284fb01ac13e4289886e0aec20e40bb81760a22134c01f05ee007c1644109821209a204dc15701350cee07a80c6867302cc0894043811e010a16ac0c1017a045c06682d481df07f407741e980ce024a014c18b031a00a40f441d78d9a075a0c2c06d03090cde128848486370944295430784a216da148c0f305210b96128866684fb008c172423b824a0aaa0f0c089010d057618d831f0d5e1b140ae83070d7106160c2802503fe09f40d1411983fa04640f0832d066a1a4c11d830702b90cc60698136860f045c08680bf058b033435a411983fa0b1435c40d78232045c0898305060e1a4c17e80d7018d046605f80c1019a037c08c80c6830b06140bf82da84fb05f413e432784a2181a190c25106410c9612a82590b3d0c8612a862a85e7049435842118402084409182f2862f09442fc431584aa140a189c2550bb10c4607b80dc85c3008c09182e081db050c07642e182860b82186c21902861b22184c2550a810b9e00f814305cd0bfe12882550b010be6128856285ef0bd406442f3865a0cd4349823b055a03c40ae40d181a20da2177c11b078e02fc06f80cd0d950bae07a80d9018a031a0b7c023024605ba167c01f059d0b9e363830285cb048c13f42cf85920b3a170c0f505dd08260e1820884fb009407e827c85bf0cac13042db84fa1aec15842d5810a032202fc2dd00bd0b4e01086d303250b460128550859f0c0414942cb8d9a018a163c6bd03c103be09280ee832b07f40ca42a38036066c0c9427d83fe09f20cbc1fd032d0a76151829c858b1acc0f042b180da0ac213bc02304ed0ad601082b48587009c0634151845e0542160c1c901f200f20f1c1e300ed00fe05480a701a600fa15fc0d301790af60fe82848577071c07b826e832307040c5818d033206ac16081908573) (ReplayFast.packedGroup 6 0x6ac079809b04d60124137402b805e173c0178487003601bc2e2858f02161404079826504d603f403082f50055042e01785c503861402074c31f06560872017c0e9005e042a0c5c1fd0321042e27a810b0b350626368806081d31664017c02f01d203d40c3c021004e13ca07ac1f5031a07bc0c540e9805e162427d80a30b96076c2e440518012075a017c0510b82162c0e080f5005e1564091824b030e0bd40cc832904be0692017c0510b82162c074807b00a2162c2e0848309fa09a407a8027038203f413282f506020d1415d82f3062209d4017808305a503a601d81ab013101460378189047a01440a6828704fd01460e0806f01d203fc07d82770216008407b858d09820eac1328051013108f62c485c3097a03a427d80ff01f6039411e4189831209c2143c1ff032109fe2a882490ab5062613b810b0312174a13bc4f3049213fa138c58901ea13ec0e482bd0b9109ae36682dd06320c8c10e426581360994133418980de07f40c48190805b00b4030426980de170414f85cc84bb07f4023424b81ea1a3a122c24f0b19053601382d0810b07240a64071810a01c2121c2530bf908fe0a1816c847701bc0954233828604f2095c01f025503c600f826901e209fa117c2530bf104f609180230279085e12a82590b8d084e12985e0841f095412c84c4841b09442ee41d58aca093c2b1416d803e05b20e5c1cb039b09541288678839718ec127863e838f0c5c2f441b584a217a20d9c5b10022131a0d4c2510b8505c62b582590aad05be12785ec82db03cc06b413f89ea004c287413d83a2037c16a40b18162124400484c8827308fc009816e8257049405382d481630034008846c810b000c0008125016202dc042812a82430bd418082ea821b0434290824f0a490436128830882130bfc08640eb864203aa03cc11b03ee042403c410f8ca6093c325410d8ade093c2b6410184a20402084c0bf02120302075c615049e1842071c0e304b209aa071c55d04aa154a03ac1d500e9036e1168242817b09740da82a500b604e205cc0b90b61010e02180bc81ab0c2c180814304e1033e128850680d301bc03440cb845e03aa025c0ab00950326006813e8173095c32a40b384b2094c2f640ad8b5a05142d7405783820af2005c00b019e01bc02b407d819e002c13b405780fa0b2417682f506020c2c35a80570166043406d40a580320b2418082f5019e038405280ad01b5015e05c80d500ad00f60e080f5007902b608680c8814b0384164827f05da01dc06180b88133009c130834104f20c8c0cc81fb0d260292025c0990466012a04cc2310097012c0658059013201bc05680a30a7d02be29e824f0a7102b6065804b00b2026403780ad0266028c29c40ad814614c204cc0ad0096032c02c8245004e0b2417a8071013200ec0d580af0a9102b6025820c813311dc067833b0a91012e0658059052e026402580ad0146073204cc0cb00b2038c04c80a30cc102660798297024a05b4129810f0132071c332410f8146195a071c01f00de085c16482f50476137a065c0cb00fd012e07981c3015a05b404c812101c6043c13d86c90396012a071c01f02e204f40e5809a819703cc02c82970196083c07181c302da0264092825909b102b6079806f0159038e10280cb81e6007c02c8297042e0384037806b01c6036417d830105ba1a4c194823b04b218d40e180cb0d1e06a403181b30242027a071c05900de038412c863902b607ec31e80e30c59083e12c84d4814b0a6c05280728373094c14340598496083c1098253004e01640dc828784ae18aa0eac25703a905260e0814884e7095c12c863e84d7095c2b74071844a1a4c09280710255093628c824f0a29092e1298622848f094c12b868080ff096403f424584a614ca121c31509ed04f600f80f30279090618385a48103072407c818705a6047c040423f89ee0044258405383f6025c029419d84a213fa0b5c5bb049e16da043c097010d038e01381c9033a038a056c0ad02d508f60e480f9075502b605682ce8467003c12984b4846302c405a812e840713ac101868a845b096412b85248453003c10b421b84ae094c333421781c20b3a108c0230ad106be00f82cf015a06ba103c259040d083e129861a841b094c295420784a618c2102c25909a5052e081814b012907b6092809883b303d40b641b983f20a840c6819903560a1a0a5c1fb029506460e082c703da06420a4c149052a05c20aec1b9053905461598151007504160d0829a81cf07ec0f240af85720b7a038c0af04fd01a60ae8119053209ca023c1a30532039a022c069056601c4069803b0342041402381d90089059e34881c102cd080e07982a483df06ac0cc834083ab096430a419781c209aa0a9c0f703dd05460d581ed034e0cbc187414d8042065a0a3c0cf0b61011e116804681d7054410d814d0181026600f80f305520aac12181d5028e0bd40a98329059206a40d282310442026404f82e900de03aa100c25104b217520f9c2510b3507c6128868c83d3050c035829083cf143c07985dc83c700840e4819d0621076e09281430485072e110809e836f07d40144081812e02020d7c0f30d4e08920c4c01b004e11ea026c04d0b51049e09181270b2505be00784b282bf05bc0af850682df03cc07b85ee82db01ac0b7405f8012017a0b4c06b05c1))) (q (q (ReplayFast.packedGroup 6 0x146a01ac01f026e03341e380df001600d4097805c806b04bc01a80470a9200e429b4035806a1472023c11902fa03ba019c03305c900f600580328073009c0e08121063a0ca401e8192806f18bc11d8634806b057c291851f00ae149a00fc00b039600d4086801f038603cc12782550c860af4325403580660b94319403384aa093c318401f821a005c128868100de02740bf8036802f193c0dd86488017002c0518017003e002c02585b30b6e04cc2de4017802e014c00f8038802f014c00f80170066049401a82ab02560bd4178800300de08e419482fd09ba02f432f4035810e14aa019c671049e19a200fc00b0096017c029801f0066002c025805f00a60932019c00b0096017c029801f0126002c025805f00a61b6200fc00b003e012c02f80af00d2011a00fc00b0096017c01d80f3001600cc01a81c301d2007c16681bb0116080a019c02700d200cc07e83010242080a02ec5310a72092429d40358cee093c33a403380de009c04f824f094e138401a803280a707e40b940478a9a093c2a1401781521962005c017001500e6036861a8067188c33c84a70cb215ec03781ff0065007e00f808500c209ac32f4031803e00642384029801e00a2005c00b015600c401c402980de050c04c400b80160684150805f008e014c0dc8257048e01bc02086788017017c04181f904a6025c0058539005219d2005c253001600a402e400b88e6002c28a40978c3614ac33581db0cd1020e02f81b90436020c005824680bb129c0058622808f094c02f4033824600cc182832d02220a04158403580de00240788035008d00e601c86750a72024c32f4039807600e404b80a50c46017429940a58126145423984b500de04b406a40978a56186c02ec14300de05b201cc67b0a8a024c33540318072017c018805c810f093c297405d812e029402e80ad010e01ac11940ad849e15fa052c0ad0076029204bc0bf012e02b4052c24f0a5e14d423a8519004e01bc05284b6817f093c29e40ad849e153a054c24f0cb500e601c805e813f19f432d84a909c603e404f40a58012059202ec24f0d0d00ee01d82bf033e050201cc03901e6007c018805d0c4e076c0a180d7049e01bc342403183f20a8409b80310236096c065828a810f093c314406d849e187a02ec039049e19fa01cc09300da00e430c812b0cc100e6049806d014a03cc10c808702560b9c0a180d508b6116401c832906660172043c09300da02940208086814b19cc0958620810f03cc043849a812703cc00f80e90d8a0b3406380c5052501b6049806d0c32076c330406d80da01bc0798567010e126c04bc0d30209021e04384d08127198c03786208113030405f80df019a04ba043c0090151020e041811280a7014c36b407580ea06ca032c00f0149002e00d800a80bf017c01584f880bf00ac04985b880bb01bc10c830d034e0c3c0f281c5037a088c1058181046d010610c8150807305741814037851a060c020403583f6047c010800705ae073c3668065006a063c01c803701860224043805c806b047c004800705ae019400a805f0186025c0f08034814300841518065031102760e180210331021627280650955020e12b80a080c70084037822505ba089c1a3831f039203dc0a98085013a09d404180628143094c257409f83920052047c08f04350266164812906160ce2049c5b3037616da047c04f040d0206009800f09a50146007805080eb004c00784da80cf050c0b0405384ae094c34640518d8e0582026c02b0b71012612c802a802b0054028403d82f20982015c02b02b20124029808101fe070401e802b009a03dc03a806701f604c41dd81270b06023c2d0407b83060a0a03ac21f03d607ec050831902ee16aa026c14d09da13d4035813902910126029814d010200f4015809901920124026807501ee02640e081b30286060c13d4053805600f4040807b00a6024c0ce806781ee008414b81c103ba056c0fd81e30d4609e4348816702aa06b40334093852e07040ee84f7004203dc10f81eb03f6078c35182790d22059c0aa822100cf0c6404f82ca80a7020401e802b0382024c0338187015a00440a580db00a60c4c0a184b8815b019c0c3807b038202b40a580db00a6050c1924067830e052c03340ad8a0a168c2ed81ed0b29024e2cb85b109ee050c0564067841e036c0d880d1051a0c8c0cd8067091a024c24540c98132052c192806b01c502662a985970b6205a42c24075829601d2040c1a9019101362768505027e05a4279403f8392051201ec03d0056056201ec02b009a00fc01580810aa6165c2c281ff024600f42d3408184a206142ad403f807e00ac026403f805600fc085818d0102160c04c81b109710206015803f021606340378251030e16340248099002205ec04084b080a7072407b81df00a6078a085c10b019206540c8802109f5065600884bc83231724113831f03fa06540be81a2819300ac2d3403f805600fc0ac40498382066201fc03f03220cdc02480c88333099c0bc809a832300ac01f818d89ee03dc0df85aa807f00ac2d385c1090200340cd84fb039200fc085c06f0b310126002810b00de11f425c804909e9042e24184bf09fa01260cd8065039203dc11a402f866e11fa015c02f005617140db8500805700bc2e7859d0b8a00ac03785010042070c261803b0b1e) (ReplayFast.packedGroup 6 0x17f40378043013a0042006c00304aa0284128800d00060cc424a400f801e0014121400f817e0044109800f04a6180400bc0630085004600c801f0032036c002801d009600cc00b80110cba00c40148656802f002c06f801d0066002c010806f00ca019c0a1819704b20c04028811f093a0ccc00b80e700e500860028156803f00dc2c3401d8996002c00c820509750066001806d0bce02b42f940118032035c00280190006017c0ab80330006017c00c806f04b2000c02f80570022146a00cc03b00be002c01b401581a604dc050401381820282002c019000a004c01580590032004c01580050425004e0018019000a17841068019000a000c00985e1009e005200cc0190bea000c047804c8033006400e8003011e16dc128802e803b013c06b40198032000c047816a803317cc00ac24f013d004e01985e2802308c40634005802201240088093000a004c0fd804300f60ada009c01102ea02540544011802200ac009803d0026010c0108011005600140af80770991004e008800b0056001405d80050a4e08a426c4011802200e400980a30006001400e80d5063a074c021834b002a04b42678021039203dc01682ae802b050c24b803f0931004e00184910bde0014021815f039200542644011802600442f98251014a179a009c0190046048c008800500260b24064830b0dba000c337804b0099004e00180130016020401740118032004400f80030056095c01280c50111009612c804b0171007e001802b0032048c0128005003e006400280410096013c00180748083012c0d780c90a95007e0a1804101d9004600880a1012e0044050801f049e02a402284948023024c00c8025000a013c0308025009e024c03580250126052c00884ce803f00640128005003e017402d8069009e0034035c14b0bdd01a6012804f00c30524067405b8006016a02ec019003e017400180a10032009412780a7000603d4300405d81a2016e03e802a803f022c049801f01b2085c00585a6803f0064027802b04b203a4061863c80330064045855704ae096400f857c8093000c024401f809e15aa00cc01900060be400c80030abe013c0ea4019803e012400c401f8032001400f8551007a157a00fc027003e012c0308143013202d405b8106803f002c2a940198ac20014001855504ae016c00f8259002d001600c800500f2000c0544019800a000c00c80cd01150066002807900060172002c019000a023c017c5870016169200cc25900bd0016046800501e6002c03f802a800b02340358019001600bc005800500960964034846f01c2032c250406b811a01ac005805f010e020c12c825701de08b40238652810700140818095010608540fd80e30412052c278408383ee040c048826c8033023402f801900960bc417e808301b9023602f82570142013c05940698106037417d8693011a03c4046808301ba0bec349801d058603bc0278201028e01a2078c4a50b7e006400e408d80060072041c143003a050c002800301de013c041825901d202340a5865081df000c05c825504b2176205cc003001602e2075c0330bb903a62d3804b0c81038e049803300d605c206fc25900ad036e005824081b3002c139401980320cfa06bc06d0bcd034604b80a0819f17bc1288600819b06dc021401d864e00742f840cb823a00ca064c1d90065031e1738032818b07a401940c382d200ca045c003011501960328032803b030c029801c8187181c12985948183093c30240bf84a6133205ec0ad0bc1010605a81d0803f012c00f85790aea013c02085728177009c038405b80e215da01ac035006500f6027803c80ab015406c805b0085029602780a4815f17f4056c24f00a60282055c24f0bf902a605080a784aa05ba052c24f0143182404fc0930c0606ec021409784ae0912049c093012d022e2fc81b50bf2014c04540978bf6093c2fc4093812608bc2c4409380a6071a045c24f0bf501b612885f2806b01bc01a404380da010c0b1805300bd0226086800b0a19010e0218508810f000c025805e810b006c12e4083805616fa036c0cf0a1101a600584a280c3002c2b8405d8be6093c2fb40578006169402586368027004c02f404783b600ca021c24f0a1900f612b82530c0500de12985f2806700cc12c800303e600ca01ac231035d00ce02c80030016165a00fc02704c5005e01382108007002c001801f00f203aa001c0370066000c00b800b0a52050c01a803909dd000e00580170112034c021805d0006018201bc047003e00f403c8017001600da01ec039006500de086810903d200f201ac06b027900ce01980350016005c00f8037021a002c0198017003e00dc02b81db021d00de0fb83c7026e040c01b80bb029e08aa019c01f00f2002c01980690016045412a8251021a070c07980a109cd01a600581ca80c3002c08b811b04fa042202ec05d0046048c11982d5014e14a202ec571047e13ba02bc655049e193201ec25503e100e60698042806f07dc09a4017802e00dc00f800b00f200ca01bc00b003e01e401e8632802f007c03c801f02b600dc005803502be07ec08681cb002e070c12782850c9500de08080390399007e01b801f008f002c12880eb0a2a046c0444037803e00d6005860f03ce009c17780ea803f002c00f8137019a0f1c06f8035006e04bc18d4037806e)) (q (ReplayFast.packedGroup 3 0x9c008400d84b20002004c0870005001e0198003801e0006008800700be000c01d8000800700140018053014202ac037801480030014003802b000600340578003000202b424a40018002000c004801700a6004a00bc003099e062c0454015800602f2006c005000600342ef848f010a1792006c003001a0ad4021400d8006014c050800d04ba005c305400d800a000c055400780be022c00680eb001a017c00185ed000e02c4001824f0029001e02f8003001a02a400185ed0022001400185eb00de006426480e502760b24003809b06020b6402a40198006006c1988490801b017c0018251012600342f080050006) (ReplayFast.packedGroup 1 0x6002c001800d000a0024003800f00020044038806f0c8e011c28f4011801a001400180010a4e00d4322400f8006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11873 : (runProg 5 (evenMask 217) (s11873,get4 s11873 0) p11873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h85 h89 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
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
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have good : Claims4 f s11873 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2205,(R Z6038 u70 70),(R (R (R Z7623 u83 83) u118 118) u119 119)⟩,⟨(R (R Z559 u67 67) u73 73),(R u50 Z2966 50),(R Z6798 u101 101),(R Z7824 u118 118)⟩,⟨(R u32 Z1203 32),Z3524,(R (R Z7091 u71 71) u119 119),(R u32 Z1203 32)⟩,⟨Z1730,Z4807,(R Z7389 u118 118),Z1730⟩⟩,⟨⟨(R u1 Z101 1),(R u48 Z2350 48),(R (R Z6126 u71 71) u89 89),(R (R Z7704 u89 89) u99 99)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z3153 u117 117) u121 121),(R Z6846 u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1371,Z3656,(R (R Z7132 u71 71) u118 118),Z1371⟩,⟨(R u116 Z1860 116),Z5137,(R (R Z7520 u89 89) u123 123),(R u116 Z1860 116)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u112 Z2479 112),(R Z6384 u118 118),(R Z7747 u101 101)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3320,(R (R Z6954 u70 70) u118 118),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u21 Z1477 21),Z3821,(R (R Z7164 u71 71) u118 118),(R u21 Z1477 21)⟩,⟨Z1989,Z5561,(R Z7539 u101 101),Z1989⟩⟩,⟨⟨(R Z323 u5 5),(R u50 Z2746 50),(R (R Z6616 u101 101) u119 119),(R (R Z7780 u99 99) u123 123)⟩,⟨(R u21 Z1101 21),Z3388,(R (R (R Z7011 u70 70) u101 101) u118 118),(R u21 Z1101 21)⟩,⟨(R u96 Z1647 96),Z3874,(R (R Z7323 u83 83) u99 99),(R u96 Z1647 96)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5813,(R (R (R Z7583 u83 83) u89 89) u118 118),(R (R Z2107 u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2240 u99 99) u123 123),(R Z6062 u70 70),(R (R Z7627 u83 83) u119 119)⟩,⟨Z565,(R (R Z2997 u114 114) u121 121),Z6803,(R (R Z7843 u118 118) u119 119)⟩,⟨(R u96 Z1238 96),Z3559,(R (R (R Z7102 u71 71) u83 83) u118 118),(R u96 Z1238 96)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z4868,(R (R Z7493 u83 83) u101 101),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z141,(R u112 Z2376 112),(R (R Z6140 u71 71) u101 101),(R Z7715 u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3222,(R Z6860 u101 101),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1378,Z3668,(R Z7136 u71 71),Z1378⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5422,Z7524,(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z259,(R u112 Z2484 112),(R Z6506 u89 89),(R Z7760 u118 118)⟩,⟨(R (R Z960 u17 17) u51 51),Z3326,(R (R Z6961 u70 70) u83 83),(R (R Z960 u17 17) u51 51)⟩,⟨(R u32 Z1532 32),Z3827,(R (R (R Z7168 u71 71) u119 119) u123 123),(R u32 Z1532 32)⟩,⟨Z1996,Z5586,(R (R Z7544 u101 101) u123 123),Z1996⟩⟩,⟨⟨(R Z405 u70 70),Z2750,(R Z6688 u118 118),(R (R (R Z7789 u99 99) u118 118) u123 123)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z3462,(R (R Z7031 u70 70) u119 119),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u96 Z1653 96),Z3886,(R Z7353 u99 99),(R u96 Z1653 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z5883 u71 71),(R (R Z7589 u83 83) u101 101),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u48 Z2261 48),(R Z6074 u70 70),(R (R Z7692 u89 89) u118 118)⟩,⟨(R u77 (R u69 Z653 69) 77),Z3052,(R Z6808 u83 83),(R u77 (R u69 Z653 69) 77)⟩,⟨(R (R Z1278 u17 17) u57 57),Z3591,(R (R (R Z7119 u71 71) u89 89) u99 99),(R (R Z1278 u17 17) u57 57)⟩,⟨(R (R Z1786 u33 33) u51 51),Z4957,(R Z7498 u83 83),(R (R Z1786 u33 33) u51 51)⟩⟩,⟨⟨Z159,(R u48 Z2405 48),Z6254,(R (R Z7736 u99 99) u118 118)⟩,⟨(R u50 Z899 50),(R u48 (R u32 Z3274 32) 48),(R (R Z6887 u70 70) u71 71),(R u50 Z899 50)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z3703,(R (R Z7145 u71 71) u101 101),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z1931,Z5473,Z7530,Z1931⟩⟩,⟨⟨Z266,(R u50 (R u49 Z2528 49) 50),(R Z6552 u118 118),(R Z7765 u119 119)⟩,⟨(R Z1015 u52 52),Z3333,(R (R (R Z6983 u70 70) u89 89) u99 99),(R Z1015 u52 52)⟩,⟨(R u96 Z1560 96),Z3855,(R Z7307 u83 83),(R u96 Z1560 96)⟩,⟨(R (R (R (R Z2029 u71 71) u99 99) u101 101) u119 119),Z5679,(R (R Z7557 u118 118) u119 119),(R (R (R (R Z2029 u71 71) u99 99) u101 101) u119 119)⟩⟩,⟨⟨(R u74 Z501 74),Z2796,(R (R Z6740 u71 71) u101 101),(R (R Z7794 u99 99) u123 123)⟩,⟨(R u21 Z1159 21),Z3501,(R (R Z7064 u71 71) u119 119),(R u21 Z1159 21)⟩,⟨(R u96 Z1657 96),Z4751,Z7361,(R u96 Z1657 96)⟩,⟨Z2164,Z5974,(R Z7596 u83 83),Z2164⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2312,(R (R Z6094 u70 70) u123 123),(R (R Z7698 u89 89) u99 99)⟩,⟨(R Z747 u13 13),Z3108,(R (R Z6816 u83 83) u123 123),(R Z747 u13 13)⟩,⟨(R Z1333 u10 10),Z3645,(R (R Z7125 u71 71) u89 89),(R Z1333 u10 10)⟩,⟨Z1818,Z5094,(R (R Z7514 u89 89) u101 101),Z1818⟩⟩,⟨⟨Z164,(R u112 Z2472 112),Z6282,(R Z7741 u101 101)⟩,⟨(R Z904 u17 17),(R u112 (R u96 Z3309 96) 112),(R (R Z6948 u70 70) u89 89),(R Z904 u17 17)⟩,⟨(R u32 Z1426 32),Z3741,(R (R Z7153 u71 71) u118 118),(R u32 Z1426 32)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),Z5508,(R (R Z7535 u99 99) u119 119),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩⟩,⟨⟨Z309,(R u50 (R u49 Z2532 49) 50),(R (R Z6593 u99 99) u123 123),(R (R (R Z7771 u99 99) u101 101) u118 118)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z3372,(R (R Z6999 u70 70) u123 123),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1642 32),Z3862,Z7313,(R u32 Z1642 32)⟩,⟨(R u112 Z2071 112),Z5706,Z7565,(R u112 Z2071 112)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z2946,(R Z6770 u99 99),(R (R Z7809 u101 101) u118 118)⟩,⟨Z1167,Z3510,(R (R Z7086 u71 71) u99 99),Z1167⟩,⟨(R u50 Z1724 50),Z4769,(R Z7369 u99 99),(R u50 Z1724 50)⟩,⟨(R u74 Z2182 74),Z6020,(R (R (R Z7607 u83 83) u101 101) u118 118),(R u74 Z2182 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2209,(R Z6046 u70 70),(R (R Z7624 u83 83) u118 118)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z2993 u114 114) u121 121),Z6799,(R Z7827 u119 119)⟩,⟨(R u32 Z1216 32),Z3525,(R Z7092 u71 71),(R u32 Z1216 32)⟩,⟨(R u50 Z1731 50),Z4812,(R (R Z7490 u83 83) u89 89),(R u50 Z1731 50)⟩⟩,⟨⟨(R u1 Z102 1),(R u48 Z2359 48),(R Z6130 u71 71),(R (R (R Z7707 u89 89) u101 101) u118 118)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3163,Z6847,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1374,Z3663,(R (R Z7133 u71 71) u119 119),Z1374⟩,⟨Z1873,Z5157,(R Z7521 u89 89),Z1873⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u112 Z2480 112),(R (R Z6436 u83 83) u119 119),(R Z7749 u118 118)⟩,⟨Z941,Z3321,(R (R Z6955 u70 70) u119 119),Z941⟩,⟨(R u21 Z1484 21),Z3823,(R (R (R Z7165 u71 71) u118 118) u123 123),(R u21 Z1484 21)⟩,⟨Z1990,Z5564,(R (R Z7541 u101 101) u118 118),Z1990⟩⟩,⟨⟨(R Z326 u5 5),(R u50 Z2747 50),(R (R Z6676 u118 118) u119 119),(R Z7781 u99 99)⟩,⟨(R u21 Z1103 21),Z3424,(R (R Z7013 u70 70) u101 101),(R u21 Z1103 21)⟩,⟨(R u96 Z1649 96),Z3875,(R (R Z7327 u83 83) u118 118),(R u96 Z1649 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5815,(R (R (R Z7584 u83 83) u89 89) u119 119),(R (R Z2108 u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u48 Z2243 48),(R (R Z6066 u70 70) u99 99),(R (R (R Z7628 u83 83) u119 119) u123 123)⟩,⟨Z590,(R Z2998 u114 114),(R Z6804 u123 123),(R (R (R Z7844 u118 118) u119 119) u123 123)⟩,⟨(R u96 Z1241 96),Z3560,(R (R (R Z7103 u71 71) u83 83) u119 119),(R u96 Z1241 96)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z4870,(R Z7494 u83 83),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z153,(R u112 Z2377 112),(R Z6142 u71 71),(R (R Z7724 u89 89) u118 118)⟩,⟨Z883,Z3234,(R Z6864 u118 118),Z883⟩,⟨Z1380,Z3670,(R (R (R Z7140 u71 71) u99 99) u118 118),Z1380⟩,⟨Z1924,Z5423,(R Z7526 u118 118),Z1924⟩⟩,⟨⟨Z261,(R u112 Z2485 112),(R Z6524 u89 89),(R (R Z7761 u118 118) u123 123)⟩,⟨(R (R Z962 u17 17) u51 51),Z3327,(R (R (R Z6962 u70 70) u83 83) u99 99),(R (R Z962 u17 17) u51 51)⟩,⟨(R u32 Z1534 32),Z3828,(R (R Z7169 u71 71) u119 119),(R u32 Z1534 32)⟩,⟨(R (R (R Z2025 u71 71) u99 99) u101 101),Z5597,(R Z7545 u101 101),(R (R (R Z2025 u71 71) u99 99) u101 101)⟩⟩,⟨⟨(R u1 Z420 1),(R u50 Z2753 50),(R Z6704 u123 123),(R (R Z7790 u99 99) u118 118)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z3467,(R (R (R Z7032 u70 70) u119 119) u123 123),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u96 Z1654 96),Z4733,(R Z7354 u101 101),(R u96 Z1654 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z5934 u118 118),(R Z7590 u83 83),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 Z2273 112),(R Z6076 u70 70),(R (R Z7693 u89 89) u119 119)⟩,⟨(R u77 (R u69 Z664 69) 77),(R Z3077 u52 52),(R (R Z6809 u83 83) u99 99),(R u77 (R u69 Z664 69) 77)⟩,⟨(R (R Z1279 u17 17) u57 57),Z3613,(R (R (R Z7120 u71 71) u89 89) u101 101),(R (R Z1279 u17 17) u57 57)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5001,(R (R Z7499 u83 83) u123 123),(R (R Z1788 u33 33) u51 51)⟩⟩,⟨⟨Z161,(R u48 Z2411 48),(R Z6262 u101 101),(R Z7738 u99 99)⟩,⟨(R u50 Z901 50),(R u48 (R u32 Z3283 32) 48),(R (R Z6891 u70 70) u71 71),(R u50 Z901 50)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z3704,(R (R (R Z7147 u71 71) u101 101) u118 118),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z1933,Z5484,(R (R Z7531 u99 99) u101 101),Z1933⟩⟩,⟨⟨Z267,(R u50 (R u49 Z2529 49) 50),(R (R Z6570 u99 99) u101 101),(R Z7766 u123 123)⟩,⟨(R u116 Z1031 116),Z3335,(R (R Z6992 u70 70) u99 99),(R u116 Z1031 116)⟩,⟨(R u32 Z1575 32),Z3856,Z7310,(R u32 Z1575 32)⟩,⟨(R u48 Z2044 48),Z5692,(R (R Z7559 u118 118) u123 123),(R u48 Z2044 48)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z2810 u51 51) u53 53),(R (R Z6743 u71 71) u118 118),(R (R Z7796 u99 99) u123 123)⟩,⟨(R u21 Z1160 21),Z3503,(R (R Z7082 u71 71) u83 83),(R u21 Z1160 21)⟩,⟨(R u96 Z1658 96),Z4760,(R Z7363 u99 99),(R u96 Z1658 96)⟩,⟨Z2170,(R Z5986 u89 89),(R (R (R Z7600 u83 83) u99 99) u118 118),Z2170⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2318 u13 13),(R Z6100 u70 70),(R (R (R Z7700 u89 89) u99 99) u118 118)⟩,⟨(R Z748 u13 13),Z3109,(R (R Z6830 u89 89) u99 99),(R Z748 u13 13)⟩,⟨(R u74 Z1353 74),Z3647,(R (R Z7128 u71 71) u99 99),(R u74 Z1353 74)⟩,⟨Z1822,Z5096,(R (R Z7517 u89 89) u118 118),Z1822⟩⟩,⟨⟨Z186,(R u112 Z2474 112),(R Z6366 u99 99),(R (R Z7743 u101 101) u118 118)⟩,⟨Z920,(R u112 (R u96 Z3310 96) 112),(R (R Z6950 u70 70) u99 99),Z920⟩,⟨(R u32 Z1431 32),Z3756,(R (R Z7154 u71 71) u119 119),(R u32 Z1431 32)⟩,⟨(R (R Z1976 u70 70) u118 118),Z5524,(R Z7536 u99 99),(R (R Z1976 u70 70) u118 118)⟩⟩,⟨⟨Z310,(R u116 Z2674 116),(R (R Z6595 u99 99) u123 123),(R (R Z7773 u99 99) u101 101)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z3378,(R Z7000 u70 70),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1644 96),Z3866,(R Z7315 u118 118),(R u96 Z1644 96)⟩,⟨(R u112 Z2074 112),Z5707,(R Z7566 u123 123),(R u112 Z2074 112)⟩⟩,⟨⟨Z512,(R u50 Z2957 50),(R Z6793 u83 83),(R (R Z7811 u101 101) u118 118)⟩,⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),Z3519,(R (R Z7087 u71 71) u101 101),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119)⟩,⟨Z1725,Z4775,(R (R Z7372 u101 101) u118 118),Z1725⟩,⟨Z2189,(R Z6022 u123 123),(R (R Z7609 u83 83) u101 101),Z2189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2237 u99 99),(R (R Z6050 u70 70) u83 83),(R (R (R Z7625 u83 83) u118 118) u123 123)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z2994 u114 114) u121 121),(R Z6801 u118 118),(R Z7830 u123 123)⟩,⟨(R u32 Z1219 32),Z3555,(R Z7094 u71 71),(R u32 Z1219 32)⟩,⟨(R u50 Z1732 50),Z4843,(R Z7491 u83 83),(R u50 Z1732 50)⟩⟩,⟨⟨(R u1 Z103 1),(R u48 Z2360 48),(R (R Z6134 u71 71) u99 99),(R (R (R Z7708 u89 89) u101 101) u119 119)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3184,(R Z6855 u99 99),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1375,Z3665,(R Z7134 u71 71),Z1375⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5213,(R Z7522 u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R Z193 u66 66),(R u112 Z2482 112),(R Z6440 u83 83),(R Z7752 u123 123)⟩,⟨(R (R Z958 u17 17) u51 51),Z3323,(R Z6956 u70 70),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1489 u13 13),Z3824,(R (R Z7166 u71 71) u118 118),(R Z1489 u13 13)⟩,⟨Z1992,Z5565,(R (R Z7542 u101 101) u119 119),Z1992⟩⟩,⟨⟨Z354,Z2748,(R Z6678 u118 118),(R (R (R Z7787 u99 99) u118 118) u119 119)⟩,⟨(R u21 Z1105 21),Z3434,(R (R Z7017 u70 70) u118 118),(R u21 Z1105 21)⟩,⟨(R u96 Z1650 96),Z3881,(R Z7329 u83 83),(R u96 Z1650 96)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5816,(R (R (R Z7586 u83 83) u89 89) u123 123),(R (R Z2109 u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u48 Z2254 48),(R (R Z6070 u70 70) u101 101),(R Z7631 u83 83)⟩,⟨(R Z591 u10 10),(R (R Z3023 u51 51) u57 57),Z6805,(R Z7847 u118 118)⟩,⟨Z1255,Z3561,(R (R Z7104 u71 71) u83 83),Z1255⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z4906,(R (R Z7496 u83 83) u118 118),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z154,(R u112 Z2385 112),(R (R Z6152 u71 71) u118 118),(R (R Z7733 u99 99) u101 101)⟩,⟨(R u50 Z896 50),Z3235,(R Z6865 u119 119),(R u50 Z896 50)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z3699,(R (R (R Z7141 u71 71) u99 99) u119 119),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z1929,Z5427,(R Z7527 u119 119),Z1929⟩⟩,⟨⟨Z262,(R u112 Z2487 112),(R Z6538 u101 101),(R Z7762 u118 118)⟩,⟨Z989,Z3328,(R (R (R Z6966 u70 70) u83 83) u118 118),Z989⟩,⟨(R u96 Z1558 96),Z3852,(R (R Z7170 u71 71) u123 123),(R u96 Z1558 96)⟩,⟨(R (R (R (R Z2026 u71 71) u99 99) u101 101) u119 119),Z5624,(R Z7547 u118 118),(R (R (R (R Z2026 u71 71) u99 99) u101 101) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),Z2754,(R (R Z6718 u70 70) u83 83),(R (R Z7791 u99 99) u119 119)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z3495,(R Z7054 u71 71),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u96 Z1655 96),Z4736,(R Z7357 u118 118),(R u96 Z1655 96)⟩,⟨Z2136,(R Z5954 u70 70),(R (R Z7592 u83 83) u118 118),Z2136⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2295,(R (R Z6084 u70 70) u118 118),(R Z7694 u89 89)⟩,⟨(R u77 (R Z667 u73 73) 77),(R Z3078 u52 52),(R (R Z6813 u83 83) u118 118),(R u77 (R Z667 u73 73) 77)⟩,⟨(R (R Z1280 u17 17) u57 57),Z3614,(R (R (R Z7123 u71 71) u89 89) u118 118),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5058,(R Z7500 u83 83),(R (R Z1789 u33 33) u51 51)⟩⟩,⟨⟨Z162,(R u112 Z2428 112),(R Z6274 u118 118),(R (R Z7739 u99 99) u123 123)⟩,⟨(R u50 Z902 50),(R u112 (R u96 Z3300 96) 112),(R (R (R Z6896 u70 70) u71 71) u118 118),(R u50 Z902 50)⟩,⟨(R u32 Z1414 32),Z3706,(R (R Z7149 u71 71) u101 101),(R u32 Z1414 32)⟩,⟨Z1934,Z5487,(R Z7532 u99 99),Z1934⟩⟩,⟨⟨(R Z270 u5 5),(R u50 (R u49 Z2530 49) 50),(R Z6574 u99 99),Z7767⟩,⟨(R u21 Z1044 21),Z3339,(R (R Z6993 u70 70) u101 101),(R u21 Z1044 21)⟩,⟨(R u32 Z1576 32),Z3859,(R Z7311 u99 99),(R u32 Z1576 32)⟩,⟨(R u48 Z2047 48),Z5697,(R Z7560 u118 118),(R u48 Z2047 48)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z2813 u51 51) u53 53),(R Z6745 u71 71),(R (R Z7798 u101 101) u118 118)⟩,⟨(R u21 Z1161 21),Z3505,(R (R Z7084 u71 71) u89 89),(R u21 Z1161 21)⟩,⟨Z1712,Z4762,(R Z7367 u99 99),Z1712⟩,⟨(R u74 Z2171 74),Z6002,(R (R (R Z7601 u83 83) u99 99) u119 119),(R u74 Z2171 74)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2333,(R Z6106 u71 71),(R (R (R Z7701 u89 89) u99 99) u119 119)⟩,⟨Z777,(R (R Z3130 u53 53) u57 57),(R Z6839 u99 99),Z777⟩,⟨(R Z1355 u89 89),Z3649,(R (R Z7129 u71 71) u101 101),(R Z1355 u89 89)⟩,⟨(R Z1844 u52 52),Z5101,(R (R Z7518 u89 89) u119 119),(R Z1844 u52 52)⟩⟩,⟨⟨Z187,(R u112 Z2475 112),(R Z6368 u99 99),(R (R Z7744 u101 101) u119 119)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3317,(R (R Z6951 u70 70) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1432 32),Z3759,(R Z7155 u71 71),(R u32 Z1432 32)⟩,⟨Z1981,Z5534,(R (R Z7537 u99 99) u123 123),Z1981⟩⟩,⟨⟨(R Z321 u5 5),(R u116 (R Z2680 u114 114) 116),(R Z6602 u101 101),(R (R Z7775 u99 99) u101 101)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z3384,(R (R Z7002 u70 70) u99 99),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1645 96),Z3868,Z7317,(R u96 Z1645 96)⟩,⟨Z2083,Z5792,(R (R Z7578 u83 83) u89 89),Z2083⟩⟩,⟨⟨Z519,Z2958,(R Z6795 u89 89),(R (R Z7812 u101 101) u119 119)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z3521,(R Z7088 u71 71),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R u50 Z1726 50),Z4804,(R Z7374 u101 101),(R u50 Z1726 50)⟩,⟨Z2203,(R (R Z6030 u70 70) u71 71),(R (R Z7613 u83 83) u118 118),Z2203⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2238 u123 123),(R (R Z6058 u70 70) u89 89),(R (R Z7626 u83 83) u118 118)⟩,⟨(R Z563 u67 67),(R (R Z2996 u114 114) u121 121),(R Z6802 u119 119),Z7831⟩,⟨(R u32 Z1221 32),Z3557,(R (R Z7097 u71 71) u83 83),(R u32 Z1221 32)⟩,⟨Z1749,Z4848,(R (R Z7492 u83 83) u99 99),Z1749⟩⟩,⟨⟨(R u1 Z104 1),(R u48 Z2364 48),(R (R Z6138 u71 71) u101 101),(R (R Z7709 u89 89) u101 101)⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z3208 u118 118),(R (R Z6858 u101 101) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1376,Z3666,(R (R Z7135 u71 71) u123 123),Z1376⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5362,(R Z7523 u101 101),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z258,(R u112 Z2483 112),(R (R Z6498 u89 89) u99 99),Z7753⟩,⟨(R (R Z959 u17 17) u51 51),Z3325,(R Z6958 u70 70),(R (R Z959 u17 17) u51 51)⟩,⟨(R u32 Z1521 32),Z3825,(R (R Z7167 u71 71) u119 119),(R u32 Z1521 32)⟩,⟨Z1993,Z5583,(R Z7543 u101 101),Z1993⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z2749,(R Z6680 u118 118),(R (R Z7788 u99 99) u118 118)⟩,⟨(R (R Z1143 u85 85) u118 118),Z3460,(R (R Z7028 u70 70) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u96 Z1651 96),Z3883,(R (R Z7344 u89 89) u99 99),(R u96 Z1651 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5871,(R (R Z7588 u83 83) u99 99),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u48 Z2259 48),(R (R Z6072 u70 70) u101 101),(R (R Z7688 u89 89) u99 99)⟩,⟨(R u74 Z593 74),(R (R Z3025 u51 51) u57 57),(R (R Z6807 u83 83) u89 89),(R u74 Z593 74)⟩,⟨Z1266,Z3564,(R (R Z7118 u71 71) u89 89),Z1266⟩,⟨Z1770,Z4912,(R (R Z7497 u83 83) u119 119),Z1770⟩⟩,⟨⟨Z157,(R u112 Z2388 112),(R (R Z6156 u71 71) u119 119),(R Z7734 u99 99)⟩,⟨(R u50 Z898 50),Z3264,(R Z6875 u118 118),(R u50 Z898 50)⟩,⟨(R (R Z1409 u89 89) u123 123),Z3701,(R (R Z7142 u71 71) u99 99),(R (R Z1409 u89 89) u123 123)⟩,⟨Z1930,Z5453,(R Z7529 u123 123),Z1930⟩⟩,⟨⟨Z263,(R u50 (R u49 Z2527 49) 50),(R Z6550 u118 118),(R Z7763 u119 119)⟩,⟨Z992,Z3331,(R (R (R Z6967 u70 70) u83 83) u119 119),Z992⟩,⟨(R u96 Z1559 96),Z3854,(R Z7171 u71 71),(R u96 Z1559 96)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),Z5671,(R Z7548 u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),Z2795,(R Z6721 u70 70),(R (R Z7793 u99 99) u119 119)⟩,⟨(R (R Z1147 u70 70) u118 118),Z3500,(R Z7058 u71 71),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u96 Z1656 96),Z4742,Z7359,(R u96 Z1656 96)⟩,⟨(R Z2162 u10 10),(R Z5958 u71 71),(R (R Z7593 u83 83) u119 119),(R Z2162 u10 10)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2306,(R (R Z6088 u70 70) u119 119),(R (R (R Z7697 u89 89) u99 99) u101 101)⟩,⟨Z724,Z3105,(R (R Z6814 u83 83) u119 119),Z724⟩,⟨Z1307,Z3644,(R (R (R Z7124 u71 71) u89 89) u119 119),Z1307⟩,⟨(R (R Z1791 u33 33) u51 51),Z5064,(R Z7512 u89 89),(R (R Z1791 u33 33) u51 51)⟩⟩,⟨⟨Z163,(R u48 Z2471 48),(R Z6278 u119 119),(R Z7740 u99 99)⟩,⟨(R u50 Z903 50),(R u112 (R u96 Z3306 96) 112),(R (R Z6898 u70 70) u71 71),(R u50 Z903 50)⟩,⟨(R u32 Z1424 32),Z3708,(R (R (R Z7150 u71 71) u101 101) u123 123),(R u32 Z1424 32)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5505,(R (R Z7534 u99 99) u118 118),(R (R Z1971 u101 101) u118 118)⟩⟩,⟨⟨Z308,(R u50 (R u49 Z2531 49) 50),(R (R Z6584 u99 99) u118 118),(R (R Z7769 u99 99) u101 101)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z3351,(R (R Z6997 u70 70) u119 119),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u32 Z1580 32),Z3860,(R Z7312 u101 101),(R u32 Z1580 32)⟩,⟨(R u112 Z2067 112),Z5704,(R Z7561 u119 119),(R u112 Z2067 112)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z2866 u52 52),(R (R Z6746 u71 71) u123 123),(R Z7800 u101 101)⟩,⟨(R u21 Z1164 21),Z3506,(R Z7085 u71 71),(R u21 Z1164 21)⟩,⟨Z1723,Z4767,(R (R Z7368 u99 99) u123 123),Z1723⟩,⟨(R u74 Z2172 74),(R Z6012 u118 118),(R (R Z7602 u83 83) u99 99),(R u74 Z2172 74)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u77 Z2340 77),(R (R Z6120 u71 71) u83 83),(R (R Z7702 u89 89) u99 99)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z3152 u117 117) u121 121),(R Z6844 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1360,Z3651,(R Z7130 u71 71),Z1360⟩,⟨(R u116 Z1858 116),Z5132,(R Z7519 u89 89),(R u116 Z1858 116)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u112 Z2476 112),(R Z6382 u118 118),(R Z7745 u101 101)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3319,(R Z6952 u70 70),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1466,Z3820,(R (R Z7156 u71 71) u123 123),Z1466⟩,⟨Z1988,Z5558,(R Z7538 u99 99),Z1988⟩⟩,⟨⟨(R Z322 u5 5),(R u50 Z2745 50),(R (R Z6612 u101 101) u118 118),(R (R Z7777 u99 99) u118 118)⟩,⟨Z1095,Z3385,(R (R (R Z7007 u70 70) u99 99) u123 123),Z1095⟩,⟨(R u96 Z1646 96),Z3870,(R Z7322 u83 83),(R u96 Z1646 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5794,(R (R Z7581 u83 83) u89 89),(R (R Z2104 u33 33) u57 57)⟩⟩,⟨⟨Z536,Z2959,Z6796,(R Z7816 u101 101)⟩,⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),Z3522,(R (R Z7090 u71 71) u118 118),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,⟨(R u50 Z1728 50),Z4805,Z7380,(R u50 Z1728 50)⟩,⟨Z2204,(R (R Z6032 u70 70) u71 71),(R (R Z7614 u83 83) u119 119),Z2204⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11873 ok11873)
