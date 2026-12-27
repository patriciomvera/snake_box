import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s35846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 945863679390810138) (lf 57349)) (node (lf 125906229502117) (lf 8855274910680699322396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463588810756) (lf 738678859104550926) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054815) (lf 9076689871766028861448) (lf 6376054815) (lf 6376054815))) (node (node (lf 900812294652502148) (lf 3408201) (lf 129753378816036) (lf 900812294652502148)) (node (lf 8707709976289488437388) (lf 9372026940224896368670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 891802896977936420) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 9224119711366920847372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837191354318991) (lf 3506557) (lf 9224281861844227407922) (lf 927837191354318991)) (node (lf 65424633258007) (lf 9372062977818008420398) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505580115) (lf 108862456578118) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 7231862345302922264590) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14563877015) (lf 7526974227183351070744) (lf 9224471024023693590598) (lf 14563877015)) (node (lf 8389107741) (lf 9372026971011221946454) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 5534662808028219293704) (lf 5973286937) (lf 5973286937)) (node (lf 9298289549712696230074) (lf 738672809643114518) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1122437) (lf 3326235) (lf 115456103563290) (lf 1122437)) (node (lf 26940786663461) (lf 6715371534432717832222) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839069255) (lf 141296774529038) (lf 5839069255) (lf 5839069255)) (node (lf 729169) (lf 9224479997138087886856) (lf 729169) (lf 729169))) (node (node (lf 15944059559941) (lf 3293523) (lf 882796793812254758) (lf 15944059559941)) (node (lf 11879702701) (lf 7600842279266732589100) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 1157532867514368038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 8707754992490189996044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6493974569610265067656) (lf 981897981551394894) (lf 7748524331441874059332) (lf 6493974569610265067656)) (node (lf 135801968320663) (lf 9371864823832450269238) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 1157560357721391178) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 7453286324582622838798) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10404369013426366930954) (lf 7896017195049270280216) (lf 9224471026222716846154) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 725162012505718792) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 7231799291609604079624) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345131228) (lf 7748515298953851863062) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617434119) (lf 3457321) (lf 91270471270436) (lf 2617434119)) (node (lf 12550791341) (lf 7896017198347805163550) (lf 12550791341) (lf 12550791341)) (node (lf 12101460473106039078920) (lf 10805755926) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105561) (lf 7305586270103599759372) (lf 2105561) (lf 2105561))) (node (node (lf 95117487743109) (lf 3178861) (lf 945847188595556390) (lf 95117487743109)) (node (lf 133602945179827) (lf 9372026947921477763116) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 1125991177113255974) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 9396142092) (lf 8523735087) (lf 8523735087))) (node (node (lf 116560313417860) (lf 8043483056850111528976) (lf 13154238532) (lf 116560313417860)) (node (lf 12416639145) (lf 9150566947541339553850) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 2105454) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050111280234678) (lf 8707773007988211138574) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 34636696870927) (lf 6715326497336932417564) (lf 135255768875116) (lf 34636696870927)) (node (lf 516153) (lf 1125988426656464904) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 7305649318299359805448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 9224281846451064619030) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926082057) (lf 3506487) (lf 9224254832549881741348) (lf 40134926082057)) (node (lf 59927477723173) (lf 9150422816960100646942) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410416455883) (lf 115459526115354) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 7231862344203410636812) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 3408249) (lf 7748515314347014651954) (lf 43432789794823)) (node (lf 134702591025331) (lf 8855355985369596788782) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436416017) (lf 13154656324) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 7305586271203111387150) (lf 16846315731) (lf 16846315731))) (node (node (lf 10256777044239291965446) (lf 7896026197850478526480) (lf 9224281872839343685702) (lf 10256777044239291965446)) (node (lf 12685107379) (lf 8855419052257054507084) (lf 12685107379) (lf 12685107379)) (node (lf 135804116164759) (lf 1157562559563251828) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702428837122097210) (lf 1098956382189502478) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270353) (lf 9297933718055750565916) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 17248124940) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 7231925392399170682888) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 90167335747610) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 1107993268392067098) (lf 1138821)) (node (lf 1026919682362613892) (lf 7527172387765978988572) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 112713432342661) (lf 882794047180668942) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 8707809033486695284744) (lf 17114587355) (lf 17114587355))) (node (node (lf 1812045835) (lf 3539273) (lf 137449960325156) (lf 1812045835)) (node (lf 12819226791) (lf 9297942731852075089960) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 11007172644) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441600868396) (lf 9076599801972504543244) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 26939175854093) (lf 3441023) (lf 9076743938051301589042) (lf 26939175854093)) (node (lf 101717107957927) (lf 9371765743541136310324) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605361377491) (lf 1157559257941311558) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461525) (lf 90169483231246) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 17044376608779) (lf 6641539518842936737816) (lf 9076743951245441122378) (lf 17044376608779)) (node (lf 16980091067) (lf 9372081016405773746266) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 6567680476157833232392) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019261) (lf 7453232285785140805654) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 901146) (lf 11074117765)) (node (lf 10920724719606218129416) (lf 6862963501421172195358) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 47834057990151) (lf 1157560353694859278) (lf 47834057990151) (lf 47834057990151)) (node (lf 663585) (lf 6124958620587021942796) (lf 663585) (lf 663585))) (node (node (lf 42334217707533) (lf 3539285) (lf 108862791794726) (lf 42334217707533)) (node (lf 11879686313) (lf 9371765739143089799212) (lf 11879686313) (lf 11879686313)) (node (lf 8707854107422429315212) (lf 909818394999078950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 111060070252556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674638256168252833928) (lf 5756068777307456864272) (lf 9076689904751377694788) (lf 7674638256168252833928)) (node (lf 9076626847213796245654) (lf 9371927874227233570870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 17248698450) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672243) (lf 7748515294555805351950) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 51129237069837) (lf 9150404799263056248856) (lf 134154512400466) (lf 51129237069837)) (node (lf 8523341855) (lf 891801246032773128) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 8707538817509052563464) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 9224254824853300346902) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13745036271623) (lf 3522861) (lf 7305712384087305895972) (lf 13745036271623)) (node (lf 15772115117) (lf 7896026205547059920926) (lf 15772115117) (lf 15772115117)) (node (lf 114912455614601) (lf 1107967980363235350) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445732885817342951584) (lf 9224047653772882788364) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552835717) (lf 3285391) (lf 129753513033766) (lf 112711552835717)) (node (lf 1089973376620331187) (lf 9150395804158429397038) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 999913480378728646) (lf 891810593559330866) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13577380161132188794928) (lf 1062926485256241164) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 30238650343447) (lf 6862900443329807499280) (lf 1062957271581818948) (lf 30238650343447)) (node (lf 12416622745) (lf 9372026955618059157562) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 17248993398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 9224281842053018107918) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882882575) (lf 7822131141761518780444) (lf 16778215534) (lf 52228882882575)) (node (lf 466993) (lf 88520081489932) (lf 466993) (lf 466993)) (node (lf 1126020867820241098) (lf 738665113061720072) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105585) (lf 9076743922658138800150) (lf 2105585) (lf 2105585)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 9076689887159191650340) (lf 79791760605869319544422404)) (node (lf 15906250925) (lf 7896107270340352737310) (lf 15906250925) (lf 15906250925)) (node (lf 8043708269824413548682) (lf 129753177489434) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909383) (lf 90169349013516) (lf 909383) (lf 909383))) (node (node (lf 81605370723237347941498886) (lf 3506553) (lf 9076680887656518287410) (lf 81605370723237347941498886)) (node (lf 12148170917) (lf 9150539919346505515054) (lf 12148170917) (lf 12148170917)) (node (lf 16174948559) (lf 1157559257807093828) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 675618016813301774) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 7600959357463881646096) (lf 9076743949046417866822) (lf 118209782210711)) (node (lf 138001528610995) (lf 9372026965513663807564) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002144061571270) (lf 6051162634893771505672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067229371) (lf 9224470993237368012814) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319057) (lf 9371729701549977747484) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 141296640311308) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 7305793433487435923464) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 11140382746) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1089541) (lf 3424537) (lf 13288128538) (lf 1089541)) (node (lf 3691307015) (lf 8043735265026314502172) (lf 3691307015) (lf 3691307015)) (node (lf 125907840311429) (lf 1157536164438687758) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 9127706632) (lf 14967038111) (lf 14967038111))) (node (node (lf 5033385995) (lf 3260747) (lf 7231925408891845099558) (lf 5033385995)) (node (lf 855780697969049742) (lf 9371765736944066543656) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 112713566560397) (lf 1098968479837356068) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 107761535320076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 878304192388087836) (lf 134152364916786) (lf 44531361882121)) (node (lf 105015642841255) (lf 9371864822732938641460) (lf 105015642841255) (lf 105015642841255)) (node (lf 1089990970819895490) (lf 13557309514) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9298276040563618513076) (lf 7231871352502177021966) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50029725442059) (lf 7895918115857467949080) (lf 135253487173706) (lf 50029725442059)) (node (lf 12684992669) (lf 9372081032898448162936) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 7748272096877392019464) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 9076545764274534137878) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 134148204118042) (lf 13221798021)) (node (lf 97318121824393) (lf 6715398556030482104350) (lf 97318121824393) (lf 97318121824393)) (node (lf 963883583378350274) (lf 738678859641421846) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827025) (lf 7748272099076415275020) (lf 1827025) (lf 1827025))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 7748542329347709157414) (lf 81000833945388945089052676)) (node (lf 16174686377) (lf 8043699245025388494892) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556295) (lf 11141390374) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007367613317292) (lf 9224281840953506480140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295441541) (lf 6862873421732043227152) (lf 909834884250943556) (lf 14295441541)) (node (lf 8120639543) (lf 8043681238323460374586) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 141301337931858) (lf 16443449557) (lf 16443449557)) (node (lf 136905775308983) (lf 9224254820455253835790) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12684861581) (lf 7896107267041817853976) (lf 9003074072938827055186) (lf 12684861581)) (node (lf 17114325179) (lf 10805641224) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 9224047651573859532808) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711701987074490430) (lf 8707754997987748134934) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40134925950983) (lf 3277107) (lf 8707664933691781955620) (lf 40134925950983)) (node (lf 15772115083) (lf 9371765731446508404766) (lf 15772115083) (lf 15772115083)) (node (lf 972888033719779464) (lf 90170758299674) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990891) (lf 891789696731136012) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 137450094542886) (lf 7527046280383705464964)) (node (lf 1482805) (lf 8855256906177794457646) (lf 1482805) (lf 1482805)) (node (lf 999913480378695822) (lf 1157554858552557618) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011597390000) (lf 1107962482066833420) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47832447000599) (lf 8043492064049366286352) (lf 1126007667170328644) (lf 47832447000599)) (node (lf 16711622809) (lf 9371873840927309676616) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748119) (lf 1157559260491448428) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 9076743918260092289038) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999887088878010510) (lf 9150296715071022415900) (lf 1099008059236008044) (lf 999887088878010510)) (node (lf 1564857) (lf 747686058225090572) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 7231871349203642138632) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 134150485868566) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370117) (lf 3522881) (lf 9002920925262728740900) (lf 110511187370117)) (node (lf 12684992653) (lf 8043735266125826129950) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 141303619682330) (lf 1679437) (lf 1679437)) (node (lf 581671) (lf 9224110704167666089996) (lf 581671) (lf 581671))) (node (node (lf 96217938927759) (lf 3244411) (lf 108863597101106) (lf 96217938927759)) (node (lf 16443187381) (lf 9371909855430677545006) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 909835981346619425) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 882783596853805070) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419859607) (lf 9371927853336512643088) (lf 134153707094086) (lf 963870386419859607)) (node (lf 4094124085) (lf 8855419053356566134862) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 7305541231908302716936) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791611) (lf 10066542614) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1315079681179164676) (lf 7896026204447548293148) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1630403) (lf 1107974028415385612) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 9002893888271801679880) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 891810587452260378) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 2483134469) (lf 3195163) (lf 1126008766681628698) (lf 2483134469)) (node (lf 11678318759) (lf 9298140883638609985564) (lf 11678318759) (lf 11678318759)) (node (lf 8412670170696942895236) (lf 17248141326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778333) (lf 1062924286232985608) (lf 778333) (lf 778333))) (node (node (lf 1171595) (lf 3162451) (lf 9076599816266155704358) (lf 1171595)) (node (lf 7583703085) (lf 9298239969427482083368) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 1157562554194542628) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 9224254819355742208012) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849055752) (lf 1144021519950659638) (lf 9076861031641613434930) (lf 82209907429036952849055752)) (node (lf 135801968418967) (lf 9371783759039157452854) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995625029) (lf 111061479833674) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040562678857908) (lf 747675610851360782) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50031738740763) (lf 7527028270378879615000) (lf 1098989367538335818) (lf 50031738740763)) (node (lf 4228341815) (lf 137449759055994) (lf 4228341815) (lf 4228341815)) (node (lf 9150562459341049888920) (lf 9224011622776840503304) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067245757) (lf 97866601611286) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 7231871364596804927524) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 8855220868584682405918) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 1157522970835828758) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 9076437672385918910476) (lf 1810641) (lf 1810641))) (node (node (lf 112709673787531) (lf 3473761) (lf 9076707902657212792870) (lf 112709673787531)) (node (lf 168228903354419) (lf 9371873825534146887724) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232104501263) (lf 1098969579348983846) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574799) (lf 9002956940865608237068) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 98966516727940) (lf 5829873768000938803216) (lf 945863681269973060) (lf 98966516727940)) (node (lf 3825541145) (lf 9371873833230728282170) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1126015366369067090) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822294) (lf 8707754993589701623822) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1302559) (lf 9372026936926361485336) (lf 1126015363751723090) (lf 1302559)) (node (lf 12819226783) (lf 141296371875848) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 9127018504) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 111060741341206) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134925950981) (lf 3424565) (lf 7453367401470543560740) (lf 40134925950981)) (node (lf 128655344107658) (lf 7822257243650597011486) (lf 128655344107658) (lf 128655344107658)) (node (lf 12175256455500821782538) (lf 141299189956634) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16443613413) (lf 1098955282677186572) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3277173) (lf 9224471006431507546150) (lf 1171471)) (node (lf 64325524299813) (lf 8043618181331607306286) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 1157560356110778418) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 6051207674188580175886) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832446984199) (lf 7379481334988652527632) (lf 8707773038774536716358) (lf 47832446984199)) (node (lf 34638576115739) (lf 9372081006510169096264) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068499) (lf 135250735710318) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 134149948997646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 8043537106642709839900) (lf 1126035154961088622) (lf 1318945)) (node (lf 1548473) (lf 909815644810723340) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 747672312316477448) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 1107967979624972310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 3260741) (lf 8707809048879858073636) (lf 110512261243017)) (node (lf 130304007577765) (lf 8855419026968287068190) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 747687708901818404) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 91268860657676) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198828687) (lf 3375485) (lf 111062620389426) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 9150666020136072118318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 13288611910) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 78072707760142) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107210760) (lf 5829873772398985314328) (lf 1098987168515080262) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 9372026966613175435342) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 630578722004631560) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134042) (lf 7305649325995941199894) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 125905692598437) (lf 7527109337371195686940) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 725162012908371982) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 7748524298456525225992) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 1107983372787269658) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 13153894426) (lf 90117)) (node (lf 125905692565637) (lf 9150422815860589019164) (lf 125905692565637) (lf 125905692565637)) (node (lf 1459212463857246212) (lf 747686058359308302) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523603999) (lf 7748542312855034740744) (lf 8523603999) (lf 8523603999))) (node (node (lf 900812294652559497) (lf 3424585) (lf 11006754852) (lf 900812294652559497)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 909817295487451172) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930605) (lf 7231925394598193938444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354310794) (lf 3539325) (lf 115460666966066) (lf 927837191354310794)) (node (lf 65424633159703) (lf 9372080992216517935150) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505596499) (lf 108860309094470) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641205973) (lf 7305649321597894688782) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416393353) (lf 7895909108658213191704) (lf 9224480031222948347974) (lf 12416393353)) (node (lf 12685107381) (lf 9372081014206750490710) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 639585915622244360) (lf 8120901657) (lf 8120901657)) (node (lf 9372076526007534436538) (lf 9076536757075279380502) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 1098993765584617498) (lf 11074084997)) (node (lf 22542605918217) (lf 6862945487022662680606) (lf 22542605918217) (lf 22542605918217)) (node (lf 47833655336967) (lf 1098966829294845966) (lf 47833655336967) (lf 47833655336967)) (node (lf 1056857) (lf 5534662810227242549260) (lf 1056857) (lf 1056857))) (node (node (lf 42332338626565) (lf 3342675) (lf 9002893904764476096550) (lf 42332338626565)) (node (lf 11879702697) (lf 8855220876281263800364) (lf 11879702697) (lf 11879702697)) (node (lf 8117504253868195217548) (lf 891803990382395425) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 891789699415851020) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674566190327676371080) (lf 1144031966183538774) (lf 108864805060676) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 9371900852629469298742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368595) (lf 1126010968322555978) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 7748434229762512535566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10404369013426501148682) (lf 7379517368183718068248) (lf 9224480033421971603530) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 88519813054472) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905947) (lf 7305586267904576503816) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345131196) (lf 107762206408726) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764917767) (lf 3522857) (lf 747687705479266340) (lf 4764917767)) (node (lf 11745468555) (lf 8043591150937750011934) (lf 11745468555) (lf 11745468555)) (node (lf 114912455614661) (lf 17248206870) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 7453160222693544607756) (lf 1777825) (lf 1777825))) (node (node (lf 95118293082253) (lf 3244397) (lf 9002956955159259398182) (lf 95118293082253)) (node (lf 133603213615283) (lf 9372080991117006307372) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609439695047) (lf 1157562554328760358) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826438094895) (lf 134149814779916) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519273092) (lf 6198817656675055681552) (lf 134153572876356) (lf 954862087519273092)) (node (lf 12416639129) (lf 9298140900131284402234) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 16375881844) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 909805197436993550) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52228882915343) (lf 6862900449926877265948) (lf 137454792163436) (lf 52228882915343)) (node (lf 516145) (lf 725157614727577612) (lf 516145) (lf 516145)) (node (lf 999920078253867210) (lf 7453223270889304653832) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105599) (lf 115458787917846) (lf 2105599) (lf 2105599)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 7453376408669798318116) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 9297996769550045495326) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813212455051) (lf 141301337702426) (lf 113813212455051) (lf 113813212455051)) (node (lf 15369543845) (lf 7305649320498383061004) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3424633) (lf 107764085456946) (lf 43433863667727)) (node (lf 103915996995749) (lf 9371864819434403758126) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965201) (lf 13154394180) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 7453160223793056235534) (lf 16846315699) (lf 16846315699))) (node (node (lf 100615985504407) (lf 9371765723749927010320) (lf 115462009143366) (lf 100615985504407)) (node (lf 138001394393267) (lf 9298140910026889052236) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804653068487) (lf 1157562559697469558) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936633724986) (lf 1107963581578461198) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319071) (lf 6862972507520915324956) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 1062938032141598732) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 97865662087176) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 1107975676205760538) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1126007667169984538) (lf 1597573)) (node (lf 1026919682631049348) (lf 8043681221830785957916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377215173) (lf 891801246435426318) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 945830695921139720) (lf 14967070879) (lf 14967070879))) (node (node (lf 5033271307) (lf 3162443) (lf 9224434976534976888868) (lf 5033271307)) (node (lf 11745419407) (lf 7379517376979811090472) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 17248321572) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639371844329504812) (lf 7305793435686459179020) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 44531361898509) (lf 3506559) (lf 9224317890641246437426) (lf 44531361898509)) (node (lf 135802102669491) (lf 8043618184630142189620) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929206034056162730178) (lf 1107994370789785670) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461493) (lf 738668411596603406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 32437673631771) (lf 6862900447727854010392) (lf 129755928952906) (lf 32437673631771)) (node (lf 12685058221) (lf 9298276037806919712880) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 7231763262812585050120) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 7748380190965030502422) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 16375513114) (lf 13221601413)) (node (lf 97318121824421) (lf 7527046288075924013086) (lf 97318121824421) (lf 97318121824421)) (node (lf 5839052807) (lf 1125988427059118094) (lf 5839052807) (lf 5839052807)) (node (lf 106390194915959185433296928) (lf 7231763265011608305676) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 42333143932933) (lf 3359063) (lf 891803993067012134) (lf 42333143932933)) (node (lf 11879686289) (lf 8043618180232095678508) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 1157536166049300518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 909804097925365772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147990681) (lf 5829855753602429288464) (lf 9224263857341322543172) (lf 12147990681)) (node (lf 9076653869361651826838) (lf 9372026953419035902006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1157554860700041298) (lf 14295916741) (lf 14295916741)) (node (lf 136905775538359) (lf 107761669537806) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164998020239958042) (lf 9371765728147973521432) (lf 135254024044626) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 909815644542287880) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 675614718278418440) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243729007) (lf 7453376400973216923670) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 22541129293831) (lf 3162419) (lf 7453286336677250744356) (lf 22541129293831)) (node (lf 15772000395) (lf 8043600158137004769310) (lf 15772000395) (lf 15772000395)) (node (lf 972891882211819716) (lf 1157560354231730198) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1925349) (lf 738667307118837772) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3408241) (lf 11140972582) (lf 112711552966797)) (node (lf 133053122248883) (lf 9297969756748374245422) (lf 133053122248883) (lf 133053122248883)) (node (lf 8191291231262545068174) (lf 909824992068845618) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663525072) (lf 9003074034455920082956) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 47830836387863) (lf 7379409277394614468624) (lf 9224434994127162933316) (lf 47830836387863)) (node (lf 16711622837) (lf 9150503904843137646664) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 16778535034) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259286072) (lf 115458251046926) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 52231030431767) (lf 7895918118056491204636) (lf 135256305746036) (lf 52231030431767)) (node (lf 1056825) (lf 141296639623180) (lf 1056825) (lf 1056825)) (node (lf 1126021967331868874) (lf 9076536749378697986056) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162371) (lf 9224317875248083648534) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454789) (lf 3440961) (lf 7748542328248197529636) (lf 92918464454789)) (node (lf 12684992677) (lf 8043681222930297585694) (lf 12684992677) (lf 12684992677)) (node (lf 8634004080183119200394) (lf 10805428250) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909351) (lf 738667312084975628) (lf 909351) (lf 909351))) (node (node (lf 81605370723245044522893318) (lf 3539321) (lf 9224254840246463135794) (lf 81605370723245044522893318)) (node (lf 134702322573477) (lf 9298113871936450363438) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448465) (lf 1157560357318737988) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 738668406630465550) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100066162573463) (lf 7600977371862391160848) (lf 9224317901636362715206) (lf 100066162573463)) (node (lf 16845889723) (lf 9298276018015710412876) (lf 16845889723) (lf 16845889723)) (node (lf 8191327264458147414166) (lf 6124949611188743929864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067163835) (lf 9224480000436622770190) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 1098966829160628236) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 7453367386077380771848) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 91266847391770) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 872488965) (lf 3473689) (lf 108859033698330) (lf 872488965)) (node (lf 10846928735012546469894) (lf 8043744272225569259548) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8412670172896167502018) (lf 945844441963970574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587343) (lf 134149546344456) (lf 17114587343) (lf 17114587343))) (node (node (lf 9597722763) (lf 3293515) (lf 97867675353126) (lf 9597722763)) (node (lf 3288719377) (lf 8043618178033072422952) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629963) (lf 1157559255659610148) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 882782500161093644) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398537) (lf 981891931620196380) (lf 135251876560946) (lf 44533509398537)) (node (lf 105015642841239) (lf 9372026952319524274228) (lf 105015642841239) (lf 105015642841239)) (node (lf 1089990970954113218) (lf 17248632906) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618382004) (lf 7305658328797149446158) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50031738724379) (lf 8043492068447412797464) (lf 137452510462026) (lf 50031738724379)) (node (lf 16980091053) (lf 88520082333708) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 78074452492296) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 9224119716864478986262) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 135247849963546) (lf 1006706695)) (node (lf 101716168335497) (lf 6862972508620426952734) (lf 101716168335497) (lf 101716168335497)) (node (lf 113263121064130) (lf 747686058896179222) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105567) (lf 78074720927756) (lf 2105567) (lf 2105567))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 111061815083046) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 17248337958) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751535) (lf 115458116829196) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295670937) (lf 7526956208386795044880) (lf 9076707919149887209540) (lf 14295670937)) (node (lf 3825639465) (lf 8043699252721969889338) (lf 3825639465) (lf 3825639465)) (node (lf 14832804037) (lf 1157559258746617938) (lf 14832804037) (lf 14832804037)) (node (lf 140204310421719) (lf 7453376396575170412558) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14832345229) (lf 8043699234030272217112) (lf 9224435001823744327762) (lf 14832345229)) (node (lf 12819292335) (lf 17248092168) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 738665108095582216) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118619870) (lf 891795196973989910) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 13745036271621) (lf 3309875) (lf 801730901007810596) (lf 13745036271621)) (node (lf 102266259734666) (lf 7379535385880762466334) (lf 102266259734666) (lf 102266259734666)) (node (lf 972891882211819656) (lf 91270269943834) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925315) (lf 945832893064888332) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582794) (lf 3506545) (lf 9076861025044543668262) (lf 7527046286980976582794)) (node (lf 31339638579237) (lf 9150404811357684154414) (lf 31339638579237) (lf 31339638579237)) (node (lf 999912930287337614) (lf 97867340300338) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 1125976880844750860) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 6715371526736136437776) (lf 9224480030123436720196) (lf 30238650327047)) (node (lf 1531963) (lf 9371927884122838220872) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1157560360003092588) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 9224317870850037137422) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 999903581619609750) (lf 9297870667660967264284) (lf 1108015258624966764) (lf 999903581619609750)) (node (lf 1564849) (lf 801729253753634828) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 7453232278088559411208) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 135249997512726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261111941) (lf 3547567) (lf 9076707901557701165092) (lf 110512261111941)) (node (lf 15906349229) (lf 8043744273325080887326) (lf 15906349229) (lf 15906349229)) (node (lf 44535388921925) (lf 135250735710234) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846266603) (lf 6567788564747913576460) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198713999) (lf 3277179) (lf 891810590136778802) (lf 113811198713999)) (node (lf 12685058213) (lf 8855419035764380090414) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 909835985037639750) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 891790796242763790) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 117659959279767) (lf 9372026932528314974224) (lf 135253218738246) (lf 117659959279767)) (node (lf 4094124077) (lf 9298140911126400680014) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 7453115184498247565320) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 82470754271254) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1315079681447600132) (lf 8043600157037493141532) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1663171) (lf 1157560353560641548) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 9076680864566774104072) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 11945787418) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 4630618117) (lf 3244315) (lf 13556596762) (lf 4630618117)) (node (lf 12215189671) (lf 9371927859933582409756) (lf 12215189671) (lf 12215189671)) (node (lf 8412670172895966150788) (lf 1062938032275816462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778329) (lf 1098953083654619144) (lf 778329) (lf 778329))) (node (node (lf 13624270987) (lf 3195219) (lf 7453367402570055188518) (lf 13624270987)) (node (lf 3288670225) (lf 9372026945722454507560) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629957) (lf 801732003941990438) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 7453376395475658784780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 981891933633462330) (lf 1098976173398802482) (lf 79724190736521)) (node (lf 105015642742935) (lf 7896107283534492270646) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 141300801060938) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 9002758783581515202574) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707979) (lf 7895963151853741735960) (lf 1107996566927294538) (lf 50031738707979)) (node (lf 4228341807) (lf 725156514947497992) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 6051207670890045292552) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 801723204426416150) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 7305658340891777351716) (lf 1543626759)) (node (lf 828759099802173604) (lf 6715425577628246376478) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 40136939708425) (lf 882794047717539862) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 6051207673089068548108) (lf 2105565) (lf 2105565))) (node (node (lf 95118293049483) (lf 3490145) (lf 9224281855247157641254) (lf 95118293049483)) (node (lf 168229171789875) (lf 8855419034664868462636) (lf 168229171789875) (lf 168229171789875)) (node (lf 61028197523471) (lf 1157559255793827878) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 9076743917160580661260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116558702772356) (lf 6198808649475800924176) (lf 9076743947946906239044) (lf 116558702772356)) (node (lf 8120639529) (lf 8043735281518988918842) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 1157562557281550418) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144050661371822262) (lf 891790798927478798) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 17044242358287) (lf 9372080980121890029592) (lf 9224471030620763357266) (lf 17044242358287)) (node (lf 17114325167) (lf 1157559253780561928) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 74774172876808) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 909809595483504662) (lf 1056895) (lf 1056895)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 107763145932836) (lf 22541666230281)) (node (lf 128655344124042) (lf 7896044219945569435678) (lf 128655344124042) (lf 128655344124042)) (node (lf 1486230763086635018) (lf 107762944606234) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15906676933) (lf 1107962482066145292) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3309941) (lf 9224480013630762303526) (lf 25840603766799)) (node (lf 11363716799950966136882) (lf 8855274920576303972398) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965261) (lf 1157562555134066738) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 6124994650483552600078) (lf 16846348531) (lf 16846348531))) (node (node (lf 10256632915856673923078) (lf 8043564121643404345360) (lf 909835983762571334) (lf 10256632915856673923078)) (node (lf 67624193450011) (lf 8855365009061525962828) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976631447) (lf 141304022384750) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979451) (lf 135249460641806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 6862963500321660567580) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 945844441829752844) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 9002758780282980319240) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 1125982378402889750) (lf 3326211) (lf 3326211)))) (node (node (node (lf 756688309946753156) (lf 3293509) (lf 945846089083928612) (lf 756688309946753156)) (node (lf 103915460010125) (lf 9150566932148176764958) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 1157516374705487908) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056427) (lf 8707610877302113878028) (lf 2056427) (lf 2056427))) (node (node (lf 783713206245908618) (lf 3391869) (lf 909824988646293554) (lf 783713206245908618)) (node (lf 1499191) (lf 9298239972726016966702) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 17248600134) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 1098956382188814350) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573028833030774792) (lf 6198808653873847435288) (lf 1107994367904038982) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 9372081009808703979598) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 9002641686692668473352) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 7453223278585886048278) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125906229469349) (lf 7600896313666168111132) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463857270853) (lf 1157507577135939598) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 108860778528776) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 1125997771565187098) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 1062957271447273498) (lf 90119)) (node (lf 810742502202318980) (lf 9297996768450533867548) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 801729253887852558) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 111059801817096) (lf 14967070935) (lf 14967070935))) (node (node (lf 1138699) (lf 3457353) (lf 134151425392676) (lf 1138699)) (node (lf 61026049777679) (lf 7822203205952626606120) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1157536165915082788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 97865930522636) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 3359103) (lf 8707809056576439468082) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 7600878312461798129716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410953392339) (lf 1098987168514752545) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 7453223274187839537166) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563877001) (lf 8043483061248158040088) (lf 115462277578826) (lf 14563877001)) (node (lf 12685107373) (lf 9298239996915272777818) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 6051171642093026263048) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 9224110709665224228886) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 1108000964973576218) (lf 13221568645)) (node (lf 26940786647049) (lf 7895963155152276619294) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528711) (lf 1157559254183215118) (lf 4899528711) (lf 4899528711)) (node (lf 729121) (lf 639588114645499916) (lf 729121) (lf 729121))) (node (node (lf 24740957921293) (lf 3391829) (lf 9076680881059448520742) (lf 24740957921293)) (node (lf 11879702673) (lf 9297942734051098345516) (lf 11879702673) (lf 11879702673)) (node (lf 8707800064226900869260) (lf 891803996489564198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 9002902897670079692812) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850316) (lf 1144046259834699888) (lf 8707755023276515573828) (lf 7674638256168252850316)) (node (lf 9076653869361651925158) (lf 8855401025763917086774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785989) (lf 1157562556744679498) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 97866064740366) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 7896026202248525037592) (lf 129756465823826) (lf 1286173)) (node (lf 4228243487) (lf 738678858701897736) (lf 4228243487) (lf 4228243487)) (node (lf 52232909840411) (lf 7748308125674411048968) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513900345000124) (lf 882787997719232534) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 9076545771971115532324) (lf 4765048839)) (node (lf 15772016813) (lf 6863008537417445982238) (lf 15772016813) (lf 15772016813)) (node (lf 119310502125765) (lf 1098966829831716886) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 7748308127873434304524) (lf 2105553) (lf 2105553))) (node (node (lf 112710479126669) (lf 3309933) (lf 9076743931454231822374) (lf 112710479126669)) (node (lf 133603213631667) (lf 7822230230848925761582) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 882803394304573490) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 135249326424076) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 6346391609265000529936) (lf 135253084520516) (lf 1237015)) (node (lf 16711622839) (lf 9371927876426256826426) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907479) (lf 17248977012) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393785) (lf 9002920913168100835342) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 52231030431771) (lf 7526983236581629083676) (lf 16375513198) (lf 52231030431771)) (node (lf 499769) (lf 1157503178955145228) (lf 499769) (lf 499769)) (node (lf 1126021967399051474) (lf 7748371176069194350600) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105597) (lf 8707809041183276679190) (lf 2105597) (lf 2105597)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 108862657576996) (lf 79791760533807327459983364)) (node (lf 11068532865974057410572) (lf 9371783745845017919518) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120410282221707) (lf 1318938) (lf 120410282221707) (lf 120410282221707)) (node (lf 1099008066820014244) (lf 7453223273088327909388) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 8707746006181656166450) (lf 81604190059559036492267526)) (node (lf 12685058227) (lf 8043708253324154880046) (lf 12685058227) (lf 12685058227)) (node (lf 14027448525) (lf 17248583748) (lf 14027448525) (lf 14027448525)) (node (lf 16309182643) (lf 7748308128972945932302) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 8043618164838932889616) (lf 8707809067571555745862) (lf 118208171548823)) (node (lf 16845873339) (lf 9150666036628746534988) (lf 16845873339) (lf 16845873339)) (node (lf 122609976533143) (lf 5239505895649074839560) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140467) (lf 1125977980356378638) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319069) (lf 8043564128240474112028) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 1157554856002420748) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 801715507845021704) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 909818389160312858) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3293463) (lf 909835981346619418) (lf 1597579)) (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1157533965415399438) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 9076743914961557405704) (lf 14967038159) (lf 14967038159))) (node (node (lf 1812062219) (lf 3195211) (lf 1107975676206366756) (lf 1812062219)) (node (lf 12819226767) (lf 7600878305864728363048) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849541) (lf 1062939682818326564) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441399271468) (lf 7453367388276404027404) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 26939175854089) (lf 3539327) (lf 129754318340146) (lf 26939175854089)) (node (lf 101717107859607) (lf 7822320306140008218676) (lf 101717107859607) (lf 101717107859607)) (node (lf 981902380739748034) (lf 945866983227408458) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664330421) (lf 9076536752677232869390) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 7379409281792660979736) (lf 13556891722) (lf 50029859676187)) (node (lf 12685058205) (lf 9372063014101892137072) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 7305550239107557474312) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 91269531746326) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1351813) (lf 3408159) (lf 16509747226) (lf 1351813)) (node (lf 101716168335525) (lf 8043555122140730982430) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027664488512367419398) (lf 1157562552718147598) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827037) (lf 7305550241306580729868) (lf 1827037) (lf 1827037))) (node (node (lf 42334217805837) (lf 3424599) (lf 9002902911963730853926) (lf 42334217805837)) (node (lf 16174686381) (lf 7527172396562072010796) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 945847192018108454) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 9002920912068589207564) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295474329) (lf 6198790635077291409424) (lf 7748542345840383574084) (lf 14295474329)) (node (lf 9076653868811560468630) (lf 9372062982216054931510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416787) (lf 115456103563297) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672215) (lf 882783599672721422) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736280076) (lf 8043618169236979400728) (lf 137453047332946) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 945844441561317384) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 9002686722688942260232) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663423) (lf 7748524306153106620438) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 40133315338247) (lf 3195187) (lf 7748434241857140441124) (lf 40133315338247)) (node (lf 12550791307) (lf 8855256897381701435422) (lf 12550791307) (lf 12550791307)) (node (lf 7969930299079227113608) (lf 1125988427595989014) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990885) (lf 747674506507796492) (lf 1990885) (lf 1990885))) (node (node (lf 6346382602072256233604) (lf 3441009) (lf 134151559610406) (lf 6346382602072256233604)) (node (lf 133053390684339) (lf 9371756733043346669614) (lf 133053390684339) (lf 133053390684339)) (node (lf 936862535504150670) (lf 11946696754) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140753663525040) (lf 9076861010750892507148) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 30238247673863) (lf 7526983229984559317008) (lf 1098986069003452484) (lf 30238247673863)) (node (lf 12416524441) (lf 9371864833728054919240) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 17249026170) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710125068344) (lf 8707809036785230168078) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 137455329034356) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 738678858970333196) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 9224110701968642834440) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 129752439291926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499205) (lf 3473729) (lf 111061680865316) (lf 110510650499205)) (node (lf 11611185293) (lf 8043699237328807100446) (lf 11611185293) (lf 11611185293)) (node (lf 8634058123378647646346) (lf 17247879194) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974919) (lf 9002749775282748817420) (lf 974919) (lf 974919))) (node (node (lf 87420906365067) (lf 3187075) (lf 7453376416366379712562) (lf 87420906365067)) (node (lf 16443154611) (lf 9371900848231422787630) (lf 16443154611) (lf 16443154611)) (node (lf 14027432137) (lf 1126007669787672644) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 747675606019424270) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117658348617879) (lf 9371864802941729341456) (lf 129755660517446) (lf 117658348617879)) (node (lf 16845856947) (lf 9372062994310682837068) (lf 16845856947) (lf 16845856947)) (node (lf 9076798002144061571222) (lf 6567671468958578475016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067032763) (lf 891795194289274902) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 29140078370853) (lf 8043591149838238384156) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 1157559254048997388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 107761266884616) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 1107976775717404698) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 2483101701) (lf 3490073) (lf 1098987168514752538) (lf 2483101701)) (node (lf 100617059377319) (lf 8855419025868775440412) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 1157540562485264398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 135249057988616) (lf 14966972575) (lf 14966972575))) (node (node (lf 1155211) (lf 3342667) (lf 8707664934791293583398) (lf 1155211)) (node (lf 3288703017) (lf 9371864816135868874792) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849485) (lf 1107975679092113444) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127639725) (lf 9002893890470824935436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82209907429036952849072140) (lf 878304192522305566) (lf 137450899849266) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 9372080995515052818484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 1062960573539254346) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 7748380186566983991310) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 32437673615371) (lf 8855148807692109463576) (lf 1062960570116702282) (lf 32437673615371)) (node (lf 16980091037) (lf 111061479989322) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 639585921259388936) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 7231925400095752077334) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 1108019656671526938) (lf 1543577607)) (node (lf 97318121808009) (lf 7379481342685233922078) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661167575234) (lf 1157516373765963798) (lf 117661167575234) (lf 117661167575234)) (node (lf 1826977) (lf 8707502790911056789516) (lf 1826977) (lf 1826977))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 909818391576526886) (lf 81000834017453136196747268)) (node (lf 32439284441139) (lf 9371864818334892130348) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 1157554857747251238) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584211023) (lf 8707809035685718540300) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295670941) (lf 7895891089861657165840) (lf 9224281871739832057924) (lf 14295670941)) (node (lf 3825639449) (lf 8043708259921224646714) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 1108000967859552338) (lf 16443416773) (lf 16443416773)) (node (lf 135805995245751) (lf 7748524301755060109326) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14832607389) (lf 8855401009271242670104) (lf 1098993765584846930) (lf 14832607389)) (node (lf 12819292319) (lf 1062938031873163272) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 747672307484540936) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118423230) (lf 9002902903167637831702) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 40133315338245) (lf 3326259) (lf 9076599815166644076580) (lf 40133315338245)) (node (lf 128655344124076) (lf 7527109338470707314718) (lf 128655344124076) (lf 128655344124076)) (node (lf 972891882211803272) (lf 141298384551962) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990851) (lf 9395453964) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980775231620) (lf 3539313) (lf 1125991174495911974) (lf 7527046286980775231620)) (node (lf 33538661834789) (lf 9297978763947629002798) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 1157559256599134258) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9076897039547911536652) (lf 16846332147) (lf 16846332147))) (node (node (lf 47830836371463) (lf 7379472327789397770256) (lf 7748542346939895201862) (lf 47830836371463)) (node (lf 33539064487963) (lf 9298239987019668127816) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441649815) (lf 1157562559026380908) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410180837560) (lf 129751902421006) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 999903581619609742) (lf 9371657643955939688476) (lf 1108019656671527022) (lf 999903581619609742)) (node (lf 1564833) (lf 882794047046451212) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 7748380183268449107976) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 137449020801046) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187435657) (lf 3178821) (lf 9224281854147646013476) (lf 110511187435657)) (node (lf 15906218125) (lf 8855401012569777553438) (lf 15906218125) (lf 15906218125)) (node (lf 51132458688581) (lf 137449758998554) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 7231871351402665394188) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 3309947) (lf 9076689894855773044786) (lf 113810124955787)) (node (lf 16443220149) (lf 9298140893534214635566) (lf 16443220149) (lf 16443220149)) (node (lf 14027399313) (lf 945864784204152902) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 945833992576516110) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1253401) (lf 9298275985030361579536) (lf 137452242026566) (lf 1253401)) (node (lf 4094124061) (lf 9371927887421373104206) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 7748263089678137262088) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 1098960780235325462) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 99517413531813) (lf 9371765730346996776988) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1125988426924900364) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 9224254817156718952456) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 97863917256730) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 4630814725) (lf 3277083) (lf 1098989367538040858) (lf 4630814725)) (node (lf 12215238823) (lf 9372026939125384740892) (lf 12215238823) (lf 12215238823)) (node (lf 1630279) (lf 1157554856136638478) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 1125974681821495304) (lf 761945) (lf 761945))) (node (node (lf 1663115) (lf 3227987) (lf 7748515307749944885286) (lf 1663115)) (node (lf 7583703081) (lf 9372062974519473537064) (lf 7583703081) (lf 7583703081)) (node (lf 121509793800333) (lf 1157522971909570598) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 7748524300655548481548) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 981896882039767116) (lf 1107983372787761202) (lf 97316510998665)) (node (lf 135802505322663) (lf 9371846809433940754486) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230546) (lf 1098989370558283850) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8523817079) (lf 9224119712466432475150) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404224882845128286218) (lf 7527046284777389129752) (lf 1126010965705211978) (lf 10404224882845128286218)) (node (lf 4228341791) (lf 1157502079175065608) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278171) (lf 6124994647185017716744) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067180221) (lf 9002812831175090257942) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 7453232293481722200100) (lf 2617368583)) (node (lf 828759099802173576) (lf 6862999530218191224862) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12101460473106039095364) (lf 945844442500841494) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1810593) (lf 6124994649384040972300) (lf 1810593) (lf 1810593))) (node (node (lf 112710479093899) (lf 3514795) (lf 115459861659686) (lf 112710479093899)) (node (lf 168229171806259) (lf 9298140892434703007788) (lf 168229171806259) (lf 168229171806259)) (node (lf 61029271330831) (lf 1107976778603741222) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856700463) (lf 9224317869750525509644) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116560313417880) (lf 6862891436130552741904) (lf 9224317900536851087428) (lf 116560313417880)) (node (lf 8120639513) (lf 8043744288718243676218) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470487) (lf 17248911468) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117028513516011702) (lf 9002902898769591320590) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 34636696870935) (lf 6346391615862070296604) (lf 15838593132) (lf 34636696870935)) (node (lf 17114325151) (lf 1107974028146950152) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 6567779555349635563528) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056893) (lf 9002920917566147346454) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852274697) (lf 3408183) (lf 882795694300626980) (lf 40133852274697)) (node (lf 1417261) (lf 8043618172535514284062) (lf 1417261) (lf 1417261)) (node (lf 1486237360156401674) (lf 108862456250394) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3342709) (lf 7305793456577180106802) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 9371783754641110941742) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 891820489163980868) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 6567716508253387145230) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777031044749778950) (lf 6715425569931664982032) (lf 9002920943954426413126) (lf 10256777031044749778950)) (node (lf 67623924949019) (lf 9298086866831360507980) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164807) (lf 1157560360539963508) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 137448483930126) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 7379472334386467536924) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 1157540562351046668) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 9076545756577952743432) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 9076897045045469675542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609028) (lf 3342661) (lf 9076743930354720194596) (lf 900803498022609028)) (node (lf 130304812884133) (lf 9298140884738121613342) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 1157522971775352868) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925323) (lf 9002758782482003574796) (lf 1925323) (lf 1925323))) (node (node (lf 927828394321764490) (lf 3416479) (lf 9002920932959310135346) (lf 927828394321764490)) (node (lf 30239992635415) (lf 9372026949020989390894) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157846528083) (lf 1157554859894734918) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134706483601589) (lf 6125057700878335901710) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10268893321) (lf 6715317487938654404632) (lf 1126008766681956422) (lf 10268893321)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 9076428662987640897544) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501002938) (lf 7748371183765775745046) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 125905424130181) (lf 7822257242551085383708) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953868503918762827780) (lf 88520215707662) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376087583) (lf 891787500392595464) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 891820483057057818) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 141837671120900) (lf 3211543) (lf 107759522054170) (lf 141837671120900)) (node (lf 1026915284316102788) (lf 9371783744745506291740) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907840344261) (lf 1157522970298957838) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 115457848393736) (lf 14967070927) (lf 14967070927))) (node (node (lf 1006739467) (lf 3490121) (lf 135250937036836) (lf 1006739467)) (node (lf 11879702695) (lf 9150368779262130241576) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 945846092506480676) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 8707664920497642422284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 3383707) (lf 945853785665323058) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 7896026217641687826484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605092925651) (lf 1098987169387544646) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641074869) (lf 7748371179367729233934) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7969822190145161576584) (lf 6198817661073102192664) (lf 945866979804856394) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 9372026973210245202010) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 6124958618387998687240) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 7231871356900223533078) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1155205) (lf 3440925) (lf 15838576666) (lf 1155205)) (node (lf 10920724719606218145800) (lf 8043537107742221467678) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5839118407) (lf 1107974028549603342) (lf 5839118407) (lf 5839118407)) (node (lf 1056849) (lf 6051171644292049518604) (lf 1056849) (lf 1056849))) (node (node (lf 42333143965709) (lf 3424597) (lf 9224254833649393369126) (lf 42333143965709)) (node (lf 16174686383) (lf 9371729710346070769708) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 891803994342080550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 7748542315054057996300) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7674638256168252850312) (lf 1144052856904466556) (lf 891820485741428804) (lf 7674638256168252850312)) (node (lf 9076653869361651925142) (lf 9371909859828724056118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804051) (lf 14094180434) (lf 14832804051) (lf 14832804051)) (node (lf 7986667575) (lf 7305793436785970806798) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 8855256894083166552088) (lf 14093762642) (lf 33537051025421)) (node (lf 8523341871) (lf 747686057956655112) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 82472499068936) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513899808129212) (lf 9076680872263355498518) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122313) (lf 3506477) (lf 7231925407792333471780) (lf 1122313)) (node (lf 12550774923) (lf 7379517371482252951582) (lf 12550774923) (lf 12550774923)) (node (lf 110514274869385) (lf 1157559254720086038) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 82472767504396) (lf 1712289) (lf 1712289))) (node (node (lf 112711552868493) (lf 3342701) (lf 9224317884044176670758) (lf 112711552868493)) (node (lf 102266796671155) (lf 8855247898978539700270) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439662223) (lf 1157532868319674418) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132323012656) (lf 137448349712396) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 17044108140551) (lf 6641539514444890226704) (lf 137452107808836) (lf 17044108140551)) (node (lf 12416622761) (lf 9298239979323086733370) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 16510099574) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259515448) (lf 9076707889463073259534) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 34636696838159) (lf 7600770212876601507868) (lf 16509747310) (lf 34636696838159)) (node (lf 499761) (lf 1157507577001721868) (lf 499761) (lf 499761)) (node (lf 1126021967399051466) (lf 90169080578056) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105593) (lf 945838392502534166) (lf 2105593) (lf 2105593)))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 891802893555384356) (lf 79791760605864921497911300)) (node (lf 11879686309) (lf 7600959365160463040542) (lf 11879686309) (lf 11879686309)) (node (lf 8634058124478226456770) (lf 2105370) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 974959) (lf 7748371178268217606156) (lf 974959) (lf 974959))) (node (node (lf 81605370651179753903570950) (lf 3473785) (lf 882803390882021426) (lf 81605370651179753903570950)) (node (lf 134702859460787) (lf 9298086850338686091310) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448521) (lf 1157554859760517188) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 82472901722126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 7527172381168909221904) (lf 945864780781600838) (lf 118209782161559)) (node (lf 12819325107) (lf 9298239989218691383372) (lf 12819325107) (lf 12819325107)) (node (lf 135804116066455) (lf 630578716367486984) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140459) (lf 9076897040647423164430) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319065) (lf 8855220867485170778140) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 88520082178060) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 9076599799773481287688) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 945847186716147738) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13020250244) (lf 3408153) (lf 945864778902454298) (lf 13020250244)) (node (lf 3691323431) (lf 8043708243428550230044) (lf 3691323431) (lf 3691323431)) (node (lf 117111747289221) (lf 909815644944941070) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 129751499767816) (lf 17114587351) (lf 17114587351))) (node (node (lf 5033287691) (lf 3244363) (lf 1125990074984284196) (lf 5033287691)) (node (lf 105015105872015) (lf 7896026211044618059816) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 1157554857613033508) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 7748515293456293724172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898505) (lf 878288799225069596) (lf 11946278962) (lf 44531361898505)) (node (lf 135802102669479) (lf 8855355988668131672116) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089988771796639938) (lf 1157540566511796298) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9298276040563618513108) (lf 9224110705267177717774) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 32437539397643) (lf 7526983234382605828120) (lf 134153975529546) (lf 32437539397643)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 7453124191697502322696) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 747680008897871894) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1613957) (lf 3490079) (lf 16778215450) (lf 1613957)) (node (lf 92919941079177) (lf 6641611579735509680158) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393167559) (lf 88520752578582) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 7453124193896525578252) (lf 1827033) (lf 1827033))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 9224263840848648126502) (lf 80999653353768227677749252)) (node (lf 11879653521) (lf 7600977387255553949740) (lf 11879653521) (lf 11879653521)) (node (lf 44535523139599) (lf 1157540564095877158) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298226494919463764140) (lf 9076707888363561631756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147957893) (lf 6715299469142098378768) (lf 111063828348996) (lf 12147957893)) (node (lf 3825655833) (lf 9372080996614564446262) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 115457378861138) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672183) (lf 9076680867865308987406) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478164998020239958028) (lf 7527172385566955733016) (lf 1062964968163213394) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 1157540562082611208) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 9076473698983914684424) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 108861718052886) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852209159) (lf 3227955) (lf 97867541135396) (lf 40133852209159)) (node (lf 15772115119) (lf 9150404802561591132190) (lf 15772115119) (lf 15772115119)) (node (lf 936859236700815496) (lf 1157562553255018518) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1876163) (lf 882782497342177292) (lf 1876163) (lf 1876163))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 135251071254566) (lf 7526974222789667537028)) (node (lf 133053390700723) (lf 7896026214343152943150) (lf 133053390700723) (lf 133053390700723)) (node (lf 999913480378728590) (lf 17248436274) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140753663295664) (lf 1098955282677874700) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 47830433718279) (lf 7895918111459421437968) (lf 1107993268392411204) (lf 47830433718279)) (node (lf 16711622825) (lf 8855365006862502707272) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 141303082762348) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284664) (lf 945833994456023054) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 855771900802154638) (lf 8855148809891132719132) (lf 137455463252086) (lf 855771900802154638)) (node (lf 1564861) (lf 1157515273583230988) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 6567788562548890320904) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 10067230742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92919001325701) (lf 3506497) (lf 909817292064899108) (lf 92919001325701)) (node (lf 15906218149) (lf 8043708244528061857822) (lf 15906218149) (lf 15906218149)) (node (lf 8634058124478159274122) (lf 134151224066074) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974887) (lf 9076536751577721241612) (lf 974887) (lf 974887))) (node (node (lf 113809185431691) (lf 3219847) (lf 7748524321546269409330) (lf 113809185431691)) (node (lf 12416622757) (lf 9150548926545760272430) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 1157562556342026308) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 801718802353176590) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117659959230615) (lf 8043708236831480463376) (lf 13288456262) (lf 117659959230615)) (node (lf 1126004373065261234) (lf 9372081008709192351820) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076798002144061472918) (lf 7231754255613330292744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578791643) (lf 945838390623027222) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1315075283132653572) (lf 6863008536317934354460) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1614019) (lf 1107962482066202636) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 882780301137838088) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 1125991174495322138) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 4630585349) (lf 3522841) (lf 1107994367903711258) (lf 4630585349)) (node (lf 100067236446375) (lf 9150566931048665137180) (lf 100067236446375) (lf 100067236446375)) (node (lf 8412634141899923931268) (lf 10805690382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 137448081276936) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624254603) (lf 3457357) (lf 801732000519438374) (lf 13624254603)) (node (lf 3288702993) (lf 9150666016837537234984) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871693) (lf 1125990077601628196) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 9076680866765797359628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907429036952849072136) (lf 981891931754414110) (lf 1062947375977168946) (lf 82209907429036952849072136)) (node (lf 135801968418983) (lf 8043618185729653817398) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972369477) (lf 1157554860163170378) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298262528114529304756) (lf 91268994875406) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50029859659787) (lf 6715371531134182948888) (lf 9224434997425697816650) (lf 50029859659787)) (node (lf 9298010295745849426076) (lf 2105377) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711884953) (lf 9076437670186895654920) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245789) (lf 7748434234160559046678) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1126034055449444378) (lf 2617319431)) (node (lf 101716168319113) (lf 8043564129339985739806) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661570228418) (lf 801729254424723478) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810649) (lf 639588120282644492) (lf 1810649) (lf 1810649))) (node (node (lf 95117487743115) (lf 3440993) (lf 9002920926362240368678) (lf 95117487743115)) (node (lf 1378133375436881971) (lf 8855364991469339918380) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 61028197556239) (lf 91270270533670) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584210991) (lf 945832894944395276) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295670917) (lf 8043465042451602014224) (lf 115461874925636) (lf 14295670917)) (node (lf 8120639541) (lf 9298086856935755857978) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 1157560358258262098) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310192311) (lf 108861181181966) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990895282853224588) (lf 9371909843336049639448) (lf 1108000964973805650) (lf 990895282853224588)) (node (lf 17114325175) (lf 88519813742600) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 882780298318921736) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061708849987774) (lf 9076689879462610255894) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 40133852209157) (lf 3391797) (lf 7305793448880598712356) (lf 40133852209157)) (node (lf 128654538801290) (lf 7600896314765679738910) (lf 128654538801290) (lf 128654538801290)) (node (lf 1663051) (lf 97867339808794) (lf 1663051) (lf 1663051)) (node (lf 133056612303042) (lf 76973196132364) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 7527046286980976582788) (lf 3178869) (lf 9076897053841562697766) (lf 7527046286980976582788)) (node (lf 64324987412517) (lf 9371765740242601426990) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 1107983375673507890) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 9224479999337111142412) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 8043555114444149587984) (lf 111063962566726) (lf 47832447049751)) (node (lf 67624059232283) (lf 9372026963314640552008) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631495) (lf 141303619682414) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 9530359822) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 6862945485923151052828) (lf 1126034055449444462) (lf 8191210140627843072142)) (node (lf 2105535) (lf 891801246301208588) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 91268592222216) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 1098960780236013590) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 115459727441956) (lf 110512261177481)) (node (lf 97318390243469) (lf 9371909846634584522782) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 141304022384666) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941739) (lf 7748380185467472363532) (lf 1941739) (lf 1941739))) (node (node (lf 113811198697611) (lf 3342715) (lf 7748542335944778924082) (lf 113811198697611)) (node (lf 16443154597) (lf 9371927869829187059758) (lf 16443154597) (lf 16443154597)) (node (lf 8855378520966094717072) (lf 13288874054) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675405039931916340) (lf 9529671694) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10330573028833030774806) (lf 9372080975723843518480) (lf 1062958371093446726) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 9298239990318203011150) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 76974940848136) (lf 5973401625) (lf 5973401625)) (node (lf 138004481663163) (lf 6567779563046216957974) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 95119098552453) (lf 7379535384781250838556) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1157562552583929868) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 7453376393276635529224) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 1098976173398310938) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9463472261) (lf 3293467) (lf 14093533210) (lf 9463472261)) (node (lf 1384489) (lf 9372080982320913285148) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 88520216395790) (lf 5302198343) (lf 5302198343)) (node (lf 761937) (lf 9076897037348888281096) (lf 761937) (lf 761937))) (node (node (lf 1155085) (lf 3277139) (lf 107763280150566) (lf 1155085)) (node (lf 7583703057) (lf 9372080988917983051816) (lf 7583703057) (lf 7583703057)) (node (lf 130305886822541) (lf 882796797234806822) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 108861046964236) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559497) (lf 1144026468625399884) (lf 7453376426261984362564) (lf 114910844559497)) (node (lf 135802505322647) (lf 8043699250522946633782) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711230532) (lf 1157559258209747018) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511255) (lf 7231925395697705566222) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10404368998033204142090) (lf 6715425574329711493144) (lf 9076897073632771997770) (lf 10404368998033204142090)) (node (lf 8523341883) (lf 725157614459142152) (lf 8523341883) (lf 8523341883)) (node (lf 51133398212635) (lf 6567716504954852261896) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067049149) (lf 7305793441184017317910) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 7748380198661611896868) (lf 4764852231)) (node (lf 828759099802157192) (lf 7600869293167915466782) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12101460473106039095304) (lf 1157540563022135318) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777873) (lf 7231799293808627335180) (lf 1777873) (lf 1777873))) (node (node (lf 112711552835723) (lf 3539297) (lf 8707809049979369701414) (lf 112711552835723)) (node (lf 102816619602099) (lf 9298239971626505338924) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300615) (lf 1157560355305472038) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 129751768203276) (lf 8523735119) (lf 8523735119))) (node (node (lf 116560313385092) (lf 7379400270195359711248) (lf 129755526299716) (lf 116560313385092)) (node (lf 12416639157) (lf 8855419042361449857082) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 1319022) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371592886) (lf 111060204470286) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52228882915351) (lf 6641539521041959993372) (lf 134156257230956) (lf 52228882915351)) (node (lf 516157) (lf 1157560353292206088) (lf 516157) (lf 516157)) (node (lf 138003407855819) (lf 7231862342004387381256) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 9076707893861119770646) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926016521) (lf 3424567) (lf 9076680879959936892964) (lf 40134926016521)) (node (lf 59926672416805) (lf 8855274911780210950174) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486237360290619402) (lf 111061479538714) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16443547845) (lf 6567779557548658819084) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3252619) (lf 7453367409167124955186) (lf 43433863553039)) (node (lf 12416622771) (lf 7600959373956556062766) (lf 12416622771) (lf 12416622771)) (node (lf 7583965257) (lf 909834887673495620) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 7231799294908138962958) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238889312262) (lf 7379517363785671557136) (lf 9076707920249398837318) (lf 10256777044238889312262)) (node (lf 11585104751533025091634) (lf 8855392030659290234956) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 118211661586583) (lf 1126034058066739316) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243499579) (lf 1062927584767868942) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 8043555121041219354652) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 10805673996) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 9224119709167897591816) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 11006148634) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294115631236) (lf 3342663) (lf 9224317882944665042980) (lf 900812294115631236)) (node (lf 130303739076749) (lf 9371927861033094037534) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625468997) (lf 882795697723179044) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 9076545758776975998988) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786698) (lf 3441021) (lf 9076707909254282559538) (lf 927837190414786698)) (node (lf 65424633258023) (lf 9298276001523035996206) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823237144659) (lf 108859033698337) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 6567779558648170446862) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416393367) (lf 6862891440528599253016) (lf 9076897071433748742214) (lf 12416393367)) (node (lf 8389107757) (lf 9372081013107238862932) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 9224002615577585745928) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034554964132026) (lf 90170020102166) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99517413499013) (lf 8043618171436002656284) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459208065542299652) (lf 141296773840910) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604055) (lf 9002902895471056437256) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 909834881834975258) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p35846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc42087e10fc6233440986c90c52137c271817b163a258c03a89aa8a0f1ee43e287c3165e1f1c59684f915ae2a4419d92f9164619dc48c8575164e141c32b52fd8f861f24595829d0f8e2cb419d87c50cee1a9c354867f0f7219141f583e911c6239c3f087e3119a2104364822909c6011c4b192fb818e04a297cc6eb0af6175c3a692f78a3a4a9447052f58f921f1433b86a708e21aa412e87c30f8e2cb45978b230a5a14ac6a28ce50dda0074979d2ef08054bc61fd801d25df21f43ee81f2a5db20dc975c8b110f52b5e3e487c50cee1aa43e187c7165a2cbc48c83e525d6195c372927d16121bb433b87c90f8a1aa413a8ad6a5d71b5c32b52e98fce205a973c073001d4b966a692e39a2616a469452a19a92355e3338d409a13064c3ae8c76984b115411f8b1d00c22a4258cc6671aad2b5e56b8d090f862464322864107d62c649658099001e00840178bbb19d2113421d8b1c963331c45f687c30c760f7c1f581b713ea309432283e914a205ac0c5817d163204a497289630132029407d82411551309663887c3123218cc1f583e907ca0f7c1eb8c4703a629440dd8c250132003c01092a1250e26aa56bcbed0f862464322863b07d60fa41ef8c71036e27d4971800f01323094965812514a2258c0c580a501b62c64554824115ad4b8e5f687c30c760f7c1f581b713ea19141f48009004200bc09492e512c6029c59084a3098a03fc14592e2a5432fb43e1864507d60fa41f28021005a2eec09492e512c6016c548823905164a82972cc250f8619141f583e91776049c0838962a5c700b465d87c307d20f946498021177608e41118a90a5c3023c22d51e78cc21b648f352df8a06227e003889f11921f4a96ec6450c8200ac00f84548fd723b43f552db8abe48c296cc5a90a014b5e3e487c50cee1a9a96ac7c30c261922969c5e7036d4b4615481f504712786968837706e62782968c9db06fe2812967d2ad10d54b3695581aea5970f5c31981d4a58f18ac96388b6a54f18ac953851ea593215c16e52c78fc2238c3a552c5842a0a42961c1e5070e0eac1f652b58766085495a92aea583299c2e152bd8cc6082295bc3ef09ce181c95e92b70c9211842c6841aa57f10142f484a28da31f2436852bd8bc2178c20d52bb90d20f3295bc4e7256e1922533c50d0a1e1b842e34a3594ce037c06e8a3494cf299c06d8adea5730fbc20c41d183c6074295bc44509954ad619592b38dbe0b32958c7e7117d4abe10a8322a55b1f8447152ab8c56209447e88b4908b23f442252a983ca17c406581b6a54f22d4952c8fd114922ee3f288bb0c554a8e04a8256920b241c48248199032201e4778806a543087411c529fa0fe16ac83a529d91fa215a94dc3ab25330eb410e52978a02068c44e881b91be206a94ac57b0bb2147c45288a70fbe1f8447088270e9a0f140d75293812a003a948c57b0a3d4a3e144825aa51b19cc357528b8a6a0be2944c36906221b8c1674c998ce61aaa5e7cbcf179a0fb264bcc9719320fb2943c1e724c219041f6528583ea08fa941c8e510b14a0636d8656a4ff02fc007527d83ea0e2c17c527b87160aa41f652798cba198c25041cf83c6073a93bc40508a949d60f181e7130d49ce1f8800ea4e30bbc1168208a4770fbc91d524d812a493290ec503243a201a937d0730cce41ba936c4070cad49ae2c89260a4d30ba409c52678cb6195a932c6e30cad498e0f38595030d49860f38186a4bf0fbc007525d83c60ebc0e752558f0e495292dc50124b3117492bc88f1139495600181a30ec2207c929c8b111e9494633d8656a49f19f432b524d87e6003a925c8df0ff149261f9867d08dd1ec63dd85ff0f61491e33d924690c7241c431524786da096a218c3f1086149163dd87b0a4871ef42ef83cd035e21a4920c8fd104948fe1e688cf11a221b291ec7bd0f821a2291dc52b0a211f5600181a3103a1f54448845e91e3227446f88f0a47302540675237812a09b406652358cc2195a919c6df0cad22ae48388aaa4630fc421b48c191da2302917c2f70415202e464880aa45b1f243e287c316f61aec5bb4ae38f921f143e18b0315fa1a04571522b8c8a18ec0078025003e12aa914c3e907be00c40158280a44f19141f583e9018e04928fbd1f708bd1f463e88006a44b47d440d5223812648223ebc0070fb21f5a910c1bb034603ac40c87f791de1fda90fc02d001d4876477889a911f237c4474839803a07ca3eec7dd1071486e3358d40a41f1f243e2920ea43347ac44c52118f921f1490851e1800e47840f952178dda1bac90ac2bb24161402450c8b11141484e464889ea42309bc354520f891e1a9a906c503057a482e45088b110a54826015800ea40f0bf4625520585fe0af2901c84b240323b441851ff85ae0aea3f7c8ed0fdd47f6017852b028147ee3e387c50a5a1c3a428c8c910a147e622e91f7800e223c8fac8df0fa147ce3928b00a3e300740f751e78f8e1f141758710954b1f243e291e7154947be8f683fe953b22c44494a9788ee1172543c7c90f8e1f0c54e8a970d762a1a8f6c88b23d723b443a51e98f8e1f0c2ae8738a3cf1f243e286850d0e2bea552caa50d022a8a8f2c1f123c7001c8f0c83111da1f2a8efc093001d34c66368d1b0b5634c28eec55f0a252e163428687170920ee477883aa3b70fa41f282150475) (ReplayFast.packedGroup 6 0xfa400788cd03ea01fc05b8099024923361f483df012a0a02465c23f043522063e387c30e751c6646888848e271c64326871290871b7c39d47458052003a283c01f001d0a6601881cb804a08fa09ac3e907ca08ec11e80cb8046003a061c7c30f922cac4658b1d09be1f1c59687c5165e030c55486830f720a6436488cf0fc622e443688cd0fc2204459185071aa21bb458488e313560cf40ef89190afe04d40bb81cb13e9030e3e187c91656141c3e28b2f11021f0c3e38b2d11c626ac19e81df11962c742bf87c91656137c96480c30196031c4fa8963053e1d143ff88010fc21f8c408886d1172072c0bc40c3a5921f0c3e38b2d0f8a2cbc06186ed1612238c4d5833d0f922cac4658b1d0afe137c28386450c760fa41ef84ab05020fdc0f581f508822a44444829d04521f9c42140c38f861f1c59688e313560cf459187c91656232c58e857f09be141c3e28b2f0f72191431d8d510e9a1a044738b210fc62214964844101860fdc25552c98f86238c4d588cb163a011c02e92fb12c5238e48c87c30f8e2cb44658b1d0afe141c3e28b2f0f720fa41ef88e325fe04cc0968b0913ea0dec19b874d25ea238414087df03d64b2297fc9190f861f1c59687c5165e1bb498448e38f861f2459585070f8a4c3c59740c3813e1f0c3e48b2b0f8e2cb44658b1d0afe137c3dc833d0e9a238c3f092f503be1ffc4fa80c312c60a7c08c52f5813e1f0c3e48b2b0f8e2cb44658b1d0afe1f1459787b925ea4bfc3408963018e2c82591c6e912321f0c3e48b2b0f8e2cb44658b1d0afe141c3e28b2f0c8a18ec69e86830d022aa45908b230956027c06380cb12c627d497f833d066e26ac984c13316112c8e29a89198f861f2459587c7165a232c28387c5165e246459186eb26124c2c914930f95524c363418d3ca617106432f8d44a6131f0c591863b0c8a141c3e187c5165e1f2459588cb163a4c2459084ab0942025c48c8d3d0d064c1455453098d020fe467353078cbe3096017841a9197141c3e187c916561f1459788811196011c322864124ee309297cc027001d30963e187c916561f1c59692f915220cec28387c5165e24643dc86450c762c8c375857b0bae1d3447087df114a30943418aa90a3e0fdc25084ab012e4c16064800ea5f3232c02385070f8e1f14322864107d20f9497c93051aa2115411f8405080e0bdc38c53058a0e1f0c3e38b2d0f8a2cbc48c86450c761bac5918405094212ac981c027012e003a97cc8cb008e191432092f908a94bfe3e287c3165e0e042ef87c91656138c14f81e10f8e2cb43dc83eb0e9a238447187df0fc220943ff88b7035a045431581c301b24b2c52852f98f8a1f0c597840516461f1c59686eb080e1f2459588cb008e1a0c55483e907ca08fc0fa87191a89343e08c8b298ffe1f84408817a839705143e287c3165e1ee431983eb07ae177c1c0862b079a072c0e98a509197141c3e187c916561f1459786450c763094341868115522c846878b29119612ac04f80c70196258c4fa81e1053e177c1c087450ffa1f7c41281ae9a1f1f0c3e48b2b0f8a2cbc3408b210d062aa428387c7165a24641f483df06760cf419b8a9113562c240fa812f24fe0a02594cbb30f861f1c5968b230af61f1459786eb0f721d3447387e31082238c3f087ff0f922cac612868116421a0c55485070c8a18ec1f483df16521d142558281080e07ac6a282290e3207d45484745813e031c4b181e10e8930962838d3c96530a7414f8a9100ee258a465c5070f861f2459587c5165e1014440cb210d0234f23a2c4e30231141e3e187c7165a1f1459789190f92191431d83e507be19dc283864d0cb6197432c873b172e35246a287450dd61bb43a18b23161204dc09a82f9026627d416789ab0bbe0e04440817b101e1f7c41281af013e003c123809d09461ab2440c7c30f8a2cbc3e38b2d0a0e19646a286eb16461bb4584865b0c8204cc4d5865d0c8a0fa41f280471849141e33b867f0f861f1c59687c916561f1459787b90c8218ec31986a90d4e141c440861d0c4215d42bd857f0b062c9c5918b1d1356101429b86e9025a04cc4fa871107021b4c3c9856d11f605f43ef92fb1196258c14f86c89103141c3e487c50cee1a9c33f87c30f8e2cb459787b90c8218ec31992f90dd21bac3768b23161214dc099813507ee123c20289ab13ea2c740ef85df070222043ef882511f606ac3c885c3165216b42d78d0e91031f0c3e48b2b09be1f1c596833d03be1ee43208633101e22044708177087a1d2c0a285470e3615b459352f98cfe1f0c3e38b2d0f922cac3e28b2f0f7219141f583e925f227d40ee85df07024bd43c983c906760cf447d8901152226ac3ef87e5119620ac36481af09be138c04f8b1d12c601e409452f98f921f1433b86a70d5219fc3e187c7165a2cac3dc92f90e9a238447188e90fbe1f843f288fb119a205497f89ab03be05ec02392fb12c64c0614f84e30d914bfe3e287c3165e1ee4096812b16462c242eb92fd86f61e4a97cc33d066e26ac0958b08a5eb0e042ef874d0f262b5e470862991fa23ea283c7c30f8e2cb456b8a91067613e43e487c50cee1a9c3548b2f0f724be459192f525fa141c3a686ed161218a45d992fb12c6016c09989aaa5f719141f583e925f518a63e187c916560a743e38b2d067619fc3dc80470452)) (q (ReplayFast.packedGroup 6 0x43454d807917394b263e187c70f922e3419b87c5171e1bb43dc88e10e991196232800ea5570cdc0ee858302ed210e3e387c3062e210a94ac81310832344420491983be2462917c7c70f8a14a436b870ea4170f340bc886b10232394408520790d60f328fdc3eb01264b2a8f3c75d170d354e96783cc9a1f077c68747ff902223943ff4d2b8c8a18ec0ff91fb0cb2197c2504b79804e2de2483c7c50f861f245c787c7171a1bac3768b7d02662c4a42dc90710b52de63e487c3124a4a4a1bfc5c50eae1e3a0d6c7c50f861f245c787b90c8a18ec31983eb07d20f94232809f017e02f404980b9012e2b0450e92cb12e612841bf829703ba177c54084e10cfe06b45c385c70eae19cc3c886a911f619743ef823f0ffa011c08c41ad83ba06342fe92ab035911963e487c30c8a18ec1f583e907be128c232809b08c62e1c09281b725962de44b98a1d150203740c68bfe99fb19fc2554ce7867a1d240bd8cd191d2323e45e881496db026c0074b6999f6344c2588d4096a7059c9304b2d870206ba588c6ed25f92aa65968ce492471f243e387c50cb21c3c32886a890030fa41f292848fc718ac37ec81111ca22da32ac7e31001108e1f7865b184907fe37e86591a7a1bf432c81ff0caa1f143e38422923305ec47e81ae910320543f288e90e991bf60ff87c50f8e1f2438786510d4e34f43e487c503fe1f1c38786510d4e1954211c71305ee25b458880210846091232ac7c70f8a193c32a870e83ff09143e487c50f86190431985150a5a07fc1f8864f0ca624944938cd90d4e1a0467e8d2b19a222042b48d530a7e248a0ffc9f512da2c4401082451a7a2a540ff8b6d259107fe122896d162207fc69e8a9500421bf4964822f251522063e387c50f861b4c39c873b0e2214e417d82d110f713fc418d20b05711f363e387c310f507fe4b68b11004209140ff91e705da24643e641ff83fe14b44b68b11004209143e487c50c760fac1ef8b530186220432686510da61bf43538aa9152a20c40be920690631904319856d10622ad2440c1ff16a62db44408b6896db1f1c3e282f70cc21c425b4c96d1622008412289f508462aa25a9c7c70f860f941eb8323064a1b4c43dc5670e7107fe4b686450c82112c0ff47d982fa05ba0ffc52d12da2c4401082450f8e1f14320863307ca0f5c4fa81ff0fb219848f3928b0e2208bc36983250ad22aa40618d4910631f243e387c316d91f664fa896d1622008412287cd9a7a108e9648a9483ff14b428a802105ee04cc040821f05a207fc0078a95010a339c67e8d2b191e00740f88831106e1f343ec87cb113221ec00384ff084610024b6c3ef12d92c4612287c90f8a1f0c32286410c7618cc588844d19ca2cb45b486590d4e19cc33a865123f617049728b5296d31904322844d16d234f2596cb2d17652da63e487c50f862d643408b56952b1f243e287c3152a2da45c74cd98f8e1f1436c82ed0e212aa66688d5307ca0f5c5544b4d825225ca588c3f10dd209143e387c50f861ee4322864108aa27d45888cd9245e34f497982f7025e04cc96e868117222d6450f8b4d16fe077404f83f925294bce3e387c50f861c4c098928b25ba1a0434292c915854b763e487c50f862e3c54a92c9919a003a945c661041148be1f483d707be0f9494383f1047e08f417b802d0cc2082c007843502ce090c10e4b1187e218ec1f583e907ca0f7c588823f05ee00b4330820b240f003c09c80bb036d2c46322864108aa1f143e18b2b1a7a1a045ac89bb16222a7a6a8cceb08ee348266cc7c70f8a04b40958712996b1f143e186450c8211545ac805d17652db65b68681171a1c8c5c04b6d8f8e1f143e18b910e462e0a5b4c68515852d363e287c30f922e3c32283eb07d20f7c094828112ee2b0c054868517c92a563e487c315292cb621d8cfa96571f243e189b915362d5c588c06117652ad666c9207197d2a563408687158125b629a9306923f347c2d48d6091c70f941ef928a900b100c97681f08fcf1f9c4024245848a238c3e183e907be2ad41408b11152a247c96e801f01822d345d9805f12d9247e3e1824511c6247c55a4b23844632ca590c05b17652c760dd8c1896231f0c55a824507d20f9411f88e307be0a0400f891f919a247c0074ab591c61f0c3e28b6f0f922ad45b440d1812a0342122c8e30f861f145b787c916d2091455ad30d156909161368244961319849174ae38cc20bdc016820a955332d41928a9185fe030a122c8e30f8e1f0c5b687c516de1f245b48d3d0d062ad41228661040235143768b10848b238c3e187c516de34f448f82451a8a1e1c6a68789a4a21b6c95042458f86247c12286570dd21f0c3e28b6f11c634f45f081eb0f8e2db436a86d71a9a0bdc3c48b110e2614d428a83371a521ee4672801b08060b7443a88570f9a1f7c44c88e109fe15d43a642458f861f245b487c516de238c69e8683156a091457186b71a81238e47189f58cb24b5a471c9f505a2238c3e287c90d5a09743e187c716da2dbc6a286eb15224b5c32d8be11916339400c92f295231f143e4826f0d5927d63e287c30f8e2db45b78b1112321bb46a2496387fe4bb40f749198f921f1c3e286590e22194435348fd904a23f440748e38f8a1f2413a86ac8d631f8c46746ad8d62192c35641ff87d20f7c47181ff003e0a02471c64507d6) (ReplayFast.packedGroup 6 0xf7c48381ab18e2208c41581ff0fd21f9445789010b621e4c3ab875d0cfe2d24255836f0cbe3362086c7c50f861f245c783810bbe07745bc87b90c8a18ec08781ad1372241c0d58c71105607fc3f289010f26043467e41ad821e1f0c3e483d70c6604240a283eb03a62a043e28b8f0f8e2e34320863b029605245c080c310d206b45be85050b8a15b433c87350ef506b619e85830702177c0ee87c70f8a1ee41f283d70a2a1bac63881ab0e260bb441281ad064d21a608487c30f920f5c319814507d6074c540814902961f1c5c68583021e166c3e28b8f0702177c0ee83530cfa0dfc5be86eb18e206ac38982ed104e31643f0920d08cb229c28e410f8f861f24492809d021e003a1bfc7c30f920f5c3198109028a0fac0e98a810f8a2e3c49287c7171a1ee4320863b0b060cf40a581491702030c282856d0b8a1c6c39a87570cae0dfc37486ed0a6e2c4c33182bf11c50dfe1c085df0f1e2b5c3a441ad8fbe1c6c4708748821f1f0c3e483d70c6604240a283eb03a62a040df81bd035a2df43e187c70f922e342bd8109028a1f145c783810bbe07745bc87b90c8a0fac1f483e507be0f5c0108129250e043c4b989b90fbe0cf44078869116a05ec1e681130c5506b63e187c907ae18cc0a283eb03a62a045bc87c70f8a1914320863b026204dc01789b902962e0428285c50ada14dc36d81ff0e2204d632c84aa821b0e042ef87b90c7618cc374865f245e0dfa084c7c50f861f245c783810bbe24943e38b8d0f7204243ef88fb021a19fc58887930f222c4c3758b7d026e04d4560800f0eae1f143e187c9171e18ec319809d048e06b209ac7c50f861f245c785df03ba04243ef88250f721f1c5c688fb021a19fc5888b1307021e4c59686eb16fa04dc5bc89250c8a0fac1f480a515f9043608487df104a043445287c30f922de41ef83e9026a0a04560863b0c8a119425383eb014a098c4b981250cfa027412b828b243631ea452c7c30f922de41ef83e9026a0a04560863b0c8a1194253892507d62f94052809d12e648ac0944465826a2de43e487c307d20f7c122846505022b0454a80ad17c9119612281090fbe23ec41287c50f861f245c783810bbe07745bc89250f8e2e343dc864507d60fa433f8b110f262c4c3758b7d026e2caa09ac8a50cba04d496b41ad9692171c8f341358f921f0c3e28b8f0f8e2e341c081090fbe23ec2ef87b9114a19fc3c986eb16fa04d40d6802316f224942028464914b04d408487df114a1f143e187c9171e177c5bc87c7171a191431d8bc709560fdc2028b7d0dd64a42955c09d001d2f1e3e187c90f8a2e3c0d681090fbe091401188250bbe07745bc89250c8a0fac1f48b2b965a029c57ec973024a215e04c800e826b06b401181090fbe23ec45287c50f861f245c783810bbe2de449287c7171a1ee4322863b16ae15fc09a8b7d0dd61e4c33f882d095609141fc851e905b198c20c4601894e0cc654a8244826b06b401181eb02121f7c42b88250f8a1f0c3e48b8f0702177c0ee8b79124a1f1c5c6864507d60fa4596857516260cc44b981250c0208bc04c81348c0304cc04043318f921f0c08280a506622b022bac6ed066e0b72198c02303ea01fa0d6c1090fbe20943e287c30f922e3c2ef81dd16f21f1c5c6864507d60fa40948973021e2df40d686ed16262cb40528ac103ea0cc40998b2a86632de43e187c90c8a0fa41f5812912e61f145c785df03ba04243ef8825165a029c122810f16fa190493b41ad8f921f0c08487df021e2df447d88250f8a2e3c1c085df0f721e3c3c9867f0eae1f0c3e4864507d20fac5bc812912e61f145c783810bbe077431d8633165a06ac0538245095614d429585c51a6616b45c3410f8f861f2432283e907d62de4094897311f6229441287c5171e0e042ef81dd0f8e2e343dc863b0dd615ec3c9867f165a147c05383f709560912086c7c30f921f145c783810bbe042e0ee81ae82131f0c3e481dd0f8e2e3440781091372160c19e817682131f0c3e481091626238449287c7171a1f141f483e507be0f5c0859287120e00840998c4716fa0bb40ff857b021a0cec1988a9b018601e41938b57001e1b4c0d6865f0e1d043648387c30f8e1f245c687b90e99042e5bc87c30f9219141f583e9021625cc0be812882171f0c3e387c9171a04345c08575116a20b43e28b8f0bbe07745bc87b915fa0f0419880c302c605f454086010c560734087810b17392bf647087c30f92042458987c7171a04345c08575178e21a43e28b8f0702077449287b9079a241c09787490e46030c0b18a81001e0e941ce8afd049a2d225e3c7c90f860a6c14b8a9b158205f4400410d8f861f240848b1310d21f145c7838103ba2de43e38b8d0f7219141f583e902ca059c54080c306620e841e6817d025225cc14d829715362004560410990d220b440787c50f861f245c7838103ba2de43e38b8d0f7219141f583e90dda0cdc95589b92592186c2ba857b0afe2e045be8b57178e05940b38a8101860e841e681cd01b204944b9810902192f1e5bc87c90f862494623813103fe14d423241098f921f0c32083e507860a6c0848a9b039a01e4540816524c104363e187c90f8e2e34964857f16ae15d45c0861b101e4aac4dc833710d220b43e28b8f070207745bc87b9178e05940b38a8101860e841e681cd0536))) (q (q (ReplayFast.packedGroup 6 0x249c1f5864507d2008403e800f024a02e404b8b6f08ea344a4fac7c50f8618cc1eb83eb03ae2a0c60c8c4313ab06ec63349b985222c0a4b8c7c50f862dec0848b030d7a1f143e18b7b1606037c6104803917a200a47dc29f09c60452471c56f170522964bb8b21153d21d63e287c323f6024c5418b1d18cd15ee68985c318ce16ac5c441ff80f226ea078c7c50f86249c322863b03fe03c443a864b0c9a197c32c857b2606128243ac7c50f861ba407881ff114a238c0108b09008e33644b884710f8e2e443dc86450c82112c5ac857f191633ec5cb8ce5003a23ec28a852d080634a443a88ed113213fc29f854119ce310c491c17d137523ee47d87c70f8a191431d83df07ae248c38784a10ca21b5404b892586de0962452c9710f8a1f0c3e386410c7618cc452853516fe1c3c36a86d30b8a15a45c48b8309f634a2471c9710f8a1f0c49386450c82114c5ac8aa90a6a00bc20c40f1937207fc3e287c3124e191431d80f10a6a128c04e800f0f8a1f0c4dc81ff0c8a18ec078853509460274098802113764bec4ea897681e326e447187c70f8a1f0c1f586450c7618cc1f483df07ae1c3c36b80f1013a026412382430b8606dc09281d50b622c0c4bb8a8301b62ffa078c9b9026a18cc32087c711c61f1438786d70da615a41ef87130daa194466c81ff0f86249c1eb812f137624944ea8a8312ee489c07889e986de096a097c12f001d27563e287c3124e003c0178021196924960dc816d124926e60ff80bf12e7009c3e287c3124e003a4b8c135012a0fc497c8134924b1f143e187c71722190431983e507ae15b41938b8301861c8c0ab8c4a920f0a2c081482b8bbe2cb4415879291fb157c0b648fb8c8a18ec25184ab0cea1fa2452c65f245d22060ef833d0b0622040bb482b92021f9645e882a88131b4c32b413587e20f7c1eb81350fca0dbc36c84088fcb04d41f886d5081310240ff457b8c8a18ec3f486570cbe12aa09bc137001d1026322863b04921f8425384ab0cfa0dfe32f86568493238c1248656826b18ec1ef83eb036e0dfc3e1857b026a1f94328825b03fe102463385b18b62286c503819913a910261f886450c760fac96580f9114a10cc2518409001d16c62d88a65031a2d123f2c63b0c8a23ec33b867d0fc923ee1bf83f104b2195c471c3e907be22be3308659050115ee3e287c30daa19ec3bd413586fe191431d86330b8e171433e86d704b215ec457865f026922be31d86330b8e19f42e286d7114f0fc432b457b87e248d42bd48a587e21f1c3e286450c761314234846f0c96194433a84330e1e21a620284aa90b30fc436b91dc86ff02641bf410d8f8a1f0c08648238f8a1f0c31d86330b8e170c33986e10ef51fa63e487c510450dfe1bf809d0fd1208e32c86a88fd3191431d87e10fcb129c0ff47e18f921f1432c86770d511f7e91f86c88eef111c03f45b18326062c53f437f813a18cc32284cf04960fc421985b10cbe48bc22386570daa0dfa300c35d241916c6322863b094607fa2bdc3e907be27d414045758f8627a43e287c316062bdc6848adc8a8b064c63b437f8c6618ec2e0864507d20fac09287c317c2344c5d98c191a52353408385a912e1050e6598d4905fe333a084c7c90f8618ec1f583df16f204240db8a1c8223111c03e410d8ce61dfa084cb790f8a1f0c3e48b8f0f8e2e3432283eb07d20f941ef83d7021205142ba8129250e25cc4dc810d048a029c5ce805b153607fc5f686ed162620043568a9517c904363e187c70f922e341f483d707be0f9408481450aea4a1c4dc833d0b0619141f58b79025225cc08687c5171e0e042ef81110dd62df41bf92bf16ae01742d84111822219145bc810d0c76128c01787c30f920fa41eb83df07ca04240a28575250e26e41f5812912e606945dd8bed00ba016c0528b5715362b0495f8801028504463228b79021a18ec25184a70cb619fc3e187c70f922e341f483d707be0f9408481450aea4a1c4dc833d0b060fac09489730f8a2e3c1c085df03ba1ee432086330dd248bc3c988fb0fbe22d447087490e3615b45c085430a8a2f745d781110c5515d63e187c9008e15ec5be857513721f145c785df07020dfc3e38b8d0b061fa22d8c1dd0b6115d61bf810d0f8a1f0c3e48b8f0702177c0ee8b790f8e2e343dc86450c760fa41ef890702662c4c0d5882710561f843f28859120215d43c981eb0cfe0a04300437f821a04240a28b790f921f0c322863b0c660fac1eb81d31502062c0c68b49170e171c2e187770eea0dfc4dc89071a5614ac5f68ce91a3e128c23c82448af7043408481450f8a1f0c3e48b8f0702177c3e38b8d0f7218ec31983eb07ae1bac2bd882303a62a040c68b870b8e170c3ab84f90f1e209647f84658fc21192411c7c30f8e1f245c6857b0f8a2e3c375810d0702177c0ee8b790f72191431d81ab104e20ac3f087e5114e240428f879307ee128c12281ff09022fb23f4c1dd067a16c60bd88fd035506b6010800e821f037460e410d88ae04240a28b790f921f0c31983eb07ae074c540810d170e06342fe8bcb021e26e43e187c70f922e3419e85830f8a2e3c1c085df03ba2de43dc864507d60fa40d588250fbe203c45a817b0c56011c0888b4c821f1f0c3e483d70c6604240a283eb03a62a042fe818d0f8a2e3c1c085df03ba2de43dc86450c76) (ReplayFast.packedGroup 6 0x2cdc1268ae690eb1f243e287c316e22dcc5ba86bb0eb62b941268b34902f2d8c5b086831561205612287c90f8a1fe65ad86b9155e1a0c5ae474395be2d4435d8b4e8dfb28d44b446fb837600ec075800723ea1fe2363c1dd067205ea310c05d052e0294687457b8df61c2432b45478c121eda228cad323e62bba227c44f0c7e114226fc4ed0bc6192225cc7c10d8d10fe27a8124886f1c342f587a488331f141a587010ea10b661c0879083ff196c20b41c98cb6106a0e3c5870c1a139c32441af83c2029c2ee81ae833b07741be80a5035d061e3de85d70de21e4a097c007244a0672078c6d707ea14b428840bf867a160c31586fd02ed01d603a80bf01321f143e18927035902fe03a87c30f8a026407887c71722249c05f89bb025e2c54007813116fe1bbc6a240bf8f861f1432283e907d6061c0948977017e32d20c3c075013225ca0b2c6db0ef504ae017800e821f078419e85831652045a063c4150832196c25340c58516096a05fc0750f8a1f0c493802f10ad01d603a8c188173009c9494075817201d43e287c307d619041f483e5191602fc4dd80c51766061c11f80c716462a7a05fc7c50f861f1c5c88583017d031e03a80c701e235143e287c30f8e2e441f483e510860c546a4821b0e8608fc05f81fe818f03c46a28c8b0f8a1f0c1f283df05f2333c16b8b14818b1f143e183eb0c660f5c25c40bf818e011c06280be818f01d43e287c307d619141f483e5024e08fc45240bf8f8a1f0c3e38b91067a2e5c08487b9176605ec40b8815117a23a4469874b0cce1b1a05cc10f083a1f143e187c7172204245ac84df0afe02e421f888511a2204c5cb80bf13760cf40bd40bf8f861f1405f8b1502121f1c5c88b5901722e5c5d984df0afe043c20e843f1106239445b87b907d618cc1eb817d026604ac0eb8c4316fe287c54181c90bb218aa05fc0b902121f143e187c717222d645d9807500422e5c0788d451916137c2bf810f083a10fc44288d11026221c45e886f124e1ee41f586450c660fa41eb833705b205ec4dd817d001e075c62188751506071c09283cd053e25da05cc7c50f862d6403a83eb0c8a0fa41f28047024e25dc02f823f153d01d63e287c3124e0fac322863b0c660fa40168075024e25dc05c800f017e30640838be1018e025c2bd8d28817f059431087c50f86249c016800f017219141f483eb00ea049c4bb864107ca115411e86630412081c0998c190836041c05f8be082cb19141f58075021e190431983d708aa059421781d50cc618843e287c3124e00b42a3800f017219141f483eb00ea049c4bb8a8302e6306408380db16060854104820702662f8405f841a82cb043c31085470f861f1432283e907d601d40938977124e2dec21b81651506037460c46218f8a1f0c2a380b90c8a0fa41f58075024e25dc087863307ae26ec02e805b16b22a7c3108889085e25c410a81d502d522261f5863307ae07540b646218f861f1432283e907d601d409389770172016c54f83e50479151e05c87c30f8a19141f483eb00ea049c4bb802d021e249c320863307ca0f5c0c381d713762a0c02e805b16b22a7c2a3842f16f625c406e8bfb02922cbc95782e9001e093495a45478f8a1f0c5c1814b1885135633b84d4826f19f490740b9976601d60f587c50f861f1c5c880470172205c09b807700ea2a7c4dd833b0452077c2c1929502f5135632e921084530cec1144137983200b43e287c307d618cc1eb8137045e01ec25cc17d03ae310c4ea8a82826f350460c87c50f860fa41eb81368173011c016810f083a1f143e187c7172204243dc83e907ae2d6426f857f087e221c45e88d3183202e44bb807f053e08bc363813799660a144dc40b98f8a1f0c5ac802d124e0fac32283e9024a031c25c86630171031e08787c50f86249c26a8434817300b441684170172031c09b820a89731f143e180f10c8218ec672853709722dfa26ac10f0f8a1f0c01689270abe003c43a8c4289731f143e1892707f22dbc05c800e88831b748f4410f821e1f0c3e2864507d20fac220812712ee30645d9810717c1043e3e287c307d618cc1eb810f03aa2a0a087c10f0c8a0fa41f58441024e1f143e18641004e12e4248844d15522d6225cc7c50f8619141f483eb0882049c4bb863309962dec06e8c11181a12c461044918922025c067410f8f8a1f0c49384b91506043c97c44b987d64b2a087c7c30f8a19141f483eb0882049c4bb81090f9218cc04b80bb017a132c56186ad16de2dec342810e818b011c3e287c30f8e2e4408483eb0c8a0fa4310861f09c6136c4bb8b6f024a01dc03a80c7018a027c54f89bb1586287c19d837d12311106220881702121f143e187b907d61914320863307d230642258cfb0972151c36384e309aa136c4bb8b7b16de049424884ca8a8f011c3e287c3119e23442a389bb02fa27d22a3c81311ce2e5c67d87c50f861f1c5c887b90c8218cc19e85830e9605e438d8547028a238a40bc1090f8a1f0c14e829f153e01dc4bb44418f8a1f0c4fa8441124512e63e287c30c8a18cc25d8a0688831f143e187c717221ee419e8b590afe011c4fa814503be05e408484df102e21cc444843f117e19143198c19088218ac25c8a0789a22dea220c1090f8a1f0c5ac84df008e1f1c5c8857f028a077c19e8179102e21cc444844102ea)) (q (ReplayFast.packedGroup 6 0x303491851f3855a1b425e3c543178d47b62748432a3d3223c22e51e785d60b2a8eec3fb087210d4606c53918191dae3b58716a15714e427f504389fe3e3e21c85390869353e27284ce9a571f445fd888f18f5347e15e80d790a21f4a069c0d70012034a68dc2830df531c637085110a1e153463845478f021dec1db85469a2f1e0c3bc83890f5134261c787a899fb0c0415e432d888e10d2194c32d07a20ca267dc59b0a22339e28a8b7596ea100a66cc5270a2132d632f8529083532761ff8c7b9626116a5c6c66f171931c62da85bb0c9131b6015841698971e043d483cf0f6d30d6337909e984b14a42874c1d8dc2144a608d1eb07fd303627f889d1132223c8f5845b16260fea5ffc43908652fee5ba83fe97ef0b4415c4be588be495c2804bcb913e13fa5e3c303008205825e2c3ff01661fd443e4bbba46210d4256843923de116a5d7c66f17112e76012844725711dfe22184328efb1dfc328877c966f088c59b4b918cce3e3a5c7c66720852e36336866721552e2633390ca970f201c0b04b83905e0f325c0c17d16ff00840404b7da3da116a5bdc01d002a37425bcc2d705712dd68f5800696e70bec10f821a96e308bc1024b6f82fa01ea5b1c0330fad2d663eb885305712d5e1a0832696a3198c47644f189e2049a5a7c597027d2d36179820a96931d9432b4b458456086224ec49d08352ce608380b2966f00540f74b2f85f60872596c45f165714e4594c4ad24612c862d58433086a12b429c845f24ae237a58ec40708652c564508836962710e4588c4ad08652c26019810700261f443f880b296070b5c57ec2b915e3480c0f94aef862a0872573c01903dd0dfe1f786d506fd2b7e1f888e495bb146c27f4ad782fa04ea54ac8bb1215299e331841a91df198c018841a91db00c410548e58daa48d246fc5ab0a05236635888b491af178c2e245458b361512468c1dd259918862708620818f0fbc06340bf83be02fa415c1dd105523261fa8a669187077492148bd8eae2a52363c57d0d8d22063df88808eef00943bb42d98f7a0b62458c7bf162121ce1a3927a90cb0d04957474d8f7e1d323a5c7bf0e951d1e3df8746835707740d547af8f761eba3a4c7bf0e911e363de878c8233078408c411583c20452364c7c10d9105ee0ef817a82ef077c0bb417983be05e23c7c7bd0f1d1e4e3de87928f171ef43c547918f7a1e42362c7c10d8921264398848905f22f441747db90ca1f6a42ac86510a9208643288208feb21943fa481f9162207a406c8b110191fce45887f2912f234444b48ad91ca22b242fc8e510bd22fe46488d8903b232440e48b991be230a3f8c8df0fe11fb647787ec916f23b446b462b917e18aa45ac8b90c5522ce45b862a90df22d4315486d916618aa1e6c86f07991f2e43683cc800f1f2c00347db8fb6001a3e7c7cf000d2b0e1f79222822f078408b41cd83b607322a3c7c30a8d10de3e28436887f07a421f449180561242416c031105907fe1f781fe830f0dec0c341c987de072247dc1e111f52b063e09300956b0fbc6124aaf83ca4b4a554c34725a12a8e014923695430d1c93e4a9f805a49c2094c1e90251048e0f48122824307a4090412783d2049a20bc3ef082d04960f48124836f07940db446b87e611aa0ebc1e303ad074e0f181d28d9f1f2436746cd8f921b32365c7c90d9510561f7841488370fbc20d450f87ea143a286c3f50a19142e1fa850a88270fbc209443587e210d2219c3f1086514461fa85108a270fd4289446787e6119a237c3f308dd11a61f9846888db0fcc23647a98f8a1ea23aac7c70ea91ede3e187b68ea71f1c3a947518f8e1d423a7c7c70e9d07560f181d48f6b1f0c3da47b38f861eca3d3c7c50f4d1e963e287a48f471f143d147a18f8a1e8250fc095143d21ae1c892a8907f02749244227844e0f3443588e5107d21c61e6862b256221c2433c86707992a6e1e6887310e1134e08d80fa899b134c31884cc8df7023437d4a958c7618cc1ef83d70b8e0dbc4ad4a8380e6215a540ca8119f5241e04c8906818b02640624a818cd235024eac67b13a9224e3b192531125287e33b827504b10fae1f5863307d20f941eb828b12d2095c007831503f2074c11f806b01f51f4e3e9800692d30a2c10e41658f8a1f0c0b2495b92b625c44b44a1d8f0e35124b4c7c50f8625a250dc10701d127563e287c30dc627524b9c9731985281e3758aec93eb1f143e185bf0ef123ce46488f28263003c098816c93cf01bc11f49d586da1dea060c0c1050126ee12086a8919f1a0412243319a42345c3d58330911318ec31985c70f921f146a78d1b1112233c40b49b9812225de2d7845e92e7336c17e8c4e88a3114461a8ab506023272391c76311e2140a228cab505fe0c0c61c40c38f8e1f0c22880c30e421c7c56740c38f861f1c22880c30e462bc20a1c3e507ae0c940a180c292e31d7c3ae807492d3256c5ba875b16e5256e3e287c3166a2ce43ac8b36924f1f0c03a8af70eba2b72491caa30d722a82471c6b915e5233e5f4847d1a9d2296555875b15791b0e5fb847d1aa915162a286bd8d861af408445458f9215d435c8adb13ce1d7c2a2488998da16bc6ad48878c8a18ec25386330b8e1f243e28bc518222ffc6168c1d0b5e11f440b4885910a2544071895a910b037406f8a3691071f143af8759245a) (q (ReplayFast.packedGroup 6 0x1f143e18779021a19344dd40c389aa322c1f5809d0cea2a041f880c304ae096c35b82491a8a0fac09b8ce51a822a041f5809d09aa13f42a2857505091bae04687d6850b190454083f101860fac33a8657026e191422a83e507d2135411f809d04ae1a8c2368219086a2c8c28282848aeb0fc40d6454587e2003c01087c90f8a0fa41f2823f04322c8c54386eb00ea2a6435d8a8889fb35041f5809d0cea2a041f880c30cae095c351846d04b61adc12481370c8218ec29b84fc850b0fa426a83e50472350454083eb0cea02741f880c30cae095c351846b098a0a1454244fd803a166c12b825d1a52146c27e883703e60b4406487c70f8a4b2227ec8a125d6146c2008f8f09f90fae6a087c90f8a2a041f880c30cee195c32d86450c761adc25186ad09aa1f0c31983df0aea0fac1238099036e1dec41184cf0a8a256c6a643eb87ca0fa410c823f04b6086410e83f10cae191431983df07ae1bbc267880107d60dba400c3f10f8a1f0c31d863307ca0f5c92387790b861104193855f150610d2377c3f125ce10ca35bc67704ea4a8a228c65d0cad103e314886e839715d46a041438e6a2ae2061cd410186032636086b70211030e3e487c50c9a194435486a715021f1c3e180c3043a0864064849f039601d45808135028635120e5cd4108a2072c36f86e30db249fa0e5c64d0f8a1f2432886a70192127c540848f0186086435487c70dde072c223840510021c4a0e5c3f10c8a18cc21981cb099e103c42b46ef8c9a1f143e486510d4e032424f8a81091e030c10c821d0d520fc431d83df15421bbc21a81cb0e6a2ae40b3840f036e04e20e5c6450c760fa41f2882d0396031a377c0c91502030c10c83e907ca111c26a823e88a3032454080c3043208743e487c50c9a194435486a70f8e1ba495086df0e6a2a8421a840508a22bfc56586ef15d511462288ac515d1114637584508193032467244518de22b220a1c6e90dda2b341608aa08187032432687c50f9219443538a810f8e1f0c320863b018601d45808451028611043698a070f8618ec319848f0b824b9457b41439a92114406180c90c9a1f143e486510d4e25cc24781430f8618ec31986d90dca170457b8927123e34ca493c7c70f862c0403a86ed159a3534161892692e71f1c3e18b0100ea190431d89730db21b94503cce90a6e281a4b9cca107ca0f5c1928a91198d030e06184518db635043358667197d030e6a084511a82030c36f87ab0cd632fa061c0c91a822a041f283d701860c94220845112e619ac65049738c9a1f143e486510d4e18ec31983df07ae123c2e0836f25c62b643ad8af488a319ac66140c395021f1422880c30ace157c5688ad512e63532061c7c70f86030c39f8d4895a303246a0864d0f8a1f2432886a7150218ec31985670abe34ec56887ab12e633ac2478d210b8216a457a4ad19986358c17f8cda92e73504064864d0f8a1f2432886a70c7618cc3d5875919d6123c2e086b315e511460648d410c9a1f143e486510d4e2a043e3863b0c66114422086d315a22b844b986b315f62be43ac8ad315e6331c24785c095c3335462382fd19752b4e3ac8ae1187e0bf46574ad18f8e1f145698ad51a9a34a46a28ccf0eb22b82228c7c908a22b424d3c9a7029629324f4cd290a363512064cd41019208742bac66b196503262ba83e507ae27a436d80c904320c924f4c9e907be194404e825b0aea0f5c1b746e7810e2ce21fdc4350e6a2ae42af86e6819315d41eb83e50db60c9c17d863b07ee190406486e10a6e19343e287c90ca21a9c3548a8113d2125c550821f1a82097423883df04de027412d8353036e0fec21c843502ce04f21fdcbed07f6199c69b4bed97da324c00d92bf15cd0fee28d83fb10fa1f7442a91f1057a31f2576c087161115d632687c50f92194435389e90192350454086df0dc61b942ba8463098a096c16282c3043a2bb4142cc19050a32ca576c63b07ee190429b87c70f8a2bb46a28d3b0a364b265748aeb158b1bb45624d3b9a6e1eac69d4aed8f8601d45668aed0de2351293fcd610f563572471c6671ac515d64f4809d24fd15163e486bd0a8a238c2ba527f8dca18cc37186510c76171423749e987ee19343e287c90ca21a9c322863b094609d435440c987ee1f243e2864d0ca21aa43538a8107e2191431d89e90946032493f49e9813a1b6436a83d707be19444f44ad18d662b4290bc40310fa21e442a9213057a25c42804ae18eb6485a55cc6410c660f941eb83270dca15b2491c7c90f86248a55bc22f04312a9e35c8ae092472adc4918aa6956f1af43e487c3156e1aec55c52bfa5da0ffa5d9c675012e125c23541378cb604da591cb2317654ad61f483e50a0e08fa958c67508d54abe1a28752a55300240928123055e020294ac1b7071a04fa948c5ed070e06da943c5e10b8d49f607c9252a4f71b8c91752718062105a929c3b903a92cbe1418b2ea493194c0074c4387660c9a620cc4318820fb2921c78f247f18a495d523788ee100c22e85150b36144291ac2fb043548be17482cca45b006c695522b845a0c2410d52278c2a0752912c03b1a55488e3e9881d033d48461c582a107d9483e3c1877b0bca34225eecbdd17b60fb2631cc6318c20fb2901c51b0df147ee17f82b8a3eb15a40b651dd88fa11dc73a4c0da3ba21dc447845b095a) (ReplayFast.packedGroup 6 0x1c663e387c516d61a0c55946bf8f921f1c3e28b6716ca1bb458740c980ea0fa41f2823b0c9a1f1c3e183df25421cec42191db05f2322c6a087c90f8603246a28ccf05ae2b343598ac68d73097c32586450c662a0421984cf11c610f604c8256821316ac28040759a82042403a86b3087915fe12f80c30c8a18ec20384a0887b042435c8a81083a2b2412f864d0f921f1c3e287c30c8a18cc5c58b771532133c19d80d90e6a1c6c39c842f16aa15fc689874b11ce1c6421e86bf16cd10f626c847708791cd6322825f0c661f143e481090d722ddc2678ac90e8e030c31d87350cbe12845b38d571aa11cd606c825f01861f243e283e907be1afc5b38a07143a027c23e8281190a098c55f46bf84be030c322863b094e128404f8ac48213191412f863b01861cd42508ac91a82042434086b30489042612f864d0c961f143e186bf0f5a1cd45408ac925420424322825f0c76030c25087c90c6611042e08ce51a9a11dc3ac8b609033024422f47358cbe2b2412f864d0c961f143e18d450f0e353435fc7790e6a4a8235cca811592350425686bf0d72206458e88ce8d731afc6a087ad096e12b45408ac90f921f1403a86b90866101c5b3847d158b306450ecac317c125c600e83fe8d7f191412f863b018612845648d4112e21afa4f4d2ad11651afe35f807492e32064467c6b9119d20666a086bf02111f3628d84008f73214415c4747818634f43a387ad84be344a3a3c6631a82339423b87ad0e8e4a823d6c64504be18ec93c82450f9218cc2648b690d662d6a3a3c64504be18ec93c82450cc6339433087c90c82110429b89e90d662d7a12fc25f1a81151601382618c9e003a12fc7cd1592097c37488190f5635244b8825d0eae192c1ef83d70396210c04e892484bf2e5c4b8825d0f9a2b24562864d0c961f243e387c50f861ee46a286611916098412f809d04b2095c1a9854500ea1eac3d68d490e76476c3598b8b15320cec6a987468a8b19343e387c30d0604243d587591a921ce439d853905f615124b8c7cd15922b1432687c70f8a1f0c950873b05f625c45658d291032072c32f8661108633946458ccf003a485c50e8afc8c0316b43004971958a34a49508ad50f9a2b2456287c90f8a2b4c4b887590d662afc5a3824101922bea569c64d0f861f1c39c85390a06227445c8ad30d192b563e6864d0f861f1c95087390a722b24562864b08e22b442cd8503113a22e456986b30d112b4e3e387c30c9a1cec17d87390a721d6c2a24ad1813a11b2565c1090d0201d250ec2d10a2a1c4a40cca1d00e91f363e187c50c9a192c3e687791a991f369508d4d0f8e1f0c326873b0e7214e42cd8ac50c961f1432086330ef60d4c3e6856b13aa18cc1eb81d305f60fa41f283df06462b2c5688ad3241a305440c8c6295a7316440c8c0695a313144834819837600ec04681a310320582565cc3f241a30e23e6c64d0f9a2a02564c0c31a791c8e3d58722958b256c5404ab9811a00ec9104a9194b629140a8898a95131d645324a87811a2fea542c09d04b12a0e04e825a940f030c33249f5895611b24ddd21b18aa32bc655897381222c824b1c26d0052081a4adc4412541249e1f283d70882157c193491f8e361eba471c6450c660a2c2674831804608bc040480580462012411c3f124a10fae29c850285330fa41f28298826f097459b410d803a100a061ca810c8a043409b8633099e0fac061410d97fe0432402c22f040d0436086865b01861f243e288050cee090c354480595020434400c02f24e51fa63598d408fc300744b1410d8fc204346a247e18cee04dc3e487c50c8a18ec32c87e10d4e135613a84a2821b4a843748ce509aa322c00e81371a262a042208d2913d204342008d4d10f216a490985008e6b2a04220863b0c66170a377c01d23dd059632c8656821b19cc09b863b0c66170c0864137950204dc0b28ce489fb313c63b86fb1859092697783fe82cb030c33a816507e61f243e283e907ae092421c8433086a131414884d509fa1a9c32b847125421cd442184410436087c37489e9199e322c16b801d100913f606183e907ae092421c8433098a135414884350a72059437487c70f861934950884308821cec17d8d2913d2333c64584ff05ae20c2124c1650cea1ba409b87c90f8e1f143e186410c760924354864d0cba072c950884308821ce439d85370a720bec04e825906a615142cd84fd107d15160e592a1108634a49068cce84931f1c3e182490c9a19d4950863b026e19040b286e9088214dc39c81cb10861a8c32e809d08d613f621783e50dd20f7c17c89e9199e322c16b8b0c8493097433a87c50f921a9c061816509aa09241f5c28b039509261248d40850b087c8f8424988e20fa41eb866705221ba46a48c8b1086110466789e905ae4bc20b2c1651a8a09243ab82850dae19d43e287c90cb21a9c31988d7107d092633a87c50f921964353849708e20a1436987e904ba0fcc2318a81098a04d412483eb0f5630a40438b09035a2efa1f5cc21010e2c240d68bb884932fa43d58bf282cb19d41f987c90f8a059432c87e90d4e125c12482850da6238c6ad42858cea19641f9865684931f143e186d504921dea0b2c6750f8e1f143e18d611632357436d873b02ca1de44fa873905f60d4c90d859b1a6614e49068cbb062e3352086c0c30f92))))) (q (q (q (ReplayFast.packedGroup 6 0x1df43c186d50f512c660188663013a19f4587820b040e09641c18b1896bf0e2412c4a67813a19f453384a8838f071c306882d0b0a0f5a533c0310cc6299c23692710b1a181c2f084e707ad2d6e33e84a9107e2d56219923107f718141fd4b4788f20ffa59cc26f0cba1aba308c61124a52c56014826d12c62c3458a820a964716a45f24b21881e1e3a58ec28304ad2c561c18b14963319f45168257075a2c561518298961f082c1a38206961b09b40148963068e082a279c4f30d9d2c26011822f040e0e2c1044b018ace05ba467c65d0cee09ac1ed82590012082c1c788ce8953027423544a5895218e42524aff80462dc257dc73b0e8216243aa4af98c261ed257bc55d0e812bd61a7823e95d7184c3db4ae9869a05aa566c5a915992ac655880c495c316fc60e438584b60e1412b4ad5850e0ac410c43fb8b0e0fea569c4b708bd2b3622f8acba4ae140a564c6770cad1cae1a292af0eaa1cac0b2427384e62b1e1b28258958b21dc55fc88f25c12a9e10c8aa704b52af613a802701a12aee246844507ad2ace04e867d15062ac610c8aa784ae0eac552c34114512a6612d8a2904ad2a161da81690c22075a540c3b50c2a133426781d709ce05a421a4a2d8cfa2a12514c2a9070a0a6250ecc31174228360f481e70046283239ac1e303ce1cd2506c22f00f5281e0f481e3138127d601681e503ce49a24eec983080527561b685c493830a2c07d49bb95c614da4c1d2190a0125f664d866b19a5256e8f5897092ab07a40f180fa927f33243388c9a924f00bc09d492583ca079c09d49238dca143a473c6a90d560e3c471c5ef0f4913a627482a70d9d233e35786a9119b13bc36748bd8c220742444c585110f18341eb48838b7e11b243ac6e30599030615580c090e70d143aa48458b121d4a421c5850a0a15b2312c61d0c4618943ad839f248520562b086dd0a1d1fa61a787548f93211413247c78c2205a41da81d28f8b123c95847c38f86029c05689548f872774054893e8f13161c2ca816e8eeb1b6417382c88d9706c401381388d7f159c91846858b2e1d52324c49f18d9191604a8257075a0962320c5e30bd2144231dc6370366149c0a0813b06924982319c03b0fee201c0758b2b02c101d603a921089bf01d463843fb80ea137a0e3c075038d0fb603a92b687d301d443943df80ea4b0a1ebc0750c910a6603a83ec83971b3c36582a7018709a412b407780ea095c10c821d04d20d041f64075818601d403b83f30f11050e29c842c8187072c5408077013a1a1432883f30186191432083e907be003c1eb802705322a149148281004607dc22a821b086a0c540a1429980ee027434283f3001e0f5c37280270ca2030c322863b0c660b1410d85c5053227d21ebc077013a0fcc00780270d0a4a8436983df150201dc04e83f3001e0fec1eb865112490fee34280c30c8a19041f483df24520a0401181f708aa0fec10d46bd866229f2343c18d14091a1603b83f300ea493a2bfcb150a01091642a82ba819308bc10d40778afe2a0434280c9108601da064c0c30c8a18ec253802b094101de34280270f8a1f0c31d863300ee1afc320868501860f7c1f48281004648a432281f708aa2a041208219137501de3428687159209140048a8107e201d4928867b04b21dd403b86bd0f921f1c06446bd9a261af42d58c668d7b2a041f8807524a21b6c38e8d368d0f2b24689847d17c11a165648875048a2a041f887c90f8a1f0c322863b0c661fa400780990b861df4123824d00ee34c426786bd12462054343868516ed21d654083f10186191431d9293094d210e1f887e8902f272c0a489828ff327040a5897c8fd301d43d6c6e124a11d1e36d92508aff15fc6a64719941a29b40c58b328d8726f4516819314511afe2e1877c8d7b1af455287c90d7a2a9a340c11b00f90916565824480ef1f243e2807715622af43408aba80ef09743e487c5170a01da35cc031040d15fe540895b0afe025454083f125f115fe31d87570c66170406192e31a7a030c322863b094e344c3e48be108fa09143f48b6089fb117c25683eb246111065108a8f0296265a1f2c2fd05710c962b3832486632d0c0c58a1884bf157c2894135820a1dda064c71916c901de3e487c5102d01d6322864100ea032403b866308aa08bc0e54077819201d41f283e9047e01dc039857f04be030c322863b0c662a0422386650d7e034409a86b90882098404c84cf09fa27542e38889110e0cc425b86c3110621d2361c0c30f921f1436187f91aa913f654086b90c8a097c31980c900ea0fa41f2823b047e01cc22386bf04c2026426792db246211042bf807701a2193432580c30f8a1f0c1ef83d7124e0874141824d0ef622244438331096e22f46778c97003a13f2198c0c30662349235cc0c907ca01d41f4823f00f201cc11d825f0c9e1ae4007884315021914320863307ae026426781d5246215b439ac31502d51ae606483e500ea0fa411f8a810d7e01e411d825f0c9a192c3e387c50f861914320863b0c660f7c1eb86b90132133c2e181d524621de41b78255042a1cec0b5856c8d7303241f2807507d208fc03982608193097c689807507d20f94064866104761ae435fc07501860f7c1f48281119a193c95a40c980ea097c06186450c760324331927903f6350469e8d4519ca11dc12286b30d7d) (ReplayFast.packedGroup 6 0x78c0f28b3d14fa0b643c786ed0d061ba452186c315420acc1af52cf80ba05ea966c1e30f824b2e9518a789433078c50b818b0c8e0f9c50c87c1189b1b4453c4a19942e078c0c5899303d2254402e8a6b008e0b441ba864303b2079432383cd0fca06bc38c8a1924ee29c250cc1e503ce145409e4a1783ca0f7431e81e7189a28643d48a1725871c0437f813c9957016c14d8cab02f5285e31e83dd03ca313450c87a70f521b540f189cd073a244c4c9864707ce285c3688a1525861d9c965837113da1c2c32b52cb83ca07a44a0829f0b060cf43df86e903b24b2654d88eb0e994b1e472823aa58707946268a190c7a0f743d387a90daa4afe33d87829a971c743d74c4d83c607944e6839d13260ddc6268a170f0a0cf42c18d4b0efa1ef40f281e9128218d40ec864707ce0f543688a15053e2a6c475874b0e361eda6a5c8a51a9531363c288a5189a4ade3be8d4aa56b1c1c5084c4d8c6a0f543db878503c607944e68993114a079c394872f0e5a27cc0b88149189a4a8633d8780914b18d41ea87570f6a2292501c1e903c6252414f8a5e9317078c0f28a61031a280a343c1e303ca1a1a4bfc1e303ca079c4bf818d131547ce50b818b14f52cf60c585df14f9264e0f181e503ce264c0c58984952b1efc19e8583258d229631e83dd0eae1e9c0f481e303ca191c2d8927f0eb225949508a95052e0a7c45291f3167d2a560f289ff0c7a0f743ab87a71686177c1c081e314ba180c1d487bb03b2191c1f38a9515362434922871b167a4ac63688b3e967b07640f389ad03d2259432183e309c621c42c1875316812a560f18a5d0c060ea40f389ad03d225943dd864307c60764197833d066a2c5c5a08b0b25462cfc271875323b61c6c3988b3b248a2cf42b88a94a547191c1f386d0a543078c0f285b10c7a0f743ab87a724fe1d6432383e70da21acc59f4b8382920cbc5c181cca4ff078c0f2875f0eb61af23acc1e303ca1d64343c68714c549e631a864701320274267526983d207941ee83e70502025401580cea487317c5e4847d18d125de19f832a912702441ae85af12ee1eac44952298b1a0f5a910c6692105486e1508280a43310cc91884390a7230fa90bc36105994846335867122dd2f866ae8be0a3db0a2c10c44a98cfa12a28edc34b0e0e1d52155c2ab0251358e04687da9ac3123c2364d5d886a139c9184d5b800206ec0ad41658da605926abc6db0ce61e0a6aac46d09ca11ba6a9c6730daa1e543c04d51804a10526a6c033096e47da6a4c89508bd351628a81409a83008c42b449d8056127260ec2bb04ba0d4c12c4aa58756082c552928a9113139437086410dc2307444485109a7b15749184d3b803e477a478c50111e21d8269bc7c50c0e11b2699c6d50cb24942698c26315cd34a63348be69a4b07a40f186710cd2270465b432587c6078c1ea81e702d60c940b64cd59a4a021c66a4d25978602245fe4d2181062c9e03e802304752c96010807c94ef0d4c15d4a7583d2079c00f807c936b078c0f38b2514ea05244da49b783c6079c5938a77029226da68ccd0b0cde3292689c6710cda32f2669c00316e1330e3358d0098ef02146618cd319de31da669ccd30112021c5fe4cd399a62f0c66ac08d179103f60f481e301f931de66981e903c6021466a808d011231dc5e14cd599a607a40f18085179231740438bfd1382335267ac671195931de4e08c7699df07a40f18ceb898a03f2672cc730cce31aa669ccd318ca023460b4cd3998602140f481e319a63392674c6710cd232da672c1e903ca027c0428caf019d336e680866b1949325e64b8ba699ab19c46294cd388c203f2661ccc319a6303c0468c5e99a7330c0488ccf811e2ff2664c66b183d331e01380ce95ef1b9418b8af6998702145038cbf0122314c3358c6a997f32a43358d1891fb078c0f388fc997719c462e4c7798ee2f42659ccad0ce233d2124c01d049132be0138bde995720449034ca187021e3a64bc66b176d324e3378bbc991709740f94c858db20b2a63ecbd10cd62f9a545c4ad01f9257e0f481e71516268c02d895e8ee31dc43da4c778ce22f5a5f8c66f17e131c61198bed010531b61a3833f0435319e014827f041531662d68502926b253c0a48934957f00fc2598abf0fa12f1623c8bc489eb020403d858709ea0f5a25cc29f09c612e23ffc33d0b0605e43ff811698ab11cc23a88b2950b0d0415182150479185e19e874883af185c0eb43af8dca2a14167925d075e07542ad8c54950b1b941da8a8503aa31563058512989f16b4280458d8b1a161421a4c478b92171c3038557246109f63a0873b0aa61d5213dc62d0c72133a13cc27d04f20a6213bc27704f60a6261fc4ff187348642004c31876e183c39b87b6985b111421a4437871e10da416c09b098a11aa0e3c3f1085e071c93885e9105930a627991ed0d9d308621992310b0e115260cc2a709d213cc2194c158cf24a02603c31b04392ffe2a084fe97e713d40934831804620c45f6c343043520c603d843f10612fa63d187a90c5a17943db878297c3115421a4bbf8bca1e9a064caff067e03225dcc25904b609ac1338b9785120a625bbc26d16ed2e2e137865d0d552e16330840896ef095c12c864516292dc628d89dc96d709b413784aa96d3164c2c7882c96cf19f41d983ab15052d961dd8aea96c3)) (q (ReplayFast.packedGroup 6 0x195a3a4c6470c7a0fcc1f784a08e130f8c1f3823c8d0718d41ea87b48c4b2b2c22e459f84ba096225cc66718e50cc63da818f831e1d743ad8a7e831f2a2452e417198ca22941ee863d02e21ea495b863d07ba1ea43764171866207940c78171033207a40f1819312724a8c4e784e3053e1f040f38979114a076437484b913a617441bb878f120222ec2be85770b0627244e589d10e0e0a6c4df85b1066a189225cc1e5031e05c40cc81e30326243c1ee863d0f4e1b54550863d07ba1e9c0c781710332064c25c867b16c112e60f281e30c7a0f743d3890f03ce1d9c2bd813c8663063c0b8819903ca078c0c9890f03ce18d41ee863d07aa17dc2fd85a50b4617e44e585b1138e1edc3da87330d8e19e432b87810f521c24385813c82e307a40f1864707ce05c44a486830c8e0f9c368818f12fe0cc44c5858303b2078c0f281711386174c2cf87490b6217ec45d88d303d2252452f86b309711d260c7897f0662262c0f181e502e2270c2e9863503b20f543a487b70e362a52420d2e902f51d260c783311316078c0f281711386174c4bf85f70b4a168c2fc8a5b14ae160c0f189150c6a0f7431e83d50f6e1ed438d87330d8e19e43c086570f521ba4384861725ee2962363c6350c8e13242ae8d0c8663167c0f18171031e07943638749066217dc2fd8a5b053616c22cfc1e302e2191c1f387c10b3d1d260f1817103ca270c0c7897f0c860f8c2be85770b02296452d8a53053616c49518a030e921d4c3aa91db0e621bfc51e8a450d0e0dec19a83a311851d260f181e9129207944e186470c7a027c053886914a91b1e0f181e91292191c1f3868389c6167a198c18f03c607940b889c30ba6076445d886f0c56240492092a525d20cc22cfc6d114bd0cc60c781e303ca05c44e181910ba625fc452864307c60cc437487548663078c0f4894903ca270c1ee863d1942298c3d486ff0e02296451e833506f24b3c3414171831e07941ee863d03ce0cc43d481712586262a0b8c1e5031e06349518a010bfa078c0b885b10f7607a449e84e30c7a0f7419887a90dd21e9c5b0867912fe0cf42c181d91a221d342cf89e8866305c445292b682e307940c7818d0c8e0f9c0b886d1140105c60c7818d0c6a07941ea87b70f6a1c6c36d817113161b1c2e88a050ece0cc2363c18f12fe160c19e81e903ca063449e84e30f8217f40ec83dd0c7a22ec47487490dd21ea4950417187aa07940c6897f07c6078c1ee83e703ce1c3414d89ef02e20524620433183ca24441ee863d0ba2173450289fd0af61ea20c7c18f0c8e0f9c95881e7031e26b43638b410b060cf4420891b03ca27fc0f4896503c629740ec83dd0c7a0a7c271886306621e9c3d486d5143207141bc8b0b15431c2c9284a1983ce26b40f4896503c629740e081bd074a0e843ff8ad9162e22a6023805b150a2a4a0e2c1c509c60a7c43883cd0352200c64788fb037605da0e2c29f0389218e14f8583067a0e0443181c5838a06fc1e68c8f02ed218e1c085df09c60a7c2c1833d10e206f405f46c79082063c0f389ad03ca07a44b281e314ba229432188630d8e0ce4197833515262c5c58592a30e1a2cfc2d884e30c061fa40f389ad03ca27fc0f18a5d03b21ba4383870116760cc42ec857d164121060c7864707ce1f0495846c7831e29ec431884103ce26b40f289ff03d225940f18a5d114a190c1f181d9079a4aec647862914322a4c02d86c7167622a43aa4a19831e29ec431884103d2259445292a31432138c59f4a7b83c629740f283a9074216c43868b1690c707940c789ff03c629741ee863d06f20e045858863066128660f389ad03ca27fc0f18a5d0c8607641e692bb191e18a43f488a9167617642be8871037e05da50bcc8f0b024b3a454c6e90dfe0cc42ef878e908307a44b2829f25462cfa0c7c8a503d2078c0ec81e51326285c0c5837512a2063c30d86230c3a15f42bb858314e229cc53d8229053616c41af872d15360a7c965472d8c86078c19c8335144e290c38387e886bf190c1f181e3121a240c3d7871b0ea21ba437f835e853718d41ea872d0f6d08a60f181e507320e7c525870d0b61063e0f18a17031607a44a88375132607640f2818f144e016c14d8339115216c49518a790f82138c485839914961c3453d8d0f06720a6c02d81e303ca0f741f3809f014a1b0c0bd8281102607ac420822892170ce465548a993260ce40f481e3031625441ba81d90f760e7c655418f83c6285c0c581e912a2264c45281d903ca0f7431e92cd031e0f04197833d066a292c53d8a43254629e4271870d0b621cbc38d873114e617fc3d7890b11762cf4431c7010f511cbe32183e30ea51c3631a83d50e5e1eda0c7ca170316078c48b81e5031e0e6c1cc839f146e292c2d8870d0ddb18d41ea86ec8e1b08541f183dd0c7a0f9c3d387a90ece4b1a376c7b70f6a1b6c950418f942e062c0f481e312a2191c1f3818f053e31320c7ca1703164b340f18375114a190c0ec8a9b12061bb4521818f14f61fa43748701167a0d7e3c78a7c831f285c0c581e30dda290c4c981e912a207649668375240e20441e692cf254629e43f2886710c62a6c4548903031e0f7431e835f0f521ba43868a710bb21a0a376c1d9142e062c9668375240e20444c98a1902f51a0e0bd81af0a3e01240298bfa86bf285c1ba818b114a) (q (ReplayFast.packedGroup 6 0x1c6c3d7890d15360ce419789d9033b4b144f9418f8d7a063c08cc7570c6a0f540f181e518ca1af408a811913fd063e0f2811513fe0ddc3de817b03c627341ce81e7130a31940b8867f0c860f8c0ec879111f22404481890515360cbc19e833513e628144f6870d0b62180c3d788bb0e3615f495a875082f7079408a89ff03c627341ce81e7130a07a44a0891318ca05c433f864303b2189c30f84dd09c61c6450a869d0d1e1a6435e89e102f61e444818a9b065e0cf44f9872b140905ee632863503c607941ea875702331d6c3da85b0822b31940b8867f03c606744c9818b031e06f408a83c106b608a4502858302321af459e82d911fe20440bd8c65033a062c0f181e912a2264c0c781bd022a0e6c51b83990662292a08ccc65033a264c0c5818f037a04540f181e5073e16c41cd8a370732292c0f4895106ea05c433f829b142a046436186a103c6245c31a83d50389046627180a504ca211c40181190663011c02d8a85144d0a6e0f189170c6a0f5434b81c58f6a1d1c3db41bd83d2078c632819d031625440b881e50f821ef450a8a7d0d321a6c53680d3014e2e4a0c7c1e903c631940ce818b12a205c431a81e507aa0a5c14f86c3142a1a4434d818f0f6a1edc0d7c6db0f01063e0f481e318ca06740c58951053e28540b881e5052e1b0c34e8a6d0d362cf435e83750cfe063c16c89010fca06ba08ac1e318ca06740c58375132607640f283dd0c7a045430d861d0aee15f42c18a7314e2281414d872d0b622a6c1af875724fe1bfc3d2411583c631940ce818b132605c433f81e5022a0cbc19e833514962814521870d0b62069c35e8b3d24fe0b6447c8905037a17fc53987310e5d06f63d7871b0e5d069e0b8864307ba18f420c87011aae1e9208ac1e903c631940ce818b12a20dd44c9864303b2079432387cb25760f3444b86b1191e285c53581bd022a069c43885dd0bb21c640bd882714e1069e632819d0316078c53581710cfe191c1f381a70d8a1b3c50a41a78c3203640f18c65033a062c48b81e912a205c433f863503ca191c1ea84bd14de133c26884570cea10bc53985ff0b621ed43db86db0f021a7c53680a7090904560ec819d06ea4aec0de8a9b12061f2c32a81e903c631940c5895102e219fc31a81e507aa069c08a8619014a029c36187190d4a1af43c88757066106f60f481e318ca06740c5895106ea05c433f81e509ba138c38c8a150d3a1b0c05287c8834f1f2c4388655035204520cec1e7135a067450285830f7e0f240d381e912ca078c52e8c6503b2298c59f829f09c607140e081bd074a0e843ff8ad9115227ba0cec64307c61d546328a7b079206740d381e912ca079c4d681e314ba05c433f81d903ca354c34185b10f76298c59f829f038a2a6c30e857d12062cec3c986ff16850f260ce81a703d225940f389ad03c6297463281710cfe07640f283cb065e0cf419a89ef140a2c2c38685b10c060f2438087070d7a2cec2ef857d0f2620ac48080a5014e22ec555871909c61a7459f43c983ce26b419e8a05065e27bc3218872833b079c4d686430dd20674197833d13de21cc50243798dc2195a0cec1e912ca0de45558297034e079c4d68c6503b20f24311861d0b06067450287e514f60f321e4c1e912ca0de455580a5052e079c4d68c650c86078c0f286470c422cc41e4861f0bba176468787191676209e0239276879307a44b281e7135a0de455580a5052e1ba40d381e314ba319432181d9033a246441387e500b6204454981770fd206f450287bf07990de637481a703d225940f389ad03c6297463281710c860f8c47d86bd0f7a177c1bc83c9053e2cfc3aa869d140a2ccc2c184dd014e042c4688827037e20440bb437991f61af42ef81e912ca078c52e81710cfe18d43238863167e1a7459984dd014e20a432a8897022a121406c80dd06f120a60f4896502e223ec35e8863167e1a7459981a7105206ba431c7bd03d225940f389ad03c62974632864307c607644318755140923ee0d381e912ca05c434d86a5167e2ccc05385dd11f620a408548fb83d22594271829f02e219fc31a86470caa225c35888fb090a1b1406c84b706f3115c2678b34834f31940b883c5078e0df40d3837907022aac5858b430d362cfc56581e912ca138c0f389ad0c86343c2be85831676476c5024acb95562c2c0f4896503ce26b41f183e7008e016c9428a92881f1e4c26e840e8fbf0a7c27187de95431a643ac48d989c62364560478b98ca2b2c0b88d530dd219fc0f181e503ce1a0c2d892c303c607944e183a90bfa190c1f186870eb21744550878a959705c46a986e918ca19fc32183e303c607940c981990d0616c43af85fb073e29e44e983770f1a2a8647c890515131ebc38d875294f3079c0f292c285b7078c0f28c6502e2354c34185b1139a0e744c986e903b20d5c93f835d0e0227b419a92bb253a0b6a50ac1e303ca28540c58a7894ff2f045de87ab176d298e32383e70d9d28166328a0516811af663281e303ca1af2522c26f04a928660c589ec940b078c0f291f293df31940f181e5162e29140c689ee93d3078c0f3816c8d3f19cc34f8b4892df1e043be86db15d5255e0f481e512ae029c4ef491b8cde31ca469c66b18a5230e0f481e314de25bc06d8ae4914b00ec8fb48698dba157428947678dbe0c5c167475d87ea) (ReplayFast.packedGroup 6 0x16740788d38817f079406d8c65017e06344bf829b0b9e17344fe82d902e2319406d829b0ba21a1c05f818d03ca07a449e8a631402138c14f8911022a25fc19e85830cfe078c08780d9037603740bc89fb102606fc35885b10d661b1216cc1e505b227e2087c1e903ca24f4271829f021d0b660f481e5127a190c323804700ba49dc4fb429b83d2079406d8c65017e063449e8a63140217f408a897f0b061efc0b8867f03b2236208cc1e501b631940c681e9127a065c08a897f067a0f8c1f3804700a6012411e8a850fae08344f7885302920aec1824117823218ac3f38116837b07a40f2893d0cfe076430f84dd13f21a7434c89e10d0e2a6c4818790833b1a74361837d014a246205fc1e3017e288c08a80db18ca05c44bf81e303d2252402d833d0b0619fc42088d51582298c52f40bf8c8e0f9c0de80db03c607944e185d303d2252408a8c6512fe0cf43df81710cfe07640ce85b1053602fc26e84e309ae295452f8a570d3a1a6427486c30d0e28cc1be8791074e48fa05fcc6501b6078c0f285b1053617ec4e185d3022a25fc2c187bf02e219fc321863507c607641ee863d07aa079c45d890105b21a1c3d286731aae1e0c37186e1017e0514193856d15210a6e1ee863d0eae1e943ac41c580ba13840d3c8410c55067606d81e303ca270c2e9811518ca25fc19e85830f7e05c40ce81e3122a07a44a4864707ce069c3678a5e834f18d41f181d907ce0f54271862b10821edc3da80470ce61b6c198419d83c6245463280db02e218d41ea85a50b4617e42fb8a5714b61edc3da86c70e6619cc0ce8780822b036c632864307c6078c08a818d032629843aa80db18ca04540c681930c8e0f9c0d381bd8d9e280a0d3c6e9022a319406d8193031a078c5308a790d0e0e042e981710cfe1e4c47c890503ca354c34185b10eb217ec32183e3034e0f0454441a78dd2045463280db032606340f18a6114f21a1c1c085d302e219fc3c9890303ca354c34185b10f76076454d81a7074627ba0d3c1e3122a190c33b872a822b036c632864307c604543c58754831f159c21a417b80362dd208ac1e303ca262c0cc89d081b7045406d8c6503ca27fc0f48941053e298c50a41198376070c3f1817881b7078c0f28115139a079c4c281e9128227fc4898c6502e20f8c1f38119037a03640dd80dd141e06fc06d83c506e60dc44ef89ed034e28142c1817b02f2011c02d928513b105ee0b881e5022a04644ff80db18ca0dcc4ef869b142a05ec33f88130d621b2206dc1e303ca31940b88115122604640de80d9139a07a44a080dd141e06fc2d887bb0536070c0dd89ff073a079c4c2864307c6076406d81c5140a063c4339207120a20443d781790e3615f43a886ff142107162c1833d241506fe31a864707aa1ed4267819d8d3e19cc93c846c81b70a6c0f2811503c627340f48941037a036c4f28c650386036408c89ff073a079c4c2891302e20f8c0ec83e7008e016c4ec81bf140a1efc19e8867240e241495681c50ce6067419c85b0833b07941f383d50f5e1c840ce429b83ca04540f189cd18ca04644ff839d03ce26140ec83dd0c7a0a6a0dec11903ca04544ff8c6503c627341ce81e7130a07641ee863d037a0a6e3ab83570f4a1ba434185b10f760b6c5028583067a4b220dec11903ca04544ff8c6503c627340ca81e7130a07a44a08171037a011c02d8053009227643eb883705360dcc1b889df03de27b434a8aa903ea0314600429b83ce079408a8985023207a44a081bd00b627640df8a05067a1efc4ff81e3139a011c1ce891302e20f8c0ec83e7079a481c41792ad038a19cc14d83398eca0cc6228823e853705c433981e5022a27fc0f189cd073a079c4c28c6507c607641ea85b11aae1e0c30186e3039a2e0c0a2832713e507160f381e5022a26144ec81bf140a0cf42c183dd0c7a1e94374874c837f079c0f2864325861fa20dec11902f6079408a89ff03c627341ce81e9128205c432183e303b2045c40181bd037e28143a8818f0832354c4f68b9906e20f320dfc1e503d204544a0817b022e200c08c89ff03c627341ce81e7130a05c4321863507c607641ea87bf067a1ffc1e681450292052c1b9837113e6284c4ef89ed064e15b434a86a105821d720dec1e503d204544a0817b022e1fec482880313fe078c4e6839d03ce2614632871b037a28143ff8149029606fc4f98a130f5e1cdc2d841bd8232079408a89ff03c627341ce891302e207640c781bd079a0dcc1b889df13da1a5435081a70e52195a0dec1e5022a27fc4898c6502e2078c3e087bb173228542d886730eca1a5c32b418f83ce079408a8985065e0cd44f989ed0e1a069a08cc17b03ca04544ff8c6503c627340ca839d03d2250435e818f0c32176c2eb87191422046437685b10efa06f414d81170ff60714482891e8537079c0f2898503d2250402e80530092282c5fd8229880a33b20e2c11903ca04544ff86bd06ee1ef40f189cd073a079c4c281710cfe190c1f181d90ffa200c31483cd0f1a0cf43748751140906f6376877d03c6079463285b1023204544e681e91282244c0b886350c8e036406d80dd13ca283c0de84cf143e28b41218bf5020e06b453f41bd83ca04540f189cd03d2250406d89e501b2319437685b1031e046430c89ff0d7a0ddc3de839d03ce26140ec83e707aa)))) (q (q (ReplayFast.packedGroup 6 0x13a627486ac8d2f0b5c340469593061002349c6831e6d1a462d5845c8d1f20dc343c8530d031a040f846858c9a1cf439d858b0c1e15aa341c6691ead1a0610f92350571195618b82ca8c930c54165463b914621f427f8421080118ae02086188c47188c33586691e25188e3118f188c4f0db450f46238ce23cea310cf170c3f19ac7ab461d8bc217a4236461b8c32228c46f461981221f6a30bc5ab103117f616b91fa80d304fc0ba80688bf70db40de45f98c9e141a2efc25d163917762df835f111211ba2edc5e107ad17662d5809123f10f9616b83e48ba729dc12c45d188e204320bcc27102f1125624a83d68b9f171402445cb85ae17261ae85ad2429169693092630b1610c22bbc13924d60502270c59b09c1147e23584e396aa11ba270c47108d9137644f850080ef19dc03b44d783c2242a25ec08b178912160478abe8833077c54a440f845e20c21e5c6611549071e33181c687930eb458a43c788862aea1e1caa704390f06013863a87030e0441543bf891e34da1dec0130dcd0e9e1448218874b2acc10e439f850e2d121cdc01f0d010e6633b8a4480b7160c02d437d8cea35821bbc65f005e14d495c43758dca144a1b9c09b19d50dc6302884284e719ec139435f8cf2220a1adc099140d0d5e04c89c086731b94917433187761eda182c3b310c90b6e33e8ad08227197408940bf876202fa16cc09b19dd0a7e32e8c6683af0ef40eb429b8b261fa214bc3510d090a4e1f78b6884cb196c32442298cfa2a0a0ecc6e5059d06fe3319270837b1b9416641af87e6493a0d3c21b043a08b41158b96833b13ac0924191872617ac3d341798cf62b1a0b8c5cb0c5a172208cc3210439045e2c78754822b0e243b487a4822700a413f820681b73cdc7ab84b11e7d02fe3b986090f69016e19e874a809318d40f181e507aa05c463280bf0b6201243da87b70ce606ba024c1e303ca319405f85b101b601240cc819302e2044c02d85a503d224e448786830ce61d9434f8657138a1a8436180d3015228b45ec41138eae1a0a02dc1e303ca319405f85b1022a036c024819303ce06644bc858303d224e43df81710cfe18d40ec83d502260efc0c8805b13a61e4448088bb09ba138c26b89c5139e271c347896f0f69016e0b881150f7e319406d8049032606640f181e703ca25e42c18113077e02fc2d8819102f221241e181e91272243c33f863503b20f5402d88b50d62045c4e2819d02321b0a0cec0a904c9045e33f81e303ca1a6408b89ce8323078c0f2890f07ba18f42e885cf0b9a274c4e289c90d261a7c2bd87a4822f07940f481e3158224e2089c1e303ca319405f85b1022a036c024819303ce06644bc8583121e1efc0b8863507aa044c08b86c306e605e42e885cf13a6271434f87b482f3240c33f81e303b20794315879100b6274a08bc1e503d2078c49c81d9022e18ac26e84e3138a1a744e7411783c607940bc4113822a319406d80490326078c0f381e5033225e419e81e912721efc0b881d9022e1b0c08981798ba2173c4e986a51389044e63281e503c6036c024819903b204543df819303d224e40f38979067a045c36180bf0b62243c0b8863507aa044c4e981198d2a1a845a487b4822f0dcc14b8a9a8227045463280db0092064c0f181e703ca06644bc833d0b0607a449c87bf02e219fc0ec83770f222a6c480829f052e22ec4e786c309ba1a744e240bf822a319406d80490326078c0f381e5033225e419e858303d224e43df81710cfe07643af85fb073e02fc4e985d106ee1e44480890311762a6c26e84e3052e27144e7869d0d8502fe024839f01b60454632819303c6079c0f2819912f20cf40f489390f7e05c433f81d9017e173c4e286990d4a273c36183730fbd02fe0b88c6501b601240c9819900b60e7c2fd875f022a078c0f381e512f2160c3df81d910da24146a5405b83ca07a40f1893909ba138c4e28699139d012608a87bf01b631940b881e903c607640f2897f0b060cf405f8d5300b606342e989490d0616c42fd81c501b6078c0f28c6502e202fc6a9805b031a1a0c2d885fb03d225242e986e9022a25fc2c187bf03b2012426e88bb11d2044a024c0db18ca016c0c681e303ca05c405f8d530d0616c42fd81e9129206442e986e9022a25fc19e85830f7e2954024819d03c607a44a481d914be138c0d3410fa54a203a024c1e314aa294c0f489490b06190c323804700a601245fd811708aa238420292a50a3e296202dc171017e354c63280db12fe07a40f181e5127a270c0cb810f00ba014c02489f700b6173c2e685a113f22fec11489fc80b7036c63281e303ca270c0f4893d12fe05c405f8d530d0616c41d485fd0dd2045419e85830f7e076402d811711d223ac45d8a9b09ba138c4fc8a010d3a1a644f041178b06044e38e861680b707940f4893d18ca036c4bf810f00b6275c0f189c302e202fc6a986830b620ea42fe81150b061efc33f81d9053e0a5c14981131402276c4f1886d11761a6c42d89010d0e22c408c410f83c607946328171017e354c34185b101b6270c2fe81e9127a1ba408a897f067a160c3df867f03b2043c0bc8a01022e0f1c14b89db0d3a1a6c4fc840f0d0d045e0f281d912fe07a449e81e3138617f40bc8a010752045c26e81bd154227e20bcc29f09c6045a087cc6502e202fc6a980db0b42) (ReplayFast.packedGroup 6 0x2240468e3696ab09b45714b498a36294e00d8a529293006c4a44b4584da082a5a1c67b04b52d062d7845c8e23199c862419183221c4259fc6e324a12cf65848ab7045e201410d820905420ecc6368298967711dc0488c9c966b199c8164b338346054c15e4b3198da01d2594c6672171239633d88e493db1cf439c89ed24612c861d887b6963b2ddc13687c0962f12dc9704b158e2e1c3c1a58844961700cc6b1450b8c3a142a583c47701222eea575c59317c10de633c837895d30b4438b4ae5807a294a4ffc9ff20c92b662d5809108ee20ca56ac6671bc92a6e54d911295a33eec3358f88959700f43fd4ac788e20b6a560c64d0ace1cf2395c30d0e552afe3338fd295770d4c15e4ab39fa62ac63338fce8d1700f46b1447f8d161a2423f878e95570bf45ac4aa98036399a553c2fd1a3d2a9621a829b0e792a8633390829537199c8874a97887214542004a4188e2290254ac7dd10aa1a5a549c66723112a46335916e94df29bc7aa4a8996fa25c2530ca6122d92a1e3359106898f131c26083d69507158c263923094ff19ac8d34a7d887225ca40fc81f057920ce419840294f719ac8de477d8b561df253cc5ab01221f6c3bec8a3112a237c29c877c94ef19748134a738cba45b2396c2870e5929c61e7921a94df19647ac4a6b85a2069427d813d02ea0572531c1e707ba07941f182f90279298632c917094bb02247174a5ba0de2966335903c8e5b0a243964a57806a361252ac70b0ef5294e240808716e9290e521910e948b01045ba4a438cd6424a511c4771445290601d8a86947b068c0ab82bc946f20740d14a339fd2289e335902894471a444b9888b0872304250cc66b2105285e00e906492b71a444b9888b0872256a50ac08f2449284e8598a118cd64632507c0351b25282e90890a8940f06ec94b4a058cd63b02270c4e10805138e16c84e29407131416c8b5a94032d6c48783a493ff19848b849fd914621f440949f393e6420a4fdc10d09c3138428049f98076358a4fbc1970a0527ce335904093df1cf44f6c3b715f127ae240882c93cb11845aa49e38aa610d2416c26315d9138e41684c509c5278604885ab152d1a46048869093bf11dc4e148fb812212cc4748d4883af193432581d68f0712cc22f472191f6197c32d91be856f2dcc15b41d78e4249740eb878293b72b5436649d9a31e197c89749cd939a197432c908493af41b4330918e93a73f7c330902a93a33f3432c8fd0939f432432c90cc885310a446f49cda10219848df49c9a34a19648d449c7a31619648c749c3812216ac92c81098a3604224e0c03f1ac612cc44a92e0937f007400d8e648fe71fcc41b49ad8cd24632212c51b084926860468e52933f443432c911093271964761498b8c2a074a4c4c26323c12616748865f1d85260e8d4865f226d25fe8158659204d25e62408263016925960438eea92a319a48874949890202245ba494181121f6a215c0171aed10962158425187d0676157819c887f01ec21f8080927b12040448bfa912f225c32e8663227d247e3348ec092330b5c347491781121f5a48ac0870fad244e0438bfa92231fdc073481f8346207c429490f850612b437d490d82ea056a485c23715fe0bcc14c49058a6e04f2481c6710cd2432a480c03f0dd515fe28a857e91f7450c32c913e91f308741a0821891d72e1c42648e9807e358a470c669238908de11b88d985de081246bc51b20552356334902891a30c3c10e48cb85a207c245dc64b116b0a2c558896891630a2c08c48a9843208741a0823e913f19a48a04897a0b6196c84046958a361a52444c1532419221e44d920d100e06540b048838642086a43bc85511ed219e02185410c3521961b6825889bb16ac04884dc90c702442d586191a91132631686390991216e33391aa909319a48d348478cd246e2421c2a50531210618b8968906b010c44f8bfe906747a443b48318c9a485a415c607250d20a60be87d90c2205aa413d2eb153a31ec4b84813a0861002408c38304b1203e3fe8f169007157c21a47ff8446364a3fec66f1eb51fee23b8d2a89e319ac7af446f86c20e2c12c40d588de11ac30288d6819b033427880d48fcf0a4412d47e385f20e3409d47df86961d523e5c3490b1649823e4c0911df11f060f281e901991eee0d281a08f730c5c10b47af87160e0c51647a78f0e1d823c9c68d117220ca3c6c3b300e906ce0d980d48f173d6428d8f4a8efb2ca440c477381ae0aea27bc4cd09ed1da601381b104e203323b2c43b17f51d7e79e851b1e6912561dd873a8917122c24a475d889201f23adc3cf07b60f6419388ca8eb319343ac41938eb61d744df819314851d760cc8a188eb727ac585818d14791d463b687508eb315342c6850e8ea30e243d2416782fa05fc0b3821b0e9b0874151823e8e6711bc6aa88868e5f0c34574821a8e5b0a64187872b8466086a394cb071476052c4cf47218c16074238ec71d148205244d0471d82ae05444c4471983ce079409c470d9eb61c1e3338f568e030a9409346ff984e199c60f46ed9e1a199c78546e78c9e02e2364c21f05f6085a0bcc09502f11b1e0f887b910691b161dd87b48d871934325839507be1dea35ec5e50f411ac634f8f368d4b10ec6c9469f8cd219b47b1469d84ba0d4c516469b8fba215434046998b5625cc28084391871)) (q (ReplayFast.packedGroup 6 0x4b7428d91ca83af06541f9822703ae280c92c833a83af02740ca82fd0082280c42585750d39042e3f2810a81ab282c109864b09c6075c06a862125ba146c82086612199084e0eb8a0b07e6280c0d787470da6328c28d92dd0c41075e06a8a0b03ae280c0ef808d0c41077e17e8041154e2aac5b487d30fb61f3c1a9835d06b20d5428d880b118e20ec5168229139a077c12e8283247a084c19982dd253a4a0c95d88ff053a11fa0ebc3f3182a280c68240eb84de2b8a06ac29501aa282c09b81450c96138c0eb82270c96138c31092dd0c4200ec04687d1249606ec86690cb0cb2177c1a98a2d0452097414182a123c203ac3668291056a1ad45b38a4c8bbf00ec04687d310a2202c28a81bb113104de501866b013a0104310808d154e001c1a992010aea28b409b8e1081ab0a542ef84f90c960354683862118224342683c4f90c960354682c66b0c4230448e445df8c9642a404e83f305fa45d41ae8c1125c60af42ef862298cf166c51b4295852a1e2e1f987468bbf0bf402085df1d3e34ec6fd4295a59a34140f5822714060a54651822718ce13e4608878a9a0b089c8b84ca780764902651d0d918223c6a5e3c66923b12dde334919a958f02347a148bb86b622ea535c3530b3e4782503c2d102ea04fa45bd2df158e2fea44cca37025e29ac15d480d8cce37620cdc09516ed06562a18041101a49044298cfd032a066c90e48718cd64762426caa725c602346138f0d16ee38e2425c67d013a177c15e835306ba28b47b5825d011a20f68f18b368bbf088c426884b1076480410985df166d1a7671092771b2d06560208bc7032a490229ec04114f10cee04e801d21ae3d9c020808d0fae2a9c41b83530aea28b409b8e1e852b4b745038f68844f19f428d869c844316ac04882210a36042416b84dd113248545558035240222dc1ac83551946329c0f881f30dee0cec14a8226844302448568d051a0e010417e8aa7155619ec30d84dd0fa20d4c1ac835505a20b4c29e85150fe208841418b4304aa002404a825d02823a940d292a2844302443eb883d09ba084c11085d908e621c2976c5ab01220d743be882110aa2ccc30c52e9a4c218dc0db52e58042215a555c041155542be00e851b0b96137402090ae9dfb460493890ac9b83008c10448bb813222ea627d1ed05160a3c54c44e1914621f427049fb8042370234ec09d003a0b5c34e88a310fa27ea503c35d189e281c4518855057a0bf477e85cb1e354b8e00d8089154d035604d84c501aa31ea503c35d0b5a02345034b6d87e62db296ec08d00762da2963c099258d4b5e05c8eb089c7026c271528d8f2a4a3261fc66d0cd240ca584c67b163923ae8af866722b5201600e8c3e874f2c24506822f100a099c1d348878cce45ca0cbc0430a820c0492088870336065c4758cfc910f010c2a088870a054b4e2c2873c851f0c74147821c83bf076c0ef815aa5a3087439d873d0c1e1b121d3c3a705314b3e335917ca59b1b4c0d7494180362502965c8f70ec14b1e1458385258d4b264b491ed16ce2d5a963c0c512d20eac1b752c58cd619bc8bd4fb79f6e199c7d952c3a306199c8be52b78b5a458295ac66b22f54ac62e282da901b010440687d6a55f3e0c3338f80a0a7199c8294b698fb62dd4451847116d21402952c9f90ef92f9628d8be4824f0abc09347b38c1e1eca951c479016921de43b8762a50b00ec93fc08f0fad49ae92c91b293ef19bc935480d8a86203445089f6a4ef0234938c35d154d49ae335908ca4bb2e3c82252598daa4942927c66721a949062a183010fa64b7c405885102c2066467e523f8602150c30052358076023c5964a95803a146c54a89fca45f1e5438b51d38cde474a90ccb99153e0a62905c6350c8615b45f05207898648c27f5c66f1fd5474e33591d29d9711e476551fb837618ca7f5c66b238d39ee23c8e7a9657199c7f5472391262cac39151f3a382199c8de51e99c2a199c70851db8b8601228dfcb352051462633b8164a27f19ac8e451118c8618f429b8a62a21318f42e250c58cd6382a85ac1bb03454216137820aa10311e4695507390aa1df2553c041154d28f640d885114793be62d588aa9caf3be40438e56a07b40740478efa97cb2f9490c4f898a3627f27b1c47918192cb62d488ab8fb64b7c44a8b2c9027146c409454b9156152a2e5c51b0b953d7e33591949e7719ac7e34f1994fa30e2789c66b1f9d35860198dde8d2b16b434a4c398a3630e408445cf87aa18f41ee836f0b9d355e2d48d4d811e35326a5c5ab21753526473820a97cb16a42568be49a6f4abc38a4c9d993a441a68fc667212d343e337919e99df43ec33390fe99d7183c3da4cab965219ac337919a96532ca485a4ca186ba33f401d808d01ad1c46388866f0cd646da388c71121812cee43e88951675216e42d91a68d3b1f7442a81f30d3a0aea64ec6672211323e33590bc98f7131491849f793ee2f1a5e2c08d007606ec5e287d298e7199c8144c678cd6475a626c66b206530462d6835d146f023401d81bb146e1f4a4f7c9ef0e71245e00d891697ff006c76848718a32145c4384bc5901605825ddc35d15712b1e2cd8ac6973309ac5a64b978c7218c427685c508d12e4e17d8aba967b283459e4b87811e022c7144b83a19e1d1c8684b7d86ba0af25b9c66720e52da62cd82da96c3) (q (ReplayFast.packedGroup 6 0x17761ed86c2897b006c25e45cb812a2c221bcc3f306f114f633c85dc881f0f8420743818f7a0e0209bc099026d135e33892c488ff00b45cc441f87ea1eb211bc02d046d0efe04a876886e71b7432a435b8cf621921acc675077d0446012811083c31b5c61241c583c207121aac66b1b29075e0368a2682bf19ac71b415b82be281c15c406d80da005c00d801102b60cec0eb9249001e193c59e8b1d1aed065e04c800f0ca60312036c15b05ba01b42a0819710ce46441ac83551e7d0d66036886706760b740218541011a06ec3e78835100e145428d815d231e05d401682f7027d0cee036833b003a488219dc33b05ba01b42a0886720da0d6479f808d12022f1441a883710a6177c15a868086b3219c0cb91910a820d5604c8969026e0bec33d860123250cee036867105ba42cc820801d10cd0b7604e82dd07e6487a16ec3f305ba006c00e80b91cd10b7604e83f302b6003c0368197008615040a2833b05ba02345e288b705f6107c68d821c85bb19f41f98f5b1e12089c7ac840914de0b7401086a512790cee33e82b3018906560138ec482b7240c03640c187e2477a036c15b07e201b400b801b00220304007819503af02546bb8bdf156e0a241438243121503060ad83f100da0044949806d002e006c6bb815b07e206546a080c100da006c00181d71d520b7417e85ab0376207c1a9835d1d8e2394761810913be226c75f863305060e620cac15b07e201b4008929300da007400d8e6882b7282c0368017003600440ad81950ca600343278b3d163a35c20cad2931d3d056e50b806c818b25a48f680c5026e0eac5ab4155802203561f992aa81830fcc0368011255501b603680d502aa056c0ca8a230122030433d8295067647046538f548677056c06082210cf60a540ca8a7912e600ec21c8c391eb103060aa815b032a4bb40488145056603048e78ca71eb905560ca815b144605140aa835306760d549528f5486ab06541f8815b06aa1d1c511867b0db605140aa8353067611449528a6f152a3c221aac15b032a05140aa835306764bb41f88f5d007627e426e8b3b0a36056219dc3f11506026414591ed051e003c12981d3055207dc1ab833380d622a2110c6d50ce61964453419582b60654110867b06650a561ad829486674644688854306022f1479f8295813222d2110c14505660304110808d0076304492091a281830fc404c828b12d247b4963800f068219dc19383cf25360ed4129835703ee0302110cf47247e3d22109c283168506560ad83f1032a19ec94088bb1e7e023401d81bb13f2001c3e787d713fa480440388530a2a146c4eb89c70bbe02e434082131d520084240882d1c0906560ad83f1028a0acc1fb919318223cfc541809912d247b4963828f001e0bec32881d30c02241c1ab853913de01ac575843482b70fc4509815b03be05541ae8041032a186426e88950a3627848e791cb1a6647020adca130e3614f40aa835d07e22e0c5118f19139d05668e691892385035606a815b052a05541a9835d22e645d42a183010cf62f140ac415b81aa45cc0ca90a881ab088401d89f91146225406a829502aa137408489e10a2a023401d87d310a21f3c4038007240206ec8b6917102b619dc0b2800b04261a0206ac22113f22254451806d22ae04244f080d502b741948b680eb22e10356110815b0db600ec036808d22ae137428a89f9112a2784451810901aa45b48548a610f2a2ba4555415b80da056a14ac06d22ad0886505806d22ae05541a9835d22ea19ec0acc0c51e6d05562d5809102aa186c3e88a3d0fa505562d5809102aa068c40d884f113a0af40ac88de82ab0554444415ba2ae42a48ba809124e10356110806d01aa172c857916081ab45740488efc80db0354036815b052a0fcc0a284f907ee0274500800f0042482a14ac3f709f2051438683f309c6026c2628c7b0cf219d42198587172e15b422a862d0c0a34ec255846882b701b40ad808d007649048b9415b80da03540a282b325921ac2036c0d502b601b44fc829513fa146c046803b0f9e0fcc04e867d001e28041f383330812198419d8575050622a2199c02d192101b604e829507ee13e40a2806d07e6487c784421385a20ad4109429587ee13e40a2806d07e60a54046808905bb02e4719429587ee13e40a2806d06660fcc04e800f0cfa07ac00387cf0fa64804428829505060a1c16e833b83761bec31984ad05f610cc28f821b07c601cc11f42dd800e48043e887f10cfa2a541f98f5905ba059405c8f551c66098c240893d23e2017c0594333807600d416ec09d0aea364a036cb6d09c6026c2628c7b15060a3c33c84330aa6074c5cb845500da0dca14ec02d13f5056e06a809d0cfa04dc14e80d502b60b7460883f325ba146c4ff874722e90b7604e867d026e0fcc27c8f0305ba2da45c2875e85bb00d400780231b19056e06a809d0cfa04dc0ad829d811a3cda0adc0d5013a19f409b815a852b19f404e822904ae0d4c12e82bd0d9247c20adccf91e6e00ec0dd92dd0fa2001c3e785172496480440385df06a60d641aa8a2d0452097414191f123c2039415a84d702b504de145835b11a2313a06ac0d5026e077e5c490ce83af02e473c413781aa065495a81d7140604dc407808d03bd084e486813e83af19f404e819503ae280c426835d10e206541f9880f24b2) (ReplayFast.packedGroup 6 0x128a5d5c0090aea2e7a4d7c1e703c6038c0b588fd0c6a18f406a85c3135e01225d4c01117522f045d58b9b00322e925f8cbd7003232025e0c1e903ca02543a4c0cf0f8209d43a4800e9757038c39a8bc0975327d40714b4b8cce32da4b3c0e31576259a58dc0e30e6a314c6568c5919812aee52380e2828712b40a140e381c63332556c1e903ca007c0674a09896e185a4f4cbf117a126be15f8718935732c41118c8892cf1cd468949278cde342a192c01d03e1038e19280e311fa33da192c0e303c6079c0b6856106491f0e0f481e50f8628244b380a51559230e1688b58910318d431e80d50b8d112e33d824d0a8d0cc60f281e70a56249a0ffc48f03fd0c96334866d1ab1038e07183250662112c67a487b802a088c8f24805a3fe005406b47378e8e173a071c0e3196515a696f87d70b36214c55d804889970f8c0f483e703ce3482225c1e303ce0c840b54331864a10742b440e381c60fbc159833081c70c9420e85690c8e190c192841d08961ba40a2863507c607a40f1863d07ce079c0b5816d06421cc439b88050c9e198432c823b0106328c43d800f01aa170c0248099049a132c071487b83d2079c0f283dd0c8e18f41f38caf013e12ac14087c3169622044d740e381c63382402c2b30b9e1e2c0f181e702d60c8431a863d0b8601241a981e703c605b429c816b05f60c9458d8671118648322b4c6430c6a078c0f391f486632eac2e7432599f2349c15981e303ce15a41f8832502d605b44d582fb0a720cc428a84ff1146215415e835314d2173c33c86d50af6151a198c3f1146a0acc31a81e507ce079c09d813d00420b4415c88531142140c2cd85cf24b219ec36a870b11520cc43bc456999f228d4321863503c607940f38c81100a04ec09e801113d20084168816b0ad22ea417d83210d8e088c652480599f228d46408d270a2a14d466e887b0e3227a401085391946201267ccd2719670acc0f281e7196600bc09d871910f7145416881e303ce05ac0b682fb0a7221ea66bc2b31967190c31e853703ca079c09d802d22212eae32f92588b9f18d42e74b1b83c6079c0b5816d0642159c6594a698c6a18f48ed4a4783c6079c65349b18db630e24d5c1e303ce159c0b649a383c6079c4d589a3131a055c4d849ab93562c6c0a58a46935705440a48a689353303c5d58aed17b126964d489a50e3e26aa664c7ed0f9d330e3378d4686070bf41818cd6994f0c640b54ca38dfa3382648ccc918052ede5db8c9e989f19bc6134c398ce61142461cca9195a16ac629488583d2078c44288c297830f8c0f483e703ce08ec03d4bb78ce23372250c3e307ba0f9c1ea8bb6850b00740f481e717f6001c21c9201050a020a161c4a1058620f601080d488c300dc41e42c384ba1284161846117822ec42388c3917be2bb460b4c39813a03f25e0c4a1013a0fcc98244d58a824b7a250c3f70c8e18f426a84a08587012412383f3260a0b0a5b5cd25194924163388cc28d470db45e042c387ee191c31e8b6b07ba0f9c14086a300920fdc1ee83d518720dbc0d7864303ca18f40f386d905861b944824c3980920db40d786d50dc244425dbcc1315da2f7251ac02d05ee1c624acc033007a2e9a3a1c1e903ce01f2071c0e30dfa0f9c32386d107ee190c2268743182e12ec67b46fd976210ec67b40e38c8e18d426883f70c8611340f481e31a022edc60f843b146a1bf44ac80e312951bf60f481e30df91d9601c8764984b31e43388c808a630604298813a89fb228454e84fc8a5f14bc29983d6982b1b7c16547df869e0a6e154823c85270a4c14d87df11a12e6636c91e6972f18342b64b4f8b1e2d3a5c1cb39043a0ee414c4b6988f220ca5abc64109552d4e18b8b388f531e8c3d485b50bd622da422c753108a163c2874b3984360a8c10e4b1d8ce6151a2c8c58b0b22143a584c44900fd219636f873b10ca16243ef46558dbe1952094c2af02512bae2c285eb07ad2ba61da816f03a12a061c787a486c70d8c43a4a7994f2403495b915494f329348b585af201d29362d585a9203128f632e8206944700845004a1b8d421ea2421c3b31085285e1d5832a9417198c1034a078c72049248ac5ab033d0f2e04a826d04a50bae36c82eb07951ca601e891489170d0c39441b3812e1f041eb848b03651e3619f835b0f1a491a418c7950ce6354c3bd86090bc2170a237c64b012a11bc418430b86160b7c1654a01827204fc2f681b693f71b6416647298b162d4a38ec71d0e51262e04690b4927b24f44bbc9770b5616b489a4977a27a16bc896493da01640042d48ffe921b4a7c2d785ad20d5242e540861524a60872481d22909a123fe33e809d06ce4a3a468c0312579231e46390c71fce16bc85848c7918e16b42d48fe4918f352c7f748b78dca14423afc61d0ebd22d633b8b38913b027433e82569133197435448898ac20c640b948658dbe0c5c3a0484f83b225dc0de41618a8648740b0484d84d60b8c12c8651059903fe07d898b01fd212e37282ca90770a0433b825a906b1b7c16745f38be606da1e5c3cb05991eb636b85108ed31b5438b870f0b260d2c3a943938d561a9c1c985eb0f491d7e2c2873287f70fec95c46c9811611e422e46c391be495c34843fb88360fec28846b5843e1b1a352c5ad146d1a769258a1a89c3146c270463385ee4a2a2efc4e7172d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a411484ad050623f46628c5b19da0d7455c8c09120b0d5c16c8bb691fb0f541ee836f0c6a18f402485c704520a0c25484ad031a07a40f188fd18ae241400d86fb180a0d5c16c893e920b1cd45e948fd87aa0f741b786350c7a01242e38229050628b425484ad0b36173c47e86d71236241404f81af115f0f741f388ae9237063425484ad03d2078c63a873517ea006c37d891a91fb0f541ee836f0c6a18f402485c7095223f4493873517e9249e1148283095212b4024859b120b1d9c39a818d17922eec5e148fd831a0f541ee836f0c6a18f402485c704520a0c2568c7703d2078c00d88fd18de357c37d835d18462a9c1ab8cb891fb006c0c683d507ba0dbc31a863d0092171c1148283095a31dc2e788fd0ece2ff401d87d70fa220dc429924b01d2041c5d1890518a6283434b8c50920b0f9c1ea820d05211d9e16c89050ecd23f600d818d050612b41fa81e903c61bec47e835d123730ac1ab82d9120a330247ec18d013a2a9c3b3818d035a2e7c01a8805243e30023b3c09d03d2078c1ab82d916d51cd60f481e50e691d2601d91f88e6b025c663471d807e1f5a06fc1e903ca037a2b4c67307de499a248c6d91591101e01680d483f300648f040df819e0b0c3e040dd81ba037c1ea80fd07e2038c33d864303d2191c1f381e70e8e198c148845504ae008c0fc807a81bf330c65840dd809a0f8c18283d5064603f407181e903c60f741f381e705f203746198cb918f2326c16b871d085e314c0dd8a3f128e037c1488a2e81bb0f8c1f383dd009a0f5462083e3060a0f7417c804d07aa0c8c07e81e903c615a421784070606124451d8b0501ba2572203c30507aa15a41f8818901fa0f9c071867b0aba0a4412b8407222115a61f18305009a0f5419186430eaa0d7c66144919a86322416b8ccc880f196c2039268882307a40f283dd07ce196c248828086bf1b6c39e4305a48e038c1f383d505220fc459f835b06da1b8c33d83dd0c7a0c1416783171436151a182c3f1167e0d6c07e867b0c860f7432383e7044219841bf828108aa2ab41618ce083f7013462d8c09146e30ea07ec0e3009a190c31a864701fa10d421981fb06da012426785bf0ece15b20fdc43503f60fc4182835f001d015e0f481e303ce252c02b892a86bf0f5402683e3064e157417d853901c600441af841117422fe46178c3d006602342b4441181c6305c2ae801105f614e407183e307ba0f9c1ea803b178a318c2b4802719a90d7e0268411186d0c1607e843507aa01341f181fb064e157417d853901c619ec0f483dd07ce079c023811100fa020c5068a7500220c1412b825d050208841af8cd708231044602435f809a287461b8b03188907ee1f880fd086a062421980e30c6a0f8c0f4864707ce079c10d84cf0e6a07ec592823e83f7283433181fa8313013432186350e8e06220fdc3e307ce08fc32181e50c8e18f40f387490cba07e4255835f03f626ec09e474987e201343a3841f24151cd61f181e903ca0f9c5518a75047d10465e28c5681fb07a40f384110106325c02683e307aa1d2426583dd07ce1cd407e8c408e93038c1f383d50522491a07ec41112fa01341f183d5064626ac65881e903c60bf407e8a2112a60374546473581c63242384c26f1479132e1f8921e88230f8c0f483e703ce2c9c11e418d809a0f8c1ee83e707aa31020c4c41f0ad9038e0f481e306ae038c65840fd809a0f8c0f481e307aa079c15982fd0646265c510895302960174547842f12bd038e3358d3e80c30c0465e40598dc60db4167404f86da0762026c0e303c6079c653804f009a324c07180fd08721cd4265404f81c61cd45238b4b1979013607e81e903ce011c02c804f00a20134384892c80b3038c39a805900c2314c0c48cad031a327c01789250a2a137406a8ca8831b016403080e30e6a062465680fd18a6078c0f3843b194a0fc40b680b90a722f44044894125be228c534418981fa038c39a88fd0662329421d8c9e80b3011c07e80e30e6a0f8c0f483e703ce015c02a8059125a27d411c406180c232ec07e8439031e246a030c04701fa10e40f181e7082223f40c7816d0a7201843848749031a01740c489868e9307a40f281e7127601744bd470981c61cd4384418d882223f403081e303ce038c0b6853901fa10e40c780470e6a0f8c0f483e7031208f44a141898312063433792df1a69018607e80e30c6a07a40f181e50c7a079c02f8061125224ac0c6818b126e275449844118ce2249a07ec1e903ca03f404a80270e9103f60718735082227d44b380fd01b200cc66a89e917ae32945f88c81020e2ea24f4c0e30e6a291c4f480e3148e03f406c8cd5082200cc4fa87350026041c55d8cbd192a2ea61118b1b9992019a55dc0fd0822004c0f181e701c605b429c88fd01b2335401987350cde32b43e992df242629a62cd89af163503f6071873512ce29a45238d1901320fc407e4a6981c61cd46018a47189d26be1b6804881fb03f400749279576249a4acc09f195d249e07187351a31104620886a3804e2f02208c96701c61cd42088ca5148e249a208cba903c6079c47e816d0a7226bc00480fd19aa2eac2ba80e30e6a2e8c5d6895925be166c2d686a3009103f600481e303ce038c0b5816d11fa0fc40f486470c7a03f407d842f195e0b6453482c50482093c3e186570822) (ReplayFast.packedGroup 6 0x33c02e818d0c6a191c16d809d0952038c2cd8c770b7e12b40418c1317fa0b74602830509a1020e0c6809d07c60f741f383d50076017c631808309aa3172041c09d0c86191c07e857508a9017e51b86fb06a6084a02ec05f028e063402f80e317fa00ec62f8479015201740c680cf01c62ff401d87db10fa11e40f281e7014a020c0a4848518ba02b4628810d12e2145421c80fd001204ea056c9f5005a315c46187188153022c62f40a5815224c2041c1e503ce26040f481e7133a0294499405f819e038c069812f0112020c056847900ba017c5ba851514c60d6c004892480bf034c0978089015a11e40f281e7005a339c09d405d800e1fbc0f281e704ba02cc5ba8515027a0b445fd91e1029e2bb402e805f180207d44cc414f829e2e940108924829f079c0f2802d027502b606780d3025e020c0718089013e063432181e50c7a079c68e8c0f037602a449880ad090234541378c8323c20b4416b813d199617ec29b40ad93522dd40108515124902a60f481e303ca02a44e280a5129902a60f481e303ca02b405489388107038c0c68083181e06ec0a7814d15c624c468a82631905053e044809f146a097436a818d03ca0f741f381e70502320c8f082d1027a14b4686883106760db4665408381c6022404f8479010609744578a35083e038c0c686350c7a170c024835306da053c19d85ab146e30120a7cc8709420a145d6408388f21b5448b8837128221f444a808903ca079c0a68ae316ea2fec28a813d05a2020c64689e1246e321a041c439011206340f481e303ce47840f88263043e306c04181bb176a263c02e894c829b1964946412f825e034c0c680cf03d20794071814f15462f645e18cd50c3228dc44a887d0b562f6c1fa86e1187205320a7c0cf01c604bc069818d07c60f741f383d501be2f645e18bcf19aa28dc3eb859b0b56214c0248bdb06da2f4c8ff80f117d504be069812e829b48dc5f1412f86a6012463b87db112a166c06f8bd91032038c39a8bc281a7038c0c6803b006a01040f481e718062e7c6078a0d1802034c004807b00fa087c21c8095178611e44b8887d0e321f7446540d3831a00ec01a8b9f008615d460540cf91fa1bfc06780d3029a04bc0a780df812a009c06f432f806a00ec5cf414f831a07a40f18bf517b216bc0a78a3717860d5c04c8bd10082186444a8a8b1371053e00e8884825f04bc0698bde825f033c069809d025d053606980cf028f2f2404a812f995e037a069c0d3025e022c0448c5e825f18d431e80d30b8e033c00d86ff11fa06340f481e3025e0d5c0a38c5f18ea314c23c804123f216a463088b70a2a29120a3c0d311fa1bfc067812f03d2078c1ab86350c7a171c00d818d03ce051c1fe814d029e113469c85ab065d11362d791f8829f18d431e85c7031a079c0208cad118e1b0c0a789b2829b07a40f18357031a01341f183d50dca144c45b851502f60104496814d198215742d7832b163d0ff647e86ff019e034c09781e903c60d5c65f432fa5be29b40a589b2828f11e465f412f8c6a18f42e3801b031a051c23c8c5f181e00ec0dd81fb025e1b9428980ad0a722f144fa82fb19060b2c16881f8828f18d431e85c7003606341f183dd07ce0f540a381c518be31d45fe8c630b521d220e2c1e703f6303c61581c50b5e26ca0fdc18d03f6343425c8d3883f7063451b86a50b56348a0e2c18d181e304c361814f0bb1051e31a863d0b8e006c0c681e903c6079c3728513116e14e428a8147172a348c62f8c0f037628dc4fc8bc5131e25342d385a110fa0cbc1fe85810389051e31a863d0b8e22dc28a801b031a078c0f381fb089a2ff42d78a6d1366051c8fc444d8036113225cc5af146d07ee00d818d03f630aa226c18d03f700ec5ba41018c6a18f495840d38ece23f431a863d07aa034c16d85c502021ed463588d315ee12e2080c635123612a2069c18d013e33541f980cf00361bfc47e86350c7a0b6c04e859b0b8a28dc0698c0b00861f5c41b866d13ea309c6008671180606b41b9844d05a2322a069c18d003628dc33e809d0c6a0f543da8c1f01a6300c495804104ae1f5c12e883713ea15d46008b37173d034e57b8667184d033e37f88fd019e2f543e180d305b6166c3e1890481a7316c044818d19da18d40f481e30c7a337c2e385af009207ec1ab8c9f00821f6c3e888951036117c22e81a1095a02b4080824112ad033e62d8ced0dfe18d40f481e303ca18f40698095019e004449b8cdf0b8e16bc02481fb048203ea49bc1e903ca0254067801105b6166c482c90503f524c60f481e303ca28ac4de80a712891f0e00c89f518fd113660586430c8e11345cf843b0f8522164fa8bcc9103008409d4735896e2f9a37fc35300921bfc00488808dff0d4c47e89f50c6a18f402489270b8e1cd40de82d118ee12a4516822904ba1bfc495892d110a2f540fc8c7e910b221449687d7106e07cc612492d831a01040218ca48dff18d431e804903c6249c2e38229050612b40ec83f5031a07a41ab8317001e004437f86fb19c924ae1f383d505b20a42494c03b0376488a493c0490c6a4422442c01b003a2f320a9c7db09c105360c681e303ce05340a9898e8b8318d431e84f90b521704442469d8d3a1f4248dc64709a124160f481e3120923f60c6863503d2078c1ee863d07aa0dbc024859b0b8e)) (q (ReplayFast.packedGroup 6 0xe0c06f42eb8c9a097c2af80ac80930124175433180920fea197c04916610c8e0248842860b0124297430380922baa16ec0490ebd0b660248732858b01243c642c38092240a156c04917050a660249218833701240cd42858092279213cc0490a3d09de024872c847301242634213809214f20d3c049034d07ee024827683d301245dc41e7809209e20f2c04909e9071e02481c683c7012454c41c5809228a20d9c049079106360248b1883130124533415780920f1a0a8c04916b5053e02483a4829701241e14077809201da03ac04900e9052602484de828f01241f6411780924b52080c04907d1038e02483d681bf012414c40dd99a6146c41940bf99a6146c92d40ad809248c43038d5d0a1e1d642ed40a98642086c39e834f0e06045a052c049091e196c0e4841300121114221835906fa0f5c2f286a70d5e0ab427940a38b521892050c31910690186223880280bf1fcc1de405d87de197c20440578fb622543c140558fb621fc216404d8cc61ae2024c0570092013468586691ab1014e25992e0809b19b467b804980ba00bc1ee80a107aa0154024836f01c6079c02e81e9022202941a9804d00ae0f8c19381e507ce017c3318aa319aa018411e821d048223b4168805305763332029c05301ad018602e86630cf6038c1ea804d07c60c9c1f7864707ce081c3848241048e1b4410e837f031203740548c0500c202b202fc1e700ba07a408883e307ce08fc05083d5009a015c19386430c6a086c0a380a3066215b202ac05d0c6a18f402f805480c306341818060814702fc06f405f814616fc31a804d0c86015c2b682d9013a48c42568c170b36014c0c6805f18c9028e02e80a3014327d40f3805d03d2044402b804d0c8618d41f183e7014215b408082390292051c05fc0bf0319040631a804d0c86015c050856d03ce01740f4811107de0f8c0f1864707ce0d5c21a9231047e086c26792790cfa0c144938101058a49b20a4c635009a190c2b681e700ba07a408883e307ce0f54195823901be051e4d58bb081bf06340f181e7088102fe05f815702a249d205fc18d03c6079c4cd8149144902b61ea86350f6e063405689b7159e1aec69f40ad8c860f8c3a983d50c6a1edc0f180ad1462294452786bb0e3e3562056c64307c61d4c0c681e7029626946a340a9831a078c0f380a9134e26d2054c18d03c6079c4da815702a2265202bc05d0662015c05480ad01be051c02e86df0cf20fbc32183e3062e4a041bf866308221d5439d80bf1459051e33c83e707aa038c1b6809d0fcd037e02b89af015102b605480570c6a18f42e189ae8153015c36f805300ba0fbc0c6863503d2191c0f380a90142249c1a99233035e093c1288955015a133c06f81fb1826303c4338c0b0222029477c40df98ea318462f85c117f9034e24786750d4d033e2d4845c815b014c05681fb0122303a056cccf18bd02a6054804906a6017432d866307de07a40f386a3005e0cc4492800f01aa1034205809900fa02b40678bfd18a2490c634882d1745033e024835300a607ec0e28c1b08fa303a056c053179207ec5e140a980ba18d431e83310b89028e19885ce80af0f8c02e80570cc60f7432f82f900ba00bc38c40a18662017202bc05d07de037a029c053012a004492f805c80ab0cc42e14053815a014c5ef805d031a0134321863507c607a40f181e507aa079c19889f500ae0c9c2b6805480af27d402e83310cc60fbc39b405580aa015c0a587f9014224ba02bc1e903ca27c4050896080ab06340f481e303ca079c0ab8817014224d2029c0ad0146014c02a8bb100ba0cc40f3805d03d2044402686430c6a15ac054804d0c6a079c02e81e90222190c2b58a0d031a0f8c1ea89f50646268c2108cda80ab01740f481e717360cc408880ce80a7078c0f3805700a601544c640cf87aa0f8c1ee83e717ba063402686430c6a15ac5eb8541019d028e05680d317be017432186470026028c20289f5028e053c2298331141a017433183ef19d22e3439b8d0a829f27d429c805d031a190c1f181e903ca079c0888331027a2eb417b85430b9e1d541af8bbc828f017433183ef009a0f8c1ea832701bf0cc439b40a383d2078c0f280df1272028c4e240df83d2078c05580a11299034e5ef80a90026017402686430c6a034c198856a81a701740f481e702222ec2067c1eb031a01341f181e903c60f540f3894f1322014c5cd8885141a2f4c1918bd105fa2922056cc8900322f7a054c1e903c607944a780a11395017663280a900ba02b424b80d305b233845ef8c170036033c06f802108721d0a06fc18d19c2290402e40cf819e33840c68c650152034c16c8c1700760174056849717be006c3e8924b0376190c32384551762041c06f412f8df62cbc5e240fd8cb2124206fcb1101cd02b667080a90c7a191c02e84ab0c860b0c31a80ac81a702a402e8ce10586191c31e80df0956025c06940df99ee033c054805d092e338406f801b1a51037e0c6804300ba33842388bfb19c2017423881e503ce1bf45ba85151101033e6328ce1010a033c02e82c301a725643e040cf81122f7a056c027036502960c681e903c6010401a80a506ae2e9a054c63d0c8e017425180df19c10296197818c80bb338402e8011003a006c00b80a5179a2e6c5068c7c814b07a40f292388107150402192de80bb) (q (ReplayFast.packedGroup 6 0x6fc21b84910d591086210864d0c9104ae1f7812a8b9b008c06a45b78062232c0df454b860242922a4c263166d0cf623e808b0b5247e2152c2a50c8a0a42091c12300f9073630181cc83cb007424241259fae40c48a6806d2369048e071858b024a048c15781e480b70cf402d43e38a9621b21ddc60f164109a63c086090ef501d636a86590ce601d432b414d8b9a0f8a03ac889029a1b5432c87950e1e0d2c006838b0ce609a406f836b0ef62d0c1dd807489df178c30280e2839713bc459414d9a6600340a686730cb21e5435484ef03950cd639285490669160e2eb873482ef181c2db84bf01c5016e02d858319a205da198c02f0a561b94198461385ae098c8ff801915e10dce1b98317102d15be302856f0c6e171a2f0c04f058a17ea050c3f106321b7c05086130cad16863ed887f112a195431d431d8b563532187c31d061e037a173c5a10a1d0b8617082e701bd144e43b8cfc8a1702348fd43fd813a19f436e855d15c227bc1fe85b30a150ff62ae84c307fa10d21bed2eb1142204a1acc6dd0a250b0e501809d0cea1f7c1be83590f8a02942f082c283f7037c0fd8235846a08120d9c65d143e06cc35b40dd88f20372468c36b01bd024e049811b01fd232e33b870909222e2a39fc26104151086016842086bf1afc2b3835f15f21cfa253c7950f2e129a20bc4c3097e00bc182841702ae106a464c17d11850e96004865f07491a9e00a8b628a3b1fbc8f580b5080606946a243358e4a1a9a087c3350a3a043c0bb48c3801201f2459c2b10d9d22be1118e108f6300b410346a787461ec22a4c6a70a9122b63b68bbe914b1b9418a88170595121e24380e291131b5432c922e910b1b743a948439096205e1c181d88f5b14a43d647df897e1dfa38ac2f715c618cc3ef871487631cf439d83b119d50e0e1c1929b1672205a41ac2e506c520ce28985111063155c29280e28ddf11dc377845c905700bc33182e9038a0b2a412c48d090e130c0ab89e301c5205e63680de90170ffc58984588ff30bec5e247058c9a1cf438282ca88bf10d45cb8432885b10ec00b8039085a117c29c859b0802145428647f382fa05aa0edc1dd03b62452210ca9f062a0ba4210470190a22fda2f6c32d0e0210ca17ac02f0a6604fa178c7db1f1103ce27580f283ff00840be813f05ea0bc40ff45378bda14da3f3c2ed19091f9617492b28f83005c00d87c1012a35da156c64d0436082410c82ad040d1f8e91582e90c920b341658577073e0f7a3e5cdcb0cce37223e1cbe10c6e18bc29188c88f8300743e080171b8d1f0600b84cb1bf6005c3348e108d0b0a5c342464985d219223c7c6050b8d1e366c88d811b1201b46c14783812a09842e54771811e2b4a0b0c30102c1182e30592528ecf021c019810712221f3a381c6e30e051d7e0dc853902e5195621684fb08bd110636f830b0caa0c5c5a982cf088208723a9c55d0e93144c3a1c50f2462357430385e10b1a038a309c65124621d04309873787621dc239ac8250f1d030e33b80c28e67181c27280e282b7202c428815a838b0eac105820906820712396c6631679163e2c792d28e3f19e41bf471988f22a22381c36d05830b3416082ce8e03183420b46ff8db2197c38b802f13f605041c485f281e703cc38046fd896e11e497042c1867e08a45168b6700e90afe15f82c10a8d0c4e1898367058d1b46016847f0412082c15480de8c6700b431946bb8ca6193c12c825704162c3c15184408d730d3411e46a7915a242220bc02f082e4ae42728304838f10cc21a84e5038d1a8e09f833f0c31191e43585f107de487c47680bd071a06da321c43507aa05b40c084548c7b0c8408c925302e5040e3c48be081f703ec20881028773301c18d83b902d50be60b3813f027631b417c4635813a084a30cc7e3027d0be61c682f885b319343258cd905b1176e1ed83e105f1173e2b3832102de0a5c39e42498902098c12440a98c9a158405488148b8b0a1c06f45c18b823efc2af915e8b8315742b08faa8b4f4a5409d45a18f9604ea056c64d015a144a2c4d2311aba045a2c0c5bf0a2115b6326864b057e29521bac37505ba22da2b5c3af111114f616782c70ca2040412c452f854a2fca268c63f0b1210d4268451f888e10ca27ac607099d13ce1b783ad04ad137e25b808f1149132629284d50a1a10bc26f841b0a22002432884c889cf0bfc5ac44df8a4a131a264c46d0991135620984c78c9a1442234c46708d2192c004841a89570eac06f404980922e62251c36f075a1ada250c6d70a5a143a248c2b109e50d461a8859724c1119627680e2889b1b742ac851288830e0c1d680de8843082c10482c725320712197c0310432086c4688a0b055b0ecc19741ff855a05aa0a3c7c50cb60df40a381fe882313ac094440d81122592205c017003635a2202cd550abe1314261850d0c3a0b0a1fec59309ce038a1fdc0150fb50fb657481d487d342441e6c66b21cd06ae1e687e503550f9e80e90230b5240da1f1c5f709f615c423288b2872300bc2958330816f02dc03d40bb801205f409c80bb0722288a1eec3210ace0f5e1f88435043a086c007807317c218bc2c9835f0d8a1cfa1eac17d02d90f26118823301bd0f1e7098dc705ae378a1e1c50f1056144a1d2c6d70a520cc21adc3d9068e2802198c3310a1d0cee16782cb2536) (ReplayFast.packedGroup 6 0x38cc4fc83fc8543055404e864b09c638cc723846d1cf20a8422c84011d6511b60aa809d0c96138c7198e47029609e414184ad0df6395222cc1550c96138c71982a103ae3a143818e550d4a3b1a200c3f70c9a192c72a8a370b3611b46aa8b5687fb055404e864b0106138475981511d820ff420042a1841a0d4c11482a11459114672a835d1d8d0a86150864b09c60354148820314e110964998ec48803199c76243eb9d8a199c76043c58aba02b20f2c64f0c9a192c75f84511cd1010e0418045008610940f28eb2866f39e445d8e3283cb39e472380a90cda3b120a1c14308e6315443792ad0c5207943a583c5066e1e4437c41e58dee1bcc1bd879082871ef43df86f2814f16841fc863a8107193c04180b91285020e04189c70e4211e40a18a6f011e273400e80a7139e00f40f28d2b14c1079604189c70e4211e40f240a78106271c3908479014e079453040a78e42020c4e3840108f2273439080a7106e47c412e8853028629bc04189c7003a192c1f5821d04aa0bec1a982bd133e250450a89d087d7273439080a7106e00740f885030676267c22c82b512fe020c4e3814314de023c4e68721003a28544e882eb139216ac1f58891112a207458581a3128e06e43f94503850e0a244e68721003a029c41b81f105a2193417d8459133e0c2490b80de88b32734390801d014e20dc0f882d123e2097404189c7028629bc0478459014e214c04189c7028629bc04789cd0e42007432582bd06a60964004897f0b560fac03689dd112a274428a8b0b027e05f44a344018106271c390847903ca100453041e58106271c0a18a6f139a079439044018106271c3908479028629bc04789cd003a100422cc9c905d648944e844018106271c3908479043e0864141821b05f6050c537808f139a00744bf83eb111a222c44a850b23d61f6c4e883ff006610e45c0894687d716ac22c880b095a21e4918921307d5029e04189c7028629bc04789cd0e42007432692eb153a043428a80a714c2202c2cd8511139216ac4bf40a78106271c0a18a6f011e00fc0534143828622ec4e74143828600dc4a3804514c20b6604c8574828719c453080990106271c327800f004e250c045872108f22734074c01d1a55029e4e68721003a1f5a041c97f010602744a54083908a027449f88a3139a1c8400e864f0c96251c39886e7139e22ec53787d3000e1f3c40e87eb0fee050c4e480e914c210ec396847105b6166c28180830a72274405c8943020e029c03281b902ea05b2074c8bb14de1cc4422809d0c9e192c13c814b095a0a0c05c80e9020e250a0a1c731108a24fc43e887f139a1c8400e814314c21d6416c41438c9a10ec396840108e2145425481430a1d1b9e4a386e7128627341118731108a0274390801d0c96001c3e787eb24021fdc8f8825d0ce2095c530828309c629bc08380e91626019a422c64b12fe02344224945803e493249fc94514de2db404d894b128e24fc01389429297193c0d64945928a00cc41e8946928b2734390801d1289251e70986591c1d25166b1897e9287264c75f4941862a0cea49fc9cd0e42007439887db0c96021c422ca6f1176138c4e7867114c11cc63258033007229bc2718a60868b1b94287884b0e260d14398884492771f443ed888f0d5f21f491b438387060b2a1a3c341068e212a2e8c6590e2e1abc28a85d092731204131805f1a6124be1e9892e88d70f2410c40e78c9a0d0c1a482ca814f0224238846d08d6166c256819f014e039a49bca7320c90c2e1b3830b01bd24d6114883f06a6166c4c54933862e0cee59c864d067631b4165435f96020a5c1af4931888a153421a492f855e03fa481c903106d0e6e31b858b0736031a496c015003235b2488c92d00822442496c9131db600dc6c04913807a00ec489492b808200f477148bd888a278a0e8c8bd03a218549184929941e3b9a493c34d17d92496492910b0b5e43da492c5ab0b5a440248dc21d11f222a41e98326922f0244563491580661a1a489c0331b39244601d80351b0d24162238972920702442d584fc90cb022443242458efa0d7412246b585f61ad247ec301178923b61fe8d3c8d0f001c3eb92010d0d234e8a8866722a5232e3359138916719ac7d248ada29a19648a4458998621622444c0191c5521de335909a90db199c797486b8512037a2a5c2fd0a95219613181f8909b19ac82e48178cd645023e2c30f034d1e0e435813c8ecf0f841ec828109e60962173c2e702810b660568557013a054416c84bf0b6716cc07147658902244a3a8c5670d7e0f540be861507d90e0e1c182ce8e6b03d49134733864205ca323c2cd038a30522ffc5890e81164e33186468afb023449443358bfe0cd2087c57d021d13462c984d08e33022c38c472d802e1d92392c0130ecd1c3e01487828dff0c5c43240c5813203122f6c4470bd9076e04881da8d7702445a046ad801a1aea2eec5350dfd09fe016827e87530f642ee404d8cc601320e6c3a903991956012872c8b031b842c0440b803a102a052c6750149034e32d80d28c9319dc5c5460f803a1002301c3611099172e01485ca8baf008c59e4389871222b214fc5e30e650a662f28750800b0014599427f873e0a62089c73d0c1e1cea026c265093e09fc089829f0922326402640c3850e030a21bcc190431013602680310392)))) (q (q (ReplayFast.packedGroup 6 0x18e432085e7082a2b5c22945298dca0d24295923b0c82248c2ab85c683c314a40f087ad0bca1e3a4a7c66f1899139627281e08e7302e44a781ac8103020439c857492a711e40458826929f05f495488c8929b12cc21647438abe1d0a427c41f0dc21a64194836d0c9a19ec34c884f163a0ecc350825492971b8c162800d167d251e21c8932858b0db416282cc83b3107c1b681d9109d24ce10f8b8091df00f493f417b88f205ea42cc33b24c91846004809502fa02ec09c813f252209520b7c16b0c2205ba31ec21d0d7e159c290800f01ee185431e41c7838e06fa0adc51502b51b4618b86df07de24cc10d8b530bda48cc11f8c6d069e1b44164484b926648ca24ac30f01be125410e482b85ee2b8c1bb80790e811e0e33186d30a6a1c523b7c6df10561f921c6c65f004a0fbc0be81ad0a6a106c56b813f071a02f239bc2d710951b4608987368543159c15080a086270ba418986d08e8314d43c188ee8e7323245c082af0e7102062ba80210fb21fcc2b280808e7b20dc69845978ace2c045f085970e7902a636e83f5102a0c8405483590e82195c304876f250d071601682e903891cee21d860e8d4700bc35147378e6e1cea272c55d0aae153432f85290bca139407147438dae1d0c42c49438dca1a6249fc55d0889212e00a822305fa1b1a0e2c84b038a06f2459c84b037a0eac195834106862dfa440c661033521ce2b386bf0ea203d41ea450f8fb20f541da87352461143600d8764836f1ba44e940bd8be202f40db411d8dc2143a03dc11d046201ea25dc55f0a19036e06d84bb231a12cc8b744bb897612dc8ab483b8e7633ac39e48338cd6384239cc341047514461f6816c85bb1b7428882dd06b1073e0a281bb039e29922f9c73910e61d02292c3950be514862b381728a3f0f6c148442f86ba0aea1c9c6750725104e28f832d0986104a1a4c02f0a56148420a84470691104e01784bf085e0c1420a4349805e104c29585570abe105420d8443085e193441980e30bce0d22290c02f0a56106c326850e8993104c26444458dca1d22209c521088a1d6420944c98a4a1f7c41d849309861322292c4690ca2143c2908525086a110c90380e28c0f198c4b145e3906214ac2f18607258117a62f185e90a1921e637282c08a271eac289486f8f560d74289484599fa45a2418c52b0a191356012800e88d311a42ab854d090e12fc217883109261352234c77f0aae15342438831092611a241dc7df0926119a405c02b2499161e014924c8b0b23fc06f439b804a161c2c2839a8fef14ac06345e58cbe1b5c58a85e50f5912768c9918b0f0e463a063c025088e1efc5ce8415018e193432044658056197c2948cb5093a119495c44c78a4a131c24e47e3893206fa24ec5250939139622184e508251efe2218d5109cb13943bf47bb9a2e0eec625448d8f760502243c48d090d1ef6254817705b51ea625482db097e124a3cdc55d0775132626480e28f2f06ec0ae46af912a1aba3c8c6dd072103b6010857502fa1fcc5c08ad700fa4a5407682af140d118600a84608f13111c1bb474b836213ca398d1530cde429a390c8b31f0d0d260a08349027516e600e8aa88b6719bc7a844938b7216ca244c4930912038a37cc6f90032004c6df46f99cc200546b746f79e5e19bc78845a5803a005c6e2434986921692379c3b307560f4c1e7883b04a508ae115822d01bd1bae33b82948d1b11dc346436985da27ea0ecc64b0dc60da40ec81bd076e15b490746e78dca0fc419d821d059e093c32b469985d6157c96d841f035e0f0a32cc0710b2a1152092c125223518ee3cd87970cc918b60468e288bff02440478e248bbb39e4337866b1da108d60118267046916363338e928a6f3b5c3338ed28a070a1c1b080de88db199c735435f86be3b5222cc64d156e0ba457f82410599114601687e2884b1e14901434580760d12077c0ef17011006010817d05fd0676821860e81df10cc2ba88c901de06721fec2d1071300840a0437582fa22021b1c2d105f6212a1afc6671d9d0a8618c82a0868b146c2a18bca823f230c5bf811f0475075604e8374810305f44648081055e03b411d83d103a90cde32780ca85ff04fc09c858d0a6d0a86580829715810a3632685110cb20b341c4834484b700f40228e2c841f1ea41c7836283cb0bb42ee40439d7e196c74880431d3e0794723820f1d8107960418ebf0cb63a4412d8eb30a36010c74f81e5003a05140aa8ea90d32395212dc3eb00860f1474f404380863a14338866d084a39e2107c3f70c9a199c3358ec51cf204640c785670d7e0f7419087890bfe1ccc07b862d24a5010e04186e903ca192c02182d716f20aec10782fb06a60a8471983370132010402282ff04b6391c74f8ec5051a0d7a021c1e51d7e196c7488853003a010c7548e5507fa0a8437543fd9c660cdc50192108087079475f865b1d22214c00e804308021f5a021c1e51d7e196c748801d0106010c1508e9f066e0df40208eb305d6391a107c1e51d7e196c748801d01060b5c15d820f106e1f5c1fe8ea90803023c502833687fb3afc32d8e9103ca020c1138eb30c6a1142107c08303ca2de416b8ebf0cb63a4400e8325041e1a0473c42a183ca3afc32d8e91003a020c16b803f007600f474f8e471cf20bac759837d0d1d055672382a10cfe39540aa864b09c6) (ReplayFast.packedGroup 6 0x96e33f8673138e229a086c2b51336043401e80370082096c7998f351b1a3b8423c85ab004205f45b88f3d13ba145456b85a700ea18e42f385f11e72247437784390e71043615a899b0fb6225408683511d3a1b248aa435193361f4c3ed889524260d4474d810913c23a947508075084b145426e435193361f6c44a86c913361f4c90987d711b620dc799859d21da0d44212459d80da3eac28087650a2a146c8ac807522b90d463e992130fae20dc41a8aaf0a02145428d915d06d20bb403a876d02821c4c09e915900421d941a8410d856a266c3ed8895021a3a7479a915509b31bf48b3410d8b36266c3e99213000e47ac3eb88db10a620dc2d585a30b3a3ccc6798cf11d361094876806d1f561d948ac860f22ba146c56e85fd0f9a1364086460f80ea354c28a8353021a183c27f920509b313642b983e28ecb15246988765128e37da212c6e30cf60db416683690f020b44212915c933702440468a5c856b0ad450c49998ce2458a02fc26300be152215ac2b5144d265e1068a42932b415c0368f7893273c0400d8e269323417c00d8e6e890f16f4243498f81120234713498d802639ba243c4870f7913ee0d68e0a891b145427d848c900b47042a48e148e3f1f5c42982d714d647fa15ac67105691516044808d1c65138e8f082d10a390ad615a809d1fd615143c54355854a095a15ad2110cf2138c4c692110b7a1c7c3de848706aa0ad43bac037007a362a15ac71f242216f43de8487131a0d5437c8703056a3caa1aac98d06aa08344c6898f0ee91c7e1069211131a264438f8037007a24446c5855518591c7e4c88703131a1c7c00c80151aed1c7e1068621056b02343eb88530e3e19ac4578e11221e47148f28805056a2de238fc71f102d26461069211131a16f43ba8991122215540c08510932308344c7c621003a027433c83f3011a1f6c270898f01061e2c92c8462931f19ac4578e1112723b024c6c97b2421261e33589818cde453a4bdc09d0ae9118e33791ca86ab00dc01e83548827111c0128433001e118c2094795803a006474845d18f2a1742434c2d70bc9190674f916d0c8237ea420c0272499051e0128146907f45e428a87e980ea45da2dec4c30b7a20fa3ddcae10bd6155c2a684888f37023401e8b748eeb19ac3ba45eb8b022b8437085bf0cf221a42ab87bb0bd61e043cd87788eeb45bc8d385bf10d219bc8e346ff887202022f9c52d00e917863df814880ef01dc4a5444b87de1b7c18b844b0676087410d923325a20a2413b824f0eea0b243f486ff0c5e1ed2225c3170dbe2d4c10d8af525a101ae147884123da25a41458099064224bc07f88a900d6065a03bc5e10be628cc03b91bf0da2114c4af83ef20363f7c4bd85ed0cbe112a2f9ca3300ee46fc2f0894b0dba257c08bc4e51262157469e8d5d0be609ec08b44d3a3da25a414580990682134a4bfc447065a25f6219845f0c1a18fc267497ba05e36e477b9029203e00546ab44d392360c9c1da84d30de52596493823e92bf47b445d828b013217b445483d307b624bc1548aef12ab0dbc129463d8cda40ca2f1d1ed12d2130409487c706ad17862d0894a818b47b4062896905160264186831b03c516867ef80771466406c8df86d10cf60fbc229829506fe112a298c2890791112e22580110032003c04a8e5488a7046419086bf0a42185493e40bd8cbe00bc1bb853502560e3420d84ed08a618dc0c085310b4e06c405e453f8a7e4b7a2b2c44708660cb4017817d00fa0be42b284eb060915be370869880ef01dc80143e78b5247da03bc8d51296406c03b8a33237e3f7c31e83e707e225942f043e78c7a0fc41478a8303a60cca03bca3312aa46fc27c85a102e23f7c80d807707ce29342208ff10ade40544af91888adf02fc2b784790bc5257e779901b2026133425b892087cf007427c901b07e218f48c4844112be25ec54a8f7507ce3bec01d88aa92f73fec5f28ff68b433f7c8df8a330b42252c31e901b0cf604dc2f0867b026e023c77b45e19ee2007477b85e1204d168651989551fbe46fc220894b04423fcc54a902a80ef19dc145809912d21adc1c286f300ed0b1621d85a0820319cc371836d00b24a2443a82c5061204024b3c033011e22aa48ac2d7002a24524b2c08b017217fa4b0c5a909bd257e80d808f207a2a54777495d84ba2bb24aac955203d18f61f8832107ba002431e495988f212124aac955237d255e16b868692ab22144a5c8d520211eb617d8b588f270c5c02c40a98ac202a23c7c78f01890cce1ab828b013247b41578333001d1e3e33b828b0132301c1c280768ed70254283468f8b6a33622fdc03b12750a36176852d0519178623b9224889740ac7b88ff31dee0c6616b92850d1d013e37086730bc20db42fd804f251231b4080c3190432040412a4319850e112c3ce80de856f20dc42982b706490afe23e8318841f19ec10785fb057e013a3acc2c500b107961f780b903c91c1632f853505da1dac1b446098c1217ca320c26308c1179601b887a87631b7c1d882ce8bc70d4c50f8e508adf0b5c28d92148633098c3c98ae68143159c18c87050141154601380c081d311dc07444ef92960162263c5290aa1031e1a4852b0bda0cb43df80c70eb2155c27784c701c5156e1a483ef0abe178c96d45518dca00bc295923b124615bc2a8855b0b8e)) (q (ReplayFast.packedGroup 6 0x139422b8077000a12b42198d3d24621dfc223855712361d6c07182870512037c6368927005e0f04500473980761a1a378c6f108ae157c39492311aba242c3214729a196190644286408de3156437886ff9f324454792910f09be16bc7f946f188ae1bfc2ae86f100ee2acc1ae84b90e191c4e8a287058cce450237fc88508ae48c46ae84f5095a03c422b8077000a1bc68e786672391001604885af06ba26e48fb8891103a214400282bb1efe0b5c7e845139e1e3c34785835d0b5e144a347cf1f1e5a3cbc4378ede8c57199c7d2455988ae18ac78b90d100ee16bc2ac909f2196137c6a68f8d00c2375a2accf17011e1b9434c8f8d0ab200ec1a9893b0b3a39e450f90c88c83199c867462b90860bec2228885114a115c29c807715662f143864627a49e436a2f0c86d1e5916e67d286671f4d15667c68f17097243422a4c03b14ad139e33390da8983414c82a447b80763e6a232c4651b1200ec6cf4465806600d476e43fd87e216e43b585a4818313043bf4045808a0044060804107fa0fd442b43fd803200743134045856a28441fe8037008a0304020846507ea026400780210cde37ec4428e1488cb00dc022916305b2381a1fec6710bc2010415a847b00ee1b841fa809107fa1d4c23282d710d2139c9728e1488cb0ff404887d7106e19bc2a886e10ea63b148e580990be615d440243fd81221b841fa867b01321c7c33781ad07fa45c48b9867f127612842ac86412246153c232447b8bc2030402082b5013201dc33d916307e202443eb871f106e46a433791ab231202e423d91a50a923aca313ceb3158644da060c04101820fb604c812a81830fb4020867101810fb640b867100822a442a88a051522010404c85750bc20fb415a86270c1e3c4a313c08b08f2010404c8627006e20ca313c67b17f61f5c5ba871f087220dc28a818f0cde201403a84628c1f01b403b45fd812201da2f0c5e100810306008801d0f2a030489145e18af2265a2edc8730ae9168e2d190e68b77445c699911a8b67154475545a38cce43a21ddc77907761e022cec7db112a11e467d86c88b070224746457981320202283c67122ad13c604780871d19138e01b8d9088f7381c2ba916280830ad4020807688eb19ac3389126828711d40a1442587de1352020c671008219ac548866f110a471a0ecc1d9078a107a1fed16d0be645c21f6c2b514210f5629585e0847708ec21f43cd87b6176c500425f8dc2097a1dbc66f1fa5097e12f855f02fa0dec2dd83ec86f7157c1ea43518dc21a3a124c6e30e0a0dfa020c04114fd0726337911282bf02540af404180820ad4508866b002a072490889051c21072600e9140808319c4020405f8b5623ea020ca7f0c3e010415a805f04920fc404a80810cd64634904808d007a1f4c40e81db0b5619ec3ed8895237a278430b83cd19c612bc25a85d90e3e4b7c23d81c88493023401e87db112a455c33d8095010243c48b6871f0cde27848b8917300ba448a0e4c4dd0ae24a9a0afc3f10a0d04d626e8515083611c42ec40818dc61d6202fc2b50082017c15a80811421017e01e9157026a00ac24f805e826b023401e87d722ae19cc3e99213000e47ac429862704ea287c891835321e2042415d917105a21b542e84081811a092202fc425039101060208f4b00820d4404082b51336458c8d28eb3007a461423e805f218a098c3eb8007106e1fbc69880b3043e04d2020c35101020ad41bd804102be0ad44cd83b709e2098c23e869111161fbc90080b303de041410f87770ffd0ede15a8f3e8083266c7998e2d1e7211f4131819d08c201043488d8d1dc2222c01287ef240202cc6988105043e2dba1bdc351056a266c01e87db112a0dec7548a091d810dee508803d033a1f6c44a8a0923790d460408feb055f1b6c2b44249807a3be20cec47d0bb1020604088cb01023cac04082b5133600f40ce8ef9225d067601e87db112a447c086ca09224d020608682b51336067412480811c623a9c5658eb481030ad44cd820d055e38bc71a85ab08ee278437788950bb210e431580371c4602046b242af807a1f6c44a8ea913c2282476442499d660ad4754899b041a188401e82210fa61f6c909889502122824767419d821a0ad44cd819d08f20d442ce82491e9a098c2308d9100420abc0208ee50ea216ca157c4e3000d092615a859d049211e44cd8757007a1ca43cd8bfb106e214c462843906f60abc1db82630d1a1bc443243b7a20a0b5c1f2887b064a3f144998e08855f0abc8d8437b807a1ca446287570dd24694157c47917f615e4131868d23c20dec2c1424993361b8c41a83fd1e9a098c2308d910aea19ec1b68059059a0da4907833f05a20edc06f81f90492010421c8ee511920abc5c043fd93360ff22cec479056a266c2ec803d006e01042d5820d1eaa364c77386ff0ddd0d4623c82b513360d447a583fd807a1f6c44a86fd234d0d462d58b7107e20d446998f5886a300f42ec419d856a461408682b5033a00f401b892b1b1e1d443378f4684b7098c24087e0833b043415a899b0fae001c3e988370fde47ac909819d10263d141108350833b001c3f787d7106e0674131854915ca25e48f08515034a0b440a080211c0906767af87d32426001c8f5819d0a2a146c03a8d0f0db6096a1a8cf4104c615244a4897923c2363c28a81a507f9) (q (ReplayFast.packedGroup 6 0x1e743cc8d09028116de1f892510cf608741938c31079e0dac3bd82550d420a02289c04d07e202e400284c109ca011442644e5a072006473a441f87e202e420f8005019213942c6450f9d2213960098dec822f1b7408b404d910a013224cc3f10a1d0f060af80131c9d031e3e08dd1002639d2026c04d08ae0cba056c0ad003a005c6de40ada08e00546f0404d800a004402680c709ca031c0268499000a115c6c080171dbe02b43fe8eda818f013424c800507823b6400e80c71dbd126624c851308ae02b4026880e8a27126402680050022144c272c80f016f02dc2724513809a00143e085e089330f0424c80c788ae031a24cc457009a01dc24c85131dfd12660268005003a3cc42d7868e8787264c00e888887830134002833908ae0f0c49883490782126462380e30aae20c21e1c7c11e0200546c543398672005400c8d64867336140098e26809b013419c800500220f0c2db80b70b4516de19c83c3009a13942d1c3b71f190f0e02683b7009a0ce422b83c30b4602b47c845a388ae02b45c843c3800a1f042dc404d86720014008804d0786168c05b8a428b470f0c0268339000a115c27285a30fee19bc874801b1d11168e739801b0fee42421e1c04d03920f0a2c9c017003635b21e1c04d06720f0c296c3f101710f0e00284570f820ecc0568dcf002639ca1d9cde100263a0a0f0c1e11bea006c6bf41e18026005c74c404d9fd601320afcdb70036359a064c0c91be6006c6be40c98026005c74b404d8672032433185ed01920ce422b804d015a189a026c3390192001422b815f015a013422b83b321a63fb40f081bb06ba16bc92a90d68767000c18082eb1655057e22b80ad000a057c6ee80131cfd057e0028e7900262032064c33902be0f0c46980050022006c2968627016f175c1178ab70bf2086c1d983270192249c05b452d89ca3a021e1c0050f82234a0afc339000a0f0c296815f09ca429400d8e7e8a5b00140af84e5098230d2272c22f081e2adc621821a8983006c2ee43c3800a0f0c26087c11be5130600283f10026005c05c8e9687870014001830105d60f0c6db841f8f8200121e1c005002e400a19cc00508ae0ce41e18f77003a00547ca80c71b3d0f0e9578457003a00541e18db1018e3ea21e1c015003a115c20f83c3018e36ba1e1c01d002a107c22b80c708ae0f0c6d5441f88ae3e9c7d283c3896e224c03b43478cde21c219cc3390982001419c834708ae00541e180c71bcd0f0e22b800506720d1c00a80c715a90d1e260801d0b450ce619c90890786001219cc005068e0ce422b80c7000a005470b4339800a000c22b8339083e111c03b81bb06ba16bc58887d4883f001400a8e148673115c19c434787e20d1c1e190610f82006c3b58e708787000c22b807703760d742d782eb0faa0c0425b908c86730c0419c4347803a234c00e800308ae01dc0dd835d0b5e0bac3ea8301096e453a19cc07705d706ec14fc35d0b5e207a14dc2090536082a0e5c0310cee09bc2db870903962262073c6e5038a0ba419c802d05d60b2c1d5832b07b20d1c0738205005a0ba4146c26d1401083e23b84791d990016442800480cf0f0c20f404f8116389a002cfeb000a019c442828c800b0a7c0338005041e2214027420f800a019c442820e837b0d840de41d983b2213c02c428d8a5a12842a686e5051a1f9c1768d36883f248c54b8430853f077c49f8066822b0d2491d829f0efd02b60168663018e24c454f852b069249842c9813a80cf221400280670e1a2a6c0568663083d02b61f886e1187215bc08a853923e62acc04786e1007624ec8a28301178a400a033c0050ade1b84033822109ca02b47928f99221a438c04785fa815b1c3427286e90ade1b8422b83f124b201dc05680830a7217bc8a288fd1f4517be04786af13f22aca033ca9b0e52001438680670ade1b8422b83f10172031c3ad852b005e48ec55782e680cf023c2b780672286416c7d182d70e710456370874880cf023c2b786e107e2107c332867f0172010c2ce803b15650016442870d00ce00cc01d8729022a00122cacbe10c5e133a197d2db0abe357426786150ab6190a002c457000a0cbc17585d70ab637b2197cfa30caa369a08ac0670e5200cc01d8005022a1d0c33085d71b4d045601d80330229071e2ca8510822b04540e38ab30abe0bac58385d71b71071e7e68e0f05d6175a08ac39f07e2197433b826f159230a435486ab0bde045446787a480cf1d443948005011e001c3f581c7239e199c03341c7811e001c3f587db112a019c25b89b91669019e1f891410cc600c419785ed038e087c708843900ce041c9498ec08ea31ca4002808f0ea21fec8f947519a5611c41cf8c290c910e4633183908e83198c2f6450f801e157c28743ff958a0ffa38ac6e105d60e4237fc445108614e43fc46439aba190a080c79302010c2e1b0830a8df30a8c49746478dbe191a1adc34d06b5101620292da8de319dc3c746ad8e822b8a281c07b0f0513461448502873718fc1cd43a78c5e1342150c337074d01ee4158632803f007c03d40a181420a822ffc08b0bfd102e20586f883ab19f40ea451d87e24622005c00b0d5901160f5804483bb006c28e41ab83ba06aa2acc6610e290c666ec86671bb900162ac86f10e52115c2ad86ff09ca00147ea90891eba0c648e640059262) (ReplayFast.packedGroup 6 0xfc405b81c7001d02de0028003026202dc0e7826f04da09740e4819f0b4607140ae8e89223212042e68aed1bcd0716046835d038a07543358bff154d075673f90d3090217345768ddc838b1304650419f816e04c40cf81c521a9073e04e867d113a28b41d6851f09e5067e05b8131033d072605b81c9130242820e4c0b70cce19ac85240b78006027433e8005022a055c0a78279016e0a0c25687130f821bec7e7814f0506027433e8279095a1bec55f415d8cde347a0abc6dd0aba001469e8435078a27b46ae85d7074e11520a4c92724c104c6001813106f2000c002865d0bd504c6001867915be001206bc35d01ad039e00b801b1ae5000e0738003110a464208fc149246102de01180b6822f004c93b4005800a010408f8005022e000c8c8411f800a039c020c469099210d491884c302ad0016002893f023e01047ad411f8e0e01060ae81c9023e010400281cf026242342b58f80826319ac09841cf90f223b40ea835318ce3f8a0e4c041023e0574442905f1322005c4a28dca82bb19bc098c11f008204c40ae88ed2089057608f8b8f02630014020811f0262057433388a506e63e0c37f8fe282bb22947f086ff1f0104c60088885249a2a844c8411f8082001408f8131003a057443c88ed03aa07241a9859b039e313451b8fd2839f3fb451b8f9082bb047c5d74131808200140ae813111da07247d3887911da07541a98c67201104c60088019110a04c20e4c041038e03520aecc35023f01040028373114a047c00e815d205a1bfc7e9415d823e0074452837315661bfc639411f914a0dcc08f90091f4e1bfc00880190263493474b411f914a18ac08f86ff2005047e0088019249a1632020c00512860102073c00300cf199c8c64041800a000c03b804120de3c147bd8a5920b20fc437f80e70ed61f02020c077000a000c08f81311e7e010403b8ad1003a27e443e815d00ce15748cd866b2171019e372806682bb011444290b88263047c001871b1955047e0028003083a0dcc222811f1e8e1704899801d0dfd047e001811f000a1114372838305f614e4001912f003a2f147dc40d7807a035c902400582623c940988005000605740ec90fb038e3e6a0aec131000a22140ae81c9000643ec84b804d1fe90576002825f026219ac44281cf0cce3fe4026c011009a0542098c8850e1a0b7c002888500120044001813120de42340ae81c71f010576001906f0426423c6508fe08263001416f815d001204c417281c700223dcc0468285006600846d5428586ba1f4c42891ff1fae03c425082850a9a1ea2172c0090426071c7ed4131800604c47dd415d85be0b9400283030012084c442801123b240cc01d808d06ba1f4c42891ff02b90c0e0028011060632846394303800a0024172821305be4722172c2df0006463216fc1d9110a1c32098c55f07e204c20ecc66b000a076416f8885157e071e004855f0d32357440192db0ca2130c20281c70925076616f8005110a002400183f1083a199c7df85c102631a646ae92db03b2133c25d861502610b7e320800504be199c0a88011029e0a0c25686fb110a40b212fc8850006199c8c841d98a1248c46ae84f4839f199c4769098838b19bc8ec41bd8dba195a0cfc66b09cd05761ae8a3719fa166c07891d4800b0354002404d921e053a002c003000a2214655404190ee44c2002c003000a41bc001888516e50016001800501ce01041f88885001e33bc03b804d00060cbc7dc404d910a000c0268085110a000c01d87d702ba06ec0a281d10a721ecc0978bc5095a0bec1808433043608748cd91a309220a24126835d039e1acc52f415d8e921b5c48c813ba33e199c8cc4041808204562df86790dc20fc445383c515c216042ab83bb0af60c0c3dd84bf08cd0106001811514b622140018040822b000c44281150099047e3338f42822b1b8434c8003000a039c03b8fb907e21b8400780850e92155c29c8885178a00ec0dd82fb0f9e08744038289049a05743db92bf02ea16d428285a681cf26fc746801920b101060208b28809b3d0c3338f46800b0fc49494003800a013400184570a5100160018395022a0012001c04d000602ae49f807f8dca0714073845908a1000e02686e50e920e5400283c308ae01dc026840b110a07641d7837b00fe0dc40dd86e50022000c00085390a9a155c08f80e319b2149c2f3859b027605d40ae88091036068c1a982cf05f6000c0dd8d5b1012206c447819f0ee211740558ec0823f22142ba86390892171c45988b705be04cc08f407f809a115c3728005002211141c1854d0aae0c44184807f099e038c2198cd90a4e179c09d814100f20b942e2821880ff1b941c183110aea18e42248c47086622dc27588c300fe04cc0de83c883b30134002839508162214008883506a20c8c12f81d88767110c3f143718b72007495743238dca11141c192890a9a155c184846b0792038c1918b0885cf164c1d941499aba1652026c885009904561ea80110e2a1b841a8852b2476047417385a70a9a2abc1ec9260809b01341b889310dc214ac08a814886e3107c1b880050022126405b83950982144e61a9144872b0fc4002801125250dc620f804d06a21b84002801107e2144c3a4856f0a9a155c0718449086613ac03f8c71017208c42ba867b0b6e0a241268b6507924afc3bd839506e2))))) (q (q (q (ReplayFast.packedGroup 6 0x175c521416b82d602ac00281731536290c2eb8ab7045e114c330828304360bec0e18f2514122234448850b242604247ce41c3a22e277c88d41738156438a0b5c0ab0217000c88140ab800a008c085817301ae02ac011865d12e60fc44d891890e1209bc33b81c2815700140b981d1021602ac2d58973087206cc0b541d1800a008c055810b02e6144c1f889b10efa21548a3842f05a2035a0e1c49111cd05ce08580ab02e606840e1806d0bb63c4a0e1c10b015605cc0d0806d05bd068640b909e82e7042c05580050a260fc4011800f00da077c33783b72382277c23182f701762b8a0b5c1c50bb9042e05580ed800629fc070c0032179035e32e9084815700140558ab7045e086c17d85d7066e41cc15c82d104862bfa055c0050bae2adc19b80f904ee090c03fc2f315fd018600183f10ed63ada002c005148601840018005124a074404883f10156035c22980e11dfe3ddc01d807f115503862298091003a22ac792829f08f5035e0028a9a8157000c492904d1e46007405584531f2e137c88340ab80063272002c1d100c2024405580050b5601b406b80e106ba1df4410885503460af40dc82fb0a423dfc04885ab1042068c0dc82fb0a4201b400e87db04223e32070c06d01c2176c7c240e180da0074048877d0fb6038401e8f5c81c3176c7c940d780c20744055800501ae08ec407801d06ba01b42d58091083a25cc3be8439104221546b181db0346038415e40d780c202ac1a38626800b02440018005207e3c1c83f82851efa035c2ed907c81af000c1fe80d6800b024400e810b01da16bc1ae816b0d7e063c2b384ad08722c1c40c80051122207442888f3034247fc1c0876082d70d7400e8091000605ac78a8aa71dc905ae00e800309723cec7c540ed803a000c1f88f53218e23bc345885310fa2cec3b591b31d7a462423c91bb0f3625c45bc83e50a2a10e417d80ed1f95042e0018710815701840e880ab021616ac048908906ba25cc3be882110aa068c15e81b905f6086c03c816b05c9042e03685ab041a024400e8a9502e61c6c22981c306ba25cc3be84391042215437780050342068c21782bd05aa0b4c1d08381060e23c443085190215070e2d583f10ed6392453e800482e7007403685ab012210740ec835d12e61df44558439104221540ed81a3057a1c34070c2fb0372007404881c301c22b3459183ff0a721c9c28c851708e605cc62483e283b300742d583f112e610e4002876b0a6d02ae0018f4b0156000c83b40ab83b203e4229801d000602441f882eb06ba12e43b58e4508f21b2405588271122145415b881d05a206840d2838885d7000c04883f11f9600ec17541d98b5e0762175cd2b08f21dac75e41d9800646b20e8c00300c205c44bb81d907d20bac0e88f2b0efa20848a3835d1316176c39041d18dee0bac048877d104221540e8873106ba068c15e81b905f61fca0e8c1d1065216e42a581bb14950bae001913d1e52438484e866f22760a142ed8fa0850b024417e82ea83b3000c030897703b21c4c87184530efa2084795914706ba262c7d141d9800644f479490e106ba07642298fa1037628dc3ea84b722710766001913d227644e4038c4b711250186030807113e50186038806103b2114c14282e5a09e01b47bf4285a0b601c6038804521260a14030807103b201b402282df8bb63e32142c071008a427a038c06103b20a1400e845300e23c941f8829f1f3600ec4fc84dd1676146c2dd429f8b56137c7cc407188a601b454a85ab01220fc44b98fd1087219ec0b28070850b07640308f2b21c60a7c229809107e20a143a382df1f4a00ec343819d05ae22b216fc5ab09be3e8a14fc019050b0fc43b58e9080c3000c83b81d9008a000c85e80032206114c048825f050a19fc00180611f850a16001809107e246943399281050a11e43b58042850b0074413883710a61a5c041425f800644da11dc9f724b9076607c871303b2084e550908681bb006c06e41d9953601140ef801d0b5602441f88a9512e610e4377800503b21dac1af41d98ed6010c92c41c9847605b61ad843e803f0ee400f80de81f3000c8d5800301d3199c8d3407f803a006c05c8e5e80e33dfc3778fcc80c3000c7a591a520ee00ec074400380fe157c0018c7b042607240388061142601fc2af8c7b000503d6048829e80c322147f5888500c2077c1fb8457039201c603f855f086a48c400183f101ea003c9738071043203e40b640f580fe157c21a9231000603d407b816d00f20862030c06108ae07640e442138ab601fa0ecc00300fe157c9188931047217a41a441c980fe157c3e1406180fe0184442914500fe018438241c7803a006c72e415f802e057a0abd1dd1cf501fe442800302ae0264222807f07e2487c0e38feb219d01fe0ab807f039107562f18432839319bc0ab844502ae2e240e3c00307e21b9c3e38332838b006c00241579fd6055a0ccc5b10d821acc51c8af303322b6a0abc15700060454867419f81320a2c4b488f90de60c9a0aec0291689055e7f580031712045606284d30c96026414591ed12d2175c47c832725360ed41e580fa816f006c2ce40ab80362da2020c8e30d51001623c91ef0d91000e00180ab0009000e05b8621016e000c08a804102ae1c32098ce4d15da36d205bc003008202dc00188ed237d02de00188ed013a) (ReplayFast.packedGroup 6 0x415a1dcc6671c010e2e0e89184865f0cbc82640c58ca603120e9c1d3120d0a061408099051625a48f688f906221be40f180df0ca20d84166838b04a50ede0e88c9c876b024454e88a10fae10a44dc429f80720a7a1d7ca93230d0e9e0338b76874319b45e3416587e605921cdc389072b221c8b743898cd219b48e343858cd219b48db43818cf61b8c1b683f1114e21641bd85470c760b34080870b1a110dee1f8884a86f3013406a43758c62074a1b8c553061e0f5a1b7c437056230a21a4ceeb0cce0d221b5ce3b08a639ba1acc3f109a90d267808f0d00da114c76c43479b960cce2298d9a865f074483543298866177c6104327806608c2191c283095a08c2181c59b05b90a6614c807680a30a2c028404f811e013a180c09d025500ae015929285fb09dc5a1836b08d50a9633e82a485d7263c2068e4a854b09d424b86b7054a2af2172c67d01890a0618a89688453073c90d828104520f4c1b742df80263992132c02b093e099413a86b70a5e034216cc08b002647da15fc3210232220c59c896502dd0ade33e809d079e0f6c14883848463021c118429f8962218a14cc0891cc90a561ae898a84bf158408c825f0c161cca0b2c67502c909ee238842284bf15841ac423b931a372a11cc2fb0ebd08c6009869c84231d5457d862f0d89071629a8ab482b30a6427441119e1e1eac786400188ae17f4000406b8e8e0562000c1d900d6115c03b81c5002a076422b82b30222000445e81f5042207442d58967125222aa108c321160107160ec806b038907d60a4892706421d3444141c583b2115c1598111038a07562298d930076369a0e2c1d108ae0acc08883f100ee16ac4558019017235da055c31d00ed000622b85fd033e00040e881c5002a0754019845700ee02ac2a88620838b06840cfc4570bfa07440cf8457056604440ec8103000200540ea803503a2115c03b83f10b5625cc21c81c50172391a0cfc457056604440ec81030002067c01a8fa2833f115c0e88001002a067a000c4570bfa0002081c18f0ace0c84081400183ea00040e884570566044403b89730efa10e46eb81d108ae01dc2d582b3022207641f8869b08a60b5c108806d0dde36a48c48dac8423115c15981111bd907d60e8845703ea067e3ed819e83eb115c159811107e202e420541d99fd604560ef81d908ae0acc08881150e1907660ec8457056604448f441ed86ba1c8a07dc4570566044407d41db8b52259a025c04b1a6103ee8f6828b12d2026417d80fb037203d403b41d983a2023c019801503ab1f6c22b819f8efa01da0b4d1ed051625a40cf816901f5074600180f920ed06a6019927e81f3000c53f800301f242f2087c67b052903e622b85fd01f2043c03580031e95043e0d480f9021e0fdc00a845700060fc403b8b0b122a22548d38983096e1d1c4dc91ac821f115c159810e822b045414a91ed0516026433d8c0711520f6c154895480a303ec10c404b80a2012c25e41a988ae0acc08881c28247199c706410f84be01dc29680e1000600142d2810f1b8a399c0918f07052a1bc433d9079121a2c1c0e2843903a9048e0018b0b112a1bf483d410f80061694048810f024607440d486eb1c6211e47a786eb000634ac01a86671dca114c7a841d18122000c5838b3b08ee34ac3fa87dd03a2098c698804b0165074671891ed051625a404c87c701f506a604880031e9a3ad414a896908f219ec17d88272366214c5be4123800636446ba91ed0de211e410f8e09104e1cf2087c0030b4a02440e189150d4e00cc585883710a61f3c003889510fa2cec34087ed0fde07440ec812308f2041c0b583bd16ea02c421c81ed035210d42198063021e14e4256812e83b3000c37e86671d72147475d41d180060fc475a91b108f21aec041926a8387000c70341998cce3d42002c0050222406a0adc3010a8600ec3e9815b17950446088874103310186012844700060cb40308432822300145138110836f0fc44d84199800a01da030c60d08be18fc0304111800a3fa408880050bae01da099c08b014716a423c81c51f1e028a096c5a909f9048e0018eb6822304440028123025a04cc23b800500ee06dc19b808511ae3032099ca7700ed04b60029002824707ac03b4111800a000c80f40618b1618dc0914005826604b401283f110ae04b4223800500c206640c7832d086614e42b184471a9e133c6a884eb0a2a044427f81751136201c7dc8f3f00761e5a0ccc12d000a2ca400186550bda25fc32f8564825b04b400290f8832707d412a4173834a0dd2096c12d02670014508412d800a42cc0028061225e01b47dc845301ef019c8c84061800a0182077c0df01db0a24603406180064612002c061120a0012030c003220600143a08005012201840768025088e10d4219839b095a109411c80f7043a0bec299841508e217c422d81410e022242030c003234e00140308003191d0186012844707ee000c1f885ed086a10cc326865f0cb6276c485860d04f6133c3b585c30c7e1efc275875d01de04cc3bb8c71052e04b422f821f046212541e781730f6a09f410a819320f646d48d7806123721e1c15f419383320d4c83b8eb3234a184c4c1417386ca064c83b82d7130501ce1f8885723da25a419980730f8e10d20b5c01b168d02ae4b984390b56071473c400585b20014055816b0cba)) (q (ReplayFast.packedGroup 6 0x2e405885bd029e494c7238103021a0d7a058c0b10206076475440b1841a067c721409b87e202e420581d11d1e3a9c71885bd029e054404e9253050612b472986fb011a3914082810d1d7101d604d9163224601d4036807707e602e4728407580ea0fcc1724075803a01d405882bf030e3cdc08480771bf600cc18e8b0b09ba225428a89e10fd104266ff80ab22f102c600e82d70a361a6c451850100ee0afc2d5818680eb007433d8fab1c823b846d1808f012a00cc7b687d10e3e13744478fb50a2a278403a8fb08137008406a809b1e4e448488f8e8b012a05e400f8f9f007601dc2d581bb02c20bf4894409b8042035404d860f01623a7c0bc801e8163026c058801d0042035433d8fab1c823b847da808f0172025436a864f00ee04247d8847713c22b64361888b1122225428a88c1103a1a6c1688717091a1e141a9859f0d1904260bc86b704ee3eda058c02101aa183c16b801d0042035434d82d7003a228c43e8add0f9a14e421c80b10fb21ad45c040b182123eaa04dce9d1e6a05e400f8fad0076008406a9155011e007494287d110a6223c04d916508ee2c5c8b3409b8d6e287c13b83531089007e0be872b003d01f605a807d013603740588123225e03547958151095a053c141804d064e36da091c0dd0246035409d8f4b029701b477b413b82a212b40a78283009a0c9c6dc4123a30a01b42d040b1816244bc2de814f24a6048c76f81030bc1048e0a884ad029e0a0c0438123064e37c40868da0824724546f640b1816216f40a79253024604ec7ac810d1dcd04ee54a8f4f1dca040c0cc412382a212b40a78283013a021c08283271c26369c086c14f050e0a240a8867b0e5e190c06f855506ca1e640bb896e820b0fc454a891509f63694081812281633cfc33d8019010e04147028033020e1a9c3e887cf0fb620dc42987f10fda46144fe868105a202c4004814b050608c4256810d0866088421c850d231504367de8103027502c628a8141027e06940ba80b107f20192082ca95122a380a06ec97b0009026e00c809b01ba3c9c88f808700760fcc04e87d1035a3ff4925881b1bd206ec083872501ca12b4141893481bb458c03690108137448c79b8395010e19ec00c809b01ba041415f8da31f6a05944f58fb0820b255c11380331bf1037636d808700323eac6fb888300661a9c48a821f000e20dc8ae893923ca47c48f5915905a209742e8409b804203547d58119064220a203ec169016a115c00c810d00fa0ca47939121225200ec2a1861b00ed01f6891845700ee04343588479011600647db807d0136459c6fe85ab122a20b441f89dc81371bf444a8b0b077101f623c8019004205f403e91670b5603744ee91790a2a01d40ff813f22ee0bec168809a80fb05f401084790116006425b86fd0e32222c21c87ef23d601f420181050a2a05cc058410d8116115c00c829f06523c9c890803b0fa2223c08680768653115c00c807700da3cd44fc889509b10a7e7d781190642220c143816f069a05f411f40b5816a000c31a9156816b0ca40e6829f016a097c1ab80031f5d0d5e370800322463cdc00c803b0b3907ce01d80351b1902d6370923b0ad2166c00c800322da11f4131845d11161fbc90080b503e6069416891fc8653000c1fa82e581723a7a14fc003011e0244779425b84b60a6602883f525c9096e02883f504b602e40dc91ed00a2115c054828f0251096e17289ac839b000c1ca41b9837201420b5c43b02d506e6001839a830f0e9c4754109821201da0b4c20d033d043e106800080a3043c02840fb803200546b840f589da129a04dc26315f901ce00a80390c36109c4314051813601442a880f501320a04039896923da1bcc09488b1076e0eba07ac32900a3026c0e6807701320a0406280b912d247b40d682fb0de604a44588051037203ec1c290ef01ea455207dc84722d5026e14080fb0532061c04d80770aa2001404c86eb12d247b4379821f025222c40b49231086a12b421c829f04b633bc1ab80890b66199c757429f803a076458387191d0d096e758825b232d0a660c3809b00ee154407d83f701320a04375807312d247b420582fb0de604a4458805102d206e414f829901ea2c1c828429980ee412c14c8356853f41d4583908a8137061c07d83f716da026c262829e830f0a040e680fb0516026406280b9043a08640d6807705f61bcc1d18129116201440dc818725860dd433390f301ea456a1bad15f01ea43d20c3c3a10cda19a48cd911d1da202440c3412981320a2c07f841102520dd448343b58cda47621d1c3f72442412483389950cce22c483441cd85020b9207dc28101f607342a88329000a01dc1da86eb23da257c10f83a306ae439486f8e83120634c21abc96905f647b42d6835d0c02207c29c81b9246210441ab43b5839a083407d832912be44d400090ea86532db404d84c5005e0a7e0108328839b0b9414f8099018a04ac0d680b9127a01dc1d181cd21ce19a486e43a38122160a0e6c96905f60d7404c881f037201420c3c35d0b5a03641068019076a219c41b885311ea0aec15e87630ec20b4c17d83a304360c1c10f886110ba34c44178629039a061c94b429f85ca0264062885700ee04ac0d68011226a44ac8a8829f1be90eee334915081f70eec2a88a0312be411c83080fb20b10eee04c92210256) (q (ReplayFast.packedGroup 6 0x2bc0139157016245bc01085a9011e12dc3b884df1646225428a869b05a204fc0be8fae804f000401380151bf5009e008800122ea02d40619163011e02bc00080110b5237ec01981a91aae1f6c96f91f719fe340c4518895095e12d401381050a0211748bb82d70ae2175423b92a68187458c07d808f0b5237ec0198d570fb63a8c4518895067a4b64364845d22ee145413d9126804f009c04a8677018609d450f81098e960332082c853085e01da05ac0af0002455a058c011000245d2057c84100020c0441e8dfb01623a7c04e867d0066021c38f80af072a05948b840afa24627ac8b64047813a051a000c04700023c92023c0470006000488140478002011c0578005000204146f28015016904160028de3002a355c87c40b5816a076c87d40b5800a3792057c84101ba378c0698e84808f004488a800180220004023810f1e7d011e0238f56814b484c0264047808e000c7a5809d07ee199c7ad83dd02963b9a023cf57015e3cac1b780a50fbe202c023867d013a053c0a88289050e130c3338f5b117a20940fa80e305b618742f3876701be1ebc09e40af9e5602741ac8d92809b0d742d68c59020a0af2000c04d00060e2c0268005015e0044000810f231901d601980b480d7020c035400187e2000403a810f0212042c1f880b91d51042e019801d023e14e404392df0b5a01da084d2d70066007404387db112a1bf48c94001841a000489741058472068a05ac0870169013605780dd009a070c069800310823aca069c0330209013602680d3029e0a0c0a884ad064e040e4208ec081a7053c1418151095a0c9c04e867d01a60234801822724e6199c08140d382a212b40a78283064e027433e89150cce034c9398103832a040c42083f11d86055420440d390823a42026ce11013a49cc3338e150206369c0268db8815f02bc069800500ea08340008109010e462c1328ea882130fc448a80f7231646248c740d3815e034c1f8820d00020424015810a821b304403b410b841a0004754410987ee021c416891508e227640e2918e81a7001403a40af802202bc06980e5804a0352069c0d301c904160a7832302a1034e1b780a51016053c0a88283095a0c9c75f40a587e219d432d848f014a034c2bd839281cb0b0c70740af87e2104c0578019002a0392057c0af01ca0414046880b1ca9041640583f7122a261420b815081cb202c6bb40af810e098c0828033020e20b435387d123c2120c41b8853118a1fc492582d305aa07bc91e80af043e089410d821905f60a0c15e80e5073a062c0d54105820a19f402e91e8820b098c70982d703f207548f440bd88f2449205ac107163502c600e80191d15026e2a48ed880eb043c7024011802243c40088075013502b604682f081373c940019103013601dc00280ad011a001408f8539016200cc6f140b18fb6228c46f90f881373c9404d85bd029e494c06a810d1fe601347cc409b9536053c14385bd013a1e2c332827306e202c203ac011209e3c9408583f100ea001404d8a9b057e119403b808d0fb61df487c409b817224b203ac487117a2a6a008c07520ca026c00880031e0e0d2478540118136000c008832f000a0fc400880b9081601dc05a8b0b114621f43be83f120b2204c83889d724b102d617580771b8635a46df85ab08f2189429c811e8023000c04e85bd029e054406a857524a60a0c256802705d600446e283271ccd004604e857501aa00446d980b5009a0cca008c0d5004e00440a884ad029e0a0c04e867b00660c9c3ed8e611c9613840268e6d021a38ea05ac09d0aea1f2a04dc301000a026c05a86ec813719ec1bf83f10db60abc45e874703ea02e4095802f01360f3445480bd0d46093490785330b1102f6017813905ea28042c483a8816b000c180832f000a0fc405a8011001e025411d807701360bec05e907305720414009846c820b19ec1bf83c6817b0b7c6e140b5860201dc9378dc7063a420a058c4890f79027e04389a080fb023403b407580fa01d401783ef0cf6027c06e837f025602e406a810f01623ab204fc07d00ea02d433d83ef025602e4042809f06fe3a9205ac3ef0ed63a7a03ec075005e19ec03e80dd06fe04ac06a810f231e02c60428e05122a3cfa04dc21b16720d6c11f407d80ea02d48b1807d013619ec017812b01aa02147998df7122a0dfc8ae409b811601d405a916300fa19ec04f80b108ae01dc045916300fa19ec00c809b017a37fc18e91788137026c2d5802f03e6041204fcf37122a37ea03ec67b003200bc1f784d501aa021403e8f33013e45741c6805d1f56056c8af409f81aa3ccc00c82d7013e1ce47d5409f85ae1ba400c809f02fa0f3421f821f046607c43638619106e0bec28a88a121561f6203ec07d1e6d02c61bf8f3c80fb00bc06a80770b560fbc26a80850cf6006403e80b1013600ec082c57d09ba069428a814105a21a1a058c38d22e1026e1bf8fb480fb035403b85ab00321ba416b807d02fa1ce47d7407d8032027c1e6843f043e08cc0f8857f0c3101d605a807d00ea0fc406e80b9013602c471581051c7e042406a804d1c9d04266b783f1041a3a342788115122a26143a3410587e202e47158d6f0066102c33d810303b23a342de814f013a494c727810d011a1c7c74a40b187e202e454a80b1028a01b42d08e5902aa4962058ca9507e2) (ReplayFast.packedGroup 6 0x3f5c053caef062a05bc04e88ff0436249c05340d3803a034c07a9183013a19f480b89f90d4a13841a9836922fd03d61bc803b07e6007404e867d01e21b6481a84e10fb6021c05c8e5a81a700740698c7281e30e0c184814f09a20b02069c543007602345e292df068a0bec2d680d30fce4602069c12f095a0542054c0891de101f618b86df013a23fc33e83b1182a0b3c1a584d103c61ee202fc05f000211041c4405f80be0004220839480c305bc10d807700f225ca02fc00108821c4c02f80010da20054054806123d1017e02f8f3700be3cac02f80010da21c32030c061088e0cb4405897c80bf034c03e805f0002112c89140d3872a01f602f800100fa029618b821b043a2d4c1bd86df0512093c1648c6d05c209f46758aa480fb1c4c42d80a9014a017c069807d1fa6039601d80b1239d034e052805f0152199c03e8ab3018700ec8e480b1965a03da054c00115de0c544a0828702de086c2f68964814b029438980010cfa0dea053c4d10a790296000814f014a06bc19d82c106121342052c1510c9a105a02fc05f00021e4c389404d8202013202fc05f00021e4c1ca40738efa03da02fc0010492000437185690da20136371836d0cf601642a3831117d20e3c43a40478e0600060008025244100ae047805e804b0094000804d004a00040158046809b007444f40478032247a012c0a5015201340238001004a01cc4d6866907ea02e44ac8ec080e700fc03e871d106e214c89784b323ee166c334869701e2453202fc4b3007e1f6c053848480bb0c3c10d85310439013e04680871c9d01360008849008e0004026808f135901360008047007e00943ed8895135a12cc02980a7113d011e41e804e804b02a4000868300020134023804f08ae01dc012803f1ac6225402e866900e6471202eccb508e2014a026c001009e009433480d52319011e00086830002011c424845700be01da023c0a5008e00ae1f7802a808f0004026804f01a619dc02380b1231e01741c440b181860002026c0011092013c00080e500ee02c4334804c8163000402780e5007e009433d80f501624654755919905ae02d2069c085011a051c03b40c38e3a246205ac087131102be043871e815302c4887404f8002013c4a8409b813a19f447484e0809b00fc04687d3103a24044298d63114601348ce40739202246202bc0571dd1013e000804f003a00543348def0002013c3348015003204ac04a8d78809f000402788d480ab0fd405c404f800201540278055016221045b040579e9e01b479640558002015c1ae8055013619a403980a9015e0fd405c800723d63d0c0698d948153000409583a50152214c3eb80af80723652054d1ff1ec1026e4748895015226b2026cc11009a3eea02ac05700021a0c1ae803f0e3a23a43e9885311ea21f440e82bd013613e418086691c22450421d872d0e7611c425482db095a166c02a82950ec615c419a409b8e3a214c21782d3041a19a48d3835d0e3a214c15e803f0fa6207447488a311ea16b46088c590cda14ec0d181c1060e217c48492450ec5015e00080570136015c0578001016a0fd405c80c30cd23d0c6ca8039000e47ac069cf2d02d638da061c0c3025502d633480739e8636540398f4e80af02bc00088e910fe225443e80570cd202d40698e1d233a25341dd40d382560e9470e891523ad02d601f80b5233a12cc70e91b9058a454205ac02f016a14d432f841b08e227048ce40b58e3a214c41b86972342017c8dd4057800223a443e889510fe1c7442988370162015c04a80b5018603ec34b80d281f71b8443e889510fe17cc44f918d0d5e12cc2168e1881870d4437080090a560e9408e85a705f2249c2c89260816b000438e8853106e1a5c00080b100ae002404a80b50cf61c74429883701ea1a5c06140f586ee14d432f805d0ed203d420d40c3a332017c8da40578cf623a443e889510fe00fc38f80c30256034c078859b00ae4632069d199229a253470d40c38cf600fc38f812b016b23a443e803f016a461c7058d2d1a5e44e4259843b0e5a1cec02a8473029a47da05ac03f018601b405a8fbb0cda0afc8cd40c3807e44c405ac4b310c502c63348000815f00043418001015e19a48e440af8cfa027401f871f0cd204ac1f980af237a34cc8e240af9c2245044f58102815312cc4dc40a58d06000204dc6691ec9013e334891680233bd40448e30800300048328001209e14b4008401f917a038a008c0dd003e000400880a903a2013c09688f510a616a422b807706ba1df43b182bd05f6087414180a5015e3c2c19c8111165a114c04d40af9042115c03b835d03a216a4585898b00260dac0f68e6a814b36146e484b7014902a6000906d1b8e3c240698e68814b000c6e28d851b9236cc2d6835d1572199c1a3401f800200447878e711b9a423c009800320fe034c05590748003000400f90f080e30464190816e804f207442880a4803f000479b801f0022000405783f5017201dc8ab917500e2009c00c8ea2804f0fd405c807722ae45d4013807186ba01c406184b91f5e02a48b9402780ee0d7425c8fb301520e5200fc0b1002200040578027016a458c2669157003e007404a812b2245007e2d4801f096e05c4490876a803f02543b58653021a3ecc0be801f04e2204436540b58002458c00080b50187006474f40b58002)))) (q (q (ReplayFast.packedGroup 6 0x162022d21107e20acc0168007001e011404b80051fd601ee36d86bf0ace165c321831f0e69011690883f1005a0acc00380dd10ae03548978feb00d206dc0c78439008901d6003881680b70d6c11e4059a316463c7548b491e7d01168c58ea90a1a3cfa00cc475000f001c0228a1900323faa029c03d006e365a00cc3ef000e198c3a34007800e006433187910006135a00cc02f07de215c003852b00a6248c29c83310cb6018418084c700ee15ac02a867100063cdc8b68faf1d3e00f400c4053800e000c26b802f07de215c003852b102a014c0018671259e115c106862321e23ebc142807680a7001c00183010a0d001e106800700ca001c029866308fe017c3d281ca80a7001c0f5805b14f5004604f8010800f0c045088a19000e014c335805880c70264939405983ca441c074806280a7014c3c4921080a719ac02991c92422036410689110c42384404780d280a719ac10680530b5225b423881e50256021422e88911486009c519405387de00bc42b896d08e20ddc21c8e1d1eca00dc111801500ea023c76987d10a5a223c029917c800f284453f80071432016403d8005242101ee335802f021e026403d88010ce245e487987371bf901ee93986711f65001e003820d24222414519400787da187c0178a1900f620cc047802f000e484203dc07b0cd619bc8ec80c100ed016650883ef005e215c50c810d00b2043e419820d0c42023c33591c510d2443a086cfeb01424842034c03d006e363a02cc3ef035a025401783ef10ae0162003c5a9002a088c01b87db0bca001c1f392df11460b443f584ad0a724b642188515087201a2060c5ab012200dc00a85e509ba1f4496f82d110364acc1a9848c803f0304541801e82170b2c50b82cc81a70054596407b8cd6387202dc05b1432034c059861e80cb01ec03240d394fe034c90880d981322002069c663041a3d743118f3f0bda364c2968037014a38ca059c02f16d9016e02d8fea80cb2b8c31980d305521ae202dd21101b2018410685030ede1c6c331867f0bda042c23f852d0f4601948c7849d00b501963358189031a11c4708895d1d81016e331803d01b200bc87c8e051d52004c08380870fa61f443e788bf0fe222e43f6805b04ba099c0598689024211c426d8483037e2ad421c829308860c1403289750bea1062085c0d900c20834281913f021646a42968663011e17b43b7871b007a00bc3c38a871d66381c23e8aed0026041c12e87d30f9e22fc3f6805a821714b433185ed007a19ac70880a51d81018e338916680b7082c10382d1043e2aac37a805b00c50296009833c808f011c052410587ee055a06bc00901ad040e001845e80eb004c03a4101913e448a07dc3c107ee057a07cc1c709c903d636f830a81e30a040cb40e983d603e2072cfeb03bd034e17b86ac8187103c000402583d6009205ac25b000102c60dc8000814f115c002405180a2000203ec003080101ce04a835480bf196c02f406f86da0da2033c2690b864a82030c00113e5017e24d853315690166000817d079a0722015cf7d00063de2000c001088200aa026c08f17c900ae109800100560dcc1c4804c8033006405a836317890136000802b06e60732015c001088200ac8d580e900570004220802b0e19011e22086e300b20db433d84ef10ea151c385804c8057017c00e80610056011c2208000808f018420e8047030d0186033806f0002030c000805f003a011c039844100fa01847e9407d800211040534073888200ec039917b22be12dc431807680e700ec22083f707e20e043b58073011e48d48408ed680e700ec8d18eaf010e02c2037c067008e017c00e800100de01cc220807d22f602ac70040c3888245ca03ec44122bd01ce02f80010882011c1fb811f1fa60c5407d8aee80df019c02f8047003a0004037807300fa45ec8af8961230501f636f8317059e0d4c03b8a79146d01ce3c9917b1c0202ac8af406f80be0004220804707ee047c03e8441003a01cc072406780de1c6c02f80470002019c1ca871b014e00040238ab100c30c540308aee814f011c07b40678e360e5438d801d07ee0e04033808f0cce030a037c06f0e360004053821d04362ce411f892702de2aca053c71b01e901f61f886e324a2013402c836d186215b443a406f808e017c00e806e80e7023c07b406f80de1c6c1ca406f80ee1c6c4fc8072808f011c037800101a611047a84047808e01bc000807d0882029c7e4407d808e01bc0008667014e3f1a023c06f0002011c33687030cd201f48db404780de000402380e901e201f48b440f188820de481240d381d201be037800101a6110434f40d380021104023806f00be000408080f1003a18f401f88e9011a034c451853f0a023f6428d83150fce4752080c66900dd03c600e866901e2023461f40f18a8200fc96f8c3f01a716b41da406f8002110438683950002017c02380d300de0004078801d000204041be883715662bbc18a816f0436249c10f832505a21344163410180023f74577831502de0354143821b124e279a07ac315156501be000806f01e31b64078406f8002017c02380d300de199c00080a71ee501be02f801d01ea02b401986670002053c0a880d5098601bc2d6869516e210e42388435256218dc22f831501f7059c0b7406f9fb6387418a816f00de086a07ac0010cce) (ReplayFast.packedGroup 6 0x9400f804323da0a3c4588128808707ac14c401f83d60094458828b051e024c45491ed013222c437c40159486432c0f5806900b2027c002805b0096010c02f801f0029010e0f5806900b2027c0028b7b0086028c0028dd68087016c03483f1009a1d1c025875700b219fc2a8804303d6027c50981a101160fc47b1851b00d501360348059000a2dec0f5809f00b6012c28e807b009a01cc03e80571e22429c6ab909a80af07ac04f851b011242ec02b8e81170e05ea044c1eb013e146c16b85c900ed01f60448f1a80e719dc50f827500e60efc251404d9ba2374c6c38ddf009a376a03dcb7b03d6027c28e867700f6428c853909b05ae091403b407b813207ac04f855100f60b5c7c487dd10aa307441c407ba16e43640998e7c80b3012c02d8069058607ac02c80f914060274001851d0cee037403e8f151baa430c73b8033015d012e86581eb00d201ec04f8005009600bc03180159bae0054051c1eb1e2e02ac5094089a16e355c86c407b8602012e034807b000a2dec84f80890aa2432473c8263090242cc6eb8953011620dc0258d2a813f000c0e890b080f7068402d8069013e16f4051807b01c1027e0d08069000642f402d8a03056e07ac114807b0d7e159c0c7924d097e130c04f40a39406159c0c780d51aba027e32c85108113432478b8dd713d614b473c407d8342089c866407b946601b47c64069a19619a4854405b83d602c407240598d6e125c5d98abd054a046c07940579ac23c72029c0531dda021c7264053811218b2027c7a10d7a3362024c5451ca900f628d803c808b227451683ad05220a8c3d8403d81163d8a01bc47d0179009e1719216803704b42264011821e004200cc6cd09ed00460168007041a004417480492422051c03c8235027a01f432682cd01ea0b2a008c02d242203740318007041a068453f820d14864844008820d008a193c05c80a90cba1984203813b007a24440748058802300b400880632421004600880dd004d004600c866b000e44e400c866b220e009c296801900f611fc022802d003600dc008814102220b4455587731f960d747b740378032006c013866b0cde0114016820d01aa00dc8c391b7235e40842b38b06804f266400cc01901ba484200cc66b000e006401390e70cd60114003804f1f4a401c8a88f2d050a44c2027c66b008a001c33e90070336015c6f78fa51d26045c8a84027803219ac0228007041a009c027826d16aa06cc0e78ff521f6445c4ef8124809f009c00c9211041a244423f866b005a001c0a082e702220bdc06a813b0fb601a43be8ff4804f0064908866b008a001c106802704da2d540ae81cf024a0b44027805300b6005c3c68e1d1b760a146d5405b8cd62f945558fda80a7023c3e4404fa03601b47dd4027803200b423f814102220bdc1689211041a2444335804501aa04ec01380e720362aac3b9835d1f81009e04f80270fb622540278ed317ca3b3a027c17b0d92146c2d491d6804f023c0458e36803319ac3378045005a001c10680270eea006429680d5009e00dc02990e6806f0fc4016800f0a5a00da029c14b03c203ec06480a50d7e224425686171bd6004c74640278cd60114016820d24220fc429680d5001e027c013803784de19dc075870901ae239c158805a804f0fc4016800f010a19bc022820d004e00dc08f8e892232014c87f819d1ff100de01b806980d23c8480d80ad21f9009e1f8802d001e0214335866f008a083401e811f00a603643e9901b004e467201ec151006f028c060803d006e3662051c0a30b5222ac5f280371af5054603480e720361f6c3e989fd004e146c8d040f586ce03d4195414d8c960b4410085d282971f4c052914b20163a640ce9134814b009c6db8e4f200a029480d4103896612dc893407985d204f401681430c8e11fc10483131402061403c8102828f00b41748143028e193416682cb06c228041a1848b0222058c3214147805a0ba40a1847f02820c4c088414584ce081c151825282870574136809508de192c32682050c8a095c165834103f62a12088c1111401050601682ef06b6082209ec02d07b2060c14682368277266c2ff901a825f1b3c4668639150222d2096c62f0c0a1822091c03d006e365208fc2f70c662b8c330802d0da60a6c2ac834f0321047601b8115811611e49164111a5d215da022c045021f000c90840d3811602da022c045014f0db493d4045808a265a04bc26f0e12002e005800e80f700f42714045808a29fa00dc01b002e35d2022d211008a19ec04b807b014e06cc440846323a6277c4a740a7a422011403d802d012e018c15980a707e21d5c003866f11ca014c064810f0cfe17fc069410f856600b404b806300f6029c003866f0192014c1f888e50182023c3fe407b805a025c031867b0566029c1f88007041a2e1403d852d036e0acc05380a90bfe0302086c47708f2010a074c2b3014e02a4060407b80c60fc4488807b001d025e04b802d03d6001c031852d0566029c3ba80e90db60fc492888971d22067480140e98566029c28740d39a5619bc23c80d31da90366695866f041d034e3ed88dd10fa228c28d87cd15ba05ec20185010bee15cc5f7814281831f6c43e88a31a56204c23b8eca8153006c215409f8036005c6bc4097800e261a027c04f015238aa022c04500ea075c78940599256)) (q (ReplayFast.packedGroup 6 0x134090800f094a3a7c6fd8037020e25aa00fc66100060e4425284cd03d6013c00f8e9f006e2d744ff91750f0e24da00fc00301b5005e0008005000611fc046839a801f12dc0818ea3001e3eca004c001005a0014137865d01d600245878056802b000401680050ca21934156814108fe09fc2eb81a702220a241d58192801f000c05b803b0d2500060028051000201540074001800a0004140805100060094023801520c5003e002800101320144095828b050202c408c805f0ca6003c00184f90ca2009400580150056398c14e9057006a02da005c005008e002c0288001004a000c140801520c6022c02a8e62801702140028047073e007c005864b11760cdc00b8053027609b401480ab0211002e042802304da00a400589628047001404280230542011c09d82810516031442b91ed03ee094c4b483ab02520c8407b808b07d5008e0028047045a2c348f6813a803f021400280470cf601641e8822d002e258c011813b00e60a2c10b830d01fe0aac31884eb03a5005e002822d008e22ec09d826d00522362002c047142601a4032800500ee007c0d08017003a3c64866806907e202e40328017008e001403b8015004e008403186210aea007c0d0801d14260da403782ed06a6094412690d10d4a18440998e3c804f005c0328047000a01dc00a8069003e068400e8a1301220fc401386210af243445f290cd12b603f40824027803a16ac4ad896708f235aa00fc017008e284c002807701220194034802f00c6188400a80e50efa25cc050844712260fec6eb401780ca0014034806107da00f2002c069003e02b402381a103d600f40548a13005a018c310808f000a375401980170fa2223c58b90c0800b00b403183f10196001404a807905d2012c32682cb046a0b3401384aa803f01a40238663003e01e4002401f9bae007c034803100c6188401980471426432c25b8049015a231c16c8e78803f01943318069009200c400f4065815a42f200fc069003e018c3108e790632011c5098033002604d47f44049808e284c01880630c42023c33180ad012a09b430383b30b962c340ae812721a20b440688471217a033c2d48891047a2144479814506a60aec02481b301564252024c7a700ca4332023c0470092020485e409385b612a404e867d04ae056412c4081815a012633e804900bd011e02384f900920142023c09d0136020486880a706a6027c04980a5003a02bc501862101ca011c05085ad146e3e32053c09b05821b7c07240a58602068204dc09b013f03540f58031007a02ba04dc0150127018405280b3007901b61fa806c809b0134000406b8126498202ec64d00b9014e0f4805e808b08443a7403d834200f4820802d00c500f6030803d04da01140a382e90aea01e402580bb048e19343f2810a808b09b4310825d04de01ac0028a13020a04c401687c1020a023c2ec8691138600cc44590cd1ad60bdc0ee403d80c2188404d809f002e00cc0228a1315c6433428d84dd007901160298044813f027c50985cd1bad027e053809e807b00f472640a788ae000c0a380a715c601e446390cd021a02fa04fc457000a35ac01e8ae32199026e03083f1012a1d12049d2630b1610d202cc39f0cf60162046c39f0f89011e5198047129501b60de839a809301240a7828904fd01260248663020201ae04e84ca80930274029833700d622ec32e86610f82012431a806d00fa254401f8003013a19f4334839b129647148e491bd05ba358c3c3835d0b364b2a036c053009218d404e83370f8201ac45d81eb0006027433e91751e6e40444ff90f11bf624dc1ae8b0b11ee0e6c18187a6809302740298337117619f4049804922c63d2c7038279029e161c2568283064e3aca024c093013a014c19b87c100d622ec330867d0136138442a809f013a014c03583370f8219f4330809301361384024808d02a600cc0368de280930274330805311760cdc049809b0a361f0432e867d204e36e4019858702a6294c024406d8f8201b45858dfb1b4e114c8f4409b899645c2049c66111c2014c035809d066e21243e088bb0c9a19f42708855012601740a68f248127027419b87c1083a026c4a5405380a6004403440538022198c84f80110cc6173404980c71406014c04e8661219a000c310867d217a375c01981528127280c387826d0156073a004c26f0cee197404986490d5200245af88e28153284c23c80a9036639da051c0a3001d02be9088068815b000c0878068815700a41748142815302a485840a381560fd405183f100d102ae1f89210815311dc85f40a5a44240ea051c64f0bae014202ec0010cc21c3434985cf00ba1c3400086610cc6028c01682fe8147249c0a4926313c5027e000864f0c96003c0fe82031e4a086c5c9825880bb0e7c02e826b15fd01ee22c807a8127197413786771a91010e016865d153e079c021820681130cdc2eb407f88fe09fc18d81a680fb000c349407b845e370202bc39f00ae0e7c1cc88cf10d501ce145843c80871974021406b873e0274301922b0b09008e11783370542008c10480c3067e0a2c10b405f800204dc058405b80220ad202cc1e900af0d94468404d873e013404a80c3156e0a24121807f01bd013619b82a10b96030a025c02107c2060c0b640438456079c5a64025816a0a04000401f8db6208a00ac05b002a) (q (ReplayFast.packedGroup 5 0x814004824311f10026000800b008e132c4d6915680070004002800304fe0a246038001005a009c001847f001e008c08840038006000401682608007008c0028001004e003c016801f001a00bc331802904d6081400c8025042a00242cb806b000500260138001005a09ac1028005042a0f3c331864b001e007c006801b002600241cf8047089e00c414b802b002a20ec1a88016804b0064000802904d600bc3258023004e00b4002839f043a095408c8024805700040078027003e0034002864b0cc600c414b802d04d608141e7801b002600241cf8047049a085400a8685022620ec0c0802a806300140008027089e00b41358205001e006c0098009073e011c09c813f070e06d412a8215002a163c00b89ba8007000c17f40298046009c0078001005a00141cf802901bd00be0118027001e0004016800508fe09fc014c0ed02210036006866115c6092c32b4023800a0004016800f004e006c00980230541009e000800505e6023400cc00b00310026000802d0012025a00cc04701ed003e000802d000a0e7c007400b800200b4002839f0016003e04a80a304da02ac2658013019a06c400c839a8017000401680050016006c009800e8037000401680052456108403d8111003e485a007c0050002002c007802d073e011c00f801b004e0f3c135847f00862b8c57f8b510e7e0174014845302320c840388015049a060414b8113107600ae071879f036a0e5a014c39b23d21c4c1f580330229009e000802d0016006c0138005073e03ba013c3d902fe280200dc0050002002c016801b07b2249c500401b8002001400d80230111006e00280010016003c00f802d008e15dc0888525070e0f3c135847f036a2b8c5a882050c96095410a8067008a20ec00d401f800200b4002864d003e050423f85d70221004e06288568017000417782f305d200b40028001073e037c1448c0701e20014000839f01be0a2455b8c0705a2002c00c8ab315361c341f591e9043a00ec00987ac80370e6c559870d07d61c4c01d8114803300140468000802f006c07185230b22153c5a78598801f000401683f510ae487c00780170cc6008c00c402587be15da00cc64d0031008e000802d000a0e7c061822f156e0a2412180df05e6081200cc019007e00e46c940198006040433480d31d810026000802d000a0e7c004400f8032003a004c26f0cba03ac06b8009161e015c097401f80020014326807e8033000c000802d000a0fd442b825f073500562528121089e0062007c001000a000c1cf800f0d9a19dc32e806c801f011c0028001005a0fd442b8003099a00541c8839f0016002400b801f00fa) (ReplayFast.packedGroup 3 0xc10680008007000c03a8000800702bc1f880b9000600240024003800602bc000866b1d82115c0008007002211e44ad807680070004335918d0016000405780070cd6280c04e8575140a000c00680e4800700047ac8e1b010e27ac23091d10106097444e8a2d075a000a006c66b02ca22bc3108a7b12723842005c0af000e0074000866b0016280c04e857502460bc45b08e56801728440004007800219ac008800700c2018c2a88a0320ba39ac010906f023a3722003c007000100260878000800b29fc00040038002083415b867d00b609041488093054e0102000c001000a00b40138003045a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35846 : (runProg 6 (evenMask 217) (s35846,get4 s35846 0) p35846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h57 h67 h73 h74 h77 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R Z7446 u77 77),(R u1 Z3 1)⟩,⟨Z927,Z5144,Z927,Z927⟩,⟨(R (R Z1736 u33 33) u50 50),Z6114,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6854,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z191 u67 67),Z3653,(R (R Z7552 u52 52) u116 116),(R Z191 u67 67)⟩,⟨Z1147,Z5309,Z1147,Z1147⟩,⟨Z1943,Z6366,Z1943,Z1943⟩,⟨Z2748,Z6970,Z2748,Z2748⟩⟩,⟨⟨(R Z351 u67 67),Z3878,Z7711,(R Z351 u67 67)⟩,⟨Z1376,Z5585,Z1376,Z1376⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6586 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z7085,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z595 74),Z4912,Z7795,(R u74 Z595 74)⟩,⟨(R u32 Z1535 32),Z5859,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6732,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3156,(R Z7316 u119 119),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3449,(R (R Z7470 u77 77) u119 119),(R u74 (R u65 Z63 65) 74)⟩,⟨Z990,Z5196,Z990,Z990⟩,⟨(R u51 Z1773 51),(R Z6156 u119 119),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2465 48),Z6883,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z258,Z3704,(R Z7593 u119 119),Z258⟩,⟨(R u96 Z1229 96),Z5423,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1971,Z6412,Z1971,Z1971⟩,⟨Z2778,Z7004,Z2778,Z2778⟩⟩,⟨⟨Z400,Z4632,Z7734,Z400⟩,⟨Z1406,Z5679,Z1406,Z1406⟩,⟨Z2164,Z6624,Z2164,Z2164⟩,⟨Z3006,Z7120,Z3006,Z3006⟩⟩,⟨⟨(R Z643 u9 9),Z4985,Z7816,(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5966,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z6769,Z2305,Z2305⟩,⟨Z3205,Z7355,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3512,(R (R Z7495 u52 52) u116 116),(R u1 Z102 1)⟩,⟨(R u85 Z1070 85),Z5241,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1844 u52 52),(R (R Z6270 u52 52) u116 116),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2482 112),Z6923,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z285,Z3810,(R Z7614 u119 119),Z285⟩,⟨Z1284,Z5505,Z1284,Z1284⟩,⟨Z2010,Z6446,Z2010,Z2010⟩,⟨(R u51 Z2805 51),(R (R (R Z7023 u52 52) u116 116) u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4763,(R (R (R Z7755 u52 52) u116 116) u119 119),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5744,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,(R (R (R Z6660 u52 52) u116 116) u119 119),Z2204,Z2204⟩,⟨(R Z3051 u115 115),Z7147,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z738,Z5061,(R (R Z7835 u52 52) u116 116),Z738⟩,⟨(R u32 Z1628 32),Z6026,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,Z6797,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7376,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3578,Z7530,Z161⟩,⟨Z1113,Z5265,Z1113,Z1113⟩,⟨Z1899,(R Z6322 u77 77),Z1899,Z1899⟩,⟨(R u113 Z2557 113),Z6949,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,Z3859,Z7690,Z318⟩,⟨Z1337,Z5555,Z1337,Z1337⟩,⟨(R u48 Z2048 48),(R (R Z6546 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),Z7059,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4843,Z7775,(R Z538 u9 9)⟩,⟨(R u85 Z1497 85),Z5807,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2231,Z6708,Z2231,Z2231⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7167 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5100,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),(R (R Z6080 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),Z6829,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R (R Z7407 u77 77) u119 119),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,(R Z7451 u77 77),(R u65 Z20 65)⟩,⟨(R Z933 u81 81),Z5148,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1751,Z6130,Z1751,Z1751⟩,⟨(R u112 Z2430 112),Z6864,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3660,(R (R Z7556 u52 52) u116 116),(R u1 Z199 1)⟩,⟨(R u85 Z1185 85),Z5338,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1953,(R (R Z6378 u52 52) u116 116),Z1953,Z1953⟩,⟨(R (R Z2756 u50 50) u53 53),Z6990,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z356,Z3883,Z7716,Z356⟩,⟨Z1388,Z5597,Z1388,Z1388⟩,⟨Z2121,Z6592,Z2121,Z2121⟩,⟨Z2989,(R (R Z7089 u52 52) u116 116),Z2989,Z2989⟩⟩,⟨⟨Z620,Z4924,Z7801,Z620⟩,⟨(R u96 Z1549 96),Z5868,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6737,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3167,Z7324,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R (R (R (R Z7475 u52 52) u77 77) u116 116) u119 119),(R u65 Z67 65)⟩,⟨(R Z1015 u52 52),Z5211,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1783,Z6164,Z1783,Z1783⟩,⟨(R u48 Z2469 48),Z6888,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z263,Z3715,(R (R Z7599 u52 52) u116 116),Z263⟩,⟨(R u96 Z1238 96),Z5453,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1975,Z6418,Z1975,Z1975⟩,⟨Z2782,(R (R Z7010 u52 52) u116 116),Z2782,Z2782⟩⟩,⟨⟨Z405,Z4733,Z7739,Z405⟩,⟨Z1410,Z5701,Z1410,Z1410⟩,⟨Z2170,(R (R Z6632 u52 52) u116 116),Z2170,Z2170⟩,⟨Z3026,Z7130,Z3026,Z3026⟩⟩,⟨⟨Z680,Z4999,(R (R Z7820 u52 52) u116 116),Z680⟩,⟨(R u32 Z1582 32),Z5994,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,Z6774,Z2312,Z2312⟩,⟨Z3210,Z7361,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z146,Z3534,Z7513,Z146⟩,⟨(R u85 Z1077 85),Z5252,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1851,Z6287,Z1851,Z1851⟩,⟨(R u112 Z2487 112),Z6931,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z292,Z3823,(R (R Z7618 u52 52) u116 116),Z292⟩,⟨(R Z1302 u81 81),Z5518,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2024 u119 119),Z6498,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2866 u52 52),(R Z7027 u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z518,Z4773,(R Z7759 u119 119),Z518⟩,⟨(R u96 Z1451 96),Z5749,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,(R (R Z6668 u52 52) u116 116),Z2212,Z2212⟩,⟨Z3075,Z7151,Z3075,Z3075⟩⟩,⟨⟨Z742,Z5066,(R (R (R Z7839 u52 52) u116 116) u119 119),Z742⟩,⟨(R u32 Z1636 32),(R Z6042 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2346 u77 77),(R Z6802 u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7381,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z165,Z3615,Z7537,Z165⟩,⟨(R u85 Z1125 85),Z5271,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1919,(R Z6330 u77 77),Z1919,Z1919⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z6953 u52 52) u116 116),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z323,Z3863,Z7695,Z323⟩,⟨(R u74 Z1341 74),Z5569,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2064 112),Z6560,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R Z7064 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z557,Z4860,Z7780,Z557⟩,⟨Z1505,Z5813,Z1505,Z1505⟩,⟨Z2236,Z6717,Z2236,Z2236⟩,⟨Z3138,Z7171,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5114,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),(R Z6088 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),Z6839,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3434,(R (R (R Z7455 u52 52) u77 77) u116 116),Z35⟩,⟨(R u51 Z956 51),Z5173,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1757,Z6140,Z1757,Z1757⟩,⟨(R u112 Z2434 112),(R (R (R Z6870 u52 52) u116 116) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3666,Z7578,(R u1 Z212 1)⟩,⟨(R Z1199 u119 119),Z5362,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1957,Z6390,Z1957,Z1957⟩,⟨Z2764,(R (R Z6995 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z366,Z4148,(R (R Z7720 u52 52) u116 116),Z366⟩,⟨Z1397,Z5624,Z1397,Z1397⟩,⟨(R Z2134 u73 73),(R (R Z6606 u52 52) u116 116),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2994,Z7097,Z2994,Z2994⟩⟩,⟨⟨Z627,Z4931,(R (R Z7806 u52 52) u116 116),Z627⟩,⟨(R u96 Z1559 96),Z5872,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6741,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,Z7330,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R (R Z7483 u77 77) u119 119),(R u65 Z71 65)⟩,⟨Z1021,Z5223,Z1021,Z1021⟩,⟨(R Z1812 u115 115),Z6238,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2474 112),Z6894,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z269,Z3756,Z7605,Z269⟩,⟨(R u96 Z1245 96),Z5476,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1989,(R (R Z6426 u52 52) u116 116),Z1989,Z1989⟩,⟨Z2786,Z7015,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z500 74),Z4740,(R Z7744 u119 119),(R u74 Z500 74)⟩,⟨(R u32 Z1420 32),Z5712,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2178 74),(R Z6640 u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3035,Z7136,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z714 74),Z5015,Z7824,(R u74 Z714 74)⟩,⟨(R u96 Z1602 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,Z6778,Z2319,Z2319⟩,⟨Z3236,Z7365,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z151,Z3559,Z7517,Z151⟩,⟨(R u85 Z1088 85),Z5257,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨(R Z1868 u116 116),(R Z6294 u77 77),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2515 113),(R Z6937 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3830,(R (R Z7622 u52 52) u116 116),Z296⟩,⟨Z1307,Z5528,Z1307,Z1307⟩,⟨(R Z2028 u119 119),Z6516,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2892 u116 116),(R Z7032 u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z522,Z4779,(R Z7765 u119 119),Z522⟩,⟨(R u96 Z1458 96),Z5767,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2219,Z6680,Z2219,Z2219⟩,⟨Z3101,Z7156,Z3101,Z3101⟩⟩,⟨⟨(R Z772 u77 77),Z5070,(R Z7843 u119 119),(R Z772 u77 77)⟩,⟨(R u96 Z1644 96),Z6050,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z6808,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,(R (R Z7385 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z182,Z3619,Z7543,Z182⟩,⟨(R u85 Z1129 85),Z5293,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1924,(R Z6340 u77 77),Z1924,Z1924⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6958,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z334,Z3869,(R (R Z7699 u52 52) u116 116),Z334⟩,⟨(R u74 Z1349 74),Z5576,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2071 112),Z6569,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R Z7072 u77 77),Z2965,Z2965⟩⟩,⟨⟨(R Z563 u67 67),Z4897,(R (R Z7784 u52 52) u116 116),(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),Z5828,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),Z6722,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3146,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3146,Z3146⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5132,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6094,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),Z6845,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3375,(R Z7435 u77 77),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3443,(R Z7460 u77 77),(R u1 Z41 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5185,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1762,(R (R Z6148 u52 52) u116 116),Z1762,Z1762⟩,⟨(R u48 Z2456 48),(R Z6874 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3697,Z7586,(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1216 32),Z5413,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1963,Z6400,Z1963,Z1963⟩,⟨Z2774,Z7000,Z2774,Z2774⟩⟩,⟨⟨Z379,Z4512,Z7725,Z379⟩,⟨Z1402,Z5662,Z1402,Z1402⟩,⟨Z2141,(R Z6614 u119 119),Z2141,Z2141⟩,⟨Z2998,(R Z7103 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z634,Z4943,(R Z7812 u119 119),Z634⟩,⟨(R u32 Z1573 32),Z5951,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2292,Z6747,Z2292,Z2292⟩,⟨Z3191,(R (R Z7347 u52 52) u116 116),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z7491,(R u1 Z92 1)⟩,⟨Z1036,Z5231,Z1036,Z1036⟩,⟨Z1818,Z6252,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z6899,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z277,Z3761,Z7610,Z277⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5487,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1995,Z6438,Z1995,Z1995⟩,⟨Z2795,Z7019,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4751,(R Z7750 u119 119),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5731,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6650,Z2189,Z2189⟩,⟨(R Z3046 u115 115),Z7140,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z724,Z5053,(R Z7829 u119 119),Z724⟩,⟨(R u96 Z1606 96),(R Z6016 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,(R (R (R Z6787 u52 52) u77 77) u116 116),Z2332,Z2332⟩,⟨Z3264,(R (R Z7371 u52 52) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z157,Z3566,Z7523,Z157⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5261,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R Z1893 u33 33),(R Z6308 u77 77),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2553 113),(R Z6943 u77 77),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3847,Z7631,Z300⟩,⟨Z1325,Z5537,Z1325,Z1325⟩,⟨(R u48 Z2041 48),Z6528,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2928 113),Z7054,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z532,Z4816,Z7771,Z532⟩,⟨Z1478,Z5788,Z1478,Z1478⟩,⟨Z2227,(R Z6694 u119 119),Z2227,Z2227⟩,⟨Z3108,(R (R Z7160 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z777,Z5083,(R Z7851 u119 119),Z777⟩,⟨(R u96 Z1648 96),Z6070,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),(R Z6814 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,(R Z7393 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z187,Z3637,Z7547,Z187⟩,⟨Z1134,Z5303,Z1134,Z1134⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R (R Z6965 u52 52) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z346,Z3873,(R (R Z7706 u52 52) u116 116),Z346⟩,⟨Z1355,Z5581,Z1355,Z1355⟩,⟨Z2083,(R (R Z6579 u52 52) u116 116),Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7078 u77 77) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z4904,(R Z7791 u119 119),Z590⟩,⟨(R u32 Z1531 32),Z5834,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R Z6727 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3152,Z7311,Z3152,Z3152⟩⟩,⟨⟨Z922,Z5139,Z922,Z922⟩,⟨Z1723,Z6106,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6849,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,(R Z7442 u77 77),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R (R (R Z7447 u52 52) u77 77) u116 116),(R u1 Z4 1)⟩,⟨Z928,Z5145,Z928,Z928⟩,⟨(R (R Z1737 u33 33) u50 50),Z6118,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6856,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z192 u67 67),Z3654,(R (R (R Z7553 u52 52) u116 116) u119 119),(R Z192 u67 67)⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨Z1944,Z6370,Z1944,Z1944⟩,⟨Z2749,Z6982,Z2749,Z2749⟩⟩,⟨⟨(R Z352 u67 67),Z3879,(R (R Z7712 u52 52) u116 116),(R Z352 u67 67)⟩,⟨Z1380,Z5586,Z1380,Z1380⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6587 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2986,Z7086,Z2986,Z2986⟩⟩,⟨⟨(R u74 Z605 74),Z4915,Z7796,(R u74 Z605 74)⟩,⟨(R u96 Z1546 96),Z5862,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R Z6733 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3157,Z7318,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,(R Z7471 u77 77),(R u65 Z64 65)⟩,⟨Z992,Z5197,Z992,Z992⟩,⟨Z1774,Z6158,Z1774,Z1774⟩,⟨(R u48 Z2466 48),Z6885,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z260,Z3706,Z7594,Z260⟩,⟨(R u96 Z1232 96),Z5427,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1972,Z6413,Z1972,Z1972⟩,⟨Z2779,(R Z7005 u119 119),Z2779,Z2779⟩⟩,⟨⟨Z401,Z4692,(R (R Z7735 u52 52) u116 116),Z401⟩,⟨Z1407,Z5692,Z1407,Z1407⟩,⟨(R u74 Z2166 74),Z6626,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3009,Z7121,Z3009,Z3009⟩⟩,⟨⟨(R Z644 u9 9),Z4992,Z7817,(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),(R Z5970 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2308,Z6770,Z2308,Z2308⟩,⟨Z3206,(R (R Z7356 u52 52) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3515,(R Z7497 u119 119),(R u1 Z103 1)⟩,⟨(R u85 Z1071 85),Z5242,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1845,(R (R Z6272 u52 52) u116 116),Z1845,Z1845⟩,⟨(R u112 Z2483 112),Z6924,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z287,Z3813,Z7615,Z287⟩,⟨Z1287,Z5508,Z1287,Z1287⟩,⟨Z2014,Z6448,Z2014,Z2014⟩,⟨Z2807,(R (R Z7024 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u74 Z511 74),Z4768,(R (R Z7756 u52 52) u116 116),(R u74 Z511 74)⟩,⟨(R u96 Z1445 96),Z5745,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,(R (R Z6662 u52 52) u116 116),Z2205,Z2205⟩,⟨Z3055,(R Z7148 u119 119),Z3055,Z3055⟩⟩,⟨⟨Z739,Z5062,(R (R Z7836 u52 52) u116 116),Z739⟩,⟨(R u32 Z1629 32),Z6030,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2343 u77 77),Z6798,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7377 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z162,Z3589,Z7531,Z162⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z1901,(R Z6324 u77 77),Z1901,Z1901⟩,⟨(R u113 Z2558 113),Z6950,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3860,(R (R Z7691 u52 52) u116 116),Z320⟩,⟨Z1338,Z5558,Z1338,Z1338⟩,⟨(R u48 Z2050 48),(R (R Z6547 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2937 113),Z7060,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z544,Z4848,(R (R Z7776 u52 52) u116 116),Z544⟩,⟨Z1499,Z5809,Z1499,Z1499⟩,⟨Z2232,Z6712,Z2232,Z2232⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7168 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5104,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z6082,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),(R (R Z6833 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R Z7409 u77 77),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R Z7452 u77 77),(R u65 Z23 65)⟩,⟨(R Z934 u81 81),Z5152,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1752,Z6134,Z1752,Z1752⟩,⟨(R u112 Z2431 112),(R Z6865 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3661,Z7560,(R u1 Z201 1)⟩,⟨(R u85 Z1186 85),Z5353,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1954,(R (R Z6380 u52 52) u116 116),Z1954,Z1954⟩,⟨(R (R Z2757 u50 50) u53 53),Z6992,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z357,Z3885,Z7717,Z357⟩,⟨Z1390,Z5603,Z1390,Z1390⟩,⟨Z2130,Z6594,Z2130,Z2130⟩,⟨Z2990,(R Z7091 u119 119),Z2990,Z2990⟩⟩,⟨⟨Z621,Z4926,(R (R Z7803 u52 52) u116 116),Z621⟩,⟨(R u96 Z1556 96),Z5869,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6738,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,Z7325,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R (R (R Z7476 u52 52) u77 77) u116 116),(R u65 Z68 65)⟩,⟨Z1016,Z5213,Z1016,Z1016⟩,⟨(R u51 Z1785 51),Z6166,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2471 48),Z6891,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z265,Z3716,(R Z7601 u119 119),Z265⟩,⟨(R u96 Z1241 96),Z5459,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1976,Z6420,Z1976,Z1976⟩,⟨Z2783,(R Z7012 u119 119),Z2783,Z2783⟩⟩,⟨⟨(R u74 Z497 74),Z4734,Z7740,(R u74 Z497 74)⟩,⟨Z1411,Z5704,Z1411,Z1411⟩,⟨(R u74 Z2171 74),Z6636,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3029,(R (R Z7131 u52 52) u116 116),Z3029,Z3029⟩⟩,⟨⟨(R Z694 u10 10),Z5001,(R (R Z7821 u52 52) u116 116),(R Z694 u10 10)⟩,⟨(R u96 Z1599 96),Z5998,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,(R Z6775 u119 119),Z2313,Z2313⟩,⟨Z3222,Z7362,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z147,Z3553,Z7514,Z147⟩,⟨(R u85 Z1078 85),Z5253,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨(R Z1865 u116 116),Z6288,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2507 113),(R Z6932 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3827,(R (R (R Z7619 u52 52) u116 116) u119 119),Z293⟩,⟨(R (R Z1304 u73 73) u81 81),Z5519,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2025,Z6502,Z2025,Z2025⟩,⟨(R (R Z2887 u116 116) u119 119),Z7028,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z519,Z4774,Z7762,Z519⟩,⟨(R u96 Z1452 96),Z5758,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,(R (R Z6670 u52 52) u116 116),Z2214,Z2214⟩,⟨(R Z3077 u52 52),(R (R Z7152 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z743,Z5067,(R (R Z7840 u52 52) u116 116),Z743⟩,⟨(R u32 Z1638 32),(R Z6044 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2347 u77 77),Z6804,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3317,Z7382,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z179,Z3616,Z7539,Z179⟩,⟨(R u85 Z1126 85),Z5272,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1920,(R (R Z6334 u77 77) u119 119),Z1920,Z1920⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6955 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z326,Z3864,Z7696,Z326⟩,⟨Z1342,Z5570,Z1342,Z1342⟩,⟨(R u112 Z2065 112),Z6564,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R Z7068 u77 77),Z2958,Z2958⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4868,Z7781,(R (R Z559 u67 67) u73 73)⟩,⟨(R u85 Z1507 85),Z5814,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2237,Z6718,Z2237,Z2237⟩,⟨Z3140,Z7172,Z3140,Z3140⟩⟩,⟨⟨Z883,Z5116,Z883,Z883⟩,⟨(R u96 Z1657 96),Z6090,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z6840,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3351,(R (R Z7419 u77 77) u119 119),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3436,(R (R Z7457 u77 77) u119 119),(R u1 Z36 1)⟩,⟨(R Z957 u17 17),Z5178,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1759,Z6142,Z1759,Z1759⟩,⟨(R u112 Z2435 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3668,(R (R Z7582 u52 52) u116 116),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z5368,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1958,Z6392,Z1958,Z1958⟩,⟨Z2768,(R Z6997 u119 119),Z2768,Z2768⟩⟩,⟨⟨Z372,Z4172,(R (R Z7721 u52 52) u116 116),Z372⟩,⟨Z1398,Z5649,Z1398,Z1398⟩,⟨(R Z2135 u73 73),(R (R Z6608 u52 52) u116 116),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2995,Z7098,Z2995,Z2995⟩⟩,⟨⟨Z628,Z4932,(R (R Z7807 u52 52) u116 116),Z628⟩,⟨(R u96 Z1560 96),Z5879,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,Z7331,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R (R Z7484 u77 77) u119 119),(R u1 Z89 1)⟩,⟨Z1023,Z5224,Z1023,Z1023⟩,⟨(R (R Z1814 u67 67) u115 115),Z6242,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z270,Z3758,(R (R Z7606 u52 52) u116 116),Z270⟩,⟨Z1254,Z5478,Z1254,Z1254⟩,⟨Z1990,(R (R Z6428 u52 52) u116 116),Z1990,Z1990⟩,⟨(R u51 Z2792 51),(R (R Z7016 u52 52) u116 116),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u74 Z501 74),Z4742,Z7746,(R u74 Z501 74)⟩,⟨(R u32 Z1424 32),Z5720,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2180 74),Z6644,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3037,Z7137,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z715 74),Z5024,Z7826,(R u74 Z715 74)⟩,⟨(R u96 Z1603 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,(R Z6779 u77 77),Z2326,Z2326⟩,⟨(R Z3258 u119 119),(R Z7366 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z152,Z3560,(R Z7518 u119 119),Z152⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5258,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z1869 u116 116),(R Z6298 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2516 113),(R Z6939 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z297,Z3831,Z7625,Z297⟩,⟨Z1309,Z5529,Z1309,Z1309⟩,⟨(R Z2029 u119 119),(R Z6518 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2921 113),(R Z7033 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,Z4787,Z7768,Z529⟩,⟨Z1466,Z5782,Z1466,Z1466⟩,⟨Z2223,Z6684,Z2223,Z2223⟩,⟨(R Z3103 u116 116),Z7157,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z773 u77 77),Z5071,(R Z7844 u119 119),(R Z773 u77 77)⟩,⟨(R u96 Z1645 96),Z6058,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z6810,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,(R (R Z7386 u52 52) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z183,Z3620,Z7544,Z183⟩,⟨(R u85 Z1130 85),Z5298,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1925,(R Z6342 u77 77),Z1925,Z1925⟩,⟨(R u113 Z2712 113),Z6960,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z336,Z3870,(R Z7701 u119 119),Z336⟩,⟨(R u74 Z1350 74),Z5577,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2073 112),Z6571,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7073 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4900,(R (R Z7785 u52 52) u116 116),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5830,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),Z6723,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,(R (R Z7303 u77 77) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5133,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6096,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2390 112),Z6846,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3378,(R (R (R Z7438 u52 52) u77 77) u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3445,(R (R (R Z7462 u52 52) u77 77) u116 116),(R u1 Z42 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5186,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1763,Z6150,Z1763,Z1763⟩,⟨(R u48 Z2457 48),(R Z6878 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,Z7589,(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5414,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1967,Z6406,Z1967,Z1967⟩,⟨Z2775,Z7001,Z2775,Z2775⟩⟩,⟨⟨Z380,Z4536,(R Z7727 u119 119),Z380⟩,⟨Z1403,Z5666,Z1403,Z1403⟩,⟨Z2144,(R Z6616 u119 119),Z2144,Z2144⟩,⟨Z2999,Z7104,Z2999,Z2999⟩⟩,⟨⟨Z638,Z4946,(R Z7813 u119 119),Z638⟩,⟨(R u32 Z1574 32),Z5954,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6765,Z2295,Z2295⟩,⟨Z3192,(R Z7349 u119 119),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,Z7492,(R u1 Z99 1)⟩,⟨(R Z1037 u116 116),Z5235,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1822,Z6254,Z1822,Z1822⟩,⟨(R u112 Z2479 112),Z6918,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z281,Z3762,Z7611,Z281⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5499,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1996,Z6440,Z1996,Z1996⟩,⟨Z2796,Z7020,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4752,Z7752,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5733,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2200,Z6652,Z2200,Z2200⟩,⟨(R Z3047 u115 115),(R Z7141 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z735,Z5056,Z7831,Z735⟩,⟨(R u96 Z1607 96),Z6020,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,(R (R Z6789 u77 77) u119 119),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7373 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3572,(R (R Z7525 u52 52) u116 116),Z158⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5262,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6310 u77 77),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2554 113),(R Z6944 u77 77),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3848,Z7632,Z308⟩,⟨(R Z1330 u10 10),Z5538,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2044 48),Z6532,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),Z7055,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z533 u9 9),Z4821,(R Z7772 u119 119),(R Z533 u9 9)⟩,⟨Z1482,Z5792,Z1482,Z1482⟩,⟨Z2228,(R Z6700 u119 119),Z2228,Z2228⟩,⟨Z3109,(R (R Z7161 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5091,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z6074,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z6815,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,(R Z7394 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3639,(R Z7548 u119 119),(R Z188 u67 67)⟩,⟨Z1138,Z5304,Z1138,Z1138⟩,⟨Z1932,Z6352,Z1932,Z1932⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6966,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3874,(R Z7708 u119 119),(R Z347 u67 67)⟩,⟨Z1360,Z5582,Z1360,Z1360⟩,⟨Z2084,(R (R Z6580 u52 52) u116 116),Z2084,Z2084⟩,⟨Z2978,(R Z7079 u77 77),Z2978,Z2978⟩⟩,⟨⟨(R Z591 u10 10),Z4905,(R Z7792 u119 119),(R Z591 u10 10)⟩,⟨(R u32 Z1532 32),Z5837,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6728,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3153,Z7312,Z3153,Z3153⟩⟩,⟨⟨Z924,Z5140,Z924,Z924⟩,⟨(R (R Z1733 u33 33) u50 50),Z6108,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6850 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,(R Z7443 u77 77),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R Z7448 u77 77),(R u1 Z8 1)⟩,⟨(R Z930 u81 81),Z5146,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1749,Z6126,Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R (R Z6857 u52 52) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z194,Z3656,(R (R Z7554 u52 52) u116 116),Z194⟩,⟨Z1167,Z5333,Z1167,Z1167⟩,⟨Z1948,Z6372,Z1948,Z1948⟩,⟨Z2750,(R (R Z6986 u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z353,Z3880,Z7713,Z353⟩,⟨Z1381,Z5590,Z1381,Z1381⟩,⟨Z2110,Z6589,Z2110,Z2110⟩,⟨Z2987,Z7087,Z2987,Z2987⟩⟩,⟨⟨(R u74 Z606 74),Z4916,(R (R Z7797 u52 52) u116 116),(R u74 Z606 74)⟩,⟨(R u96 Z1547 96),Z5864,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6734,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,Z7319,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,(R Z7472 u77 77),(R u65 Z65 65)⟩,⟨Z1001,Z5202,Z1001,Z1001⟩,⟨(R u51 Z1775 51),Z6160,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2467 48),(R Z6886 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z261,Z3708,Z7595,Z261⟩,⟨(R u96 Z1235 96),Z5429,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1973,Z6414,Z1973,Z1973⟩,⟨Z2780,Z7006,Z2780,Z2780⟩⟩,⟨⟨Z403,Z4720,Z7736,Z403⟩,⟨Z1408,Z5694,Z1408,Z1408⟩,⟨Z2167,Z6628,Z2167,Z2167⟩,⟨Z3018,(R (R Z7122 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4996,(R (R Z7818 u52 52) u116 116),Z671⟩,⟨(R u32 Z1580 32),Z5974,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2310,Z6772,Z2310,Z2310⟩,⟨Z3207,(R Z7358 u119 119),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7499,(R u1 Z104 1)⟩,⟨(R u85 Z1072 85),Z5247,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1846,Z6282,Z1846,Z1846⟩,⟨(R u112 Z2484 112),Z6925,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z288,Z3816,Z7616,Z288⟩,⟨Z1293,Z5514,Z1293,Z1293⟩,⟨Z2016,Z6494,Z2016,Z2016⟩,⟨Z2864,(R (R Z7025 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z512,Z4769,(R (R Z7757 u52 52) u116 116),Z512⟩,⟨(R u96 Z1446 96),Z5746,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2208,(R (R Z6664 u52 52) u116 116),Z2208,Z2208⟩,⟨Z3056,Z7149,Z3056,Z3056⟩⟩,⟨⟨Z740,Z5064,(R (R (R Z7837 u52 52) u116 116) u119 119),Z740⟩,⟨(R u32 Z1632 32),Z6032,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2344 u77 77),Z6799,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7378,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z163,Z3613,(R (R Z7533 u52 52) u116 116),Z163⟩,⟨(R Z1119 u21 21),Z5267,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1906,(R (R (R Z6326 u52 52) u77 77) u116 116),Z1906,Z1906⟩,⟨(R Z2574 u116 116),Z6951,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z321,Z3861,Z7692,Z321⟩,⟨(R u74 Z1339 74),Z5561,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2058 112),(R (R Z6548 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2939 113),Z7061,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,Z4854,Z7777,Z545⟩,⟨(R u85 Z1501 85),Z5811,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2233,Z6713,Z2233,Z2233⟩,⟨Z3132,(R Z7169 u119 119),Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5110,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z6084,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),(R Z6835 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,(R Z7415 u77 77),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3428,(R Z7453 u77 77),(R u65 Z30 65)⟩,⟨Z936,Z5160,Z936,Z936⟩,⟨Z1755,Z6136,Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z6867,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3663,(R Z7562 u119 119),(R u1 Z205 1)⟩,⟨(R u85 Z1188 85),Z5355,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1955,Z6382,Z1955,Z1955⟩,⟨(R (R Z2759 u50 50) u53 53),Z6993,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z359,Z3886,(R (R Z7718 u52 52) u116 116),Z359⟩,⟨Z1394,Z5610,Z1394,Z1394⟩,⟨(R Z2131 u73 73),Z6602,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2991,Z7093,Z2991,Z2991⟩⟩,⟨⟨Z622,Z4927,(R (R (R Z7804 u52 52) u116 116) u119 119),Z622⟩,⟨(R u96 Z1557 96),Z5870,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6739,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,(R (R Z7326 u52 52) u116 116),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3462,(R (R (R Z7477 u52 52) u77 77) u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1017,Z5217,Z1017,Z1017⟩,⟨(R Z1787 u33 33),Z6168,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2472 112),Z6892,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z267,Z3719,Z7602,Z267⟩,⟨(R u96 Z1242 96),Z5464,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨Z2784,Z7013,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z498 74),Z4735,Z7741,(R u74 Z498 74)⟩,⟨Z1412,Z5706,Z1412,Z1412⟩,⟨(R u74 Z2172 74),(R Z6637 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3031,(R Z7133 u119 119),Z3031,Z3031⟩⟩,⟨⟨Z695,Z5007,(R (R Z7822 u52 52) u116 116),Z695⟩,⟨(R u96 Z1600 96),Z6002,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z6776,Z2314,Z2314⟩,⟨Z3226,Z7363,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z148,Z3555,Z7515,Z148⟩,⟨(R u85 Z1082 85),Z5254,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1866,Z6290,Z1866,Z1866⟩,⟨(R u113 Z2508 113),(R Z6933 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z294,Z3828,(R (R Z7620 u52 52) u116 116),Z294⟩,⟨(R (R Z1305 u73 73) u81 81),Z5520,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2026 u119 119),(R (R Z6510 u52 52) u116 116),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z2888 u116 116) u119 119),Z7029,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z520,Z4775,(R Z7763 u119 119),Z520⟩,⟨(R u96 Z1456 96),Z5760,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,(R (R Z6672 u52 52) u116 116),Z2217,Z2217⟩,⟨(R Z3078 u52 52),Z7153,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z749,Z5068,(R (R Z7841 u52 52) u116 116),Z749⟩,⟨(R u32 Z1642 32),Z6046,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z6805,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,(R (R Z7383 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z180,Z3617,(R (R Z7540 u52 52) u116 116),Z180⟩,⟨(R u85 Z1127 85),Z5280,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1922,(R (R Z6336 u77 77) u119 119),Z1922,Z1922⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6956,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z328,Z3866,Z7697,Z328⟩,⟨(R u74 Z1343 74),Z5571,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2067 112),Z6566,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R Z7069 u77 77),Z2959,Z2959⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4875,(R (R Z7782 u52 52) u116 116),(R (R Z560 u67 67) u73 73)⟩,⟨(R u85 Z1510 85),Z5815,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2238,Z6720,Z2238,Z2238⟩,⟨Z3141,(R Z7298 u77 77),Z3141,Z3141⟩⟩,⟨⟨Z894,Z5122,Z894,Z894⟩,⟨(R u96 Z1658 96),Z6092,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),(R (R Z6842 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3352,(R Z7421 u77 77),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3437,(R Z7458 u77 77),(R u1 Z38 1)⟩,⟨Z967,Z5183,Z967,Z967⟩,⟨Z1760,Z6144,Z1760,Z1760⟩,⟨(R u112 Z2436 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3670,Z7583,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u32 Z1212 32),Z5389,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1959,Z6394,Z1959,Z1959⟩,⟨Z2769,Z6998,Z2769,Z2769⟩⟩,⟨⟨Z377,Z4212,(R (R Z7722 u52 52) u116 116),Z377⟩,⟨Z1400,Z5652,Z1400,Z1400⟩,⟨Z2136,Z6610,Z2136,Z2136⟩,⟨Z2996,Z7100,Z2996,Z2996⟩⟩,⟨⟨Z632,Z4933,(R Z7808 u119 119),Z632⟩,⟨(R u96 Z1561 96),Z5923,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),(R Z6744 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3189,Z7343,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R Z7486 u77 77),(R u1 Z90 1)⟩,⟨Z1027,Z5225,Z1027,Z1027⟩,⟨(R (R Z1815 u67 67) u115 115),Z6244,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),Z6896,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z272,Z3759,(R Z7608 u119 119),Z272⟩,⟨Z1255,Z5480,Z1255,Z1255⟩,⟨Z1992,Z6432,Z1992,Z1992⟩,⟨(R u51 Z2793 51),Z7017,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u74 Z504 74),Z4745,Z7747,(R u74 Z504 74)⟩,⟨(R u32 Z1425 32),Z5727,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2182 74),Z6646,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3041,Z7138,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z716 74),Z5043,(R Z7827 u119 119),(R u74 Z716 74)⟩,⟨(R u96 Z1604 96),Z6010,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,(R Z6780 u77 77),Z2327,Z2327⟩,⟨(R Z3261 u119 119),Z7367,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z154,Z3561,Z7520,Z154⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5259,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1870 u116 116),(R Z6300 u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2518 113),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z298,Z3832,(R Z7629 u119 119),Z298⟩,⟨Z1312,Z5530,Z1312,Z1312⟩,⟨(R u48 Z2038 48),Z6524,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),Z7034,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z530,Z4803,Z7769,Z530⟩,⟨Z1472,Z5784,Z1472,Z1472⟩,⟨Z2224,Z6688,Z2224,Z2224⟩,⟨(R Z3104 u116 116),(R (R Z7158 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z774 u77 77),Z5072,(R Z7849 u119 119),(R Z774 u77 77)⟩,⟨(R u96 Z1646 96),Z6062,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z6811,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3324,(R (R Z7387 u52 52) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z185,Z3632,Z7545,Z185⟩,⟨(R u85 Z1131 85),Z5299,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1929,(R Z6346 u77 77),Z1929,Z1929⟩,⟨(R u113 Z2713 113),Z6961,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z3871,Z7703,Z341⟩,⟨(R u74 Z1352 74),Z5579,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2074 112),Z6574,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7075 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4901,(R (R Z7786 u52 52) u116 116),Z565⟩,⟨(R u32 Z1522 32),Z5831,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),Z6724,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,(R Z7304 u77 77),Z3150,Z3150⟩⟩,⟨⟨Z920,Z5137,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6098,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6847,Z2401,Z2401⟩,⟨Z3380,(R (R Z7440 u77 77) u119 119),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3446,(R Z7465 u77 77),(R u1 Z45 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5189,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1765,Z6152,Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R Z6880 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3701,Z7590,(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1219 32),Z5416,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1968,Z6408,Z1968,Z1968⟩,⟨Z2776,Z7002,Z2776,Z2776⟩⟩,⟨⟨Z391,Z4604,(R Z7728 u119 119),Z391⟩,⟨Z1404,Z5671,Z1404,Z1404⟩,⟨(R Z2159 u10 10),Z6618,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u51 Z3004 51),Z7106,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z639 u9 9),Z4957,(R Z7814 u119 119),(R Z639 u9 9)⟩,⟨(R u32 Z1575 32),Z5956,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2302,Z6766,Z2302,Z2302⟩,⟨Z3193,Z7350,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z7493,(R u1 Z100 1)⟩,⟨(R Z1040 u116 116),Z5236,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1839 u52 52),Z6266,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2480 112),Z6919,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z282,Z3763,(R (R Z7612 u52 52) u116 116),Z282⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5501,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1997,Z6442,Z1997,Z1997⟩,⟨Z2797,Z7021,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4757,Z7753,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5738,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2202,(R (R Z6656 u52 52) u116 116),Z2202,Z2202⟩,⟨(R Z3049 u115 115),Z7142,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z736,Z5058,(R (R (R Z7833 u52 52) u116 116) u119 119),Z736⟩,⟨(R u96 Z1608 96),Z6022,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,Z6795,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7374,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3574,(R Z7527 u119 119),Z159⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6314 u77 77),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z6946,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3849,Z7688,Z309⟩,⟨(R Z1333 u10 10),Z5541,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2045 48),Z6534,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),Z7057,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z534 u9 9),Z4826,Z7773,(R Z534 u9 9)⟩,⟨Z1485,Z5794,Z1485,Z1485⟩,⟨Z2229,Z6704,Z2229,Z2229⟩,⟨Z3115,(R (R Z7162 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5092,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z6076,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z6816,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,Z7395,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3641,Z7550,(R Z189 u67 67)⟩,⟨Z1139,Z5305,Z1139,Z1139⟩,⟨Z1934,Z6360,Z1934,Z1934⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6968,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3875,Z7709,(R Z348 u67 67)⟩,⟨Z1374,Z5583,Z1374,Z1374⟩,⟨(R (R Z2105 u9 9) u33 33),Z6584,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2982,Z7082,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z593 74),Z4909,(R Z7793 u119 119),(R u74 Z593 74)⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6729,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3154,Z7313,Z3154,Z3154⟩⟩,⟨⟨Z925,Z5141,Z925,Z925⟩,⟨(R Z1734 u33 33),(R Z6110 u77 77),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2405 48),(R Z6852 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,(R Z7444 u77 77),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3424,(R (R Z7449 u77 77) u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z932 u81 81),Z5147,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1750,Z6128,Z1750,Z1750⟩,⟨(R u112 Z2429 112),(R (R Z6863 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3658,(R (R Z7555 u52 52) u116 116),(R u1 Z195 1)⟩,⟨(R u85 Z1175 85),Z5337,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1951,Z6374,Z1951,Z1951⟩,⟨Z2754,Z6987,Z2754,Z2754⟩⟩,⟨⟨Z354,Z3881,(R Z7714 u119 119),Z354⟩,⟨Z1385,Z5592,Z1385,Z1385⟩,⟨Z2112,Z6591,Z2112,Z2112⟩,⟨Z2988,Z7088,Z2988,Z2988⟩⟩,⟨⟨Z616,Z4921,(R Z7799 u119 119),Z616⟩,⟨(R u96 Z1548 96),Z5865,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6735,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,Z7322,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3454,(R (R (R Z7474 u52 52) u77 77) u116 116),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1014 u52 52),Z5203,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u51 Z1782 51),Z6162,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2468 48),Z6887,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z262,Z3710,Z7596,Z262⟩,⟨(R u96 Z1236 96),Z5430,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1974,Z6415,Z1974,Z1974⟩,⟨Z2781,Z7009,Z2781,Z2781⟩⟩,⟨⟨Z404,Z4732,(R Z7737 u119 119),Z404⟩,⟨Z1409,Z5697,Z1409,Z1409⟩,⟨(R u74 Z2169 74),(R (R Z6630 u52 52) u116 116),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u51 Z3019 51),Z7128,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z679,Z4998,(R (R (R Z7819 u52 52) u116 116) u119 119),Z679⟩,⟨(R u32 Z1581 32),Z5978,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,(R (R Z6773 u52 52) u116 116),Z2311,Z2311⟩,⟨Z3208,Z7360,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z141,Z3533,Z7512,Z141⟩,⟨(R u85 Z1076 85),Z5248,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1848,Z6284,Z1848,Z1848⟩,⟨(R u112 Z2485 112),(R (R Z6926 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z289,Z3817,Z7617,Z289⟩,⟨(R (R Z1301 u73 73) u81 81),Z5517,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2021,Z6496,Z2021,Z2021⟩,⟨(R Z2865 u52 52),(R (R Z7026 u52 52) u116 116),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z517,Z4771,(R (R Z7758 u52 52) u116 116),Z517⟩,⟨(R u96 Z1450 96),Z5748,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,(R (R Z6666 u52 52) u116 116),Z2209,Z2209⟩,⟨(R Z3074 u52 52),Z7150,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z741,Z5065,(R (R (R Z7838 u52 52) u116 116) u119 119),Z741⟩,⟨(R u32 Z1633 32),Z6040,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2345 u77 77),(R (R Z6800 u52 52) u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7379 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z164,Z3614,(R Z7535 u119 119),Z164⟩,⟨(R u85 Z1122 85),Z5269,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1918,(R (R (R Z6328 u52 52) u77 77) u116 116),Z1918,Z1918⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6952,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z322,Z3862,(R Z7693 u119 119),Z322⟩,⟨Z1340,Z5564,Z1340,Z1340⟩,⟨(R u112 Z2061 112),Z6552,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2942,(R (R Z7062 u52 52) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z548,Z4859,(R Z7778 u119 119),Z548⟩,⟨(R u85 Z1503 85),Z5812,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2235,(R Z6716 u77 77),Z2235,Z2235⟩,⟨Z3133,Z7170,Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5111,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6086 u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),Z6837,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z7416 u77 77),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3433,(R Z7454 u77 77),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u51 Z945 51),Z5167,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1756,Z6138,Z1756,Z1756⟩,⟨(R u112 Z2433 112),(R (R Z6869 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3665,(R Z7563 u119 119),(R u1 Z207 1)⟩,⟨Z1191,Z5357,Z1191,Z1191⟩,⟨Z1956,Z6384,Z1956,Z1956⟩,⟨Z2763,Z6994,Z2763,Z2763⟩⟩,⟨⟨Z360,Z4124,(R (R (R Z7719 u52 52) u116 116) u119 119),Z360⟩,⟨Z1395,Z5621,Z1395,Z1395⟩,⟨(R Z2133 u73 73),Z6604,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2993,Z7094,Z2993,Z2993⟩⟩,⟨⟨Z626,Z4928,(R (R Z7805 u52 52) u116 116),Z626⟩,⟨(R u96 Z1558 96),Z5871,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6740,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R Z7328 u119 119),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3465,(R (R (R Z7478 u52 52) u77 77) u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1018,Z5222,Z1018,Z1018⟩,⟨Z1796,(R Z6234 u77 77),Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6893,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z268,Z3733,Z7604,Z268⟩,⟨(R u96 Z1244 96),Z5473,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1981,Z6424,Z1981,Z1981⟩,⟨Z2785,Z7014,Z2785,Z2785⟩⟩,⟨⟨(R u74 Z499 74),Z4739,(R (R Z7742 u52 52) u116 116),(R u74 Z499 74)⟩,⟨(R u32 Z1419 32),Z5707,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2177 74),(R Z6639 u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3032,Z7135,Z3032,Z3032⟩⟩,⟨⟨(R Z697 u10 10),Z5012,(R Z7823 u119 119),(R Z697 u10 10)⟩,⟨(R u96 Z1601 96),Z6004,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,Z6777,Z2315,Z2315⟩,⟨Z3234,(R (R Z7364 u52 52) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z150,Z3557,(R (R Z7516 u52 52) u116 116),Z150⟩,⟨(R u85 Z1083 85),Z5255,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1867 u116 116),Z6292,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2509 113),(R Z6936 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z295,Z3829,(R (R Z7621 u52 52) u116 116),Z295⟩,⟨(R (R Z1306 u73 73) u81 81),Z5526,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2027 u119 119),(R (R Z6512 u52 52) u116 116),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7031 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z521,Z4778,(R Z7764 u119 119),Z521⟩,⟨(R u96 Z1457 96),Z5764,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,(R Z6676 u119 119),Z2218,Z2218⟩,⟨(R Z3100 u116 116),(R Z7154 u119 119),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z771 u77 77),Z5069,(R (R Z7842 u52 52) u116 116),(R Z771 u77 77)⟩,⟨(R u96 Z1643 96),Z6048,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z6807,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R (R (R Z7384 u52 52) u116 116) u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z181,Z3618,(R Z7542 u119 119),Z181⟩,⟨(R u85 Z1128 85),Z5287,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1923,(R Z6338 u77 77),Z1923,Z1923⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6957,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z330,Z3868,Z7698,Z330⟩,⟨(R u74 Z1347 74),Z5574,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2070 112),Z6568,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R Z7071 u77 77),Z2962,Z2962⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4878,(R (R (R Z7783 u52 52) u116 116) u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1515 u77 77),Z5816,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2240,Z6721,Z2240,Z2240⟩,⟨Z3145,(R Z7300 u77 77),Z3145,Z3145⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5127,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6093,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),(R Z6844 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3372,(R Z7422 u77 77),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3439,(R Z7459 u77 77),(R u1 Z39 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5184,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1761,(R (R Z6146 u52 52) u116 116),Z1761,Z1761⟩,⟨(R u112 Z2437 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R Z7584 u119 119),(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),Z5412,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1960,Z6398,Z1960,Z1960⟩,⟨Z2771,Z6999,Z2771,Z2771⟩⟩,⟨⟨Z378,Z4236,(R Z7723 u119 119),Z378⟩,⟨Z1401,Z5658,Z1401,Z1401⟩,⟨Z2138,Z6612,Z2138,Z2138⟩,⟨Z2997,(R (R Z7101 u52 52) u116 116),Z2997,Z2997⟩⟩,⟨⟨Z633,Z4940,Z7811,Z633⟩,⟨Z1570,(R (R Z5930 u52 52) u116 116),Z1570,Z1570⟩,⟨(R u112 Z2287 112),Z6746,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3190,Z7346,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7487 u77 77),(R u1 Z91 1)⟩,⟨Z1029,Z5230,Z1029,Z1029⟩,⟨(R (R Z1817 u67 67) u115 115),Z6250,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R Z6897 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z276,Z3760,Z7609,Z276⟩,⟨(R (R Z1275 u9 9) u17 17),Z5484,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1993,(R Z6434 u119 119),Z1993,Z1993⟩,⟨(R u51 Z2794 51),(R Z7018 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u74 Z505 74),Z4746,(R (R Z7748 u52 52) u116 116),(R u74 Z505 74)⟩,⟨(R u32 Z1426 32),Z5730,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,Z6648,Z2183,Z2183⟩,⟨Z3044,(R (R Z7139 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R Z721 u77 77),Z5046,(R Z7828 u119 119),(R Z721 u77 77)⟩,⟨(R u96 Z1605 96),(R Z6014 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,(R Z6783 u77 77),Z2329,Z2329⟩,⟨(R Z3262 u119 119),Z7368,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z156,Z3564,Z7522,Z156⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5260,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1871,(R Z6306 u77 77),Z1871,Z1871⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z6942 u77 77) u119 119),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z299,Z3842,Z7630,Z299⟩,⟨Z1316,Z5531,Z1316,Z1316⟩,⟨(R u48 Z2039 48),Z6526,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z7036,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4808,(R (R Z7770 u52 52) u116 116),Z531⟩,⟨Z1476,Z5785,Z1476,Z1476⟩,⟨Z2226,(R Z6692 u119 119),Z2226,Z2226⟩,⟨Z3105,(R (R (R Z7159 u52 52) u116 116) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z775,Z5077,(R Z7850 u119 119),Z775⟩,⟨(R u96 Z1647 96),Z6066,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),(R (R Z6812 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,(R Z7392 u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z186,Z3635,(R (R Z7546 u52 52) u116 116),Z186⟩,⟨Z1133,Z5302,Z1133,Z1133⟩,⟨Z1930,(R Z6348 u77 77),Z1930,Z1930⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6964,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z342,Z3872,Z7705,Z342⟩,⟨(R u74 Z1353 74),Z5580,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2079,(R (R Z6578 u52 52) u116 116),Z2079,Z2079⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7076 u52 52) u77 77) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4903,(R Z7787 u119 119),(R Z588 u10 10)⟩,⟨(R u32 Z1523 32),Z5833,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3151,Z7309,Z3151,Z3151⟩⟩,⟨⟨Z921,Z5138,Z921,Z921⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6848,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,(R Z7441 u77 77),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3447,(R (R (R Z7468 u52 52) u77 77) u116 116),(R u65 Z62 65)⟩,⟨Z989,Z5192,Z989,Z989⟩,⟨(R u51 Z1771 51),(R Z6154 u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2462 48),Z6881,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z247,Z3703,(R (R Z7591 u52 52) u116 116),Z247⟩,⟨(R u32 Z1221 32),Z5417,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1969,Z6410,Z1969,Z1969⟩,⟨Z2777,(R (R Z7003 u52 52) u116 116),Z2777,Z2777⟩⟩,⟨⟨Z398,Z4620,Z7733,Z398⟩,⟨Z1405,Z5675,Z1405,Z1405⟩,⟨(R Z2162 u10 10),Z6620,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3005,Z7118,Z3005,Z3005⟩⟩,⟨⟨(R Z640 u9 9),Z4979,Z7815,(R Z640 u9 9)⟩,⟨(R u32 Z1576 32),Z5958,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2304,Z6768,Z2304,Z2304⟩,⟨Z3194,Z7353,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,Z7494,(R u1 Z101 1)⟩,⟨(R Z1041 u116 116),Z5239,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1843 u52 52),Z6268,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2481 112),Z6922,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z283,Z3764,Z7613,Z283⟩,⟨Z1281,Z5504,Z1281,Z1281⟩,⟨Z2004,Z6444,Z2004,Z2004⟩,⟨(R u51 Z2804 51),(R (R Z7022 u52 52) u116 116),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4758,(R (R Z7754 u52 52) u116 116),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5743,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,(R (R (R Z6658 u52 52) u116 116) u119 119),Z2203,Z2203⟩,⟨(R Z3050 u115 115),(R (R Z7146 u52 52) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z737,Z5060,(R (R Z7834 u52 52) u116 116),Z737⟩,⟨(R u32 Z1627 32),Z6024,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2338,Z6796,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7375,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3575,Z7529,Z160⟩,⟨Z1108,Z5264,Z1108,Z1108⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6318 u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2556 113),Z6948,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3854,Z7689,Z310⟩,⟨(R u74 Z1336 74),Z5543,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2047 48),Z6538,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2934 113),Z7058,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4839,Z7774,(R Z536 u9 9)⟩,⟨(R Z1488 u21 21),Z5798,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2230,Z6706,Z2230,Z2230⟩,⟨Z3121,(R Z7163 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5097,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),(R (R Z6078 u52 52) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),Z6817,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R (R (R Z7405 u52 52) u77 77) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3651,Z7551,(R Z190 u67 67)⟩,⟨Z1140,Z5306,Z1140,Z1140⟩,⟨Z1941,Z6362,Z1941,Z1941⟩,⟨Z2734,Z6969,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u67 67),Z3876,Z7710,(R Z349 u67 67)⟩,⟨Z1375,Z5584,Z1375,Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6585 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7084,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z594 74),Z4910,Z7794,(R u74 Z594 74)⟩,⟨(R u32 Z1534 32),Z5852,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6730,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3155,(R (R Z7314 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z926,Z5143,Z926,Z926⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6112 u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6853,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z7445 u77 77),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35846 ok35846)
