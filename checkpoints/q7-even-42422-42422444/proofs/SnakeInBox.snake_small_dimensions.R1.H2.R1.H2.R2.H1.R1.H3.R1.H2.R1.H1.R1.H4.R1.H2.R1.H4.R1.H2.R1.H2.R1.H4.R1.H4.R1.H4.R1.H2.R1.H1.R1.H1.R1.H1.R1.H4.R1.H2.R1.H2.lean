import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s25418 : Store4 := (node (node (node (node (node (node (lf 110511187435657) (lf 9298140907827865796680) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361651925142) (lf 1157560359734657128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 7748542322750639390746) (lf 138003542139091) (lf 138003542139091)) (lf 3457393)) (node (node (lf 10330573028833030774806) (lf 141300532838470) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325111) (lf 90170289389594) (lf 12819325111) (lf 12819325111)) (lf 1941737) (lf 9371783745845017919518)) (node (node (lf 12215189671) (lf 16375619700) (lf 12215189671) (lf 12215189671)) (node (lf 14631403723) (lf 111060741341206) (lf 14631403723) (lf 14631403723)) (lf 68727329169461) (lf 7527172396562072010796)) (node (node (lf 131403384971431) (lf 801731996492808225) (lf 131403384971431) (lf 131403384971431)) (node (lf 6040485971) (lf 127556637229126) (lf 6040485971) (lf 6040485971)) (lf 140204578824383) (lf 9371864823832450269238))) (node (node (node (lf 1171471) (lf 9150666036628746534988) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 10335879194) (lf 12416622745) (lf 12416622745)) (node (lf 6241869909) (lf 945864784405479494) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 14698127515) (lf 141303217225838) (lf 14698127515) (lf 14698127515)) (node (lf 1548465) (lf 1071972169431236690) (lf 1548465) (lf 1548465)) (lf 16712081641) (lf 9150368779262130241576)) (node (node (lf 8560118009301034107016) (lf 1157559254720086038) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523139655) (lf 130852219371546) (lf 44535523139655) (lf 44535523139655)) (lf 139654621749462) (lf 8043618181331607306286)) (node (node (lf 7583703085) (lf 1157540564364312618) (lf 7583703085) (lf 7583703085)) (node (lf 120960776315090) (lf 134154512400466) (lf 120960776315090) (lf 120960776315090)) (lf 3383707) (lf 9372026953419035902006))) (node (node (node (lf 79724190736521) (lf 9372081009808703979598) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001528610971) (lf 1044919785072951322) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087631) (lf 8560181054193896308774) (lf 6376087631) (lf 6376087631)) (lf 8855419023669752184856)) (node (node (lf 52228882915343) (lf 1157555955648282638) (lf 52228882915343) (lf 52228882915343)) (node (lf 47284235075655) (lf 738675010813771790) (lf 47284235075655) (lf 47284235075655)) (lf 69826572574799) (lf 7600959370658021179432)) (node (node (lf 1351139265865949226) (lf 1157555956453589018) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 122609439695047) (lf 93469628776486) (lf 122609439695047) (lf 122609439695047)) (lf 2056315) (lf 9371909855430677545006)) (node (node (lf 12282405043) (lf 1157560356110778418) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 747687708163620886) (lf 135804250415315) (lf 135804250415315)) (lf 3424553) (lf 9150512904345811009594))) (node (node (node (lf 47830836387863) (lf 9372062999808240975958) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 10067476502) (lf 12685107373) (lf 12685107373)) (node (lf 106390194915959185433296928) (lf 9003056051943247773766) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9371927859933582409756)) (node (node (lf 1319069) (lf 13288874054) (lf 1319069) (lf 1319069)) (node (lf 114912455614601) (lf 8560090969007209201678) (lf 114912455614601) (lf 114912455614601)) (lf 62129856946281) (lf 9371909852132142661672)) (node (node (lf 26941189349415) (lf 141300801503306) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965257) (lf 129753781469226) (lf 7583965257) (lf 7583965257)) (lf 68727732084845) (lf 9150666023434607001652)) (node (node (lf 34638307680279) (lf 1157560357721391178) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384981) (lf 747687708432056346) (lf 14564384981) (lf 14564384981)) (lf 3506497) (lf 9372062984415078187066)))) (node (node (node (node (lf 109961364504713) (lf 9298276015816687157320) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655849) (lf 1157560360003092588) (lf 3825655849) (lf 3825655849)) (node (lf 138003676356819) (lf 891803996690890790) (lf 138003676356819) (lf 138003676356819)) (lf 3375481)) (node (node (lf 972878685320454294) (lf 141303619846260) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 91270472106022) (lf 12819292319) (lf 12819292319)) (lf 1941669) (lf 9150566932148176764958)) (node (node (lf 1333096279248805926) (lf 1157509776696098838) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 59928820162635) (lf 130851950936086) (lf 59928820162635) (lf 59928820162635)) (lf 68177573347380) (lf 9150503889449974857772)) (node (node (lf 131403384938639) (lf 1157540564095877158) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 135253218738246) (lf 14698586323) (lf 14698586323)) (lf 1056893) (lf 9371873831031705026614))) (node (node (node (lf 42884040736783) (lf 9372062994310682837068) (lf 42884040736783) (lf 42884040736783)) (node (lf 34638576115755) (lf 13288669254) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 1062960573740580938) (lf 8389369941) (lf 8389369941)) (lf 3506559)) (node (node (lf 14698373275) (lf 1157507577135939598) (lf 14698373275) (lf 14698373275)) (node (lf 1515681) (lf 11007016974) (lf 1515681) (lf 1515681)) (lf 1941613) (lf 7379517376979811090472)) (node (node (lf 3087368235) (lf 90170289299482) (lf 3087368235) (lf 3087368235)) (node (lf 52232104534087) (lf 11141414950) (lf 52232104534087) (lf 52232104534087)) (lf 1144050661371592886) (lf 7600959373956556062766)) (node (node (lf 11879702673) (lf 1157559256062263338) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254355) (lf 130857453863016) (lf 65426915254355) (lf 65426915254355)) (lf 3457297) (lf 7600959380553625829434))) (node (node (node (lf 7674638256168252850316) (lf 9150666041026793046100) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7010609527555859234970) (lf 108862658117702) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8523603999) (lf 9002956955159259398182) (lf 8523603999) (lf 8523603999)) (lf 9372080980121890029592)) (node (node (lf 86441664369572614550798350) (lf 10805755926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5772001351) (lf 8781343811501069385742) (lf 5772001351) (lf 5772001351)) (lf 69276749652046) (lf 9371846801737359360040)) (node (node (lf 95119232770189) (lf 1157560354500165658) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439694991) (lf 115459861659686) (lf 122609439694991) (lf 122609439694991)) (lf 69827243499579) (lf 9298239972726016966702)) (node (node (lf 1482805) (lf 1157552660871446598) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 1044925283570614294) (lf 135804116164759) (lf 135804116164759)) (lf 3457327) (lf 8043744288718243676218))) (node (node (node (lf 47282624069655) (lf 9372026973210245202010) (lf 47282624069655) (lf 47282624069655)) (node (lf 12685058205) (lf 11409653802) (lf 12685058205) (lf 12685058205)) (node (lf 2105567) (lf 9003083080138081812562) (lf 2105567) (lf 2105567)) (lf 9372062967922403770396)) (node (node (lf 11611218085) (lf 14093533217) (lf 11611218085) (lf 11611218085)) (node (lf 972891882211819656) (lf 8560235084195285319694) (lf 972891882211819656) (lf 972891882211819656)) (lf 111225898279995991998988336) (lf 9150666016837537234984)) (node (node (lf 61026049810471) (lf 141301338374226) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 137450362978346) (lf 16174948559) (lf 16174948559)) (lf 114852675792886373586534460) (lf 9372080995515052818484)) (node (node (lf 65425170161703) (lf 1157552661676752978) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 945846092036718618) (lf 14564368585) (lf 14564368585)) (lf 3490127) (lf 8855365006862502707272)))) (node (node (node (node (lf 112710479126669) (lf 9298086866831360507980) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639541) (lf 1157560360137310318) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 945849391242690602) (lf 120410684874907) (lf 120410684874907)) (lf 3506553)) (node (node (lf 50029859676187) (lf 141297311645718) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 945847190608822310) (lf 17114325151) (lf 17114325151)) (lf 66528037642313) (lf 9372026940224896368670)) (node (node (lf 101716168335525) (lf 1157522970835828758) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082829) (lf 91269800181786) (lf 114912724082829) (lf 114912724082829)) (lf 69827109511223) (lf 8855419034664868462636)) (node (node (lf 8781505959783715651726) (lf 1157555957258895398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973385299) (lf 129755928952906) (lf 5973385299) (lf 5973385299)) (lf 2105597) (lf 9150548930943806783542))) (node (node (node (lf 113260302041231) (lf 9150548944137946316878) (lf 113260302041231) (lf 113260302041231)) (node (lf 67623924949019) (lf 15838806124) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853205) (lf 1062964971787092050) (lf 14832853205) (lf 14832853205)) (lf 9371864802941729341456)) (node (node (lf 10478164998020239958042) (lf 1157516373229092878) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105505) (lf 108861181181966) (lf 2105505) (lf 2105505)) (lf 68726792233005) (lf 9371765736944066543656)) (node (node (lf 11678351531) (lf 1157518573057687578) (lf 11678351531) (lf 11678351531)) (node (lf 52232104534031) (lf 13557334090) (lf 52232104534031) (lf 52232104534031)) (lf 66528440295513) (lf 8855355985369596788782)) (node (node (lf 16174686377) (lf 1157536166854606898) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907539) (lf 130857722298476) (lf 65427317907539) (lf 65427317907539)) (lf 3490073) (lf 9150485882748046737466))) (node (node (node (lf 1466519) (lf 9372081013107238862932) (lf 1466519) (lf 1466519)) (node (lf 8389107771) (lf 945864782526431302) (lf 8389107771) (lf 8389107771)) (node (lf 14967070879) (lf 8560181060790966075442) (lf 14967070879) (lf 14967070879)) (lf 9150404801462079504412)) (node (node (lf 8191210140627843104918) (lf 1343649) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14362935495) (lf 891802895702867982) (lf 14362935495) (lf 14362935495)) (lf 132507191861423) (lf 9371864816135868874792)) (node (node (lf 97318390243469) (lf 141298385584166) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 134151559610406) (lf 131405532684431) (lf 131405532684431)) (lf 140204713140443) (lf 8855274923874838855732)) (node (node (lf 1098981675520925874) (lf 1157559257941311558) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061571270) (lf 8781397859094644441110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522871) (lf 8855419042361449857082))) (node (node (node (lf 14429659287) (lf 9372063014101892137072) (lf 14429659287) (lf 14429659287)) (node (lf 4228341815) (lf 14094008402) (lf 4228341815) (lf 4228341815)) (lf 2105565) (lf 7896026205547059920926)) (node (node (lf 1368103) (lf 15570575464) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8781695092272004923406) (lf 1663051) (lf 1663051)) (lf 9445818464107210014896) (lf 9372062974519473537064)) (node (node (lf 91277957943850287122169870) (lf 141303083204716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432081) (lf 127555295051826) (lf 14027432081) (lf 14027432081)) (lf 2089087) (lf 9297996782744185028662)) (node (node (lf 135802102669463) (lf 1157555960211685458) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 1125990077131866138) (lf 51133398278219) (lf 51133398278219)) (lf 3408225) (lf 7896161336625625464904)))) (node (node (node (node (lf 112160656195725) (lf 8855401037858544992332) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416639145) (lf 1157562559697469558) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 1044932981091532850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3416479)) (node (node (lf 49481915793435) (lf 141300532871238) (lf 49481915793435) (lf 49481915793435)) (node (lf 1564849) (lf 909835985775837254) (lf 1564849) (lf 1564849)) (lf 65978214719560) (lf 8043555127638289121320)) (node (node (lf 101716168319113) (lf 1044917583901630486) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280989769868) (lf 111061009776666) (lf 990906280989769868) (lf 990906280989769868)) (lf 69277286588470) (lf 9372026947921477763116)) (node (node (lf 3288719377) (lf 801734202965245994) (lf 3288719377) (lf 3288719377)) (node (lf 7852466261) (lf 137452510462026) (lf 7852466261) (lf 7852466261)) (lf 3449251) (lf 9298140897932261146678))) (node (node (node (lf 1187857) (lf 9371927887421373104206) (lf 1187857) (lf 1187857)) (node (lf 103916399648939) (lf 90170020921366) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 8781451911086266007590) (lf 14832804045) (lf 14832804045)) (lf 8043537104443686584344)) (node (node (lf 8117414157133615939724) (lf 1157536164438687758) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 696397) (lf 129751902421006) (lf 696397) (lf 696397)) (lf 68177036410924) (lf 8855274917277769089064)) (node (node (lf 59926672416811) (lf 945844442769276954) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300615) (lf 15973253230) (lf 114912858300615) (lf 114912858300615)) (lf 136905775554777) (lf 9150512897748741242926)) (node (node (lf 3624304691) (lf 1157552659529269298) (lf 3624304691) (lf 3624304691)) (node (lf 52232641372183) (lf 134156391448686) (lf 52232641372183) (lf 52232641372183)) (lf 3490077) (lf 9371864826031473524794))) (node (node (node (lf 1728691) (lf 9371927891819419615318) (lf 1728691) (lf 1728691)) (node (lf 4094009373) (lf 1071972169162801234) (lf 4094009373) (lf 4094009373)) (node (lf 17114587343) (lf 8707809056576439468082) (lf 17114587343) (lf 17114587343)) (lf 9371783744745506291740)) (node (node (lf 270365) (lf 11409825834) (lf 270365) (lf 270365)) (node (lf 5973286983) (lf 7748380186566983991310) (lf 5973286983) (lf 5973286983)) (lf 131957436039342) (lf 9298086847040151207976)) (node (node (lf 8707709976289488486564) (lf 141299190890546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 108863060230186) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144052860663316666) (lf 9371864822732938641460)) (node (node (lf 65424767508531) (lf 1157552661139882058) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901719) (lf 9002812831175090257942) (lf 8120901719) (lf 8120901719)) (lf 3375425) (lf 9150666026733141884986))) (node (node (node (lf 14429905047) (lf 1319048) (lf 14429905047) (lf 14429905047)) (node (lf 4228309023) (lf 16375709812) (lf 4228309023) (lf 4228309023)) (lf 1777825) (lf 7896044219945569435678)) (node (node (lf 3624206375) (lf 15973228654) (lf 3624206375) (lf 3624206375)) (node (lf 6040420427) (lf 91269531746326) (lf 6040420427) (lf 6040420427)) (lf 2007157) (lf 9371765739143089799212)) (node (node (lf 131403519221927) (lf 137449960644730) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 135251876560946) (lf 1728595) (lf 1728595)) (lf 115457138711704186097745982) (lf 9150485880549023481910)) (node (node (lf 135802505322647) (lf 1157562557281550418) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 9002812833374113513498) (lf 50033349713947) (lf 50033349713947)) (lf 3514795) (lf 8855401035659521736776))))) (node (node (node (node (node (lf 110512261177481) (lf 9371927884122838220872) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076626847213796245654) (lf 1157562558757945448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 138003542139083) (lf 8560235090792355086362) (lf 138003542139083) (lf 138003542139083)) (lf 3482023)) (node (node (lf 1261056277933719577) (lf 141300801273930) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325103) (lf 891797398010511386) (lf 12819325103) (lf 12819325103)) (lf 2007273) (lf 9371864810638310735902)) (node (node (lf 12215238823) (lf 17248977012) (lf 12215238823) (lf 12215238823)) (node (lf 14631420107) (lf 115458787917846) (lf 14631420107) (lf 14631420107)) (lf 68177774944340) (lf 7896107278036934131756)) (node (node (lf 131403384971407) (lf 1157522971909570598) (lf 131403384971407) (lf 131403384971407)) (node (lf 6040502355) (lf 129755660517446) (lf 6040502355) (lf 6040502355)) (lf 9445881518900173848766) (lf 7896134305132256542774))) (node (node (node (lf 43432789811215) (lf 9298239989218691383372) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 1343624) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 1044943976207810630) (lf 8389369947) (lf 8389369947)) (lf 3408255)) (node (node (lf 12550660251) (lf 141303619879028) (lf 12550660251) (lf 12550660251)) (node (lf 1548449) (lf 1098993767195508818) (lf 1548449) (lf 1548449)) (lf 16175145161) (lf 8043591156435308150824)) (node (node (lf 1400875) (lf 1157560354231730198) (lf 1400875) (lf 1400875)) (node (lf 61028331806795) (lf 134150754304026) (lf 61028331806795) (lf 61028331806795)) (lf 139654621749430) (lf 8855274920576303972398)) (node (node (lf 7583703081) (lf 1157552658992398378) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716114) (lf 135254024044626) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3375377) (lf 9298276005921082507318))) (node (node (node (lf 97316511015053) (lf 9298122900026426048596) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816351084699) (lf 1071941382837223450) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604059) (lf 8560235097389424853030) (lf 8523604059) (lf 8523604059)) (lf 9150566928849641881624)) (node (node (lf 34636696838159) (lf 1157559254183215118) (lf 34636696838159) (lf 34636696838159)) (node (lf 47284235075655) (lf 7305604285601620901902) (lf 47284235075655) (lf 47284235075655)) (lf 69826572574767) (lf 7822320299542938452008)) (node (node (lf 1351139265865973805) (lf 1098962979258638362) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 131405532717255) (lf 97867675353126) (lf 131405532717255) (lf 131405532717255)) (lf 69827377979483) (lf 9298140893534214635566)) (node (node (lf 12550840499) (lf 1157562555134066738) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 801730903692165142) (lf 135804250415303) (lf 135804250415303)) (lf 3522857) (lf 9298086856935755857978))) (node (node (node (lf 47832447000599) (lf 9372081014206750490710) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 10335911962) (lf 12685107357) (lf 12685107357)) (node (lf 1827037) (lf 9003083073541012045894) (lf 1827037) (lf 1827037)) (lf 9298239962830412316700)) (node (node (lf 1319065) (lf 17248600134) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 7748524301755060109326) (lf 119310502125705) (lf 119310502125705)) (lf 62129722695761) (lf 9150566937645734903848)) (node (node (lf 61026184060971) (lf 115459727441953) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965201) (lf 130853293113386) (lf 7583965201) (lf 7583965201)) (lf 68727732084829) (lf 9298239976024551850036)) (node (node (lf 30239992635415) (lf 1157562556744679498) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 765702106941571098) (lf 14564384969) (lf 14564384969)) (lf 3522881) (lf 8855355999663247949896)))) (node (node (node (node (lf 109962438246537) (lf 9372062992111659581512) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639543) (lf 1157562559026380908) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356811) (lf 945847192219435046) (lf 138003676356811) (lf 138003676356811)) (lf 3408249)) (node (node (lf 972878685320454280) (lf 141296774774798) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325175) (lf 108862658150470) (lf 17114325175) (lf 17114325175)) (lf 2007205) (lf 9371927861033094037534)) (node (node (lf 10920940896786848227366) (lf 141298251251734) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 6241755211) (lf 134150485868566) (lf 6241755211) (lf 6241755211)) (lf 1135043461982617780) (lf 9371864818334892130348)) (node (node (lf 7010555477762724118670) (lf 1157552658723962918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 137452242026566) (lf 14698602707) (lf 14698602707)) (lf 1056889) (lf 9371900852629469298742))) (node (node (node (lf 113811198713999) (lf 9372081008709192351820) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450027) (lf 13557104714) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241820701) (lf 1071967772995338314) (lf 6241820701) (lf 6241820701)) (lf 3539327)) (node (node (lf 981886983952629915) (lf 1157509776159227918) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 91268994875406) (lf 2105529) (lf 2105529)) (lf 68727060930637) (lf 7896026211044618059816)) (node (node (lf 3892674603) (lf 141298251284506) (lf 3892674603) (lf 3892674603)) (node (lf 61028197556295) (lf 11409850410) (lf 61028197556295) (lf 61028197556295)) (lf 139654554370230) (lf 8855337970971087274030)) (node (node (lf 16174686383) (lf 1157560355573907498) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587159) (lf 134155988795496) (lf 48934106587159) (lf 48934106587159)) (lf 3490065) (lf 7896107285733515526202))) (node (node (node (lf 7674638256168252850312) (lf 9298239993616737894484) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9224227824150620029098) (lf 115459727884370) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070935) (lf 9003056034351061729318) (lf 14967070935) (lf 14967070935)) (lf 9371657643955939688476)) (node (node (lf 86441664369572614550765582) (lf 10805788698) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 9002704740385986658318) (lf 118211393167559) (lf 118211393167559)) (lf 69276749652014) (lf 8855355982071061905448)) (node (node (lf 130303739125925) (lf 1157562553523453978) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 127554489745446) (lf 131405532717199) (lf 131405532717199)) (lf 69277555056698) (lf 9372026949020989390894)) (node (node (lf 1387172460931514421) (lf 1157554859894734918) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 135804653068487) (lf 1062939682080129046) (lf 135804653068487) (lf 135804653068487)) (lf 3391797) (lf 9150548933142830039098))) (node (node (node (lf 47282624118807) (lf 9298276025712291807322) (lf 47282624118807) (lf 47282624118807)) (node (lf 16980091061) (lf 11946524722) (lf 16980091061) (lf 16980091061)) (lf 1826977) (lf 9371720695450234617886)) (node (node (lf 12148088997) (lf 14094180434) (lf 12148088997) (lf 12148088997)) (node (lf 1044949476249747592) (lf 8707809036785230168078) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 111225898279995991730552880) (lf 9298239969427482083368)) (node (node (lf 61027123585067) (lf 127554355527713) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448465) (lf 108863597101106) (lf 14027448465) (lf 14027448465)) (lf 139105067245789) (lf 7379535399074901999670)) (node (node (lf 65424633159703) (lf 1157554860700041298) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 1062939682348564506) (lf 14564368537) (lf 14564368537)) (lf 3359067) (lf 9150512912042392404040)))) (node (node (node (node (lf 112711552868493) (lf 8855392030659290234956) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639529) (lf 1157562559160598638) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 891810593760657458) (lf 138003407855771) (lf 138003407855771)) (lf 3539321)) (node (node (lf 50031738724379) (lf 141297580081178) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056817) (lf 1044926382411153446) (lf 1056817) (lf 1056817)) (lf 66528037642281) (lf 9298275992726942973982)) (node (node (lf 92919941079177) (lf 1157533965952270358) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 93468823470106) (lf 121509793849485) (lf 121509793849485)) (lf 66528440148023) (lf 9150566939844758159404)) (node (node (lf 8781505959783715618958) (lf 1157559255793827878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610195) (lf 130855440597066) (lf 64327403610195) (lf 64327403610195)) (lf 2105593) (lf 9298122883533751631926))) (node (node (node (lf 113261375783055) (lf 9298122896727891165262) (lf 113261375783055) (lf 113261375783055)) (node (lf 67623924883483) (lf 15973023854) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853197) (lf 1071972171041849426) (lf 14832853197) (lf 14832853197)) (lf 9372026932528314974224)) (node (node (lf 1279072875734892573) (lf 1157518572252381198) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 9445588753034933305504) (lf 111060204470286) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68177238007884) (lf 7379535391378320605224)) (node (node (lf 12483657899) (lf 1157522971104264218) (lf 12483657899) (lf 12483657899)) (node (lf 61028197556239) (lf 14094205010) (lf 61028197556239) (lf 61028197556239)) (lf 66528440295481) (lf 9298077843139431333934)) (node (node (lf 16174686353) (lf 945853783786012705) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 134156257230956) (lf 65426781003847) (lf 65426781003847)) (lf 3375389) (lf 9298059835337991585850))) (node (node (node (lf 1728663) (lf 8855419057754612645974) (lf 1728663) (lf 1728663)) (node (lf 4094074925) (lf 945866981549686858) (lf 4094074925) (lf 4094074925)) (node (lf 14967038159) (lf 9002902918560800620594) (lf 14967038159) (lf 14967038159)) (lf 9371765730346996776988)) (node (node (lf 8191210140627843104910) (lf 1343617) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14362984647) (lf 909817294212382734) (lf 14362984647) (lf 14362984647)) (lf 140203773255855) (lf 7896134297435675148328)) (node (node (lf 103915460010125) (lf 141298654019626) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 135251071254566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139105067032763) (lf 9150485879449511854132)) (node (node (lf 1098981675520925860) (lf 1157560357452955718) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 9002758787979561713686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3359035) (lf 9150566947541339553850))) (node (node (node (lf 118208171548823) (lf 9372081028500401651824) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 15570403432) (lf 4228341807) (lf 4228341807)) (lf 1810593) (lf 9150404802561591132190)) (node (node (lf 30239724216359) (lf 17248878696) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 9003056021156922195982) (lf 50033081294923) (lf 50033081294923)) (lf 9445818464107209818288) (lf 9372080988917983051816)) (node (node (lf 91277957943850287122137102) (lf 141303217422446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948553) (lf 129754318340146) (lf 16174948553) (lf 16174948553)) (lf 69827243729007) (lf 9371783759039157452854)) (node (node (lf 100617327796375) (lf 1098993765584617505) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 7305658335394219212826) (lf 51133398212635) (lf 51133398212635)) (lf 3440993) (lf 8855392028460266979400)))) (node (node (node (node (lf 112161729937549) (lf 8855419052257054507084) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416639129) (lf 1147016) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 1062947379601047602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473789)) (node (node (lf 49481915809819) (lf 141300801306698) (lf 49481915809819) (lf 49481915809819)) (node (lf 1564833) (lf 945864782794866758) (lf 1564833) (lf 1564833)) (lf 65978214719528) (lf 9297933724652820332584)) (node (node (lf 6789194545579406164104) (lf 1157552657650221078) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707854109071898132620) (lf 115459056353306) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 65978684325942) (lf 9298276000423524368428)) (node (node (lf 7583703087) (lf 1157522972178006058) (lf 7583703087) (lf 7583703087)) (node (lf 7852499029) (lf 127557442535506) (lf 7852499029) (lf 7852499029)) (lf 3482023) (lf 9371927874227233570870))) (node (node (node (lf 1225005489071464462) (lf 9150666037728258162766) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 103916399583387) (lf 891795198718820374) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 9002812839971183280166) (lf 14832738461) (lf 14832738461)) (lf 9297915701458217795608)) (node (node (lf 990895282853224588) (lf 1157540562485264398) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5637767240) (lf 130851414065166) (lf 5637767240) (lf 5637767240)) (lf 16980517101) (lf 9150422822457658785832)) (node (node (lf 59927477723179) (lf 1157540563290570778) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967755) (lf 16375906420) (lf 131405666967755) (lf 131405666967755)) (lf 9445854497302812360920) (lf 9298086850338686091310)) (node (node (lf 3892740147) (lf 1157554858552557618) (lf 3892740147) (lf 3892740147)) (node (lf 65427317907479) (lf 135256305746036) (lf 65427317907479) (lf 65427317907479)) (lf 3359007) (lf 7896134307331279798330))) (node (node (node (lf 115460667555990) (lf 9150666042126304673878) (lf 115460667555990) (lf 115460667555990)) (node (lf 8389107757) (lf 1098993766927073362) (lf 8389107757) (lf 8389107757)) (node (lf 14966972575) (lf 8560235114981610897478) (lf 14966972575) (lf 14966972575)) (lf 9371864809538799108124)) (node (node (lf 270361) (lf 17248370730) (lf 270361) (lf 270361)) (node (lf 7047028807) (lf 8560036925811680657422) (lf 7047028807) (lf 7047028807)) (lf 1144046262788145326) (lf 9298113868637915480104)) (node (node (lf 8707709976289488486540) (lf 108862657576993) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 111062083518506) (lf 5436465225) (lf 5436465225)) (lf 138555311210682) (lf 8855364995867386429492)) (node (node (lf 31339772698647) (lf 1157554860163170378) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 8560181045397803286550) (lf 8120901717) (lf 8120901717)) (lf 3408193) (lf 9298239979323086733370))) (node (node (node (lf 118209782210711) (lf 141297311612950) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 16509927542) (lf 8523341879) (lf 8523341879)) (lf 2105553) (lf 8043618172535514284062)) (node (node (lf 3624255527) (lf 17248927854) (lf 3624255527) (lf 3624255527)) (node (lf 6040436811) (lf 93468555034646) (lf 6040436811) (lf 6040436811)) (lf 68727597867093) (lf 8855274919476792344620)) (node (node (lf 131403519221903) (lf 141304022728826) (lf 131403519221903) (lf 131403519221903)) (node (lf 50033618231379) (lf 137450899849266) (lf 50033618231379) (lf 50033618231379)) (lf 115457138711701987074490430) (lf 9298059833138968330294)) (node (node (lf 135801968320663) (lf 1157554862176436328) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072694811) (lf 8560181047596826542106) (lf 67626072694811) (lf 67626072694811)) (lf 3539297) (lf 9150548940839411433544))))) (node (node (node (node (node (lf 110512261243017) (lf 9298239987019668127816) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651826838) (lf 1157555961956515948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 8781695098869074690074) (lf 121510733373595) (lf 121510733373595)) (lf 3506545)) (node (node (lf 101715094462601) (lf 141302814539880) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 1044919785341386778) (lf 12819325087) (lf 12819325087)) (lf 1908901) (lf 8855392005370522796062)) (node (node (lf 1384489) (lf 17248993398) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 127553416003606) (lf 1679437) (lf 1679437)) (lf 68177774944308) (lf 7600977387255553949740)) (node (node (lf 105015105872015) (lf 1157533967026012198) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 130855172161606) (lf 120410953392339) (lf 120410953392339)) (lf 2105473) (lf 8855364996966898057270))) (node (node (node (lf 25290780835855) (lf 9372026965513663807564) (lf 25290780835855) (lf 25290780835855)) (node (lf 1531963) (lf 11409621034) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 945866983428735050) (lf 6241869853) (lf 6241869853)) (lf 3441023)) (node (node (lf 14698143899) (lf 141304022532218) (lf 14698143899) (lf 14698143899)) (node (lf 2105533) (lf 82472901722126) (lf 2105533) (lf 2105533)) (lf 15638012073) (lf 8855247895680004816936)) (node (node (lf 32438747504683) (lf 1157562553255018518) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139599) (lf 135250265948186) (lf 44535523139599) (lf 44535523139599)) (lf 1144050661371592886) (lf 9297996778346138517550)) (node (node (lf 7583703057) (lf 1157554858015686698) (lf 7583703057) (lf 7583703057)) (node (lf 134155184308437) (lf 137453047332946) (lf 134155184308437) (lf 134155184308437)) (lf 3408145) (lf 9372062982216054931510))) (node (node (node (lf 114908697059469) (lf 9298140914424935563348) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001260109995) (lf 91270472073254) (lf 138001260109995) (lf 138001260109995)) (node (lf 6376087583) (lf 8707809049979369701414) (lf 6376087583) (lf 6376087583)) (lf 9298239960631389061144)) (node (node (lf 52231030431767) (lf 1157560353694859278) (lf 52231030431767) (lf 52231030431767)) (node (lf 5235081287) (lf 7748326143371455447054) (lf 5235081287) (lf 5235081287)) (lf 62129856700463) (lf 7896107275837910876200)) (node (node (lf 97318390292645) (lf 1157559254988521498) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 108862791794726) (lf 113813078204559) (lf 113813078204559)) (lf 69827377979451) (lf 9371927869829187059758)) (node (node (lf 12550856883) (lf 1157536168196784198) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164807) (lf 891802896239738902) (lf 135804116164807) (lf 135804116164807)) (lf 3391789) (lf 9371873833230728282170))) (node (node (node (lf 47832447049751) (lf 9150666044325327929434) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 1343628) (lf 16980091067) (lf 16980091067)) (node (lf 1827033) (lf 8781695129655400267858) (lf 1827033) (lf 1827033)) (lf 9372026939125384740892)) (node (node (lf 1319057) (lf 13557309514) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 8781541969884674048014) (lf 128106595147913) (lf 128106595147913)) (lf 62129722695729) (lf 9298140890235679752232)) (node (node (lf 34637770743847) (lf 115459728089170) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448525) (lf 134151828045866) (lf 14027448525) (lf 14027448525)) (lf 114852675792889672658419772) (lf 9372026952319524274228)) (node (node (lf 65424633258023) (lf 1044950569250865185) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 801730903960600602) (lf 16711885015) (lf 16711885015)) (lf 3547567) (lf 9298077857433082495048)))) (node (node (node (node (lf 109962438312073) (lf 9372081006510169096264) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825639465) (lf 1099009158747635745) (lf 3825639465) (lf 3825639465)) (node (lf 122610245001371) (lf 1044926384021766182) (lf 122610245001371) (lf 122610245001371)) (lf 3424633)) (node (node (lf 1269787) (lf 1319052) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 115459727917138) (lf 12819226783) (lf 12819226783)) (lf 134156258181284) (lf 9150666011339979096094)) (node (node (lf 1333122668064800809) (lf 1157516373765963798) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 7315497035) (lf 137449020801046) (lf 7315497035) (lf 7315497035)) (lf 2023543) (lf 8855392013067104190508)) (node (node (lf 8781505959783715651750) (lf 1062940780182470694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119861130461395) (lf 115462277578826) (lf 119861130461395) (lf 119861130461395)) (lf 1056881) (lf 8043744286519220420662))) (node (node (node (lf 113811198828687) (lf 8043744299713359953998) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439015923739) (lf 14093975634) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369933) (lf 1098989370759610442) (lf 8389369933) (lf 8389369933)) (lf 9371765723749927010320)) (node (node (lf 1286173) (lf 90169483206670) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 93468018163726) (lf 1450145) (lf 1450145)) (lf 68727060930605) (lf 8855256902879259574312)) (node (node (lf 3892690987) (lf 747682203089248282) (lf 3892690987) (lf 3892690987)) (node (lf 43435743043599) (lf 11946721330) (lf 43435743043599) (lf 43435743043599)) (lf 2039929) (lf 9150485876150976970798)) (node (node (lf 11879686313) (lf 1157562554597195818) (lf 11879686313) (lf 11879686313)) (node (lf 65426915254343) (lf 135255500439656) (lf 65426915254343) (lf 65426915254343)) (lf 3408153) (lf 8043681238323460374586))) (node (node (node (lf 7674638256168252833928) (lf 9372026969911710318676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9224227824150620029082) (lf 945847190340386854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070927) (lf 9003083055948826001446) (lf 14967070927) (lf 14967070927)) (lf 8043537106642709839900)) (node (node (lf 87421577519247) (lf 17248239642) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 747687707626749966) (lf 117661570236615) (lf 117661570236615)) (lf 61580100878382) (lf 9150503887250951602216)) (node (node (lf 103915460059277) (lf 91270471270433) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606491847) (lf 129753513033766) (lf 131406606491847) (lf 131406606491847)) (lf 68177976049722) (lf 9372062977818008420398)) (node (node (lf 846777897163571364) (lf 1157555959406379078) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804653068439) (lf 6567788570245471715350) (lf 135804653068439) (lf 135804653068439)) (lf 3424565) (lf 9298122885732774887482))) (node (node (node (lf 10671562903) (lf 9372063002007264231514) (lf 10671562903) (lf 10671562903)) (node (lf 12684992669) (lf 13288702022) (lf 12684992669) (lf 12684992669)) (lf 1810649) (lf 8855220868584682405918)) (node (node (lf 12148121765) (lf 14093918290) (lf 12148121765) (lf 12148121765)) (node (lf 1044953874296258696) (lf 8781596013080202592270) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 111225898279994892218925104) (lf 9372026945722454507560)) (node (node (lf 61026049810447) (lf 127554355732584) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432137) (lf 111062620389426) (lf 14027432137) (lf 14027432137)) (lf 139105067180253) (lf 8043618185729653817398)) (node (node (lf 93696104730989123407757334) (lf 1071972167417741345) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 1071946881603321882) (lf 16711885001) (lf 16711885001)) (lf 3539291) (lf 9298086864632337252424)))) (node (node (node (node (lf 112711552966797) (lf 9298113888429124780108) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639513) (lf 1157560360539963508) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 909824992270172210) (lf 138003407790235) (lf 138003407790235)) (lf 3375485)) (node (node (lf 50031738740763) (lf 11007172748) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 945853787678588978) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 62129453998121) (lf 9372062969021915398174)) (node (node (lf 101716168335497) (lf 1157536164975558678) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 97866870046746) (lf 130305886871693) (lf 130305886871693)) (lf 69826975031351) (lf 9150666019036560490540)) (node (node (lf 8781505959233624260750) (lf 1157560355305472038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 134153975529546) (lf 64327672045651) (lf 64327672045651)) (lf 2105585) (lf 9371909859828724056118))) (node (node (node (lf 927837191354318991) (lf 9371909873022863589454) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 94905178124558541550665754) (lf 16375677044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1098993768806121554) (lf 16980353243) (lf 16980353243)) (lf 9372080975723843518480)) (node (node (lf 121506572230797) (lf 1157522970298957838) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704884297) (lf 115458251046926) (lf 5704884297) (lf 5704884297)) (lf 68177238007852) (lf 7600896320263237877800)) (node (node (lf 12483674283) (lf 1157533966220705818) (lf 12483674283) (lf 12483674283)) (node (lf 61028197523471) (lf 15570600040) (lf 61028197523471) (lf 61028197523471)) (lf 113643749955258445950812216) (lf 7896134300734210031662)) (node (node (lf 1466419) (lf 1157540564901183538) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 135255768875116) (lf 47834326425623) (lf 47834326425623)) (lf 3391773) (lf 9371846811632964010042))) (node (node (node (lf 1466523) (lf 9150566962934502342742) (lf 1466523) (lf 1466523)) (node (lf 4094074909) (lf 1044950571398529106) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 7748542335944778924082) (lf 17114587351) (lf 17114587351)) (lf 8855274910680699322396)) (node (node (lf 8191210140627843072142) (lf 2105508) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 945846091231412238) (lf 1646665) (lf 1646665)) (lf 139654084813006) (lf 8855364989270316662824)) (node (node (lf 130303739076749) (lf 97867541135393) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 137450094542886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139654890217690) (lf 8855355988668131672116)) (node (node (lf 1499191) (lf 1157562556476244038) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7305712376390724501526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391803) (lf 9298140900131284402234))) (node (node (node (lf 12282224791) (lf 9372081032898448162936) (lf 12282224791) (lf 12282224791)) (node (lf 4228341791) (lf 15838838892) (lf 4228341791) (lf 4228341791)) (lf 1777873) (lf 9371765731446508404766)) (node (node (lf 29689901285415) (lf 15839010924) (lf 29689901285415) (lf 29689901285415)) (node (lf 49483258363979) (lf 84672461881366) (lf 49483258363979) (lf 49483258363979)) (lf 9445818464106941382832) (lf 8855220876281263800364)) (node (node (lf 97318524510375) (lf 141303620075636) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399313) (lf 130853829984306) (lf 14027399313) (lf 14027399313)) (lf 69826975227967) (lf 7896107283534492270646)) (node (node (lf 135801968418983) (lf 1157559258746617938) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232909905995) (lf 8781397861293667696666) (lf 52232909905995) (lf 52232909905995)) (lf 3473761) (lf 9150539933640156676168)))) (node (node (node (node (lf 112161730035853) (lf 9298140910026889052236) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711622839) (lf 945833996200853518) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1071954578855804978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506557)) (node (node (lf 10671595675) (lf 141302814572648) (lf 10671595675) (lf 10671595675)) (node (lf 2105535) (lf 1098987170125742150) (lf 2105535) (lf 2105535)) (lf 61579698176040) (lf 7379481348182792060968)) (node (node (lf 8560118009301034123428) (lf 1157554856673509398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062970472298815628) (lf 127553684439066) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 69277219209270) (lf 9372080991117006307372)) (node (node (lf 3288703017) (lf 1157533967294447658) (lf 3288703017) (lf 3288703017)) (node (lf 134704738771155) (lf 129756465823826) (lf 134704738771155) (lf 134704738771155)) (lf 3514795) (lf 9150666024534118629430))) (node (node (node (lf 10035389090458612408334) (lf 9298239990318203011150) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001394393259) (lf 90170289356826) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 7453376409769309945894) (lf 16980353181) (lf 16980353181)) (lf 9371765728147973521432)) (node (node (lf 1302559) (lf 1157552657113350158) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 134149948997646) (lf 1630279) (lf 1630279)) (lf 1135039063399170220) (lf 9297996775047603634216)) (node (node (lf 1351112876781576234) (lf 1157552657918656538) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 131405666967751) (lf 16510124150) (lf 131405666967751) (lf 131405666967751)) (lf 9445854497302812229816) (lf 9371873826633658515502)) (node (node (lf 3892756531) (lf 1157555958064201778) (lf 3892756531) (lf 3892756531)) (node (lf 65426780905495) (lf 137455329034356) (lf 65426780905495) (lf 65426780905495)) (lf 3408159) (lf 8043708259921224646714))) (node (node (node (lf 1237015) (lf 9372026971011221946454) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 1126015364691345490) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 8781596043866528170054) (lf 17114587295) (lf 17114587295)) (lf 8855419025868775440412)) (node (node (lf 270353) (lf 11946696754) (lf 270353) (lf 270353)) (node (lf 57729796874311) (lf 9002758783581515202574) (lf 57729796874311) (lf 57729796874311)) (lf 139654017433774) (lf 8855401018067335692328)) (node (node (lf 8707709976289488437388) (lf 108862658060358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965263) (lf 115460130095146) (lf 7583965263) (lf 7583965263)) (lf 139654822838458) (lf 8855392017465150701620)) (node (node (lf 65424767508519) (lf 1157555959674814538) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 8781541974282720559126) (lf 8120901705) (lf 8120901705)) (lf 3440961) (lf 9372026955618059157562))) (node (node (node (lf 963870386419859607) (lf 17248321672) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341871) (lf 16778363002) (lf 8523341871) (lf 8523341871)) (lf 1712289) (lf 8855274911780210950174)) (node (node (lf 100617059377319) (lf 16375513121) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 97866601611286) (lf 120410416455883) (lf 120410416455883)) (lf 68727597867061) (lf 9297996777246626889772)) (node (node (lf 105015105904807) (lf 765703206922960934) (lf 105015105904807) (lf 105015105904807)) (node (lf 49483795300435) (lf 111063962566726) (lf 49483795300435) (lf 49483795300435)) (lf 140204578889967) (lf 9371846809433940754486)) (node (node (lf 7010591510958326464662) (lf 1157555961688080488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072629275) (lf 8781541976481743814682) (lf 67626072629275) (lf 67626072629275)) (lf 3408241) (lf 9371909869724328706120))))) (node (node (node (node (node (lf 92369178460297) (lf 9372026963314640552008) (lf 92369178460297) (lf 92369178460297)) (node (lf 9076653868811560468630) (lf 1157559260491448428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 9003056027753991962650) (lf 122610245066955) (lf 122610245066955)) (lf 3539313)) (node (node (lf 119307280507017) (lf 141303082975340) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 1071941383105658906) (lf 12819292335) (lf 12819292335)) (lf 2007277) (lf 8043744273325080887326)) (node (node (lf 57727649128487) (lf 17249026170) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436448843) (lf 129752439291926) (lf 5436448843) (lf 5436448843)) (lf 65978550091828) (lf 8855355984270085161004)) (node (node (lf 131404458746023) (lf 1157536166049300518) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 134153707094086) (lf 14430150867) (lf 14430150867)) (lf 1056895) (lf 9150512902146787754038))) (node (node (node (lf 42884040622095) (lf 9298276018015710412876) (lf 42884040622095) (lf 42884040622095)) (node (lf 33539064487979) (lf 11946491954) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 1044946175231066186) (lf 6241820749) (lf 6241820749)) (lf 3473791)) (node (node (lf 120409073901723) (lf 10805690382) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 84671925010446) (lf 1515697) (lf 1515697)) (lf 1117024664621220008) (lf 9297969753449839362088)) (node (node (lf 31888924573739) (lf 90170288513050) (lf 31888924573739) (lf 31888924573739)) (node (lf 44535523106831) (lf 137449289236506) (lf 44535523106831) (lf 44535523106831)) (lf 136356019486902) (lf 9371783754641110941742)) (node (node (lf 11879702701) (lf 1157555957527330858) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 129757942218856) (lf 1761367) (lf 1761367)) (lf 3440913) (lf 9372080996614564446262))) (node (node (node (lf 97316510998665) (lf 9371927890719907987540) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001260044443) (lf 97867541839922) (lf 138001260044443) (lf 138001260044443)) (node (lf 8523604047) (lf 8781596026274342125606) (lf 8523604047) (lf 8523604047)) (lf 9372026936926361485336)) (node (node (lf 86441664369572614550798358) (lf 1157562552718147598) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5771952199) (lf 8559982882616152113166) (lf 5771952199) (lf 5771952199)) (lf 69826438094895) (lf 9298059825442386935848)) (node (node (lf 97318390292621) (lf 1107974029354909722) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606491851) (lf 111061815083046) (lf 131406606491851) (lf 131406606491851)) (lf 68727731871803) (lf 9150666020136072118318)) (node (node (lf 102266796671155) (lf 1157540566243360838) (lf 102266796671155) (lf 102266796671155)) (node (lf 118211661586583) (lf 945846091768283158) (lf 118211661586583) (lf 118211661586583)) (lf 3359023) (lf 9150539925943575281722))) (node (node (node (lf 47281013456919) (lf 9298239996915272777818) (lf 47281013456919) (lf 47281013456919)) (node (lf 12685058221) (lf 11141218342) (lf 12685058221) (lf 12685058221)) (node (lf 1827025) (lf 9003056058540317540434) (lf 1827025) (lf 1827025)) (lf 9298275991627431346204)) (node (node (lf 99517413531813) (lf 17248632906) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874766045382) (lf 7748542316153569624078) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 111225898279995991999184944) (lf 9371927866530652176424)) (node (node (lf 25841409253391) (lf 115459727827026) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 135251339690026) (lf 14027448521) (lf 14027448521)) (lf 114852675792889672658288700) (lf 9298276004821570879540)) (node (node (lf 65424633258007) (lf 1044950573076250706) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 891802896508174362) (lf 14564384921) (lf 14564384921)) (lf 3391821) (lf 9371864833728054919240)))) (node (node (node (node (lf 95118293082253) (lf 8855365009061525962828) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639449) (lf 1157559260625666158) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 1071947981786038310) (lf 138003407855819) (lf 138003407855819)) (lf 3449251)) (node (node (lf 32437673631771) (lf 2105484) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 891803995080278054) (lf 17114325167) (lf 17114325167)) (lf 1908841) (lf 9298239963929923944478)) (node (node (lf 97318121824421) (lf 1157518572789252118) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285802504266) (lf 11007115290) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 69827109511255) (lf 9298122878036193493036)) (node (node (lf 8781442908838841073806) (lf 1157554857747251238) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 127556905664586) (lf 1744981) (lf 1744981)) (lf 2105599) (lf 8855401025763917086774))) (node (node (node (lf 95668115996815) (lf 8855401038958056620110) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924949035) (lf 15570370664) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 1044950573277577298) (lf 8389369885) (lf 8389369885)) (lf 7896044212248988041232)) (node (node (lf 1279055281669775386) (lf 141298251186190) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 2105521) (lf 97866064740366) (lf 2105521) (lf 2105521)) (lf 62129722466349) (lf 9150404808059149271080)) (node (node (lf 102816082665643) (lf 1157516374034399258) (lf 102816082665643) (lf 102816082665643)) (node (lf 61029271330891) (lf 13288898630) (lf 61029271330891) (lf 61029271330891)) (lf 66528440393833) (lf 9371846805035894243374)) (node (node (lf 11879653521) (lf 1157533967831318578) (lf 11879653521) (lf 11879653521)) (node (lf 48934106488855) (lf 137454523727976) (lf 48934106488855) (lf 48934106488855)) (lf 3424537) (lf 8855337977568157040698))) (node (node (node (lf 1269911) (lf 9298276022413756923988) (lf 1269911) (lf 1269911)) (node (lf 9224227824150619963546) (lf 945853787410153522) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587355) (lf 9002956957358282653738) (lf 17114587355) (lf 17114587355)) (lf 9297915703657241051164)) (node (node (lf 8191075032088930599054) (lf 1343521) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13826064583) (lf 801730903155294222) (lf 13826064583) (lf 13826064583)) (lf 69276682272814) (lf 9298077839840896450600)) (node (node (lf 130303739125901) (lf 91270472015910) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609439662223) (lf 130853024677926) (lf 122609439662223) (lf 122609439662223)) (lf 69277487677498) (lf 9371765743541136310324)) (node (node (lf 9002857885867424759972) (lf 1098987168514752545) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 7305658333195195957270) (lf 135804116066455) (lf 135804116066455)) (lf 3359031) (lf 9371909862027747311674))) (node (node (node (lf 12282175639) (lf 9298276037806919712880) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 13557137482) (lf 16980091037) (lf 16980091037)) (lf 1810641) (lf 6863008537417445982238)) (node (node (lf 98967590600869) (lf 17248698450) (lf 98967590600869) (lf 98967590600869)) (node (lf 1044953874766045320) (lf 9002956941965119864846) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 9445818464107210014928) (lf 9298275998224501112872)) (node (node (lf 61026049777679) (lf 141302814769256) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 115460666966066) (lf 16174948557) (lf 16174948557)) (lf 9445872510601273245884) (lf 9150422830154240180278)) (node (node (lf 135802102669479) (lf 1071972168693039186) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1107975678622351386) (lf 1794139) (lf 1794139)) (lf 3375457) (lf 9371873840927309676616)))) (node (node (node (node (lf 94568470151309) (lf 9371900864724097204300) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639157) (lf 1157562559563251828) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 945853789289201714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391869)) (node (node (lf 31887850700827) (lf 17248321676) (lf 31887850700827) (lf 31887850700827)) (node (lf 1564857) (lf 1044932979480920114) (lf 1564857) (lf 1564857)) (lf 66527500509225) (lf 9372080983420424912926)) (node (node (lf 128104447402121) (lf 1157540563022135318) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815690) (lf 108861986488346) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 69277286588502) (lf 9298239971626505338924)) (node (node (lf 3288719401) (lf 1157562554328760358) (lf 3288719401) (lf 3288719401)) (node (lf 7852433491) (lf 135253487173706) (lf 7852433491) (lf 7852433491)) (lf 3416479) (lf 9150566945342316298294))) (node (node (node (lf 113261375897743) (lf 9298140911126400680014) (lf 113261375897743) (lf 113261375897743)) (node (lf 94905178115550791936065562) (lf 16778330234) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853149) (lf 1126015366570393682) (lf 14832853149) (lf 14832853149)) (lf 6862900447727854010392)) (node (node (lf 990895282853224602) (lf 1157533965415399438) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 696393) (lf 127552879132686) (lf 696393) (lf 696393)) (lf 61579966644268) (lf 8043618178033072422952)) (node (node (lf 1417261) (lf 1157536165243994138) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 15839035500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 113643749955257345633878072) (lf 8855364992568851546158)) (node (node (lf 32439284441139) (lf 1044932977064558625) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 137454792163436) (lf 65426781003799) (lf 65426781003799)) (lf 3440925) (lf 8855355991966666555450))) (node (node (node (lf 1728667) (lf 9298140915524447191126) (lf 1728667) (lf 1728667)) (node (lf 8389107765) (lf 1062964969908043858) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 8560235103986494619698) (lf 14967038111) (lf 14967038111)) (lf 9297996768450533867548)) (node (node (lf 270367) (lf 11141390374) (lf 270367) (lf 270367)) (node (lf 5436416071) (lf 1062939681543258126) (lf 5436416071) (lf 5436416071)) (lf 139654084812974) (lf 9150512894450206359592)) (node (node (lf 6936768500368374268044) (lf 97867541782578) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 97867943788586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139654890217658) (lf 9150503893848021368884)) (node (node (lf 31339772796951) (lf 1157540566511796298) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 8560090973405255712790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506491) (lf 9371927876426256826426))) (node (node (node (lf 14429708439) (lf 141303619682337) (lf 14429708439) (lf 14429708439)) (node (lf 8523341883) (lf 15973056622) (lf 8523341883) (lf 8523341883)) (lf 2105561) (lf 7379535385880762466334)) (node (node (lf 3087335463) (lf 17248911468) (lf 3087335463) (lf 3087335463)) (node (lf 5235114059) (lf 11007082518) (lf 5235114059) (lf 5235114059)) (lf 9445818463007429755056) (lf 9297942734051098345516)) (node (node (lf 131403519221931) (lf 141303754293366) (lf 131403519221931) (lf 131403519221931)) (node (lf 16174948497) (lf 134152364916786) (lf 16174948497) (lf 16174948497)) (lf 115457138711704186634616894) (lf 8855337975369133785142)) (node (node (lf 135801968418967) (lf 1157560358258262098) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 9002758790178584969242) (lf 67626072694859) (lf 67626072694859)) (lf 3490145) (lf 9298113886230101524552)))) (node (node (node (node (lf 918828892453732493) (lf 9371927886321861476428) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622761) (lf 10067443734) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 909835987386449990) (lf 1810525) (lf 1810525)) (lf 3359103)) (node (node (lf 12550643867) (lf 141303083008108) (lf 12550643867) (lf 12550643867)) (node (lf 1548473) (lf 1044950571666964562) (lf 1548473) (lf 1548473)) (lf 65977744687144) (lf 8855220874082240544808)) (node (node (lf 8560118009301034123400) (lf 1157555956185153558) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 129752707727386) (lf 1695823) (lf 1695823)) (lf 136905775308983) (lf 7600896323561772761134)) (node (node (lf 3288702993) (lf 1157536166317735978) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716114) (lf 130855977467986) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3547567) (lf 9298239977124063477814))) (node (node (node (lf 1225023082331373585) (lf 9372062995410194464846) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 138001394393243) (lf 891797397742075930) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087639) (lf 7748524314949199642662) (lf 6376087639) (lf 6376087639)) (lf 9371864807339775852568)) (node (node (lf 17044242358287) (lf 1157554856136638478) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 137448483930126) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 9371783751342576058408)) (node (node (lf 11068532865974057410602) (lf 1157554856941944858) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 114912858267791) (lf 16778559610) (lf 114912858267791) (lf 114912858267791)) (lf 9445854496202495295672) (lf 9150539919346505515054)) (node (node (lf 102816619602099) (lf 1157559256599134258) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 738675011350642710) (lf 119311441748167) (lf 119311441748167)) (lf 3490079) (lf 8855364999165921312826))) (node (node (node (lf 30238650343447) (lf 9298276023513268551766) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 9530605582) (lf 12685107381) (lf 12685107381)) (node (lf 729169) (lf 9002956972751445442630) (lf 729169) (lf 729169)) (lf 9150566931048665137180)) (node (node (lf 1319071) (lf 17248436274) (lf 1319071) (lf 1319071)) (node (lf 7047094345) (lf 7748434229762512535566) (lf 7047094345) (lf 7047094345)) (lf 1974385) (lf 9150548923247225389096)) (node (node (lf 1433647) (lf 141300533067846) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 127554758180906) (lf 7583965261) (lf 7583965261)) (lf 2072701) (lf 9150566944242804670516)) (node (node (lf 65424767508503) (lf 1157559258209747018) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120901657) (lf 8781695096670051434518) (lf 8120901657) (lf 8120901657)) (lf 3473729) (lf 9298276008120105762874))) (node (node (node (lf 10330573028833030774806) (lf 141298653790250) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341855) (lf 891795198987255830) (lf 8523341855) (lf 8523341855)) (lf 9445732885817342951584) (lf 9297996769550045495326)) (node (node (lf 11678318759) (lf 16375881844) (lf 11678318759) (lf 11678318759)) (node (lf 13826097355) (lf 108861718052886) (lf 13826097355) (lf 13826097355)) (lf 66528305913909) (lf 9371783753541599313964)) (node (node (lf 96218744414351) (lf 1157518573862993958) (lf 96218744414351) (lf 96218744414351)) (node (lf 5772050515) (lf 115462009143366) (lf 5772050515) (lf 5772050515)) (lf 140204578824415) (lf 9150503894947532996662)) (node (node (lf 9076653869361651925158) (lf 1157559260223012968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 9002902905366661087258) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3441009) (lf 9150566955237920948296))))))
set_option maxRecDepth 524288 in
private def p25418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x341c33a40c588f611dc1af848f05de163c2ca87a10b261e941af84930d62123c68b85910f4e16146928d27000a000c31e862d01b60f7c1b180c50f0210b4255803f0b4a169c2d485ab0b2e16642cd859d0bce16bc2fa8605061e020423084e9065e1e2463587950a4a0eec50440c58b1e16543d085930f4a0d7c24986b1000618b4002863d1a4e349468b847b08e20c742c785950f420d8c2c987a507be036c68b85910f4e161423882b1054a00fc2d285a70b52165c2cc859b0b6a171430b85af0bbe17d404080c50ca6005405b86f900ae015404f84ad04b604fc63a89bb0ee608bc2b240c580ba16442c787a70b0a11a4158829d085e097423080b1052a031404680d10ce90d7e68b858f0b2a1e842c887a708f611c41af84ad09561be43c0831d00260054316865301ba0694217825d09ce16942cb85b50165139e009862d01ba348a1afcd170b1e164c3d285950f4216443d38585110e27ec1728d2506be17fc2cc860d1a4e139c3c584fb07b614da273c58f0b261e9468b88871a4e27ec17285950f4234941af85ff0b32170427383df0c7a001408686b09a4f084c10a86b1000a18f2273cd17110e27ec172858f0b2a1e84692835f0bfe166430685930f4a161423b84710a6e13e41d2435f9a2e163c2ca87a10b0a11ec238846909da139c1af835d06c612fc3c087890c5a0c7402083589a4b068c0d286b1000618b2691c363007d34861fe89d69a3f095c2b44c758b1e164c3d285910f4e11dc23884f909f631d268ec25d085e14dc2b4860b1a37186430b4d199a321d3a68bc4871a2e163c2c987a50b221e9c15582a50912073c3a784fd12e9345e02c8d169a33039c0e94d17890e163c2c987a50b221e9c23b8471073e1e2c27d89029a2b01541274d13998a182a688c47105620a9405d4d0f854a0a74637824c9a1b27541958a12882716442c78555082631ba685c1e301f50f1e1e382d29a13163c22c847e887f109421f85b98b7202ca67ac4690b1e33d23cdc5130a1e194c3b980930f35341e14e846901a5341607080b69a07161c210854919cb11842bb8ce50bdd340613480e1014202da67fc58f0b2a135a67ec0e104c60a0415947ab8ed601943d544f78b2a0dcc27b4cfb8b2a13da46ac8d511a20aca67cc5db052933de27084cc99cf339c14a4cf589ae0d62679cce50b6533c6290820099df08bc0de4ced8b3e17ea675c0fd03f933a62cc860c8b7311842da86190be102be2dc80ae8173038421d8015017117de2ce85f708c1339e2ec8ce58c42187a671c6190b9533861bc805a92f3225c44a82b28b9b25e44bd82b28b6f02cc0e585b70c1e173266fc489062d337619682c48b7316e414a859d0bc126664cd8999056525f64be897f0565336e2be819099b30a041244cd7866600a266ac1d502be040a669c0e901fd236e46c88db056533461da82c6999f18842e94ccd80b22cca665c245026933262be852a998f162421782950166176c662c6190b69330e2c4858d096917f630c85fc9983052400b484180b229c2399c5950b22163c42084c310791bd62c886f50e6532fe0b4816f11653276238846905620a74052841b00a6034235dc47108d2016402a841a8d7311ec15882af00260122359c5950b261aec35984910d7131be07885950b22163c2388469055e0a746378c9d0aaa155c12284d509ae062c1a58059083132e60b3812c996b16542c98cb8993b31bc07885950b2616442c7847108d232742aa8557192e13542908523044a106418f83a703aa0d0c0de82c9135d327663785950b22163c2388469054a0a7426a84d70aaa155c1f782250492060c64e8c93126622d465a841900a62444650c0bf013532764e08c6f0b1e165426b815f01f6328464e4cbd890a25da650c5910b1e155c112855507de014c6504cbb865a0bea3cec5950b26125424b879c996b0c7c2078343196a26d265cc495092e216a65ac9af194b0ecc1644c6f8b22163c637855498eb0e8c3c54c6f8b22163c1f78c75194a155c65a824518de27c46598cb7941e3246245897298df03c41128c91134231bc0964c91844a32441f78c7907020e5c4d44c91844a122c6484cb5996a122c4ac4cb5936a26fc659c39707011e1626384c30f0932c62c9858f03aa07942928a14995f0e9c1c14cad87660e0a655c4fd037532a62808380994f16542c9858f0f4a1e742608786994b31d41f785930b22163c2ab8225037a07540f28523194332844fb4ca3891225da650c5930b2206ec1c081c9071e142c6454c9f82de03ea645c397142931d607885910b1e103c2ab82251916091464b8c7500a606f464ec1e51929326e508832b13a531d61f7838b136231d417d8c99863e0b4a64bc5930b1e0aac14e85210a460f240fe4c9583c6248a649c1e503791bde289883e8deb16542c886f70de9322e1128c8b19260fbc63c899f19122692649c489192331e44a94c8b9916323e2448972991727741f78c8a991b041409b80ee99172814644c30d05f1321e0ea80fa990b164c2c783c50a41320e11681bc9903010401946f78b2a164425784b10e911bd637b84ab0de931fe29081f707a531f648f8169121d31ee2ca858f0302135a63cc169025931de4d1816913f931d64de89b1135e31ce19582fa98e307d42914c6f93e205a44c44c6d855e0aac07e811c98d711ec23b82cb05cd) (q (ReplayFast.packedGroup 6 0x1d2a2cfc5950b1e11ec67a84da807f036c041803f0b5e183c2d343d98c0201742ca858f0b2221cc2c988710b0a01b4306807100de014402786910cca2174062852507b2144c1058279129227040478cab0fba14d4687861303da167c2e8461b82da2642306c47105620a94300804f016d180615882ab08ee02222ffc5ff05b631dc4c545ff930a26740b489cc8bfb16542c7818909ad17d64e489d9065627f22f3c1fb0a45177e12e80b289db13f468f44e78b2a163c273849109d9139e2ca858f09ce201a2edc08308be02ca2e5c5950b22163c34b84ab0d21170e0ea851c8b6f08c40de45a38b26163c2d145ab923a26ec155829d040228242d4c1e7018916962c9858f0a45168e1e785208acb0abc152801902b905564e589eb0766282201ec5950b22163c01e815510e513a64dd8a0905560a7427444ed892e1bb2273c4930d910d861e98520846f144c42e41a18b2616442c788750a26218a0aac4af0e3900f62ca858f0079050e2ca8593094e163c43886ed100e125c44240e7938232544ca403d895612c438c400f807a120c00740c385560a9414e820101fa013c05dc24d0269003e007858f0b2220ac2c9882905560a940e98759015b13f4481403d8b26163c4148595104a00f43688493001e25ba01ec00f0b26163c4148595104a00f415782ab024202b43f3849112dd02b60aa82a5055e003c0ae858f09ce05640918593105216444158595104a161423882b105560a7400180050c62006431f80dd034a0d8c01f83df042a168c2d385a10b32174c2d7860d010214d402e850d016e023402a809f0142073410087b9103e1d640628251036e151c11b403d801e05542c78593105216444158595104a0abc155870b095a27ec24884930fce1b440908003015a196c00d8d10801f05542c78593105216444158595104a003c3688493007a1c2c256848513f500f6076803c809b07040e8403d8b26163c4148595104a003c36884930b2220ac3ac84fd091612144ff400f8b1e164c4148591105616544128585001e1f9c1b08491007a03a4385403d834212b412d814309da17f42e2400f8b1e16444158595104a003c001863101ba06941b1803f0b4a165c2e2803d0eb2039c38584ad04b6050a01ec58f001e001431f80030c62164c4148591105613f401e400f82aa163c2c988290b2220ac2ca8825001e13f43ac80e70185003e02685930b1e20a42c8882b017618c4007865b003a10bc12e80e70eb20844216c0d90b6d003e02681550b1e16444158595104a003c061c70b095a221a05dc04d007202ec073801a8177163c23b82b105561d64216803d8b26163c41483df0422164441582570b2a20941b181a501ba161423482b1053a072c2e585970b4a16b42ed803d00fe0a54010805d01860354341404d82aa164c2c788290b2220ac2ca8825055e0aac1528565091e124424987e70da2013431880bb01ba16a40ad80e70eb2095c2d5811f18f623ec27088f68b570844002863f07be020c0e58ce30b5916a62c78595104a05542c8882b0e1612b444f40bb8b1e164c4148595104a159424887e709261b4402681550b2220ac23882b1054a13f43ac80e70e1602b405d404d88f60ac41578003009902ee05d865a8b3716442c781e5143215a62ab824718dd1596242889c89d3263c1ddc1ff045707940624155890e05542c885950b1e164c414882b104a11ec23b8471077613ec40b822b09020e7c44e852f09221f9c1738c8512ed08ae2c8822b0b2a03b425e43bb82aa228a115c1550b22163c2c9882910561d6424384fd114505562c88595097a12a42c78593105220ac412858508e20ac41528155029e0eec273848109d21d6412b8211090e26a44ff88770922124c3f386d1000618c40d28363007e16942d485970b36185c2ef85690aca0a54217822b0cb602dc04f87b889d3121c2c88595097a055418744e78b26163c414859110560aac15284f909fa074c3ac445f8b6a18642d643bb8b26163c41485911056117c27e83bb0eb1117e2c88595097a05542c782af0556120409086d10b22165425e84a90b26163c414882b104a161410981a30926139c007865b085e097468e856908be186c276859b0c01139e2c9858f1052165441284930346084c254858508ee0ac4155863106c613b42ff85990c1a14dc1ef842d811618fa1ddc5910556165425e8155054a13e40e9430f85560a940e940ad815a04dc256801f113d0ad644082db110904fe2cf85c2818b031415a847708e20e92062c48309f2163c2ca87a10b261e94062877d09220f7468b85910f4e11ec23889fb095a12ac37c8781063a004c00a862d0ca604fc10982110d621d3c073896e856b16442c787a70b261e943c584fb0b2a1e84062877d0922345c23d847105560a9415a8781063a0eec2418a07095a1be400980150c5a194c18782130422346435843bb88e211ec68b858f0b221e9c2ca87a1018a1df415a8781063a164c3d2849108ee0ac415582a513f612b437c8013002a18b4329830f0426085410886b10c7a1d3c073808900a207321afc48305dd04fe2c8858f0f4e097421785950f420d8c0d280dd0b261e942c282b1027d0c3e2c8858f0f4e097421785950f420d8c0d280dd0b261e942c282b109f60f6c09fc5370c1618342cb85990b6a169c2f980b1007a118404680c10042) (ReplayFast.packedGroup 6 0xaac152890309fe0e5c3b480c111dd0d8e4fe8169131500ee23d8471055e0a940ad803a86bf05fc09a431b82ae0c6425e42dd918622f429788c48217084c08541a588f611dc17340618b26163c29040058b22163c2c982b108ee0aac14e8005034a0164029838701121484324820100c107362088300834b001415282ab091616442c9850b00b20732002c4830b22163c2c98875002211ec23b84710742214447984910926203437982ef000a000c3248635034a00441b185910b1e164c43a821507b600fa030c0610f4d06860e6850a80c316442c781a100c2218a09ec38313ed01860318922807b16542c8813d00c211ec238803c8127024c3308659012a192a049c0930d0202443eb42759282138449e425d8b22163c2ab4199833209741188233133509764d6822d1385095e2c8858f08e211a42ab841c833324c44a5822f12650186030800e80770c6c01d800e827b122c09e41438022164c2c787e109261afa049c093011e1a2a09ec2af054a121c0ae41078b2a163c26a407f931628040f289b880c312f401d40118022223a02fc5910b1e155201ec487063900ee01e889e804f00f400740118b22163c2ca88730b2621c41ec864701b60f7c10a801100fe00442c7859500761a441ec864701b611c415882a5016e023404f80270fba185405082750b4221a42dd8445018d009e2c8858f0b2a21cc2c98871020e1d9427e82570b0a027c3ee80a110d2108c2a38566802316442c7859510e6164c43881070eca13f401d869107b2191c10a83df0b0a0aac14e805d00be031400882010a1a14d430585970b6a04f4332806100ae009a09ec0db0c01018623882b1054a02da008c5950b1e0f64323803b0d22018442e805d002211dc23481ed00b20f52083c58f0b2a00441ec8647028607b4083848b00a201640e08199027a0312083c1430b1e165401d869107b2191c12e80510382041c490425d8286163c2ca859110e6164c438847708e213ec4268059074508de49e852f129107b62c9858f18e1067e06d85da82870aac15281cd0916074209ec58f0b261654438847708d2248c1ea82368163183c2d7403b8076027623482b1053a014402a80d080770aac14e803b013a02b603a8200804f164c2c8847708e2009c1d0850a813b163c2ca829d08d20ac401d801103f60344046850d0b2621c41ec8647042a0f7c06d859110e616140408665004e10bc12e84f90162344c29a403b8b1e164c291803a804f16442c7859510e6164c43882ab054a009a01dc03b018901fe332842f0bbe117c03f403b8b1e164c2ca887108ee11a4158829d0076144c42e807707aa015c068403b8b1e16541ec864708ee11a401d804f00ae248c1ea819e807711a4158829d00760342040c47105620a9404e80b68077017400880f10b1e164c2ca887107b2191c10a83df0b2221cc2c2847105620a9414e803b016e13e43328535085e0974304860b0b42165c2e7861703da159c1388541049a1f72008c5950b1e164c438801100a2013c040869100ea01dc062885d0a4a144c4a48995138231bc6878a1904621f72040c58f0b2a00441ec864700ba164c438821507be036c05685970b5a0202056c5910b1e165443982a50022013c23882b1016e199412e842f07b2191c01d84f900a6036c2c284690b6a185c05885670122150420d8868807716442c7859510e6164c43882ab054a0144013c1d1007500462c7859507b2191c23482b105560a9414e8011004e02b4245813d03a102b62ca858f0eca122c2c8858f0b2a21cc2c980ad10e1009e2c7859507b2191c008859110e6164c43881990eca13f448183d90022163c2ca8647004e06640a1859310e2164423b847105620abc15582a5053a142c241811d0742001c1c48057070e016464b80410aaa02dc126885d03fa22ac3cd88c4828716442c7859510e6164c438876509fa11ec23b82af0556046c0a1835f12e9067e031885c833316542c7846905620aac152829d039a04f60e08055018a034402f8690820f017c062403b815a1d92013c0110b1e16541ec864708d20ac4155829d00420354348805f017e03140fe80551199004601d82af053a06640c98011020e16542c784d5063e22a40af859310e20f64323821507be036c04085ad0b2e171448581230b2a163c2c8887302921c6412d813d033e009a01dc90d0b1e16543a58cff123e05bc01d88a8820f24342ca858f121e041c45482dd0e9631f41a884da85bb243448781071152163c2ca82af053a06340a0c35109a9041e2ca858f055e0a74010816703161d2a008c90d0b2a163c157829d033222a4008818b0ba2243a008c58f0b26165443883d90c8e08541ef80db0b2221cc2c2847708e20aac15280810b6216743088011091e14dc27c84fb09fa21343b283a3018301640e840118b1e164c2ca887107b2191c10a83df01b621ec04085af0b3217cc2d685970b8a16d4234829d0562066406a86911152244c486891b1216048c2c785930b2a21c41ec864707be036c2c888730b0a052438c825b027a05040cf8107007a18cc376800f00060044403866505ba10bc05880c108c10666486819902be21ec1ec8041000e169e08280f68333163c2ca874b007721ec010858f0b26165443883d90c8e08541ef80db0082020431985af033216642d3803a8c0310bc2ef45d182ce))) (q (ReplayFast.packedGroup 6 0x144c49986690fc2023c34a478998f6163c2ca84d702be19c403f84d50f0f0c7c39a478389aa1cde18f82c88e6b0b6c162467180b219c2394c2af055603ac08e46718b26163c23b84690ce21a1e63f85228ce3163c2ca84d509ae060c12282b11a0e057c18f8c7b0e520144338463f8c7e139a338c47708d20f44238841b0d2e19c44fb8a191246252405f86868e5322dc45d8ca5118909162c8858f048919c634b82ab053a081423b846907a619c439486ec8ce324d44898735017e19c2394c73701f518f6155829d040a11c4234841b0b76286450187290c791e064ce82db13451bde2c9858f0f021bdc06247818a1e14543c3477d93c218c450c47798b26164440485430ffd1dde4e684e1139518b62ca862d0eee125c24987e88eef16542c9883b092a1faa31fc63f0b9d1dce20883028ee311ec238848902920c723b6c5910b1e1da620785548c7f145431f4765856211a414e80d3009e03523acc41518dd1d3e027841a8d0f0fec343474b8d6213843564745942226f40f3891e83371a7c27384c103351d062ca85930b22163c3dd882f106a20c441986d30926151450146af8d5e20d230bc61714211cee2ef874514251a0e2c986828c5b16542c9862c8e5b008414e82af032611a423d835908ee0f4436a86dd066a177a362c6c5135518f62ca85930c791ad620a855483371a7c2c985910336151435a84930f811c664ea872d14311a863a089948b37166c4e1469d939228041d989e88d231cec38c89cc8d071a0c34886a109221a723a2c5910b1e11c4234883510661be42a2841b04861eea30dc61b02ce05bc4d3461b8c3625fa3a0c98507662622362c9a1076626722e7c5930b9e1b1239ec56100091cee19983351389091612285568e7315844e8473783d6329448b4735930a07ac489472d876627e2394c99703d6249238ec46908f600841ac8a13139a277430b832d0df1185e4e683b313e1173e2c98617196a173a38cc32d13b91bc650889cd195a27c2362c6170ff6124c36246e98dd2348449d46e987f60fdc49b46e78b26163c008886d09261b9a36cc9f11422264423b846905560a7410283d50de2247a352c47108d219d620e8057082d180e33a88c68a9315242a386028c4f164c2c785730a2621b2301c591018a15242a287988b930a7415581ff054a284c4c88a11137a27740f285c913e2015c1268941046215222e4c0c50b260fdc3cb850f070515ee2ca85910022219c2a287d08ac715ec2b184e1002215cc482457b929627e41fc89e28ac724fc1fd89ea89db0fbc1c1419b8db212543f641978ac215320b8c4e70b2a164c2c2827d0af6187c31386210c0618542e481710336065c2d786a50dd215842b184ec8e171acc09a4705898603ea176c5950b1e0bb237cc5910b1e20cc41a8543105916ee2c8858f0b76151c3e785430f991bce1fc882c8de307ac1db878c8dd71bac68689e28ddb32944c446eb943232944fc46e18ae6153a013c9e113b615cc01345bb8b22163c2dd87c88dbf0e0c4f846838b2a164c34146dd853a0aac0ff85911426264450889bd13e207941d980c50f26150c1c146bf853a0aac0ff80e714221afc4ca46d780a6039a36ac29d055607fc4e689d513a6261411589ae8da303ec4ca46ab932228442da89bc8d5328441de891e8d2f1a5c35589d28d2f1aa434b46bf8b2a1afa364c83f0e721b06261883a8bbf16542c785df0e691afe07d878501891ace0af80fa8d63164c2c7801110c212443fe46af8f06144441846ad8b2a164c42d85110f1d1aae4e383b712251aa61d983bd122d185e2ca86168c8f057c09640e78c8e243407381e713051a7e27385950b2616bc2a286b30fb2125c3d745af8b2a164c2c885ae8d2f27dc1da89228c2f1b7465a87f889cf164c2c7801109ce185c24a880a8d23124c24a872c8d071d1c34f84970e5519d614e82ab03fe230445888c5116a08ae2b9822a8c03180450046658b26163c008886109261b82330ca1913aa165423b846907ae24941de81e70f1d196e28881bc8cb305a407d465389b616542c787bf09861f12325c1d5037918fe2ca85930c7e1e743bb84930ef1192650c85b51385191e07381e503d6244203fc98b00fe03ea31fc5950b261ab435784910d510eee4d582af053a0aac152897d0776266231ec78f0d56124c3c8463593c227142c7847708d2033448a83d7077a1d02319c7230a8a1d22318c5910b1e1cf439d854305f518b636a86d709221b0230bc5930b1e139c378461383c606f2306c573099d182e4ea847708d20f5c49283bd03ce1e0a304c5950b261ce439b84910e5118064fe891b137216a62b985a88bbf20d4261882e819b033401b45db85560a740ff807f0189174618f82fa8b9f124436f45c583ca26d22ddc8570a8a21622dac1e501f516c61d382c88b5f21bc3758497100915262c880c50eda150c3b845478a92151c00245ad8b3220e42a288368b4308cc096459d860a0be22ccc5910b1e1ef43e285430f85165e2b0852f0fbd13ae2c780050e8a151c39344db898e1314008445f92820ff45094445928208cc50943d9801e16542c8880f09821c14256881085db1ca43f784c30fd10bae175847505d90e8e1b6843308fd0e262c684ea80930dd4024438787c6114c1b3847e81830f9c04440058b22163c002847708e20e94428859310ea) (q (ReplayFast.packedGroup 6 0x15cc27486650e17122408e45ad8b3615a423b846907a2150403f808f08f611c4152829d06a6105c36a86350d2e16b4375c04f04991b7e0bf80cc8c6b11ec047846906a61504152829d0df216ec34884db0656093445c89e102fe15cc31a46d588e211a42a0841708ee0f44350898706561be22cdc56908ee11a41e8854100fe023c4c889f10c2e166c36a85bb07de1b7a36ac2ab054a0a7412686d50daf013c10046d5811e11ec234867106b213b4181459b93e21e444ee45698f32166c2b485db08ee11a41e885410daa1aec2dd46d58a82023c23d847108d2090c20d830306b205fc35fc1c5020519c60bf81028bb711dc23483d1011e11ec1a987990b8b11c42348541082e163c37c85bb0656090c4f086e90ae621622b4c47708d20f4403f82af0556262c4ca86a10ae615a4332852f023a122c4c9459b88ee11a41e8808f13fa284430b85690a5e32da2b4c5410b2616442c7847108d2217c43085450a861f2c42a81718486106a03fc5910b1e05c403f856913a901fe03f81710f4e164c2c7852303aa14841d3808f0bb6284a03fc17101e2023c155829d0b8a07fc03f84131426270c2cd80530cc3031438286608c7b0314509859508f611a41a9878501f501fe2e2863d0ce2013c3cb807e8ce311dc23483d101e20a7415581ff0b2a19c2324cc6f0dd518f62e28171011e16442c78a130f2e155a2e2c05902e2091450c80f108ee11a4155829d07a21c642e2863d00a2081231ec1c700a20154394863c8b8b05c41228a03011e284c07882af055606942e7811d091207143a58a0a82e303c42c9858f02e21924291852103aa0e9c2e289af192e271c300c1bd0a8e0e0a2e2c5930b1e1b540b8c0f1011e164c2c781710b8a148c2908c9703aa0e9c2ed86010a8e1b7a300c5930b1e171429181d502e2023c0de89bc8b8b05c4300813502be1b5c2e2807e8c0305c468780570f2d05c62c9858f0f72148c0ea870b0b26163c3dc85210a460e9c0ea808f02e2176c4fe41718b26163c3dc85230a420e9c0ea81710bb71afc16441718b26163c3dc8523037e090c23b852108d207dc1e983a703aa1434300808f0246164448f8941034a1cdc1c2850b141e176c164806b01f603e40088447017e04140b847378e6e0c0a3dcc0590f711ef616d82c68f73015423486010a8211c420d83030eeb0c7c3cc82c88c0303c42c9858f0c0227143248521074e1dd464b89c70f230fdc1c147758b26163c30086d58c92148c290847708d21b52324c9c9011e27342a080f108f611dc15782ab13a619242b984e78912047417384e68c0318043ba85930b1e148429180f1192e01e4294477588ee164c2c786010a4211a429186d583ee01641e946bf89b603ea300c6bf0eea1b5404786bf01e2013c30047758d7e1504078808f08ee11c423483d1082e1b743cb85bb0b5a1a5a35fc0550f71180614e82ab03fe11ec23483530b2a164c23b80e707ae1afc30080c50ae6069435487750f1e12443c847b9811e03c4028805908d211dc1eb84710a82107423d83530b2a163c37486970db21be442c84c110a51e9e63787a5848e09722d6c47108d2150420b847b011e0d4c2cc832b1362013c23884690a82105c2c786e9126e15ec11884c10fad16662cc85470b591e6e00885950b221e6a3d1c56113fd176e163849501f116b62c8858f0b5913a600885db09c213a23cdc7bf0a8a20f236bc0f10dae03ea36ac0f1011e31bc36a829d055607fc23d846906a61e6c4f18a191a1a1e8637b82c88f3711c46378469083a03c4687829d055607fc36b85488f1326f40f28a108c9327344e989c913aa1ddc2b980108b8b057c02780f10f1101fe078847708d20f440478c6f0daa04d40af807f0c9211a42388c6f083603c414e82ab03fe16542c985bb0a9217144a489f7138208c41fd87d30fa2124c07b479980a21a5a3cbc0f1011e343c123847708d20f4436a86dd01e20a7415581ff08ee11a41e88595009e19c607386970f120314261878e811f19c404746b58b22163c35a408f98f626142c78595011e135418f85930b621482376c5930b1e089432585228ce3163c2ca84d70dda023a294c5930b1e11dc23482ab053a07f41e98528811f163c2ca8c7b0ce2023c26a831f00ae1e564c286a1059119c62c7859509ae023c338815f18f61e3602787888f1716442c782470eb215622e2c3b30b891e2607380fa8ce30154047cc7b0ce2023c3b5c5930b1e0aac14e85230a4201e40fe46518fa632ac3ea408f8ca231ec047848512a1023e2c7859509ae057c07d8c7b0b1e165423484d7030619c468782a518de0a7415581ff0562341c23b847101ce014c1e8841b016e166c2dd808f12091946338858f18f6164c2c88651192e1dac4c4876f0a4215541d384ec8edf325c4c18989125e262c2c9847108d20a9414e824d132e106c11883fb0af61f4c24881a50f591dae2c7859509ae1944376c15f0d2b164c2c78673990e148a328c67108f6163c2ca84d508d2135c0c18355063e31ec155829d03fe19444ca89850b22163c3398555081e1bb2339c92f1306262c4c285930b1e11ec23b82a5053a09344cb823105ce0b6c3b587b50a221ec2328c6710b1e165426b815f0f12274c2da89ae811f343c63785930b2219a4062850f0ede19cc3d186510a8a023c4a546699a1e164c2c781e50a2a) (ReplayFast.packedGroup 6 0x284438e88c0818711a4047807f08ee0f4415782a5053a064c06186dd0c061cb409a86a1049a05bc3c640c380fe023c14e82af032611a423d835908e2153c1818171026901fe03f867106be0714061407f88ee11a41e8808f0b2a0aac14e859b0dba07fc03f89971386286438c81e5018a1c143c7407f853a0aac2cd81ff011e11dc23483d10dba01fc0118471054a04f4027841b049a0c0409a81330b7602e435083030a9216ec02785930b2200b433489f71382252424183fb04621944658413d853a0aac0ff847708d20f442c880e70d2e03143c985730a8604f22cdc07f0eea08ae35d830280ff023c23d8469054a0a741a9822b0ce20d7c294807f0b36093203fc2b108d20a7403f422b88e211a420b847b011e0d4c23b83d105560a742a786dd03fe08ac4cb89c31432079431e422b853a0aac0ff86d50b5a0cac4f0822b136116b623b846907a21be42cc8697009e343a2a7c08f0b5a153c2e2c0550d71153e2388469082e11ec047835308ee0f4436a85c50d2e153c02785990dd2136c19580fb0c4e27822a7c22504861ba42a7857318e627822d6c47108d2105c0478a1313e227741fb80510db1066e2d685228047008c471407f848607cc068402380fe008c2c9858f0a420f241d3808f0b220ac423d8469053a066c122825d0aaa325c123840f01a20d4c294865b11821a44164452982fe00da0cdc02300fe164c2c78521074e14a464b86090d0e066c33288bc833711a423d808f00fe008c2948c970d0e0d6430485930b1e14841d38523054a0a743a58773049a069409a80fd03361d04316474b811e196a343c2a5053a1ca41af4609804601fc2948c970b26163c29181d5011e11ec2348a13137a18241af835911821a1c369c7730b6e2502343c9dd0d2206f42a382fa8c1326f4300c225037914a602c807f804601fc2c985910b1e11dc23485290aaa148c29083ef074e0f4c0fd86d28a53008c2c9858f08ee11a429486010c11196e35482c88c13018401146018bce0f4a2efc3b5059114a601180ad00fe1dbc02785288b63164c2c7852303aa18022d6c1fb06c102b62c9858f08ee11a434340238b22163c2d680ad0ed202b42d885ad004601fc047847b08d20abc15582a5053a265c32d824d026a04cc0bf835905fe1dc42e640ad8b5a023c304830307de02b437885df140227a445e83351949177e04785ad0c120c0c1f780ad0de2177c379c335117632b446245df811e16b4304830307de1bcc378846908ee0f4448281a50bbd1d0619a88c6815b18242d880ad0de716b4304830307de01fc35086d387062622357c1bd1369182604785b108d211ec1ac831f0c1219c40bf86af02691b060de89c08d5f08940ea81bd11bd182603f87948b63016403f8023048a265c0478a1308f611a42d88359118e0cd436945b182fe19c40e281348b5b008c03f808f0b22163c23d846906a615a42d686af0de602b435485b10aaa0fbc17d88e68bbf139c2ca85930c5a1d2c07e85df0c12143c36045b1943216c4155829d09ce1bde02982008de71abc2d6807f004615a423d808f08d20d4c2c8858f0de61aa436986f70e77091c2ab46f7804611ec047846906a601fc2b485ad0d5e1bcc35486d30b1e164423884190aa91b4e23b846907a216542c98a1914061c6427388310bbe20bc24980fd0da51bce23d808f08d20d4c2c8858f08e2166c20c85550d7311ec234835313c6343435c46af80b2008c1228a190b5a01fc2b4847b011e11a41a9847707a21abc35487190e761ae427380fd04861d0235cc46908e2106423b83d113c627e438c86f312951abe23b846907a211ec047835302fe332c4f187191a1a1cea2d6c07f004615a423d808f08d20d4c2c8858f14262774122855507de02b465d88c08ad3023c2c8858f1322261c4cb832b09d315541f782fa89cf1bdc2c9858f0d5d008e047847b08d20a9414e854109d2008c2d684e70ad2196c1268135026605fc1ac82ff0d720ac423b82af05560a7402982010112040407481a5001204823a5c5930b1e004441f84910fdd139e03f847b08ee0abc155898b132a15cc00884e109ce263a2d6c54108d21d2c23d808f06a6008c03f85ad0ad202b435486a50b3102b6155829d02fe19c405680368e9715a42748541054a0a74394c05704991b7e0a781328d6323141de88a88d531a4419588b88c5f16442c788330f76151441a45ad8b26163c23d8477131626544c385730656004441f849105ce1fba011c4e90a8201fc047847b08d20a9414e89910ad216b432d824d026a05fc1ac8303071601fc047899109d215a42d68541054a0a7432d824d026a05fc099846908f60d6417f86b90562034c46089bd128208c401180530d51008e33c87bb004618ba32dc08f08f611a43b980c306b116b604789bd142215042c9858f08e211a4152829d13ba015c20e824d1282117c11887d70cb61f4a2cdc2ab053a19c436f82008ad30164274c59b0ad21504047847b08e211a42d684e90d621a5c394813502fe0d643a783028e5315a435886970a820a9414e86ea8d6315a42cd84e90b5a11dc23483d1011e11ec39b813502fe0d64394858f106a0cd445e81a50d611cde2348541011e11ec11280c306b20c0c1f7854f0e5315cc4628665866a0b22061c17f0ce2030c07f44e988ee11a41e8807f055e0aac4c589950d42)))) (q (q (ReplayFast.packedGroup 6 0x159e2c485668bc717e42f445bf8bf216fa2eac6190ba9178631085ea88c317ec23045dd8be611822edc5f108c117662f78460852b178414a40c781ae031a064c0d70191032e06b80ca8093039402440c181c603022e9c4db0e65012e072804a81ab037c06a40d181be034227ac59509e913ce2ca84f289e3165427844ef8b2a13ba044c0e3011115be2c8856e8a7f164c29f45838b1e160a29ec5930a7914ee2c9853a819f037c06740d381be034a2e3c4371a0102e613680b88b83008c4ce42cd89b20b3426f859b85aa12622b4c4b705ee153e26f831f09b1139e14a846119da178a213c49d0823137c26c43c985a60ea618f818f861a0bda03fc07f182a16d40b381e5185630945698c93044a063c184c51d070615c41f7855c831f0e9c1d9808b183d01fe03f8c1b182e063c4aa8957025204b409c813b01f607a40ee82950bb2178c31085e50ba617ec11a83f907060e0417c83b10752109c184846085630a5411a8ccf0bb1063e0b3816502c2306460e8acf031e0e0c1fc8be5056207ac0278bc28563255c4aa851d0a3614cc158436197ca03345e142b18ae20fbc1fa855d0af2089430f812b0c4204ec14cc5d90529063e1d383b30116304a03fc07f031d089e14a85e50bc5063e0f28c3101f6059c56b815f03ca324c112822d17d6063c1f7804f17960edc28e85710ab9063e1c182fb076e0c7c0668bca80ff01fc0f28c93031e07ee09280fa832b010400d418f992608940f28c8907de15742b8851901f2124c25a81718abe156a086c4df09ad02de5e2808f809e2f9a045c35105a501fe0f28c93044e08a40dc80fb02c203e44b5896d041a0a542ee860f0b820432030c18f05320652011c023090a257c03f80b70b1e022c2c88555081e05c423d808f08d20d4c1228c97053a01841e482b104ba091c0688529074e196a09ec48512e502de05b813d004502de045807f00c2023c23d846903f602dc0f6868706b20e2c18141fb811602dc0f68023090a11ec047846906a601841d381fb0cb625ca0fdc2a5053a0d7c29480a3049902de03f808b00b2325a045c07f004616442c7808b0aaa0fbc2078481016e271464489ca816f01fc029807f0116104c2c785910aaa103c2a08569048a11ec047846906a60fbc23b82ab053a0f5c100867108221aa427388c519762782045c023011e07ec045807f05560a7437b802306c201fc234847b011e02dc1ac84850902022c241830300a60e2c2cd854f12ee15cc27380050b560cd42b088c28b37284c4de87450da50d8604582ab053a0d842cd82008b8b0a9415582af053a17322cdc05300fd1046234847b06b22844460869109cd0d86045846908f6023c05b835900fe11dc152829d00a6015c35283d7049a0d8435484e70b350d8650987450a9102de05b807f05560a74338808b0ded02de011808f016e07ee4e689d513a615cc002848109061ce44e540b780fe023c23d8469055e0a9414e81fb011602dc1ac81930ee602ea05bc08b03f601fc152829d06c202dc3b982ff0606093409a813302be0a7415581ff00a6327401880e7002603143688573114902de14e808b03f601fc01182a50b8a104417e824d026a04cc01582b108e20abc15280b700321214240815c8b8b01fc04582a5053a1ca41b0808b00fe014c14e82ab03fe039c2a489c30cc2265a1b0c08b03f601fc04782a5053a0d84208824d0d5616b60af813486c3023c045836114260a7415581ff00fe0a94394854886c31e244c841fb8d4a07ea115c6210b8d07ee03f805708f6023c2348353011607ec115829d055607fc03f8477054a09342cd836100a60f5a2cdca1913c20cac2cc436189ce0cac4f1898703ca1522115c29d055607fc4e089b106561e820fdc29d055607fc047899114261e244de8549044a324c508408b80b201fe2c9858f08ee11a403f82450116148429183d303f61daa045c8e3011e11ec234836102e2166c1ac830307de1bcc03f824501160754115860104b916a611285568457270465289b48117166c234829d05620d8403f847b011e0d64181841501a608ac23b83d100460b2434b808b022e04022cdc07f048a08ac338835f03aa089402f83ef0d8232b4357436188d201fc2c8858f08e20d8439d841886c3017c03f408b856211dc155808b00f908ae23b846907a201fc122808f08f60aac14e81ff045627344d789d3130a079463780c50f160d4c2738ca70982143c356422b845601fc0278c6f0d422624276805e845708ac03f8245053a0aac0ff847708d20f4404785950d2e039c062878f06c21d644c88995131213046524361848a16442c78559044a091c63781bd130508ae03f8541011e16442c785690e76192203fc02300fe04f6242895e80ff164c03f858f027a179c234807f0b26163c23b836082e3023c47d413d80fe02b43b540c3995e018203fc08f08f611c423482ab053a01fc1ac80c302e204f4181841b009e08041158a130a9f270c50c88c7066a182a115c08f08d211ec1ac830307de1bc423b83d105560a7410086970e6e18bc19a88b5118a16a4454413d88d211ec047835908ee0f44155829d027a1aa41158a190d721b5c273422b811e04f4354847108d2105c23d835908ee0f44152829d0c6a1664375869682e311a423d808f00fe0d64115808f027a176c2e2413d88e211a420b847707a2) (q (ReplayFast.packedGroup 6 0xb9451140c78be209e407d833103ca07a40ee82350bae17542df8623018e15e4012851701ba162c67c421587660e9c1e4830d01b70be41fc80b681930bec1fc827880d315a409d813902ce059436e84a303d601a4035851d0a3617c406d8215089203242c385bf0529128e2b486dd02ce057c09d81390946150415882c90be20c7c02a8ac1150200cc0208a3c89471b740b3815f0be2128c5e28ad117ce063c18f80cc89470ea416784a309b11b760b3815f074e0ecc1e48a8b15a2063c18f8c8114911abe26e83e30afe0f521b0c309044a04aa158c2c90be20c7c196836102be03ec09681e503d207744ab8955056107ee0fd81bc86c313742b8851d03ca0d82332c6650591189629b8ce90c490d861b08ace84f300a407d82fb04f207940f583f5046a031c2df85d68d57059c07d460b83d2077427345078a0e182c604862b86fe0adc163462785e60e0a305c27b05be0ea416746038baa33e2283c27b076630241d382d105bf0b94522427b897e12a41c984bf09520bc41bc854100fe023c2f8825180aa2c3a047c3a707660f2416f830d05f20fe404741b7811a150424581d90a5e13940db825083b31ef463141b78276146c28b81d50b0e09ec2bc81030202188c315815f020a1754096849b046a12b40ec81b7044e14145064251825212dc128815f0922189c081441187662e120b8c12b097208940b842738cb60c3417c82f707ea0fc418f82cf05aa122c12886a10a5e2ee2128c4e5198604a409584b70972057c13984e304a203fc082849f0a5e14c42998a0d09cd08a632481cb08221a1c0af81290452141c29786870312122c1868b870db22af2283c51b0c160754082810084531a1c0af812d025204ec09c81890be21aa41bc850d09161a842c5852f0a6214cc283894315960c3417c82f707ea0fc418f83250d56139c028822917f1141e35483790d5d10461d9865b0dba122c18682f905ee0fe41bd831f17fe104429781370a0e180c51f46dd8cb60edc1d986dc8de3044c07746dd809e2bfa36cc32d05ed19263248ba88d73157c25c464983961ae436c86d7076617c434381890c911b660e586b90c6a122c35c868706fe06240c7839718c20cb45794635809e18d236bcbfb0dab0c34362c3f905f108fe11f86c48d73196c35c46d382be04a2368c37100951b1612082b28d8301545b846b98be22c7435483790a1a1abe1d4804f0d551ab62f885fb180d1aae16982cf07c613dc1ea857f09a91aa60bc8669821e03fa301c1130be7072407741cb83962ce216fc3b3076e2f120e5cb35039617cc301868702be0624096863d03aa09c408081050c1614cc2988101020a04ec09c83830b160fd41f88669093a0b6c16f895b09cd19a62c586688c17145c24d857109be12bc30584d48d0f040c07f81d50a3a15c426e84d70cc30da433046038396180a332c31f0a3a15c426e45f3966a072c2f885f3027204ec332815f031204b411286871582249c49486a10a6214cc18682f705f20cc419283ef07e21574273857104e21472350c51b03aa0404082849f09360b54257860b059d1a1e343869180aa2cb2343c225027604e4114838307ea0fc41c183ef03120c240ea81d9020204142ae815f0ae2134c28b82cf0b1614c416a849d0cd3138c27380d701ba00944564665820603fc0ea851d0ae2137426b833d0cc306c467d45f3825604a4112815f0be5072e1d983b70cb62f140e5815f025a013c5f3822d00a2304a0e5c3b30cb615a409d813912b60edc5e2895d020603fc0ea81f3020a304c08681b9037a14bc299822919f2338c0e545698252057c18685688cb70e9c1e445f38be6040c2e1c5710b85043628c849b0ae20432301c12b025208940af86028c930b241968ac68c07180c081463587660edc5ed4629874e326230fc3f90ba20b3a30cc3ef0ab517e60c480fe8a9f04a417b84b702be153a2b5c56b0ab5104609484b702be1042289c10502be03fa1c9cb4d16962ca41c9851306fe17c42fc45fb872e0dfa289c3b3061a0be41fc851317e513962728139096d17e6245839717ed144e1d3848b05a20b4c16a831f05f60bdc1fc837b0c322fda1c9c08d072617ec1c98513009e2f440f3851b0a5e122c62643938a2602342a0804f0c6a187c5a2830d05f20bdc1fa83f106420dfc24586490a5e0e4c28d85170b0e09ec2bc85f90bee18a230fc513009e18d4245830d05ee0c7c324852f0c3e194616a82ce8c93015461d463587060dfc1f786348c7b0894184463589160c3417b831f0c5e079c1cb8bd28c5f06f428e82250ae2156426a855f09be12ca313c1d50a3518862af85588c3f145c24c857109be1352289c3b70a26013c5e84513876e144c02780551799144e1db83b3074e187c0de812d0a26057c0278bcf07520b3230fc3b7044a013c2458bd30a5e0c3417c83ef06f6140c283855f036e15642b885188c3314bc28184ab0931183e169860b863e0bda304c5010375180e0ea83088bff15c428b45fb987201545fa45f99302015449645f38aba13741f785d08be30fe41c145b987de05c206cc0d90b7102be06c80ae887f036421f427784ee340a216c0230bfd095612a842c8bdf036466345eb80461e022f4c0230d89179e35680108bcb086467545378b1614da059c0d9016515de2c385768af3161c2bc45358b1614d2041c0db0105) (ReplayFast.packedGroup 6 0x1abe67d84d88ccb1abc35083f10cc91a86254868701fe041435046af8d5e063c1968ae886c3057c54d818f063e0d8407f811314a109f662e818f063e0cb413e8aec8d5f2a7c52a818f063e3202350c18f063e0afc213466595222b640c7831f040d0fc6196818e86c330fc0b382b115c50b1e09b812a856332045284207990229320dbc207036e0ac41d985f10f7a3012158c6d517f906de103815f09520d840db839302ce0fc416382c9063e19940668037017a0ac416d8bde8ccb0b6c57843f195ca063c18f80cd006e2f7405e82b0836f01a42548649061a0be41fa83f1036d0d862088207895208a41c9815f040e0d8433285f10bfe0b1c164831f05b62a146408a408ccb0ecc36a85ff9506063c18f8c81147d0d862ff8665058e0b241b0831f006e033405e82b100aa0b6c5eb46658bfe01540c7831f006e033405e836105622f522ffc3b3076e063c18f80cd1476320453f4207895208a41c98167040e141c1d982c70be20b6c56345078daa2b0a103c4a904520e4c0b3850715620b1c164832905b6081a1b0c1e5016e0d82103c54109ca17ec103450782ce0ecc55844e583ca015457042b1876e0ac2230c1eb0a390b361d982c6806b01cc01a41b386d20b3a039c48500d100d60af8073006a06cc623816715da063c18f827d94b2320455041b380e600d44f78c6513da0c340af810303aa03fc082854105f20bdc2728441063e0b3c16982d5074e127c283851d0a6604ec13e8ce70af100d60af80690952143424581b302ce00d45748aef031e14bc18f82cd09ba0e9c2ff41b380d2122c254830d031e0c7c16782d309b2137416a83a709be15c415d85170d0e12cc27d8c4880e712a40d9807304e701a425482730c9106ce254822900e70e4c0b3815f08c201cc186818f063e0be41fc8ac914863204543407380d212a4286848b006a0c340c7831f059e0be416a83f905760e5c565403586a20b3c16984d909ba0f8c27b83730afe0bbc0d881b307aa001c039803488c3059c0af80690a1a0c340c7831f059e0b5415d839708c22aec0198a33008229da230c48b157a0d4406682cf0d5e0b4a13cc1b109ed089e1a882cf09ee136203fc2bb06fe0b541d382d080d3089c034807f061a0bdc195827885bf0bdc25784cc84f3015c029805904f1089e33282df00d201fc094812d027204ec112830d07520bdc17c831f065e0c8c1f783c7059e0b4c16182d5074e1634260851d0a2e0754138820b0202089c08b8a3903ce0164523422792d60aec113842107b61182332c2df02be040c0ea807f0c5f0c3417b8625863e131c2e1c2d3074e147216fc06900fe0c3417b831f0c4a0ea42e18c0d05be0b3a312c2f706660c7c0af8169159a2a246408a448b87015c0298059042a170a1dfcccd182d01fe59c807f00d214341df805700a601640c7831f04f20cb431280ff0206137410c8581040109e613c8bc48c4b057c0c48acf025a08b4560427997ce09e4609462185b62cd2086c52f02190efe03f80690a1a188424183bf1445188603f80690952015c02c818f063e0b4c1d3868702be2c3c596861d845a04b2305c05716ea08b459045db8aba1554132856e8a7b09ac2b743bf85ca045c16782d101fe04041df84d1094e087610e853c8a27014c58243dd863e0cf416582fb05de0fbc1f4838c80d301a459943ad85a60b4418f82d505ee12bc24c410d81fe040c08281d50219081e07d80f902ca147428d83dd0af2084c3124203840e0a5c101407f96722ca40c7807f06420eb418682f907de11040b881390276144c16c81e903ba079402b805912ae25545f283f309cd144e28983bd00ae014c02c85c280ff0eb4594807f0bb607ac0298bc48bb7015c02c8be71906304a1d6cb2900fe01a46198c21151a0b640c7832112c6259c18682f90882153c2ed8139027607ac3058bc707e6013c5f442d985b20eb416345db865a2b5418f80fb02be320452545c3977e2f0c2dfc1e51905144e07d815f0cc910262af85710aa910060f381bc84f3079c641407f96522ce4186818f05f20fbc18f806909520b4c1d3807f00b22cb40f2862e80ff0c7c16782f10a82292c1728ccd00fd072e1b382e707d20f8c1c6408f8802102423f40698396023c18682f906fe0e5c1c883f1031e0cac18f80690a2609e45974513831e0c8c197832b0a82144c4ad895d1846176c2708d1b0945144e0c7831f059e0b542898b34839701a425481cb011e0dfc1cb858789062cea2acc3a70c1d144e27083a90a26127229bc52f0d41141e17c8129025612e41f7815f044a157c08185c30ab1077e270849c81b70fe41c04069861a077c2a08069167205a406d85f105f20bdc094812d07de04e409d822505861634260851d03ca07a40ee8235199e233c14c40db874e183c06d42b183d601aa0efc0690a82303c4a6894f061a063c197832305620be45e083f1076e0dfc1c883970bba17dc674861d09461384260851d0a2e077c29b44a3896e12cc09d856681b705a417b832b042a036a1d4c4e109960be409684b30ae20fbc1128620858712cc265855f0ae21562158c2f907f2013c5f0429586560b0a13dc2f7098a12da063c167018e32e20fdc60b01f502de0f281fa80d309ec2838069016e08560f580fa816f08542b4813b027215042f88295016e0ac402a8051177d0a561d48279859e))) (q (ReplayFast.packedGroup 6 0x5c409682df044a0c7c16983a70c4e0be41d483ef05861634260851d0a2e09c41058055046a26dc301417181ea007c25f8069095214340af812501fe040c088810f09e20154027820104820a2c18682f7098e13143ee4161819a058400f8069091603d406482df06560c341d486350bf631820b0c0cd003e12fc28680f5019204b416f8225063e0b4c1d3838306120fbc0ea855d0206115414785828193057c09280c881eb007c094830d04f5033606680f5003e05a409482df065601a40b0830d07521b5a0b0c16902520b7c18f848b05a60e9c356838305e60ea207ac6d51621033607a801f02c205a4066801f02520b7c195830d00aa0ea462840cd803e05a409482df063e04b4112807305a60b3c1d383e3019a13b42ae40cd874e12fc286857108aa160c265851d07aa0a3c27080cd09c9058600f817100d2007c0c7831f09160b3c16a86c109c2126402a852f187503d600f806902c207640b4827d025203d40e48c8c83b3007c0b8c18f06562d120b0c01f02e204140b0801f00d2122c0c7831f05a60b3c1d382d506fe077c1cb8c4a82e301a4254850d0916063c18f82d3059e0e9c1f1838307de0bcc0b8804f026e0f54077846308aa14f42aa416585aa0b420b0c16901e904362b38d1b19f101ce199816d00870b7c09440358c96040200fc01f006a010c096815f00e601645ba4073880201cc064c64b020501ce0298c9317a1010e00f803500b2182a00fc069090a007c01a8043025204b40b08069025204b411280c9027604e4245830d031e0be418f83ef088215742ad85710abe12cc26f858d09c6136402b805300b204340b280fb00e607945ec40c9826e14bc06483ef05f212bc258849b06c208a20b0c225027604e4034848b061a063c17c831f07de11042ae855b0abe12cc26f858d09c613640868057019201640b0818902ca0cb455e416598a608b45ff416197ee08b461d40c98a5e0322086c57103ba0b4c1678271074e0b5428b82bb0a6614c4297842111fa139a064c55d0ab615c42af85170a060e9c05bc38f0719010e00f8035025a016402b8b1d045a2dc200fc0350086007c0b0816502be01a4254812309160c340c7854f05f20c7c09b813b07de110426c84df0966162421180b700ae032205bc31f09b2137c08280b70936127429985310a5e0b6c1ad89cf09cd007e02c80690916057c254812303b20c340c7854f05f20c7c09b83ef09ba13642c084df0966157c2ad805704920a8412f826319f603bc1b78377020a007c24e82db021907a608980fe821b2a740868a8e83b301a4254830d031e153c18f813709b20b3c05b84f701de0a8415381d0808700d4021815f00d212a40918569026e0c340c782f9063e0fbc26e84d90b02137c259855f0ab6015c06481b119f60dbc1bb805902460924131801f152e16fc54240c98abe156c0af84dd0b0203bc12f80590491010e01a806902be122c064850d008603fc081811100b2063c18f84dd0b021bda021c4a918822a4c0c7832d063e010c56d40c989520324625830d031e0c7c26e84d905a60b3c2b884df074e0b542598517036f13ec15d40c981fe1a1c08980b7074e0f7416840b789b209e41674073877a118201ac069016e01cc01a848518c900d603980b7006a01a4094812d026e08940db8c47061a0be41f785a7019106de0348073016e00d4094812d044a04dc18682f914b20fbc08980c981de122c0e4855b18d2157c114407380e6032401a85a700d202dc0648035025a0894094813b027204dc25480ef036e122c0e4830d031e0be41f784410ab6157c135856f0966107c2c6835d03b208a44f98c5f05b207ea0ecc58d13ca0e2462d860505b217da0dbc069091604ec09c81370952143407782070ae215fc186818f05f20c7c1f7844105a60b3c2ad83a707c60b542af826b0ade145c28e83d5057612cc20f858b041607a40f2805107b60d744d984e6819301a424280b7006a01a40db81291692044c0648a55031e2944350832d03122872064c48b14aa032452d41b7816e00d40348129025a04dc11284a901de122c0e481b70d5203fc0808189030e075410b81d9040e15c40ee85190a5e2bbc1f88c5e840f15742ab84350a7907762b884d30b8507664f389e9061a0acc17c826b0c3106de6218c490a5e0c3428285b905f1032629b852f074e0eb2063c93b12720aca05bc035019201cc0db8129016e04b45c2813b0272150432d85f1061a0be417b83ef07ea0cdc10a80c6836f01a424284a907261924139812d170a01a4208848b0c7a0754080810505b60764297849e819301a424280c9036e00d405bc3b30a8203dc094812d059a0b242f880fb027204ec05b832903d207ac0ee8235199e175431185790a2e162c24b8299123201444db40f583ca03d2064c1b7006a01a410380c9025204b409b8225061a0be41f785a701de07242ad855f170e0e5c2844361820a17ca064c035036e1504094812d027204ec064813b061a0bdc17c831f07de0fd41fc82d3074e0cde11285410aba156c2b8855f0a3a12cc0f481e506ba08d419b85e30bad09f60f281b8819304b406480fb063e07ac16983a7018d08a62978504840f122c03441b780d212142548229072501161038a90806b01a4242803502be01a40db827d06c219940b3818f156a0c7c5168c8114e1010e01980450086) (q (ReplayFast.packedGroup 6 0xddc167831f05320eb2114c157091208a21d6c15711cd09ce13989a6872716442c787ad10061514400437780460ddc1be8385890e26a21bec1570252121c4ef412982c6057c2ca8591025204b409b85470b3a12f21bbc02302ae16542c7837713c226ac14c831f09aa326a1bbc16302be164c2c8858f0a5e20244058545025a008c15782ab054a0a7446d436f93fa0b6c4e643638b2a163c157829d031a062c1a584d4851f0a9414e828e866f280c3b689e905160dfc2c9858f074e148434e428f84ba1ad41244157891216542c88157066e12f20abc28f0902008c0b182af054a055c0fd831f06c217042f582c486c304dc369435b82260ad2147c48906b60a3c2ca8591029e0c5425e435d817e00a21adc48902c60b1c157829d03220d140fd828e866f0c5414742c78b2a163c1a184d485630804080420582c616542c8858f097a04bc2ab416382c605c6243848912e9058e2408163040a12241638cff0b22163c15782ab054a0a744b98953066e25dc4b7852f02e20ac41a288af02da04b430682250aae173219bc1630912164c2c78c850a4225a4197c3a70bf50c6e23b8471070a0e7a179c39706f9081610282c7858e0bb60a78130858f122414740c18556003403880c0851f0abc15582a5053a25e2102c58f0b2208142ab855508e211a414780a908310a3e176858f0b2208142aa83ef051e0abc15582a5053a104c4c382c712f90bb62c78591040a15542ab847108d20a9408180a90832016466c4205840a0b7e244897a858f16542c882fb05f2136c10442c3825a136c17d428f99fe323a102ccff040a323a104c209025109c62a3812c840b09c402a820484fb15cc2a0847108d209f414784c10b321df46428416851f16542c8863284fb136c261879a840b08142a085950b220a9414e824f04ae09f42a385430fb6130c392427d8b2215ec261828f0e41082609b8208840b1504138829d054a345413885930b1e09f4102852300b2015402882de840b09f413882c3040a07cc163805505bf11c42a08469082e11dc1ea85bb0b1e1ba43eb8233129224ec1db8908858f01641384205858609f42a0847108d20aac14e8205058e05a433a84ea858f058c13e898705be261c2a0858f08e211a420b898907ee1f5c0278233125d0b0e13e82710a82058c2388469190a07d420b84eb09b605a414c898684fb09f44d4848b12a509f613884f90a82163c23b847100b2015435d839f0dd209f442342718a8209c4161827307760bcc08142c384e2267c0b185930b1e321429089a1074e1e42147c4c3051d09c62a082a5053a092c1768271058e1692138c9c113c208bc161827085db14342b982f30206031417680e685e70aac14e820105db014c2a082a5053a092c2c7847108d2105c02781990dd21f5a16fc3c7063e0a62138c27105310b1e0ea82c705b333bc4d842c782c616942c785930a420e9c0ea8c850f2233bc4da42c389b60a62158c1710b2a164c2c786c8853316542c882f705f60c142a382c709790a3e2a28742851727a41cb89fe84fb240c13dc39711dd09e638f82718b2a163c138872684170abc15582a5053a32fc105897c84e726b42b989aa84e313043914235940615cc50041638902058a105c16d02d222c2104c3050979070616285c082e3136c2ca85930b1e1d1c260874c82c711ec67f846902c60d4c23b82e7046a05c40e081dd93b20b6c4e241c1846a11dc23d82e719fe11a40b1835302e217ac15a85950b22077418284bd026e082464081c10251077623b847b05ce33fc234816306a608d40b885eb056a16442c781dd0482082c64081c104d716a409641c188ee11ec1738cff08d2058c1a9823502e217ac0b681c105b622f2105c23508f633fc234816306a6082a120c9d505b6280a0eec47708f60b9c67f846902c60d4c11a8171056a165423881dd038218c419988b719020c6400784c10e61070623b847b05ce33fc234816306a608d44e481c102e217ac15a802302da10b445b81130481077623b847b05ce33fc234816306a608d40b885eb056a008c19582db0c620d8c0ee816d022622f4120cc81045108d667f88fa845316542c8847b08e20abc152831a82c733fc2408163091207ec4b9820b88ee11ec17381710413227416d889883f70c5417f41dd81fe10b20e0c68309b618b20b8c5950b1e0bb426d872b09821cba0b1c46908f633fc1ac81630912225c18a808082c7008c23d847705ce33fc24480ff12a225bc4b9895302d21a0a040c2af055604840208019010200ba0b0c1ab09e5042614680d281eb138425b40cd8a22126a034c52f093501160348485003e01a4066804502120c3407a83a9025204b46018137045a315c52a81130202070407740f5831e0cac18f807302be03d457182b115350426022801f019a1504046830d02c2063c197831f061a0be4078807302be058c26284c70966108c1ff85ed0bc204fc30a84a302e214bc28c849b041204220b8cae9153e320452a4045803e0334039830d031e0c7c022816187522e6a022c15f02d2011456c40f599aa1892066c0cd02c2007c03980f5061a0bdc17c832b07f2141c36b85ff02be0ea207ac0f5003e05c416f831f05a60e9c2f8830d07522c720b8c15f020607543174161819a05840b8801f061a0bdc19581d980aa2daa0b8c08d003e150407a81390276) (ReplayFast.packedGroup 6 0x17141c9897687770e14135805308d20a743b980d1020e000423d8471055e0b7c011819100620bfc18e804110fd097612e87ae875b26b4139873d13510e4e37083ef06050e16083876d06f2284c13c837d84520c66160897285bf0c0c1c582d28583000450285930b22122c2428a0f0b2e27f213cc973000228142c8847b08ee122c2428a0f05ce0dbc2b087b284d7194c13c425d8f5213043da4257800e1294004421182b2005a0d2c4bf08f611c423482f106a60694195895f19be0c3410841a5897e0bc423d846906a61384247800109f216542c98591107a20ec27e875b034a18b4075848c8453284464289f0842300042ca85910b821ddc4e68823101e158426d83a91a19083e2ca8591095e12c440242098b2a16443f184ad0fc9073e07f89868383143c160417183ce146a038c0710111058e23d846918f605fc1ab412982260032060c2af02460a740c685951326283c18681690e6102be07b898e800300041d64079845e04b2000c001015e05c2000c48909020abc155807918f60474094800105aa21f406082d082af264c6378a16828316442c784e8815f04a40e0831f028101e60948079091211ec0e0815708d20d5c0b1817f09020abc155811d00020b540b181c108f6055c23483570056002c43e40798252000416a816305a202bc0e0847b02ae11a41ab802b09020abc155807900e2073c00484890241081616a85930b2216bc24a84910ddd02be244812900020b540b182d10556120415782050242073c2c8858f015e08242aa820d8152155a104c1290556120415782050242070418f81570d4a0a640a08208815f04a4057820d03da321402d420d85560a741bb82008413268c01e89ac840b04a40b1800105aa070423d815708d20d5c01584770556022400441c18ca20002094c48100020b540b18477055e0aac14e802309120ad41148129020e06440208009006201b404441298902000416a815702c611ec23482af05560d540158129023a002a094c15708f611a41a985fd06a900062408001091225ba02fc5950b261fd436184930fe500060ab80010252008c642858f0b2614841d388e70346017c244896907060fdc48341a3804632142388469082e1e9420c419f81fa148a094c0010252067c32585a4833f00042c9858f0a4604a40da80010dda09740cc8163053a067c02785e4833f04a400086ed04ba067c01e82de833f000409486ed04ba055c2388469082e015c12b4129800204a414c815702c616442c782af053a15541f7819f03da068c0c68413020e17444c3419f855e0aac152829d033e2662094c00102ae058c15782ab054a0a7412e8205038206340f689b1025226620e0c00104ba08140e0815702c6164c2c7847108d2041c10480af190a03f40f68417136a14944d883f705960e4a104c1070002097410281c1091e055c0b1847b08d20abc155835503121c2a102c16302be164c2c789c303da19cc4cb41c184ba055c352803c834707b405780ac8283058c0af85950b22082417b400180020504483419f82c6057c2c8858f04d505061d6858f0b22155c112816302be050409681718912254a0a1c053121d05062c785910aaa0fbc2ce82048003000409181710a82123c0ab816308f611dc17380af0d4a0a6401e80fd0a9205040ab819f02860f720cfc1570b2616442a385430fbe050e288812913c105060ab854100021a940918299077604a41be852f13c100f61fa803c815f058c2ca858f055e0a740c68141031500f60a185470dcd00060e0848902e21504247815702c616542c8847b08ee11c4155829d0d4a00f409784bd090e0c3c17783190156005c02080030eca000437380af0486013c10080c50202039a057c541054a0a7412680590dd102ae23882a5013e3412000c5950b2616442c28017000600040558543033e1bbc3b3871b10de199c34981a304a60834048827f015d067e2c88211033e193c31d86a7084a0964107419f8b2a164424982130ec61914331825307be10940cf42118b2a164434d84930e2d02ae2ca80ab070a084438884930d310e162ca859110ce124c372421184b60e1432686a30c7210bc107c211041d0e1624982130cba1904217820f87be067a055c5950b261644432886b0dc61a2432f87130c861d7c0d1827f04b2083c2f7403d82ae150435281c10912123c0b182af05561b7c68883c7015600f41c283f5023a31b463d854914222774288845f07b90fd62ca85930b220fd42a385430fb61f7c24986bc87eb16442bd83dd09261b942a286b687bb164c2c8886b0a8a1f4a1c2c1570ae627844a483fd0af6130417d403d807a0e141dd43c780460aac14e8765013a05fc01681ff05a6152403b80e6870b163c0558093046e25120e0c171135607041c243bb8b26163c43685470fc10dde23b846900b201441ea4299854a0a7468a824a8383055c0b185950b1e11ec234852f053215cc4d384d5063e07040c483550596055c4cf82fb07de150c1fb8503016e26820e0c31f055e0a740e042998a5e058c2ca858f055e0a7428c849f03aa04140e784d5063e04040e0c18b06a207020e7c2af053a04040c6417185320abc15582a5053a236c0b884f90a82055c0b185950b2616442c7847108d20aac1528489194614bc404880b0a8a1de43d8841d025e090c25e81cf060a1d4c28082ba8533))))) (q (q (q (ReplayFast.packedGroup 6 0x163c2388469054a0a7405e841b0aae1d6411282490046031c066848512b212140de81d512d20e0c1c083a7072e055c08084a505a1033606681bd0376075406a89f7131227a44fa810109c2041403440d58b2a164c2c883830702035427080110a2a285465484ff10dd03564ff8a011952145400240cd938226d44dc89bf0706138429783a702ca1262063c483018e27044da89b9070613841d3801105a2143c2cd40c78b2616440de81bb03aa0724285838f070227dc4c489e90202138408280cd002102f605c83ef00c61ad44fc8a1907060edc027892481730fbc03185930b1e14841d38091070627e2048c5930b1e148c29083a707de018c2c8847708d20a742ab87590d6a089404883d301a202e412281ed06c624bc4868ca111620d1401b40b988d20a7406882af05560a9414781fd017202f41c188bb1942031a05ec3450a5102e61c189168123168c0488023051d024e00088f68123164c2c781f70a45018e00088f700ae018c0e684e1039602e43b682a5053a093c11480d50126130c05e892b09c202f40488975090625ba048c2a50b2211c42b081970122341432b40bd890a04b44d140938eda018c05c81cd09c208a406a829d054a093c0e580bd020e00042c782af000a12ac2568561001e1bfc17e815902b600542458093128909760b6812c84531db405c825c839b072c03180b9020e1db4152829d00ae093c0e682fd04ba004400085950b26164423d8477055e0a943ed87d90f6e12c437d815901d2122c24280ed0ea213f450b89ff0ae61a7c50a8c8505cd07363b6829d01720a9402b824f002216542c8847100b2066468287db0fa219542a180911295072e0298469053a072c0e68273045202e43b680570b2a164434782a5053a093c4a585450cf909ce0e58063097e015c13a8485125507360e580b900c612fc0298469053a0734114c05701a107360088005095a00042c782af054a19ac0ac848500ae09d20e5c0b900a61db42c78469054a0a7404680d1049e072c12e868083971db414e80b9054a0234127805308d2034403185950396097433e41cb853a023423480d10986138406a85a1053a0a94127859104ba268c33f84830ac226a206aca03090a25ea05cc063020e0c7c029876d0b2a164c234829d004632141a280d50396015c0e689251432252c05f80b904e61a34288850f00d502e63b680630046321408383450396014c0e6892500ae252c05f8001141611a414e80d50b1e004400285cb095a003c33582fd01720b7c04941cd8046018c642805300020734504857300b216aa0e6c10700460d1402b876d00c632140e5805308d20a7406a858f045215cc0088005095615840e6800f1242251417e80bf0d16151c16f86808453041c011834500ae1db40318c850396014c234829d01aa0c7c2ca85911246252405f8229142a1584002868f04e7130c0144229804632142458977039b018c241848b0ae60044270896e8397000445f88c7118a15cc008800509c2158445e84831185018e0838229058209e403181cd00020abc1528273039605641c241cb820e018c0e6876d05620d141a58a131282269c11981ca85631214245876d053a018c0e682a5049e08a400085930b2222fc46382b111860b742b087de845309e4083822900c60734029876d06f2000415782a505d20c641be8363070a056407480590b26163c155829d02020e2c678438588e20a94682801c86fb0a74152824f004216542c7847b09ae33d41be8a1286330ba411483ef00c607340298023058e247c650894085d3018c0e6876d0562008c1638a13128208c402c89bc8563018c0e6876d04b909e611483ef00c60734029876d04f20ac412e88911942224a158c279004208a41f78063039a014c01182c7123e250405f82b1044a026a158c023190a0b1c0298001055e0aac152829d026604d40ae819301d201641584279820e09e4160c023058e0d14460427980c60734083876d04e609e41a5888a84f30a9414e824f1426269c5088445063109ce2c9858f04520e2c29042298602018e02b810705fa014c3b685950b22163c23d8469054a0a7406882290046093c031827904e6008467a815f025a26b4498890f017e0b0213cc5950b1e06640f6836309ae11144d3427380c61db411481cb0b26163c29181d50046041c1a5859f06c607b40de88b483970a741528023049e09e450940638eda0a7415282290046093c029846901a2041c17e800108f611dc23882af05560f5c1c68059040206640448d05074a0c74241848b0396056400b827305d2018c3d582b5048201042dd86b1116d0ba648f834b115109ce23b846907ae0a74068890b053a0a94011824f00c61eac05f8241126a25241de85ba80c719e433780630c6d08a60298469053a034408382fd0eda0a941638345123e250446080bf045209cc50985910b1e04cc4d38445058319ec33f85430d0108a6163876d14260de41148001055e0a9416f82e902b2269c22282c085d31dc44b942df854a0a7413941078eda0a9414e8773020e09ce02c824c820f1dcc3b6810704ba0b7c011426b800226944d38273075a004424184e11345097602c8198820f014c234829d0ee60344083876d000216542c9858f08f611dc23882af070a09ac1dd8123032200c418182ff063a01041c5852105a60ba412e82b5090a) (q (ReplayFast.packedGroup 6 0x283c4fe83970ac2212c42784930db501362388005054a0abc000815908ee018c245839f01d2121404c80690b2a163c23d82bd05ce013426b8a0f13fa0dbc1cb805e809b11dc23d8005054a0abc0008159090a0af4173809906020c14074848b00c611a41b180c707a201342b08a1513fe0ecc2e7404d800a04dc25c400580c616542c78005009a0b1c26a84d70046170418f8363018e17a416440918b22163c0488554809b01a447d4005800a0b1c0348099009a32442fd8a0e809b01a400282c70246026403185930b1e11ec23b8471055e0a741d3852114220b4c1688345118206444b9848b090a0e7c50789fd05de0e5c29781e90c361cfa002c12300d2018c2ca858f000a273426b8363018e013434b85950b1e01a44e684d70246018c1b180c713a602642c9847708e20a9414e895f09161214027839f13a2272449a8051072e14bc12489af045a1f1a026c099000a16542c78069139a135c0af8591025a08944af8557091627544e8854705e50016091809900d2018c2ca85930b1e013426b80050a4202b414783a7137a16c4509400580d216542c7804d09ae018c002847708d20f4430b80b912e611ec23b848505ce0dbc38140b9800228142ca847b08ee12b44b9848505ce0dbc3fc404d800a048c04c80630002165423d847708e20d8c06386d3009a05541d984ad12ee122c24282e7073e322c34e82db0fe5013603480010b2a163c026878314090136234847700c6048c1b180c707a2026423d8471009a25dc245848505ce0e7c6458a0105b61fc2026c0050da612b42ca846908ee018c0918363018e0f442c785e701fa1e0c03482ab054a25cc245804d01dd001603480630b2a163c00280cb0172135a065c1230b220a9414e80cb015a0a3c4de824b142608bc37e40cb8b2211dc23483d10c2e1c3a05cc6d3000b048c0348063000216542c985910b1e11ec23b8471000a02e4245848505ce0e7c4fe89fb05161fdc26b8139109e212c16b82b506c60e2408980f10c0e1b6c09f810a817301a42ca858f12de120c05c84d712e502e6238847700c60e7c09180990002164423483630172281c1cb80c707a2055442140c78b26163c23b8469033502e60af847108ee018c1cf809900d216542c8858f12e625d426a8397109612bc40a82fd0aaa211413885c4800b048c2ca858f091e02e406584d509ae0c7c1b180cd091e11ec23b82e705b600142c985910b1e202424986c701fa148c063877a819b048c1b1848f0132018c23d847708e2122c1cf82e7019a0356247835b0409033600285930b22163c40487f70382124c645819f0d8d032e04c806900c6164423d847708e225cc245839f05ce283c1b783970fed02e62478069000216542c8858f08f611dc06584d70e9228144b980b909660b9c216820e8197123c091847b08ee0d8c05c80cb01fa0b9c2d740cb8b22164c2ca886f000a163c291879f018f14444bb40b9891e16542c8847b08ee0b9c402835b0b5d0266031806913e20b1c4e3858f0b2a135418f8969090a1cd44f4406980c6024c034809902ca026404980630172138408389e88173026403180b913ea16542c8847708e20e7c13d884a8173018c0ad80998126026427080b909660c14063830107de030a063c0b900d2024c04c84e1002215cc03185950b2211dc23880c7073e322c42540c7812602642708069002215cc06640b980d2024c04c84e1002215cc2b080b9019a285205cc4e10022150c061409980d2024c05c848301321584481409980d200142b980b9090a25dc05c848500d2018c2c9858f0a420e9c2d88099015a256204cc0690b1e164c29083a70b62148c0ea80b90906026409b80cb137e07b406a80c701f5032e2c78593065e1482063c15f0ba60d14098820a817301a404980630b26163c06384f90ac202e42b98a010a42148c1d381d50b6226e40f680ad1316327c07d88bd068a174a063c0bd13fd026603480930132031c0348093013200142b080ca8133018c04980690132055c4f484e1096a05962b089f502b7122c4b4415780c60264083c48512d103564c584831325026604c80d500d2024c0618543097103562c78593013214841d3830509da0c0204cc0690126026406a8573019a28542b08cbd1402138425a40d5802212ac0024099813215cc0028561018e032e241848512e9031e00884e1017202f6245896e8173004400284e10f45026607a8a010972120c2b08a1480d3024c03185910b1e01a42aa80b9143202644bd40b98b1e1644034855500c6164c29083a712f6163c2c8855513f2122c2fd8a1680d302f4034409993f216542c9847708e2122c242839f142e280c1cb84e10a5e2122034c0c701720fbc04980630b22163c23884690836155c3ac824500d226844c48225025a057c35f4069844a0354034848b12a60e0c09683b702be242c4a881f3020501a611284bf020e055c04c893d04ea251411b80690932041416a85910b261654437838319520e9c3b081bf0c7d02661c1812d070204ac04d8099076e0ec40b6816b085604ec06585bd198a02ca0abc5950b2616444d489a309c214bc008886f19521d840348499070606fc28a879c820f1214659897481ab25244d580cd142a32f450084e10022026c04c8381025609fc2248395027615dc67980b2819b122c4bb40c781720fbc04980630b22) (ReplayFast.packedGroup 6 0xbbc00180e90196006a011c2a5055e000401181590022017c15584a50242000c065801b112d008e008805f05560abc252811d0086008c02640278002009c4f14023804600142c8858f054a0a74098813302c6015c02c82d3019a0932026c0110556017c15784a50046010c08e8005009a07b4098816306ee0b4a026c0110556017c15784a50046010c08e80050b2616442c7847708d20a9414e81310266058c07e82d30a4602441ea85550dd5010e02f8011094a000424682ab055e048400180cb0b26164423b8471054a1594682805700aa0e840d0401180be0014008804301d22582021c005000200444ed89dd00be041423d847108d2010c2428cdf13b2138444d849d03ba031c4414043800a2584008c011090a25cc0088485054a0abc000807102b2013423d800508e20c5c241830d00d20b3c4ba830d090a0a94157800102b211ec0028471062e010c23d800508d20d5c2388001062e003c24282a5055e056444b8063098612b437a802b003501a623d846906a601a41ec40718022001402f810508f611a401182cf06ae01c4098817f0262057c24280f712a101c623d800508d20044242805f00460b3c1ab82d1055e0aac0388081023501c600082a5055e057423b82ab00e1020608b848510f9018e23d800508e2000418b848509060aac15281d3018101360008011090a25c2021c00f0b2a1c1c26082f680230004008848b12e200442458973009a1384021404d817a0042021c011091611ec002847100020c5c026830d0085013602f8005000211ec23482af054a0564026802306ae0b3a026c001054a0abc0ae8159055604740bf80808087017c15782ab023a0484002859508f611a414e80d5112e06541ab819107b2136c398401180be0014000847b08e2010c66f80eb002227f44fd89ff061a02b400780c1013202e2008c05f008603ac23d800508e2337c07480010022018c502830d0182030c248804c8187164c2c88827095a1c22031c01100be010c23d800508e2337c07481050002030c03180ed113d018e00085930b1e127c2978a090a420e9c14a89cb190a018a076c00108f611a416d89cb110e031e167819506ad030e008805f008603ac23d800508e2337c270830d018316542c985911046208427e8754802311ec00284710086337c02f80010b2a16445038a0f111213841868113002203d44118209018217ac16780c3063e031a021c05f055e0aac08e81210002001423d8469054a25c44b9897512de0694167831f06ae010c4a980d501da0572021c00112e20abc15582a5053a010c17b815f060a02044bc40ed800a11ec23b846905560b3c168835700e30104038800881ab001401182cf02c604c2066c0910aa9032e002800108f611c418b40b9817208d2063c141142d030e2b98543142a321406189f48127163c2c88557044a15541f782c2812300142c8858f08e211a41c586a5041a106202fc05f055e0aac152829d11a901a64b0832b12bd017e02f809280c717ec4f5405f800a1214245805f00d22764270806313b2277c2ca85930b2211ec23b847110de16bc29782e713c232144eb839f072e212a031c00508f611c466f848b13be12144ec84e100c6226c2ca85930b22163c258856113c615542ab822501221c540a4899f024e057c0b481ce8123001424289d90916277c2ca85930b1e14bc27e84fb13c2148418d875d01da1c32031c5950b26018c41086cb09f6125c15d406988f600142388cdf090a122c02f85950b2616442c7809113fe0c3400780ad013228042b98a030aaa02e4411882100d2143c18d88188173163c2c8855507de130417a40ad800a12142fa82f68133163c2c98521074e12142458c8513d20a2c1bf4091861a1384008847b000a11c466f8485091616542c9858f0b0a018c41086cb0426125c3f1809110ee026440983db085202b450a85350a421844635880f088e0c8c2fb40ad842615cc2ba80f504b606740864099871e0aea048c5950b2606dc410405f800a00042c985910b1e11ec23889dd140a04f44fe805f142214844b9848b19be283c18680630ac2284c2aa855703460c6c1128069134e12b409540698b2a164c41084fb1025018e2ca85930b22208c3678493104d017e09e89fd0002281400289dd0b2a164c2c8847b08e20c5c18689730916283c29788270d9a208425684950e120aec07685010ead01361048700800b01a40268023058e25cc002804d00460b1c034809114260004502809900c611dc238848b090a0e7c0564005809a008c163806900be0012048c04d00460b1c00280690b22163c2aa85570eb204bc4c880ff00bf03a44b9404d800a02640348063000216442c7847708e20abc152829d02b2122c24280e9073e013405c85550aae1ad404883ef0492017c6598a0e80bf11ec23b8469058e0b9c1e883370f32173a026c0690132001415282af00020564245848501d211c423b8063073e017c2ca858f08f611a42a0804d015a106c16384d509ae0b9c18f8363018e0f4402786970b9e0b244e4405f800211ec23b8a05140e27ec163839705ce272c16d805e817311ec23b8a13142e280c163839705ce090402f404d88e2001415282af0002056423b806309160e7c0748485013201a42ca858f08f6013405682c709ae0b9c4e889c906c60e5c2b080d500bd02b62ca85930b22))) (q (ReplayFast.packedGroup 6 0xdac1ac424f8ae2152a125c57d0a4508fe18181c1047e05320b0c21d05ca068408b833901fe04040b080b9094d09161a1813e848715f40a642418352064a106c20d081e0c0c0e0823f88b20d6205ec0bd003508f621884390601051e11e814715dd08f61cb8ab4846f0cec18882fe846b014c5524127826e049a114c2db0599088e1d3837e843b0b941684217876a1ef2109c30d0576063c15f862a842306f407d82250b59082e2be820c829b07fc1058300820f0534083420f8626024a106c40f018607fc105c3130bb508260fd848c82ef0fbc0fe4147872e2af208dc14702ee04c2024c1130091035e0a4811a804f035c013414b888609da076c0ed020504460ba866880f70a2403d40b987ca02e2087c10102060444087814a840b088c04441ff862a0c020fec305060107de07280e1002d054e0a9809283e70ab415180e101ca08420cfc19f15ed07b61cb8b3a83bb05b4266407b80f6074e22b80d0839f060c09a41cd86660bea0e5c2d106ce0b4a0e3c3e707d60e320e0c30106ca0c0a0dfc09f003906de2be84d480130394071800881bf039406f80308367039406f8345006106c615480e5055a038c0038009094a04720d2c5610971068e18a84bd0aa60c020d0c2e5059d067e55480bf161d0676006800707c60dd4049419b866a1cd20ccc3fb0701054e1f483e105a105460a88153012106160c2802f0512040a0cac34505fd063627b81b319f505ae16782d307c60bba0b2c3b506fd058e21e8d0482b705240994049800e012409440d38522117406941598de2085c01d4157877a01aa0a5c17d012105161b480d5026205140a58cfa82ab13540a1c4dd028306ac67d413f85fe04f618182cf05a604be22580aa824f057c098411b9982007407783710226012a075c0eb06bd043609a82610261042e0ba81b101fd02ae1f180aa820f08f409940ed826a03ae07f8131050208640d68261012103a607280e30226001a073c0e501be05fc01740d586d213440d584f4819b0dcc27740cb88a6024a063c57d0a41031626b84dd0cc203fa061c40f0601029e1428451014e0342060c041032a02f600c826d1a0902e628f821c815f04c41418132811f00a4314806a8003000404740ad800208fa055c0010745027600083868133000467e4093800211fa048c001056502061178233162901c613481d100aa3412034c0870045018e07a81370262017e0af8cf6809b0fbc021c31f060500f618f82c48077044c0804027889209fc672402380820022008c2470265003e1db837e800b0bd418f8caf05a500062ca85930b1e0aac14e8005001e135426b831f02be008c00889e10a46009c1a885a311722454000899f18f607f402a835d126d000601180050b1e1644000855713c600444f08027001e165426a83510b26148c0ea84d7055e0a74091818b03da0b62013c005004600444f085950b1e003c26b815f09aa11ec23483550bfa1a544c34011804e0014011800f0b1e16540088c7b133e1644000855713c6135c0af812d0466015449b4027800a008c007858f0b2a004463d899f0b2200042ab89e309ae057c03c89b080230014011800f0b1e165426b815f130e00442da89b0802300140118987001e163c2ca85910002155c4f184d702be11c42348059082e03dc082803d01f627640ea8483090a0c3c0e34001800a008c0008011133e163c1128595001e191c26b40018046001423d847100020c5c44d82990b2a163c00784d7025e009a008c123048e0042013c0ab0039008e2c78595001e135418f82f700020c3447b40118b1e16442ab82250aaa0fbc007800508e211a415782ab054a0a746378419002224c44be85fd116632840a1401188e2163c2c88555000a11a420c8c6f0aae08941f78595001e135c63d8183125e22c465080531219003e00285930b1e11ec23b82ab053a017c0828011094a032c011848b01d203ac1778003022600ec00d8043009a04cc11282430152018c02781fd0a42039c2e480c5004e08d40de800f137d013600880cb00be008c23b84a508f60bbc00180e90036001444d800500860044065805f004603a423b84a508f60bbc001801b114211c4234841d022603ac2458105114a0134000859113f627fc49e8561061a0ff440e404d800216540078a07128a138418683fd1035003e007830d0002227a007c001001e030427084c3015d010e01d805f00221294011847708f60bbc08980050b22163c23884690aaa155c122824703460894687841900a6260c07381bc8077008c02f84770022129423d82ef022600142c8858f055e0aac152829d007615542ab80a918de261c4c8809312f900ee2c78593002211dc23d805f094a008c173804d05961484002846906ae010c1778113055e0a740c68003055600bc14c86a5013a07fc01d804f01ce1524452403b800a0044065805f004603a42c7859308ee11ec25282e7009a0b2c29082ef0006044c157829d031a010c135846906ae00bc04e86a50b92009c000803b046a03440cc80530ac60b0a026c47708f6004402f84a500460b9c16982ef02260134031c5930b1e11dc23482ab053a015c027805507aa07f4291404d88ee11ec008805f094a008c17382d300860bbc08982af053a063400280010b22163c152803b0122155412788a104fa2292021c02300be11dc00884a508f6) (q (ReplayFast.packedGroup 6 0x3dc52640d7835e052402581f102b6098c6608131001a027400480af0152010451640a9998206a40a4819304ce035c0ac813303a1012e00681af0292056c0fb8131015e02a411d809f06060704660802b0352012c0c9815901210036006811b035e05240ad81f7026202bc0f8818302c608e40e18263012203bc08c826682c70524098815f03ee04840b1815a8363169c0774163844a00245b78009029a2d22061c009174100360048b33023605240ad81f7026202bc054823b013e060c048830304ce046418f80ef0442003416a82c4814b120418a81fb029e1b7c17680d502c50276245809d00b206ba04ec0a5090e122c0d8801500ae030c0f981f904322aa404e8a228187029424581b1002a015c0fc8219155201d40618a228433122c0cd8b3883f3120c2458b348363122c0d7c0091665005615e830105fe059400a84070042096a08ec5390a4102761898053053a0c0c1a4809c8187014c14e830306920c4c24581b1013b083c1ce838d07ce0272052c48b01862aa40b2834b060602940fc80090916047452540a58012122c24182bd01862aa41a581af02ca0c0c10c8057009e105405280a91822305c08e8bc7186e0b6c175822f19de1ef40328676843330bc02b81f980a60a6451140c38186122c0048b3300ae014c2458b2b165a2c3c57b822d037a078c594812d019204aa061c1f90042122c0048b2d11a22c3c599812100a62ca457b819f03c616dc59f80c3081e0c0c1a3806b041e0e9c1ce838c817704840c0810d053602ea0fcc00900ae07d62458b3283e30c4c1398300835f08dc1a5828e821f05240fb8055038a08e40d0810f0481053607b81050be606ea090c26f0302040c10c80fe814f029c1814099835e0482034c1f50075006e1178196802f2c2c0288b76801301a417f831106260c14181801b04da00242458485029a0b6c0f882db0916122455e8bb301322ee40ef80f5020a04dc0778a350b8e010400b4099891605fc0468098829b0c0c1f78cb3175501a63c3801b04da0024245848517562c144788ab7072e0d241c083ef06020c1410782bb05aa01a4517401b84da00242458485003601445828b0b05b60e5c03bc2c5063e0a0417f401b80ee0bfc1888313060a0c0c00d82db04da00240a681f1872e0aea0a6c48b02fe023404c819b177102662458489090a0de40aa844f083615f41148bba80ef1e1c00d404789a6053200dc009091612145d5839700360076157830280370024242848b04da2eac1cb831f05920ecc1d38077033202340108379057a016c4788baf145e2eb4158848b0afa33240a681f103f20bf420181510036007402380991a0909b61da862a843f0e5c5d5400980120c041f7821f03da0e0210fc00909062cd416d803d05fd039e116812a8013039c15e8009051a008413681ed054a066459f821f074e0ecc59e82ab056308fc157c3ef07010aae063857d0942053417e84d4854b2bdc151c04f161d09b61da821f81ce17ec59d417f9616013c591417b80ba3382073c4830c423344073414183ce10040358225012a0c245f840e781ce0c441898315007a120c1bc830302aa113c0bd8541059a05020bdc41b009e2bda0a0cb3d05222cfa075cb1f009e2c1a073c4830c420af40048b3901bf0cd41624077960a013c58e407581ce05fc075867080130594554825714460104004830301be00c40d58451053a083c03b807500d20b541f68527059a2cf2004c483007a0d2418f82d505b6002410780690bbe2f2208ec04109060c44189831506960c0c06f8c81054606ac0a0818902f6083c14e841b09aa01a4043855107d20fb4003850b043e0472053c1cf0306029c01b412181fe040c10c812084af038c51141c7945a014c50f41659552288c02080158142006c00c826d0029038e0718057009e2cbc59981ed02ca2bda0d5c2fd014a00c2050c30101420062071c1ab155201b6020827900da0a3402d825701c60a741818349038e083a14ec2fd053101b60208279051a095c071806d010e00c41a4820e84f30104180829d01810816141846308ce1194060802305ce120418b40238082008a016c27908b60344142802d0269008e0118205001509e6020802f03060a9413c80c0854b118c23783528547114422780370282135214ec43700310a66020828308a200c204ec09d00450a560af8c808523121c24181438afa050c0db428f890e120c0c1811b0d5d0a3618a848c85170e5c5c34289830604c20d5cccd03562cba141c04119020a2401841ab8356120c1414289851a0342141c05115ee085c59a4281860a0aea0d5cb2f03da05940d5427f830632020d5c05115ed00566828015086e0c020d0c017003610ec68240b98342045c07f8101017206aa13ec20f01260ce417f427b95d60c34573427986ca0c5a13bc30305fe112c219841a84eb0d041074267802e1b4400e413384ce097c0994273886e0072138c13304e2098c18b801c84e304cc131801d06e2005a137c10d0302046c081813505020242107c311041d02f618882ff06d602f2065c38b07820c0418980ca84d714bc0b8426384c634120b1c4bd003a09940b140cb860607040654269812207bc08a810084c3135425d8554843711440674089843602220d5c2cb03560b2c253836909a213ca0d5c1ab094d026613780990aad04360c0810c84b7) (ReplayFast.packedGroup 6 0xc3405b848b03360b6c3de82f9031e1b641d383ef07f20c7c19582bb071e0e345168b9f14e209fc0a3419b816e12140218077011a12a40cd805314e62c145178149005a04c455b815f065a0d720cdc04300ee02dc242848b02fe2e6a0c9c48b090a2eaa0bfc155175502de0218077061a05fc16d87bd05f20e9c1f783f9057602dc599417f80ee010c04684a907e2040c0aa8b3300a6288c554802d14c905561cb80da8207161c59a407780122d6c0048a6f01be01dc0a4813102be1214004807501962acc5c981a3171d037e0048b3080ef0524098815f02b60894004814d168d00b600482bd0059010e03b8a63008601dc06f830d01be2c4c0a4815b0262089436c815f029a04aa06fc009163101de02b807714e2010c02b804f00ee040c03780de8207122c242819317560b6c6688b0a81bf00245374077808601dc081830d00de015c5ae814902b61b64098822501be0552081c05700122e3402784850012040a099c149037e056a081cb01042e2e3a03bc0570086122c2428009172a0c3403b819f0292056c36c8131044a04cc06fc15f029901de5d582db19a205fa021cb0f00ae010c0048b31166601be1cb82128087010c02b82a5042e065a021c0570012066c03b8213185a120c613402d805a0812004c06f00b20024535806f00a6015c0048103090a298450d8a7314c60b6c0218a69045a06f405d81e314cd010e004806f00ae298c06f81e30b6e29f4162840f0085037e0048a670142032c06f8a768357210454a401b863e006a0d2cc11181601d456a406f801201bc53841a3866a33da0cfcc110916313a0cdc19b186a1214633419b8916120c617419783ea2e820c9caa309162a320b2cb0300a22dba0b1cb03009e2c6a0aeca7100a629820abcc4500ea2baa0aacb5d156a01d45a4414f801a016458a413395de312403a8c4e82572a9c58980751621049e1f7857d0ab9047e1cb8016822f2d5c557807516850446535805114c101de0f68483166901be0378485020501be081848b0012035c53982db00ed01265338a1b00ea0444089804900de0402086c3fb0462065a081c00914c903de59480751551038e1cb8bb281af0e5c53c40cb8302030e66981308143297c03a8a6681032d2c03a8ab680db2af403a8b50807b0e5c5b24039957e01d45aa40158302043409880ff035a0572006cb6f00aa2c6a004c0150012015c0298059001a2abc5968a27090a021c3c38b70801b002402c805300ae00540068afd162a2d5c59680bf090a2dc416d82c5063e0c0c1f7840f16f6020404d40098072005400481af156a2dbc516848500a201540438787173500e600a800d00122ccc5b78b5d09121214028805516062c6c5cd82db00561ef411983bd174a066c1628ba3173e0c7c11b81428037086c1814015801a005400d803900ae014c036809d05b600f40298057058a0c7c18182ff07de103c18282bb014208bc304854c81432afc0438a36807b014c02b8aad007a289204ec48516be2c7411680d280db00e4029805700360054242809d157a2eac51a82db007b00f4043403980360054242800d007201b405080cb05b6002455a8b1b145a08b413c81bd01860c1415d812d037613fc079849e819712140048b9a814300245cd8ab5145a0b6c02080a10356010c16240c3969202ec516408785320c0a00dc015090a122404e808700ae014c06180cb003608b406980d7143e02ec65c8af881af08b4015c2db005616342c5849881a712145828a2f0176184c5a5401b963e2bd458e82db0f7a0ef4592819b058a2c8418f820b06062c9c1f7801a8197030c043805300ae008400a8485091200345b08b5f15f62c4c05f80cb16d208c42b085b708021ef40ea8b67074e093c29540cb801a014c57d809d057a0834207824316ce0ef40f3806a8187021c0298057002a1214006809d16ca2c8c1168b0b120200ac5d54087802a1214244800d0072021c03640bb822600d2043c021036a00244758b9b173a28b416d87bd074e066c1628b9f063e08dc0aa830305fe113c1f7820f00362e9420a805b1636034c043822d0c9601f2036c00916b900e604e80c2805702fc16d87bd075e0b1404b809b02560c9c12c843e802b027415e8257001a06bc0298a2316562bdc00a8013165100560068b2b00ae2c3c116809d00a62bdc46881bd0802075459e81010206032c08b852b04120a3426980148027059c685400d801a01640298057013a004c0a4815b026207c4131815f198200e401580bb162a2bf40368aae817705240f8805702b6098c09880af00b200ac05480bb198200e40af822501ae2aac685823481af014c02b814d16222be4036c0bf004900ae0a4813103e2015c0ad8263198206a4057848500b201d4020802b0606103c126829f0266047c0774013801a02740098015060a015c052805900a60af45118b3b166e2bdc5878b3901c601b405f8335041a2cfc0148127034903560f182108027016459680130042015c02980d515ee2c3c0cf81e30b6e2cfc10581571679035605d8b2880272aa400982888177016402980570242060405d829b0552040c105820080272aa40b2834b0306004c019404b89020c540fd81ff029e1b7c17681bf089a03540f881a308350036004800d035e012c0a481f10262057c0ad80af04c6330406b810f038601d402080ef020a)))) (q (q (ReplayFast.packedGroup 6 0x2e2c1db83ef0327090c5c4404781be011c242800917022e1451481fb007604dc07a4047803a037c04b84f906f201740da800900b62d645368a2903d202ec1178b8b082a011c181401d81be025c27c84a906f2007407280e1032606d402e805b013e035453341938952037c00e80e1012e0e5c27c805d01ca12140da837900b6064c04f888d14ee04fc0bbc31f02ed027e0a4815b015e027c098419391e20724539401d803a064a0bbc06302ee0e020c9c00901aa2d1200ec0df090a025c1cb80cb00ea00740048b8103822e1206fc0df012f025c245819317290726076814902b602bc04fc09f0151064e24581d3032607245dc80e50409083e0b68adc840b2d440678abc839323fc122419383a6122c242816b1772064c0fd80f5026e28d401dc03b0de207540e481b882d70d0c122847d01d205aa072c345036604fa070c343048a0bfc239847d01c20394660831c83f70c1415c82af0601074e2458009170d025e0da80968383074c1c083ef0381037e25484f9091a123c10581fb01be12a40048b2f16562ca408e81e30cb22ce206fc48d00122cbc08e80de83f707ec0fec0d5165107ee25480f1091a002459780d901bf0584511409786f2017404b80de820b08b430940cf83c6327a037c4e1063e0d0467b80cf00de057c34280ff056e04140ef41f3845a039c064812c83c3033c03782b90d09075e1a1824505a611f4235847904ee0a441ea41d3863e0d64031844d03f9054e09f813d81da017e18f805e82730d440e7808b030600dc14281d2823b0d0c12282ff08e611f40f9831c814f0d2c05340df841a2cc4254848f091a0de402e8009023a2f9c06f8bed09c204e41f78383074e0edc16882d317de0b5418f8499099214b42b88520827313841818301063e0d141828ac100c607745f1411d80122cbc46882451672138409c83ef080a10341c183a7076e0b4c0e58b3d063e024c2648571023904e6270830306020c7c1a2830500c62aa40ee8b2a81bf0d0c12280df05a611ac23c850d07a9037e1a1824505a611f44a3814304ed01be11e8152805706541a2813c801304e4015813b00de0154028813901be122c0158009038b2c0400b815515e901be09c802b027604e406f848b091200ac0048b6d16e601bc00b40c188da11d418b80c0827309b406f8489005604e40ddcb7300b22e7209cc1bb061a09b402e8009057a04e402c80550db20bdc55a831f10820814516413983760c34136805d005604e404686d905ee0c7c0158009057a2abc5358205144d06ee136802b001205ce5b680591719059636a8b948277059402c813a81bf05cc0288af702e6037c66641ad8afa33240e2855c81bf085c06f81ad166a120c0aa8b3a835b09440b9c02b165904ee0b2805315f904e60068057162904865b680551631042e608822d01ce04b40de80c90431036659488d1002902de2be855d0aaa09942b7824919b211b414b853f049502ce57d805316b9027657c80531691026e2898b9a812f023402d40799692015c5884065968e01d4559402d821613c200ac121002900ae015802d00ca002403c848903f202dc075407984020e5c598838107f20a92032c02b033d00b603c82db005600b4004809d091206b41168b910f7a06f41dc83af03c60194073812d03760b1404b809b04a603241908425131a036204ec05d00f20b6c0048cd1035e07ec5984079805601e42448485174d01e60158b3509022cda015c02d0952027411680b3091e0b6c01584f9091a039c0dd8137039203bc082849d093e12bc27f82ba805700ac00481bf00f2034e100848b1616014c0cb40b3805a0274116802b001208341058155040212145cd805301a50276015800902c601dc03cc30d05f218ac1bd8212805700b4254809d091e0b6c03c822d03ae13e424687bd037a07840f1806501ce04b40dd802b012e026c09b813b0272072421280ef016604142d981df045605ca0ebc02d00f208b404e8009037e0c343de82f9037a0fcc0eb80650376095404b41bf9662122c5ca4079813a0b6c107802d0012010c18682f70db20c7c1948321033632243de83ef074e0ebc15d838f07360e344748a7111da28b455a85d9190217840af807907fd066e0cb80571646122c587409d80ba00240df808d0416066c04e421983c6302a0cdc485144629940cd818e813b01740168123013a2cd20dfc20f042212140df4211963a015c5cd420f876a1ef4004820b00de083610684850b0d083659a848b1755082e5988209890a2e3a0facb8d00a62c02021cb8d00ae2c62016c02d0912010c0fa820195ee014c59941f580ba00b42448481166a0b6c0048b3103ea02340fdca2314ca0b140cdc009057a0c7c19682051551010e0168487091207d459d8155005a122406f402d83ea010c0cd80b7166e12145d382db005a07e65ce8053160d00b60048b9100ba023453a8a3116c200b466e8ab8816f055405b419b8086066a05bc009016e30a20fac043035a12242408b3505b60a9466881bf961e06be02b8b32835b2cdc2428ba705b603ac66881a3973a015c58f419f833612242438b3a83372ecc2458b3682c7066c0b1805315e9066e046805702c502de0048489172101de58c804f1601010e0218077061a02dc0cd84850d8a0c345af82db0f7a0be41d383ef05760e3c1c68b5c83372cac05bc04300ee) (q (ReplayFast.packedGroup 6 0x44046805b015600ac0a58127028200f436a8b5b001e2e5c0458b9306fe0e9c1698a2b063e01a467b8169168d022e111808a807b00d4245800500c20044015803c824f0174002803500c2004405f802b01560de4046805b091600f4093815516b6003c5cb8a2b00d22d1c0b3837f074e32640144127806a122c0028061002200ac01e8087172900f61cb81648057018401a848b007a01fc1bc8397028e23fc015403d806a122c03080ab0952011c242807f072e00f410f88ff177204560b68cf7063e04fa055c37900ba001401a80610022023402d848b090a02ac0a58127028204e40b7839702aa2e4c1bf8199074e2e6408a82d282df00d4245800500c20044055816482832acc0aa8abc824f00d402e800500c200440558379011a016c01081410172049c0438a6e829705fc1054127815600d4002806100220e5c093414180ba001401a8061002202ac1bc808d00b6049c1cb8155001e06641c0837f172e2e641f783a70359049e245816481570de402e8005006a0184008808d00b612a407280e10172297c02e8035090a01841bc848b000a0044046805b01ca12a407080b9015629cc0078a7714f6223450d8069027e299c090c31f021f05bc67b40b98292056c09880af021d02ae1cb821f11fe2ee409f831f19ee057c0b780ed16a10046245801100aa2c8c1cb80b901560316589848b16460e5c2428b1d0952011c59084e107020fbc181831f068a077455340b98916004402a8b23072e02ac053c8cb090a2c74122813f02ee2c82008c48b16ee2c5446e83970022013455780a70157021c09040a7868a065418182d3059e1034055404d96ae122c5bb8397090a2dc425480a716da011c5ba816d0702013467b401189162ddc1cb8b1501722abc072838102420fbc1fb830d00222dea05cc48b16ee237401080a716da091404f8a6a814f0e5c043c30d0425018601a848b090a001402e800903b201845c3839702aa02e45c08b7d014e2d640078b89018a2ac4043831f06962e1467b8169168a01a45144087801229b40438a28814f00240028061006a122c5c3815501722df42428b81072e01740628ab1014e2e141c0819907de2e2c181811580be332a062c0c5001200d4010800500c2122c5c3815516fa0e5c1c0819907de2e2c11f8a6c818b00240028061006a122c5c3815516fa0e5c1c0837f03320fbc1db8b8b032629b205cc009000a2daa01ac035061a02e402a86c5161d02e60028b2c8147022c1a883cb050501860ec8b168037138402e8021017e018467b801b0cd902660b68cf6806b028c2548097006a2cc4595811d1672138404c40ad8382102c201827c813323440728aa9027e0c7c0ee4035812e12a4051848f091a0de402e8035166223440eb80e5027e2ce4554831f19ee23440af816f01da2ca201ac0050d21007605c821c8023091c008855b026e1ae2002c035003a0c340e7800509160de404c8213072e122c02e8a79146a02b45a881e3031e0c7c35580fb052a051a056c48b11fe12a408981e9017604041438225045e2ef40228bbb036607bc0448151000e1bc40d4804119b6081a04cc30d007a084a01ac1cf00122d6400e830d039e001410b848b00122e1c0b88b89006a2d140f1861303a633bc6448225024e2e2a01ac00911c229b45148033822607a4080828703de054401d4005803a0c3404b8209012e028c24781cf00662f8c5408a3d003a0c3410984a900ba063c002831f07ee0dec16982cf02822fc41708bef02860f2c5f6828300e62b02019c0970952028c247848d039e00741868379165623445118099167a06cc0198b2903c6184c677818f000a089459f831f07de0b4c167856b07960b840494033967a0c341098391119e123c01a8aa900662ce427080f5031e00140648323025a052c2654035891e12a401a8073167102660f3804519de2cfa01ac2f911a20fbc1fb8b3f0afa03142ae8179044a02b408a803480670d440c485f904360264019421b86a206242fc803300060b3a0e7c01d061a073c10b80d50436122c186822100da0e5c109422189160c3406f8213072e2d440658bb88437007418681cf042e072606a8009168a032c0e442178916121410b421982be023a10bc0091702087c109c55906fd073e00e830d014603540e7420987f200120e7c4a901ee036406f8b38839301d45c28ab101bf0ccc03140a38952025c10684f9072e12341bf83a7043a288a01bc1cf03060d440518036812f0024597401d81be007404b81b704122d1c5ad81c9172508265ad8a2b03d20d8401d41b7831a03545a3418d94de28ac063c1490075025e00e80df012e0e5c063818d041605c45ad8b47172e078c3098cef070208940938b98831b025c1cb80df003a031c0da837900ba06341bf83a705a20b5415d830500b604cc537418d80122a6461e814903c604a63598130818f121425486a90426063410480cb090a13e402e817116b62e5c51581b3022602ec080822f03de02245cc853f025206dc16580c6842700245be401d803a025c102c39700fd07061818275060106ce1e1818b85c60b4203fc1fb00fd011e2428343048a05ac167829b055a06cc27b818b09b1007600e8009008e07040e9cb85168a2d640e4c1e30cb10706023801d012e0e5c27c8009038105c629783b702e107065a28b5914da078c677837f0702) (ReplayFast.packedGroup 6 0x44c0038100806b00c401a804b00b2015c001800900aa016402b801903e6002a021c059022607a4080828703220a8415381a703a203ba01ac031006a00c402c80570012010c02fcb4500ab2c5c0f98b6a808700c402c80030086235c5a18b47048a2d3c0b6808880871214244805900ae010c0b58055163e2dcc5d8822d04b90156045831f090a05ac02c805516e202645ba4055890a015c0018055042202645904055845a04b405d816d1465010e001804303e605ca01ac09700b2015c5988b2d11a22c3c122822d04ba2ce200ac015006a01542448b4c80ab005402a804b80962aac0728b4680ab015401084a9006a121400a803100ae000c02e8b41168e01e45a588d701c202fc09f8b4f063e0d0419c814500c613840f04055802a012e0048b44806b2ca400ac031002a00d4025848900aa2e440728ab880ab008424584850912016402b8b9116c205ac061817d00aa29d2025c0150062015c5988b37165602945324035802a0024016c09709122e0a00ac03100960054016803480ab052402a815a806b00d424280750196019404088a7157604f4045405b815e01560f88263015100b62428059000600b45ab817316e22374065808b01da017c5ba402d8042121425480570006017402a80bf005a2d6c5af88d902d6022c5b1833909de01ba016c0bf0042122c24284a900ae0174065802d036e022c19c806100b601bc074887880b7016447c8a7700b628ca030c05911e229cc517805b81da052405781f102b21bc403880a880ab121402b804316260844465816b011603b402f8b20802b012c2548b311656234400a813f01da2ce418f815f19ee288c1068b3509f20582025c097006201640048b5916d629b40638a288063000c02a802f00b62d24001804b091200c4019c1bb03e6068a018c30d00c2012c242803300062e6c04f800d011a2ad40348b9f09c228b4001811303d204040af84cd063e0b4c03d8031008206aa04fc48517362ad40348b9f09c203d409b80c9096600ec1d4856114b9012e0918003013e0efa019c0ab009606d4001800d145a02fc0898032809702ac0da804a8157000c0558489016a31640d1822d0176295a05ac0ab00062dbc0398b9f0916122453888eb145a044c0f480bb0202061c112822f174a01145d181ef0afa054410386f08157048c0018c17013f06bc0858be881270ccc67b405b8006016c5a440898c3a01e202dc02f00aa000c002805b036a000c04481730912000c0dd808b063e12140b58003173602645cf408b890a0b4c16782ff027e0f8c1b680e905dd02260da83be80b7000c049800300b6039456f81f3001e2b1202dc00300b60224045809398aa07cc021408b890a12240018b9d00062e6c5cf88eb0229022602d84890246000c0238c550112300411680bb14a50226001808d0085016e0018c1712ca30941228c3302da06bc30e8be8805f00bc02d4037806e04e202dc003169100be017805a80d3121424486a90312089a02dc00316b900be0178075036a000c02d83be805f01d401782f1000601a40d28adf09121214065815704f62ba457680f5026e00ec50e4069800601a4244848501962e745cd8b9f061a037a034c00312ca03b40af818118660ccc0d7835d17d100be001802f169206d4025800316ba000c03a805b819602e4420404b80060efa017c055000601845a484f9000601740178b5d00ea032c02d809f14e100be4b28c11184a2a345258245009600ba030c003032d0156001803d80122dfa017c1610919002e55780e516d9001e0208185005e03f4005800705c60222017c041190200bc1a780d0806b2ab40728b5a8067040407f81d50431009e1e5834f05a5006602180e5154d003e02b8005971a039455a4003807a000c2448035072e009c01a803d02aa00d400c800f00061204244805d00122cbc59a8b29000a2f945548a81147a078c0b88bef01462fb406a865917c50016001848109122cd40048b2f006a0e5c00c805d14462cb45548a6502e22cf40d9802305aa0aec1bf8305074e0014169402b8506115c01840198006122401e8035072e0064013c05501b62c3a00cc00f000612245948b2d01aa004c595400f801e000c01e8035072e036c2448b0e801f01540018481090e122401e800914462cec0f68b2d11a2234c5978b3514ca05c459e8213060a0c2c183800f1656006459c837f074e0eac1698005039a0ccc0b683f70052009c26740198912002459781b30702122446883ef07ee018459f400f81da1b7c0ba823b001d00164688b351552288c532817100820cfc1a78b3d003206cc05a8092800700f400280690006015406d8b1e8007022c242800300d200ac01e8005033e2e9c53a88f514622dcc5b0817104262ed418281b300662d340f18613002633bc1c0837f044a2ae45db83ef074e01042ae855b03960b4c00c843d1a1100ce47a8032800701a4015803d000a022c05580e314ea2c7c518814902b608e40e181a101de000c30f40e3800a00f40158069011605ec055ca7502660c14109408b800a2cda034c005072e067a01ec005007a12245c88005091201a424580e300fd01a6244802a807b00f459840618afa09842aa834d067a15b4049403d800a00d41cb8b3714ca0abc0ff4035800a067a015c00500122e0a007c17d04d10016030803509161214002837900ba))) (q (ReplayFast.packedGroup 6 0x1445964005800a0034151800d009e000400281630912122c0758b23072e003c0628006801f00040028163001a013c2458b23072e122407580a7000d0036000800502c62bdc244848b01d62c2c1cb8007000200140b18af7091608145854007810e01da002c005000e05540008201002605740e38005000212240fc800d016608b405d809d031e06f418f812d18f20b3c0af80f3001e0b54213400d8292056c098822502be00ec0a6809c800f0014000819f061a08240694005800e00341cb807f000a2e442448b30801b00140cf4007800a00040fc8489040100162548007001a039400280150916011c00c8205045a2ee40f98c79041e04b200cc20516c90056254811d01ca2ce4595822d03e604b463c816d1599001600680e5000e12a400080b3000a08b400a804704ba003a00ac001040100360038001037e2cc410581f516b608b40068b47017628aa006c22d072e06f41bf83a701ce04b416880f305aa127425782ba800f12a404681b5001a001c00c8015020613e4511801d16510066072800109160384001804914c1005625488d1165203640a98b38801f2e7c0298b08800f0034000800f000e0814009c09b090a0802003c00f09f2003407284a9011a06d4000848f091a0384001815d072e001c53b400f841a003407284a9011a06d400780130916038400180d700fd004e0098b3911a20912009c4e103f6018c25b831f026e04fc0fb8894801f003407284a9011a06d4000815d0402122c0708002800b08d4002400d966200340c68b46801b00040fa8b31037e0e5c10584a9011a04340038b93160223945158a6f1732052408d810704e204c4057846302be060c084809101f602140ea81e500fa0f3c5cb400786fe0e9c16882d305aa0c7c0ef8cf702be03cc3008134800705240ad805b026100060048001000e2d6400380030012003c0068489000e00245c18013001a12140038009061a07245c04013800e00040048b59000e000c004800f0002035400a400d812e001e0008007165600040098015000e003402b8b2911a22c3c07b80ed030202fc59c815f19ad004e0788007001a01640008b2d03fa2caa003c001000612240038013002a2d340d18b6100ea032c0618ab91762057c05f8cd68027001c244800d00b200045b98b6103c6008c53a4007890a003402b80010006004c00a830d000e006403c82110256032c06f8b208033001c0008013002a122c00d820d16a201b406580c300322ee200dc001002600540068059000e0c34242848b00ba006c04080a1029204c40af801f004e032c01b8aaa803f138417c83ef07fa12cc01c84090995006e0008013002a003402c800700360c34242848b003e2d2c517802514e5007e245805901be009c065801f0c1d009e5a78a3314ee00960a4815b0de2056412f81d0800f0004006801300ba2d045128025155a001c5344025822604040ea81e902be015c0258b128037121402c8b43022e2dc45ab80cb01862dd400cc15f0125004e000800d00ae006c186801901aa078c58982f9037a004c17b401980360c3417884850912003402c80570002000c02e814f16e22d5c5358a27029209c4098846308de057c0128b7509c200642668aaf063e0a0a012c1490262057c242848905f20bdc1fe831f16f608540a18b7880470524094401b8006000400680590036035446c8b5b01ca091455680cf16c5006e242848916e205cc00588dd16ae038409f812116e90066199810e801b000c000802f001a03545ae4013863e025416983a700d5003600183bf16de0004017800310822d740a4815b0262070c0af81b08003000c000800d0012003c0f1803d00ae320c58b400f96fe01645b5400d8002000c006800f035e0414587400f800200340f180030912003c64181a2801f121400d8001001a078c001819b0422184c00981b901f603e4092800f061a12e425b8501092a0aea007c00f0031006e0008105001b000c0068ccd1659003600080f100060174244848b090a06ec006805700b22dc40a78b7714d6289c00d82f1061a009455780c100460b840138b79040614ec29781eb031e1dfc18f8cdf08c60a0a013c05900ae0f1405182d300662dd2012c05902ce02fc014831f05a60e9c1e2806b03d62de200dc14f090a2dc424481bb01e2048c0b9800b008e059c5ba801b09de11bc05e400d8006065c0008003090a12240dd803102e60c34006808d00ba009455a818f05f20c7c1fe82d3004e2a5452780410055009e01380451749009e006808d10822e6c5d18a2d004e028c1418b9f00670c7c0b48cf6804b000c24481bb000200c40b9830d001a059c05f8029004a0be418f8331064a03741f982cf05a60b541d382bb00d6019c1cc81db010600fc05882930bb900c6006808d091206ec24280f10246011c0728b9f156a05b405f8029063e0c0c16782d305fe0334097801b13cd0006004803100ae016402f800100622ca402b8b0f00b207cc596401d803a1232000c003091200040198b4c800312142458035006201640008b5116862d2c1e4801f874e0f141358b528003015401a848509161224018805900ae048c02e81f31196288453180bb000e08bc5538043164e01cc00f8b25078a06cc05b81cb00010156018805900ae017458a8a27022607a4080815f03aa29ac0038aaf009702fc047400780ae) (q (ReplayFast.packedGroup 3 0x1c005805116d6013c58b848b170e0a2c0018b59045a28a405d8b45192604341bf81bd17122e2c1d381d518f233245c240038012002c0028001000e013c58b848b170e05545be805116d623845368a2902b6052405781f10262098c0af8cc10352010400180cb168a043407d8b8b03aa07940838b89012233240428119079a0672005c0090002001457f400795fe014c5bf4005801600040028007091203ac008813a80170014000813b000e122c00b8489011a00340288b7311ba05540058b6d004201341228003022100360468005000204ec003848b023e07144648a6103320dfc50f8b0d074e062c056400795ee) (ReplayFast.packedGroup 0 0x1200140168009000a2cbc0048001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25418 : (runProg 6 (evenMask 217) (s25418,get4 s25418 0) p25418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h57 h73 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s25418 := ⟨⟨⟨⟨⟨⟨Z185,Z5781,Z185,Z185⟩,⟨Z1409,Z6668,Z1409,Z1409⟩,⟨Z2327,Z7461,Z2327,Z2327⟩,Z3829⟩,⟨⟨(R Z590 u4 4),(R Z5996 u4 4),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1599 96),(R (R Z6932 u6 6) u18 18),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u114 (R u113 Z2549 113) 114),Z5267⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6223 u10 10) u74 74),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7180 u10 10) u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2965,Z5464⟩,⟨⟨Z1187,Z6405,Z1187,Z1187⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7259 u10 10) u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3252,Z5679⟩⟩,⟨⟨⟨Z300,Z5811,Z300,Z300⟩,⟨(R u96 Z1451 96),(R (R (R Z6749 u4 4) u10 10) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2349 48),(R Z7532 u18 18),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3881⟩,⟨⟨(R u73 Z651 73),(R Z6088 u6 6),(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R u96 Z1649 96),(R Z7018 u6 6),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u114 Z2665 114),Z5337⟩,⟨⟨Z1041,Z6284,Z1041,Z1041⟩,⟨Z1978,(R (R Z7198 u10 10) u74 74),Z1978,Z1978⟩,(R (R Z3046 u115 115) u121 121),Z5537⟩,⟨⟨(R u32 Z1216 32),Z6468,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7275 u10 10) u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3341,Z5704⟩⟩,⟨⟨⟨Z380,Z5837,Z380,Z380⟩,⟨Z1508,(R Z6787 u4 4),Z1508,Z1508⟩,⟨(R u48 Z2403 48),Z7599,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z5047⟩,⟨⟨Z739,Z6156,Z739,Z739⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7068 u18 18),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,Z2795,Z5374⟩,⟨⟨(R (R Z1120 u6 6) u18 18),Z6336,(R (R Z1120 u6 6) u18 18),(R (R Z1120 u6 6) u18 18)⟩,⟨Z2014,(R (R Z7215 u10 10) u74 74),Z2014,Z2014⟩,Z3105,Z5576⟩,⟨⟨(R u73 Z1283 73),Z6528,(R u73 Z1283 73),(R u73 Z1283 73)⟩,⟨Z2218,(R Z7307 u18 18),Z2218,Z2218⟩,Z3510,Z5729⟩⟩,⟨⟨⟨Z519,Z5861,Z519,Z519⟩,⟨(R u96 Z1547 96),(R (R (R Z6901 u6 6) u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2471 48),Z7784,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5186⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6198 u10 10) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1851,Z7122,Z1851,Z1851⟩,Z2841,Z5407⟩,⟨⟨Z1149,(R Z6372 u18 18),Z1149,Z1149⟩,⟨(R u48 Z2047 48),(R (R Z7233 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3163,Z5647⟩,⟨⟨Z1372,Z6624,Z1372,Z1372⟩,⟨(R u112 Z2269 112),(R Z7398 u18 18),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3618,Z5751⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5786,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),Z6684,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2333,(R Z7492 u18 18),Z2333,Z2333⟩,Z3858⟩,⟨⟨(R Z614 u74 74),(R Z6020 u4 4),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),(R (R Z6946 u6 6) u18 18),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u114 (R u113 Z2555 113) 114),Z5304⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z6236,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨Z1927,(R (R Z7184 u10 10) u74 74),Z1927,Z1927⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5478⟩,⟨⟨Z1193,Z6424,Z1193,Z1193⟩,⟨(R u73 Z2116 73),(R (R Z7263 u10 10) u74 74),(R u73 Z2116 73),(R u73 Z2116 73)⟩,(R u48 (R u32 Z3280 32) 48),Z5686⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5815,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1477,(R (R (R Z6755 u4 4) u10 10) u74 74),Z1477,Z1477⟩,⟨(R u48 Z2360 48),(R Z7541 u18 18),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3885⟩,⟨⟨(R u73 Z663 73),Z6108,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R u96 Z1653 96),(R (R (R Z7039 u10 10) u18 18) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2734,Z5353⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6295 u18 18),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1988,(R (R (R Z7202 u10 10) u18 18) u74 74),Z1988,Z1988⟩,(R Z3050 u115 115),Z5543⟩,⟨⟨(R u96 Z1235 96),Z6484,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2192,(R (R Z7279 u10 10) u74 74),Z2192,Z2192⟩,Z3395,Z5709⟩⟩,⟨⟨⟨Z403,Z5847,Z403,Z403⟩,⟨Z1513,(R (R Z6797 u4 4) u18 18),Z1513,Z1513⟩,⟨(R u48 Z2411 48),Z7615,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z5056⟩,⟨⟨Z748,(R (R Z6170 u10 10) u74 74),Z748,Z748⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7078,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5381⟩,⟨⟨Z1127,Z6344,Z1127,Z1127⟩,⟨Z2018,(R (R Z7220 u10 10) u74 74),Z2018,Z2018⟩,Z3121,Z5582⟩,⟨⟨Z1307,Z6580,Z1307,Z1307⟩,⟨Z2231,(R Z7314 u18 18),Z2231,Z2231⟩,Z3540,Z5738⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5865,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1557 96),(R (R (R Z6905 u6 6) u10 10) u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2475 112),Z7827,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5191⟩,⟨⟨(R u114 Z922 114),(R (R Z6205 u10 10) u74 74),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R Z1866 u98 98),Z7152,(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2864,Z5412⟩,⟨⟨Z1161,(R Z6376 u18 18),Z1161,Z1161⟩,⟨(R u112 Z2064 112),(R (R Z7237 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3184,Z5652⟩,⟨⟨Z1378,Z6632,Z1378,Z1378⟩,⟨(R u112 Z2279 112),(R Z7404 u18 18),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3686,Z5764⟩⟩⟩,⟨⟨⟨⟨Z288,Z5794,Z288,Z288⟩,⟨(R u32 Z1426 32),Z6696,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,(R Z7505 u18 18),Z2339,Z2339⟩,Z3863⟩,⟨⟨Z622,(R Z6040 u6 6),Z622,Z622⟩,⟨(R u96 Z1608 96),(R Z6964 u6 6),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2645,Z5309⟩,⟨⟨Z1017,Z6252,Z1017,Z1017⟩,⟨Z1954,(R (R Z7189 u10 10) u74 74),Z1954,Z1954⟩,Z3006,Z5499⟩,⟨⟨Z1198,Z6436,Z1198,Z1198⟩,⟨(R u34 Z2138 34),(R (R Z7267 u10 10) u74 74),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u112 (R u96 Z3306 96) 112),Z5695⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5825,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1485,(R (R (R Z6759 u4 4) u10 10) u74 74),Z1485,Z1485⟩,⟨(R u112 Z2375 112),(R Z7547 u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4875⟩,⟨⟨(R Z695 u6 6),Z6120,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1657 96),(R (R Z7044 u10 10) u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2754,Z5362⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z6304,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1992,(R (R (R Z7207 u10 10) u18 18) u74 74),Z1992,Z1992⟩,Z3060,Z5555⟩,⟨⟨(R u96 Z1245 96),Z6504,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2201,(R (R Z7283 u10 10) u74 74),Z2201,Z2201⟩,Z3437,Z5714⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z5852,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u32 Z1523 32),(R Z6849 u4 4),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2431 112),Z7699,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z5135⟩,⟨⟨Z773,(R (R (R Z6178 u10 10) u18 18) u74 74),Z773,Z773⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7086 u18 18),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2823,Z5389⟩,⟨⟨Z1133,(R Z6352 u18 18),Z1133,Z1133⟩,⟨Z2022,(R (R Z7224 u10 10) u74 74),Z2022,Z2022⟩,Z3134,Z5604⟩,⟨⟨(R Z1356 u74 74),Z6592,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2236,Z7328,Z2236,Z2236⟩,Z3579,Z5743⟩⟩,⟨⟨⟨(R u73 Z542 73),Z5870,(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u32 Z1573 32),(R (R (R Z6910 u6 6) u10 10) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2479 112),Z5252⟩,⟨⟨Z936,(R (R Z6210 u10 10) u74 74),Z936,Z936⟩,⟨Z1871,Z7159,Z1871,Z1871⟩,Z2888,Z5416⟩,⟨⟨Z1172,(R Z6384 u18 18),Z1172,Z1172⟩,⟨(R u112 Z2071 112),(R (R Z7242 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3211,Z5661⟩,⟨⟨Z1396,Z6640,Z1396,Z1396⟩,⟨Z2300,(R Z7410 u18 18),Z2300,Z2300⟩,Z3759,Z5768⟩⟩⟩,⟨⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5803,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),Z6712,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,(R Z7516 u18 18),Z2343,Z2343⟩,Z3875⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6068 u6 6),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1645 96),(R Z7001 u6 6),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5322⟩,⟨⟨Z1029,Z6269,Z1029,Z1029⟩,⟨(R Z1972 u98 98),(R (R Z7194 u10 10) u74 74),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5505⟩,⟨⟨(R u32 Z1209 32),Z6450,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u34 Z2150 34),(R (R Z7271 u10 10) u74 74),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3333,Z5700⟩⟩,⟨⟨⟨Z353,Z5831,Z353,Z353⟩,⟨Z1497,(R (R Z6765 u4 4) u18 18),Z1497,Z1497⟩,⟨(R u112 Z2385 112),Z7584,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4947⟩,⟨⟨Z721,Z6140,Z721,Z721⟩,⟨(R u34 (R u2 Z1730 2) 34),(R (R Z7048 u10 10) u74 74),(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5369⟩,⟨⟨Z1099,Z6322,Z1099,Z1099⟩,⟨Z2004,(R (R (R Z7211 u10 10) u18 18) u74 74),Z2004,Z2004⟩,Z3081,Z5563⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6512,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2207,(R (R Z7287 u10 10) u74 74),Z2207,Z2207⟩,Z3456,Z5724⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z5856,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u32 Z1533 32),(R Z6865 u4 4),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2435 112),Z7713,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z5147⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6186 u10 10) u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 Z1820 34),Z7100,(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R (R Z2836 u115 115) u117 117),Z5395⟩,⟨⟨Z1143,(R Z6360 u18 18),Z1143,Z1143⟩,⟨Z2028,(R (R Z7229 u10 10) u74 74),Z2028,Z2028⟩,(R Z3155 u117 117),Z5624⟩,⟨⟨Z1364,Z6608,Z1364,Z1364⟩,⟨(R u48 Z2248 48),Z7350,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3614,Z5747⟩⟩,⟨⟨⟨(R u73 Z554 73),(R (R (R Z5962 u4 4) u10 10) u74 74),(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u32 Z1578 32),(R (R (R Z6914 u6 6) u10 10) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2483 112),Z5262⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z6218 u10 10) u74 74),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7175 u10 10) u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2946,Z5453⟩,⟨⟨Z1181,(R Z6398 u18 18),Z1181,Z1181⟩,⟨Z2083,(R (R Z7246 u10 10) u74 74),Z2083,Z2083⟩,Z3235,Z5669⟩,⟨⟨Z1405,Z6652,Z1405,Z1405⟩,⟨Z2313,Z7441,Z2313,Z2313⟩,Z3763,Z5775⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z186,Z5782,Z186,Z186⟩,⟨Z1410,Z6672,Z1410,Z1410⟩,⟨Z2329,Z7468,Z2329,Z2329⟩,Z3830⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R Z6000 u4 4),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1600 96),(R Z6937 u6 6),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u114 (R u113 Z2550 113) 114),Z5284⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6224 u10 10) u74 74),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7181 u10 10) u74 74),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5467⟩,⟨⟨Z1190,Z6408,Z1190,Z1190⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7260 u10 10) u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3262,Z5681⟩⟩,⟨⟨⟨Z309,Z5812,Z309,Z309⟩,⟨(R u96 Z1456 96),(R (R (R (R Z6750 u4 4) u10 10) u18 18) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R Z7533 u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3882⟩,⟨⟨(R u73 Z656 73),(R Z6092 u6 6),(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R u96 Z1650 96),(R Z7019 u6 6),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u114 Z2666 114),Z5347⟩,⟨⟨Z1042,Z6288,Z1042,Z1042⟩,⟨Z1980,(R (R Z7199 u10 10) u74 74),Z1980,Z1980⟩,(R (R Z3047 u115 115) u121 121),Z5538⟩,⟨⟨(R u32 Z1219 32),Z6472,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2185 u74 74),(R (R Z7276 u10 10) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3392,Z5705⟩⟩,⟨⟨⟨Z382,Z5841,Z382,Z382⟩,⟨Z1509,(R Z6789 u4 4),Z1509,Z1509⟩,⟨(R u48 Z2404 48),Z7612,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z5048⟩,⟨⟨Z741,Z6160,Z741,Z741⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7073,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,Z2796,Z5375⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z6337,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨Z2015,(R (R Z7216 u10 10) u74 74),Z2015,Z2015⟩,Z3108,Z5579⟩,⟨⟨(R u73 Z1286 73),Z6532,(R u73 Z1286 73),(R u73 Z1286 73)⟩,⟨Z2223,(R Z7309 u18 18),Z2223,Z2223⟩,Z3515,Z5730⟩⟩,⟨⟨⟨Z522,Z5862,Z522,Z522⟩,⟨(R u96 Z1548 96),(R (R (R Z6902 u6 6) u10 10) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2472 112),Z7791,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5188⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6200 u10 10) u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,Z7138,Z1853,Z1853⟩,Z2852,Z5409⟩,⟨⟨Z1152,(R Z6373 u18 18),Z1152,Z1152⟩,⟨(R u48 Z2050 48),(R (R Z7234 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3164,Z5648⟩,⟨⟨Z1374,Z6628,Z1374,Z1374⟩,⟨(R u112 Z2273 112),(R Z7399 u18 18),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3619,Z5757⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5787,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),Z6688,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2335,(R Z7494 u18 18),Z2335,Z2335⟩,Z3859⟩,⟨⟨(R Z617 u74 74),(R Z6032 u6 6),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1605 96),(R (R Z6950 u6 6) u18 18),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u114 (R u113 Z2557 113) 114),Z5306⟩,⟨⟨(R Z1014 u4 4),(R Z6240 u18 18),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u34 Z1929 34),(R (R Z7185 u10 10) u74 74),(R u34 Z1929 34),(R u34 Z1929 34)⟩,(R Z2995 u121 121),Z5480⟩,⟨⟨Z1195,Z6428,Z1195,Z1195⟩,⟨(R u73 Z2122 73),(R (R Z7264 u10 10) u74 74),(R u73 Z2122 73),(R u73 Z2122 73)⟩,(R u48 (R u32 Z3283 32) 48),Z5692⟩⟩,⟨⟨⟨Z336,Z5816,Z336,Z336⟩,⟨Z1481,(R (R (R Z6756 u4 4) u10 10) u74 74),Z1481,Z1481⟩,⟨(R u48 Z2361 48),(R Z7542 u18 18),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3886⟩,⟨⟨(R Z668 u69 69),Z6112,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1654 96),(R (R Z7040 u10 10) u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2748,Z5357⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6296 u18 18),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1989,(R (R (R Z7203 u10 10) u18 18) u74 74),Z1989,Z1989⟩,(R (R Z3051 u115 115) u121 121),Z5547⟩,⟨⟨(R u96 Z1236 96),Z6488,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2193,(R (R Z7280 u10 10) u74 74),Z2193,Z2193⟩,Z3397,Z5711⟩⟩,⟨⟨⟨Z404,Z5848,Z404,Z404⟩,⟨Z1514,(R (R Z6799 u4 4) u18 18),Z1514,Z1514⟩,⟨(R u112 Z2428 112),Z7620,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z5072⟩,⟨⟨Z749,(R (R Z6174 u10 10) u74 74),Z749,Z749⟩,⟨Z1796,Z7079,Z1796,Z1796⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5386⟩,⟨⟨Z1128,Z6348,Z1128,Z1128⟩,⟨Z2019,(R (R Z7221 u10 10) u74 74),Z2019,Z2019⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5583⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z6584,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2232,(R Z7315 u18 18),Z2232,Z2232⟩,Z3564,Z5740⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5866,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1558 96),(R (R (R Z6906 u6 6) u10 10) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2476 112),Z5221⟩,⟨⟨(R u114 Z924 114),(R (R Z6206 u10 10) u74 74),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R Z1867 u98 98),Z7153,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2865,Z5413⟩,⟨⟨Z1163,(R Z6377 u18 18),Z1163,Z1163⟩,⟨(R u112 Z2065 112),(R (R Z7239 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3190,Z5653⟩,⟨⟨Z1380,Z6636,Z1380,Z1380⟩,⟨(R u112 Z2281 112),(R Z7406 u18 18),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3733,Z5765⟩⟩⟩,⟨⟨⟨⟨Z289,Z5798,Z289,Z289⟩,⟨(R u32 Z1431 32),Z6700,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,(R Z7513 u18 18),Z2340,Z2340⟩,Z3864⟩,⟨⟨Z628,(R Z6044 u6 6),Z628,Z628⟩,⟨(R u32 Z1640 32),(R Z6965 u6 6),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2646,Z5310⟩,⟨⟨Z1018,Z6260,Z1018,Z1018⟩,⟨Z1959,(R (R Z7190 u10 10) u74 74),Z1959,Z1959⟩,Z3009,Z5500⟩,⟨⟨Z1199,Z6440,Z1199,Z1199⟩,⟨Z2139,(R (R Z7268 u10 10) u74 74),Z2139,Z2139⟩,(R u112 (R u96 Z3309 96) 112),Z5696⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5826,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1486,(R (R (R Z6760 u4 4) u10 10) u74 74),Z1486,Z1486⟩,⟨(R u112 Z2376 112),(R Z7548 u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4900⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z6124,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1658 96),(R (R Z7045 u10 10) u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5363⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z6308,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1993,(R (R (R Z7208 u10 10) u18 18) u74 74),Z1993,Z1993⟩,Z3061,Z5557⟩,⟨⟨(R u96 Z1247 96),Z6505,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,(R (R Z7284 u10 10) u74 74),Z2203,Z2203⟩,Z3451,Z5715⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z5853,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u32 Z1530 32),(R Z6856 u4 4),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2432 112),Z7702,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z5137⟩,⟨⟨Z774,(R (R (R Z6179 u10 10) u18 18) u74 74),Z774,Z774⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7087 u18 18),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2833,Z5391⟩,⟨⟨Z1138,(R Z6356 u18 18),Z1138,Z1138⟩,⟨Z2024,(R (R Z7225 u10 10) u74 74),Z2024,Z2024⟩,Z3141,Z5614⟩,⟨⟨(R Z1359 u74 74),Z6596,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2237,Z7329,Z2237,Z2237⟩,Z3589,Z5744⟩⟩,⟨⟨⟨Z545,Z5871,Z545,Z545⟩,⟨(R u32 Z1574 32),(R (R (R Z6911 u6 6) u10 10) u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2480 112),Z5255⟩,⟨⟨Z941,(R (R Z6212 u10 10) u74 74),Z941,Z941⟩,⟨Z1873,Z7160,Z1873,Z1873⟩,Z2890,Z5417⟩,⟨⟨Z1173,(R Z6388 u18 18),Z1173,Z1173⟩,⟨(R u112 Z2073 112),(R (R Z7243 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3222,Z5662⟩,⟨⟨Z1400,Z6641,Z1400,Z1400⟩,⟨Z2304,Z7414,Z2304,Z2304⟩,Z3760,Z5770⟩⟩⟩,⟨⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5807,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),(R (R (R (R Z6714 u4 4) u6 6) u10 10) u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R Z7517 u18 18),Z2344,Z2344⟩,Z3877⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6072 u6 6),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1646 96),(R Z7002 u6 6),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5325⟩,⟨⟨Z1036,Z6272,Z1036,Z1036⟩,⟨Z1974,(R (R Z7195 u10 10) u74 74),Z1974,Z1974⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5506⟩,⟨⟨(R u32 Z1210 32),Z6452,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u34 Z2153 34),(R (R Z7272 u10 10) u74 74),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3335,Z5701⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z5832,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨Z1500,(R Z6770 u4 4),Z1500,Z1500⟩,⟨(R u112 Z2389 112),Z7585,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4950⟩,⟨⟨(R Z723 u74 74),Z6144,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R Z7049 u10 10) u74 74),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,(R u114 Z2771 114),Z5370⟩,⟨⟨Z1104,Z6324,Z1104,Z1104⟩,⟨Z2006,(R (R (R Z7212 u10 10) u18 18) u74 74),Z2006,Z2006⟩,Z3099,Z5564⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6516,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2208,(R (R Z7290 u10 10) u74 74),Z2208,Z2208⟩,Z3460,Z5726⟩⟩,⟨⟨⟨(R (R u73 Z455 73) u74 74),Z5857,(R (R u73 Z455 73) u74 74),(R (R u73 Z455 73) u74 74)⟩,⟨(R u32 Z1534 32),(R Z6866 u4 4),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2436 112),Z7776,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z5164⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6188 u10 10) u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1821 34),Z7101,(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R Z2838 u115 115),Z5401⟩,⟨⟨Z1145,(R Z6365 u18 18),Z1145,Z1145⟩,⟨(R u48 Z2035 48),(R (R Z7230 u10 10) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3156 u117 117) u121 121),Z5628⟩,⟨⟨Z1368,Z6612,Z1368,Z1368⟩,⟨(R u48 Z2254 48),Z7364,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3615,Z5748⟩⟩,⟨⟨⟨Z557,(R Z5968 u4 4),Z557,Z557⟩,⟨(R u32 Z1579 32),(R (R (R Z6915 u6 6) u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2484 112),Z5263⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R Z6220 u10 10) u74 74),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7176 u10 10) u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2958,Z5460⟩,⟨⟨Z1184,(R Z6400 u18 18),Z1184,Z1184⟩,⟨Z2084,(R (R Z7247 u10 10) u74 74),Z2084,Z2084⟩,Z3236,Z5670⟩,⟨⟨Z1406,Z6656,Z1406,Z1406⟩,⟨Z2314,Z7455,Z2314,Z2314⟩,Z3764,Z5776⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z187,Z5784,Z187,Z187⟩,⟨Z1411,Z6676,Z1411,Z1411⟩,⟨Z2330,Z7475,Z2330,Z2330⟩,Z3831⟩,⟨⟨Z599,(R Z6008 u4 4),Z599,Z599⟩,⟨(R u96 Z1601 96),(R Z6940 u6 6),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u114 (R u113 Z2552 113) 114),Z5294⟩,⟨⟨Z989,(R (R Z6228 u10 10) u74 74),Z989,Z989⟩,⟨Z1924,(R (R Z7182 u10 10) u74 74),Z1924,Z1924⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5473⟩,⟨⟨Z1191,Z6416,Z1191,Z1191⟩,⟨Z2110,(R (R Z7261 u10 10) u74 74),Z2110,Z2110⟩,Z3264,Z5683⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5813,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1466,(R (R (R Z6752 u4 4) u10 10) u74 74),Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R Z7539 u18 18),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3883⟩,⟨⟨(R u73 Z657 73),(R Z6100 u6 6),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨(R u96 Z1651 96),(R (R Z7037 u10 10) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u114 Z2670 114),Z5348⟩,⟨⟨Z1044,Z6292,Z1044,Z1044⟩,⟨Z1981,(R (R Z7200 u10 10) u74 74),Z1981,Z1981⟩,(R Z3048 u121 121),Z5540⟩,⟨⟨(R u32 Z1221 32),Z6476,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7277 u10 10) u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3393,Z5706⟩⟩,⟨⟨⟨Z383,Z5845,Z383,Z383⟩,⟨Z1510,(R (R Z6793 u4 4) u18 18),Z1510,Z1510⟩,⟨(R u48 Z2405 48),Z7613,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z5052⟩,⟨⟨Z743,Z6164,Z743,Z743⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7075,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2797,Z5376⟩,⟨⟨Z1122,Z6340,Z1122,Z1122⟩,⟨Z2016,(R (R Z7218 u10 10) u74 74),Z2016,Z2016⟩,Z3109,Z5580⟩,⟨⟨(R u73 Z1292 73),Z6572,(R u73 Z1292 73),(R u73 Z1292 73)⟩,⟨Z2229,(R Z7311 u18 18),Z2229,Z2229⟩,Z3528,Z5731⟩⟩,⟨⟨⟨Z531,Z5863,Z531,Z531⟩,⟨(R u96 Z1549 96),(R (R (R (R Z6903 u6 6) u10 10) u18 18) u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2473 112),Z7819,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5189⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6202 u10 10) u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1854,Z7141,Z1854,Z1854⟩,Z2853,Z5410⟩,⟨⟨Z1159,(R Z6374 u18 18),Z1159,Z1159⟩,⟨(R u112 Z2058 112),(R (R Z7235 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3180,Z5649⟩,⟨⟨Z1375,Z6629,Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R Z7400 u18 18),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3620,Z5759⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5788,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z6689,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2336,(R Z7495 u18 18),Z2336,Z2336⟩,Z3860⟩,⟨⟨Z618,(R (R (R Z6034 u6 6) u10 10) u74 74),Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R Z6952 u6 6) u18 18),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u114 (R Z2574 u98 98) 114),Z5307⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z6244,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u34 Z1930 34),(R (R Z7187 u10 10) u74 74),(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z2999,Z5490⟩,⟨⟨Z1196,Z6431,Z1196,Z1196⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7265 u10 10) u74 74),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u48 (R u32 Z3284 32) 48),Z5693⟩⟩,⟨⟨⟨Z346,Z5823,Z346,Z346⟩,⟨Z1483,(R (R (R Z6757 u4 4) u10 10) u74 74),Z1483,Z1483⟩,⟨(R u48 Z2362 48),(R Z7543 u18 18),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z4848⟩,⟨⟨Z671,(R Z6113 u18 18),Z671,Z671⟩,⟨(R u96 Z1655 96),(R (R Z7041 u10 10) u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2749,Z5359⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6297,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1990,(R (R (R Z7204 u10 10) u18 18) u74 74),Z1990,Z1990⟩,Z3052,Z5548⟩,⟨⟨(R u96 Z1238 96),Z6492,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2197,(R (R Z7281 u10 10) u74 74),Z2197,Z2197⟩,Z3433,Z5712⟩⟩,⟨⟨⟨Z405,Z5849,Z405,Z405⟩,⟨Z1515,(R Z6811 u4 4),Z1515,Z1515⟩,⟨(R u112 Z2429 112),Z7627,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z5083⟩,⟨⟨Z761,(R (R Z6176 u10 10) u74 74),Z761,Z761⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7082 u18 18),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5387⟩,⟨⟨Z1129,(R Z6349 u18 18),Z1129,Z1129⟩,⟨Z2020,(R (R Z7222 u10 10) u74 74),Z2020,Z2020⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5585⟩,⟨⟨(R Z1354 u74 74),Z6588,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2234,Z7321,Z2234,Z2234⟩,Z3566,Z5741⟩⟩,⟨⟨⟨(R u73 Z539 73),Z5867,(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R u96 Z1559 96),(R (R (R Z6908 u6 6) u10 10) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2477 112),Z5231⟩,⟨⟨(R u114 Z927 114),(R (R Z6207 u10 10) u74 74),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R Z1868 u98 98),Z7154,(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2866,Z5414⟩,⟨⟨Z1164,(R Z6379 u18 18),Z1164,Z1164⟩,⟨(R u112 Z2067 112),(R (R Z7240 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3192,Z5658⟩,⟨⟨Z1385,Z6637,Z1385,Z1385⟩,⟨(R u112 Z2285 112),(R Z7407 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3741,Z5766⟩⟩⟩,⟨⟨⟨⟨Z293,Z5800,Z293,Z293⟩,⟨(R u32 Z1432 32),Z6704,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,(R Z7514 u18 18),Z2341,Z2341⟩,Z3873⟩,⟨⟨Z634,(R (R Z6046 u6 6) u18 18),Z634,Z634⟩,⟨(R u32 Z1642 32),(R Z6985 u6 6),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2647,Z5311⟩,⟨⟨Z1023,Z6264,Z1023,Z1023⟩,⟨Z1960,(R (R Z7191 u10 10) u74 74),Z1960,Z1960⟩,Z3018,Z5503⟩,⟨⟨Z1200,Z6444,Z1200,Z1200⟩,⟨Z2142,(R (R Z7269 u10 10) u74 74),Z2142,Z2142⟩,(R u112 (R u96 Z3310 96) 112),Z5697⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5827,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1489,(R (R (R Z6761 u4 4) u10 10) u74 74),Z1489,Z1489⟩,⟨(R u112 Z2377 112),(R Z7549 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4903⟩,⟨⟨Z706,Z6128,Z706,Z706⟩,⟨(R u34 Z1723 34),(R (R Z7046 u10 10) u74 74),(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5365⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z6316,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1996,(R (R (R Z7209 u10 10) u18 18) u74 74),Z1996,Z1996⟩,Z3075,Z5560⟩,⟨⟨Z1254,Z6508,Z1254,Z1254⟩,⟨Z2204,(R (R Z7285 u10 10) u74 74),Z2204,Z2204⟩,Z3452,Z5716⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z5854,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u32 Z1531 32),(R Z6863 u4 4),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2433 112),Z7705,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z5144⟩,⟨⟨Z775,(R (R (R Z6180 u10 10) u18 18) u74 74),Z775,Z775⟩,⟨Z1818,(R Z7088 u18 18),Z1818,Z1818⟩,(R (R Z2834 u115 115) u117 117),Z5393⟩,⟨⟨Z1140,(R Z6357 u18 18),Z1140,Z1140⟩,⟨Z2025,(R (R Z7226 u10 10) u74 74),Z2025,Z2025⟩,(R (R Z3152 u117 117) u121 121),Z5621⟩,⟨⟨Z1360,Z6600,Z1360,Z1360⟩,⟨Z2238,Z7344,Z2238,Z2238⟩,Z3591,Z5745⟩⟩,⟨⟨⟨(R u73 Z550 73),Z5872,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R u32 Z1575 32),(R (R (R Z6912 u6 6) u10 10) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2481 112),Z5257⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z6214 u10 10) u74 74),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z7173 u10 10) u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2891,Z5427⟩,⟨⟨Z1175,(R Z6392 u18 18),Z1175,Z1175⟩,⟨(R u112 Z2074 112),(R (R Z7244 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3229,Z5666⟩,⟨⟨Z1401,Z6644,Z1401,Z1401⟩,⟨Z2306,Z7419,Z2306,Z2306⟩,Z3761,Z5771⟩⟩⟩,⟨⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5809,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),(R Z6741 u4 4),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R Z7518 u18 18),Z2345,Z2345⟩,Z3878⟩,⟨⟨(R u73 Z645 73),(R Z6080 u6 6),(R u73 Z645 73),(R u73 Z645 73)⟩,⟨(R u96 Z1647 96),(R Z7006 u6 6),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5330⟩,⟨⟨Z1037,Z6276,Z1037,Z1037⟩,⟨(R Z1976 u98 98),(R (R Z7196 u10 10) u74 74),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5508⟩,⟨⟨(R u32 Z1212 32),Z6460,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2165,(R (R Z7273 u10 10) u74 74),Z2165,Z2165⟩,Z3337,Z5702⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5833,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1501,(R (R Z6779 u4 4) u18 18),Z1501,Z1501⟩,⟨(R u112 Z2390 112),Z7597,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z5001⟩,⟨⟨Z724,Z6148,Z724,Z724⟩,⟨Z1765,(R (R Z7050 u10 10) u74 74),Z1765,Z1765⟩,(R Z2784 u117 117),Z5371⟩,⟨⟨(R (R Z1116 u6 6) u18 18),Z6328,(R (R Z1116 u6 6) u18 18),(R (R Z1116 u6 6) u18 18)⟩,⟨Z2009,(R (R (R Z7213 u10 10) u18 18) u74 74),Z2009,Z2009⟩,Z3101,Z5565⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6520,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2209,(R (R Z7291 u10 10) u74 74),Z2209,Z2209⟩,Z3462,Z5727⟩⟩,⟨⟨⟨Z512,Z5859,Z512,Z512⟩,⟨(R u32 Z1535 32),(R Z6868 u4 4),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2437 112),Z7778,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z5183⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6190 u10 10) u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1824,Z7104,Z1824,Z1824⟩,(R (R Z2839 u115 115) u117 117),Z5404⟩,⟨⟨Z1147,(R Z6367 u18 18),Z1147,Z1147⟩,⟨(R u48 Z2038 48),(R (R Z7231 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3157 u117 117) u121 121),Z5634⟩,⟨⟨Z1369,Z6616,Z1369,Z1369⟩,⟨(R u48 Z2259 48),Z7366,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3616,Z5749⟩⟩,⟨⟨⟨(R Z563 u67 67),(R (R Z5976 u4 4) u18 18),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1581 32),(R (R (R Z6916 u6 6) u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2485 112),Z5264⟩,⟨⟨Z967,(R (R Z6221 u10 10) u74 74),Z967,Z967⟩,⟨Z1899,(R (R Z7177 u10 10) u74 74),Z1899,Z1899⟩,Z2959,Z5462⟩,⟨⟨Z1185,Z6402,Z1185,Z1185⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z7257 u10 10) u74 74),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3248,Z5671⟩,⟨⟨Z1407,Z6660,Z1407,Z1407⟩,⟨Z2315,Z7457,Z2315,Z2315⟩,Z3827,Z5778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5785,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1412,Z6680,Z1412,Z1412⟩,⟨Z2332,Z7476,Z2332,Z2332⟩,Z3832⟩,⟨⟨Z600,(R Z6012 u4 4),Z600,Z600⟩,⟨(R u96 Z1603 96),(R Z6942 u6 6),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u114 (R u113 Z2553 113) 114),Z5298⟩,⟨⟨Z996,(R (R Z6232 u10 10) u74 74),Z996,Z996⟩,⟨(R u34 Z1925 34),(R (R Z7183 u10 10) u74 74),(R u34 Z1925 34),(R u34 Z1925 34)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5477⟩,⟨⟨Z1192,Z6420,Z1192,Z1192⟩,⟨(R u73 Z2113 73),(R (R Z7262 u10 10) u74 74),(R u73 Z2113 73),(R u73 Z2113 73)⟩,(R u48 (R u32 Z3274 32) 48),Z5684⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5814,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1471,(R (R (R Z6753 u4 4) u10 10) u74 74),Z1471,Z1471⟩,⟨(R u48 Z2359 48),(R Z7540 u18 18),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3884⟩,⟨⟨Z660,(R (R Z6102 u10 10) u74 74),Z660,Z660⟩,⟨(R u96 Z1652 96),(R (R Z7038 u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2679 u115 115),Z5350⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R Z6293 u18 18),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1984,(R (R Z7201 u10 10) u74 74),Z1984,Z1984⟩,(R (R Z3049 u115 115) u121 121),Z5541⟩,⟨⟨(R u96 Z1229 96),Z6480,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,(R (R Z7278 u10 10) u74 74),Z2189,Z2189⟩,Z3394,Z5707⟩⟩,⟨⟨⟨Z391,Z5846,Z391,Z391⟩,⟨Z1512,(R (R Z6795 u4 4) u18 18),Z1512,Z1512⟩,⟨(R u48 Z2409 48),Z7614,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z5053⟩,⟨⟨Z747,Z6168,Z747,Z747⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7076,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2807,Z5380⟩,⟨⟨Z1124,Z6342,Z1124,Z1124⟩,⟨Z2017,(R (R Z7219 u10 10) u74 74),Z2017,Z2017⟩,Z3115,Z5581⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z6576,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2230,(R Z7313 u18 18),Z2230,Z2230⟩,Z3536,Z5735⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5864,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1556 96),(R (R (R Z6904 u6 6) u10 10) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2474 112),Z7820,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5190⟩,⟨⟨Z920,(R (R Z6204 u10 10) u74 74),Z920,Z920⟩,⟨(R Z1865 u98 98),Z7145,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2862,Z5411⟩,⟨⟨Z1160,(R Z6375 u18 18),Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R (R Z7236 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3181,Z5650⟩,⟨⟨Z1376,Z6630,Z1376,Z1376⟩,⟨(R u112 Z2275 112),(R Z7402 u18 18),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3672,Z5760⟩⟩⟩,⟨⟨⟨⟨Z287,Z5792,Z287,Z287⟩,⟨(R u32 Z1425 32),Z6692,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2338,(R Z7497 u18 18),Z2338,Z2338⟩,Z3861⟩,⟨⟨Z621,(R (R (R Z6036 u6 6) u10 10) u74 74),Z621,Z621⟩,⟨(R u96 Z1607 96),(R Z6962 u6 6),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2628,Z5308⟩,⟨⟨Z1016,Z6248,Z1016,Z1016⟩,⟨(R Z1948 u6 6),(R (R (R Z7188 u10 10) u18 18) u74 74),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z3005,Z5497⟩,⟨⟨Z1197,Z6432,Z1197,Z1197⟩,⟨Z2136,(R (R Z7266 u10 10) u74 74),Z2136,Z2136⟩,(R u112 (R u96 Z3300 96) 112),Z5694⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5824,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1484,(R (R (R Z6758 u4 4) u10 10) u74 74),Z1484,Z1484⟩,⟨(R u48 Z2364 48),(R Z7546 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4853⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R Z6116 u18 18),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u96 Z1656 96),(R (R Z7042 u10 10) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2750,Z5360⟩,⟨⟨Z1070,Z6300,Z1070,Z1070⟩,⟨Z1991,(R (R (R Z7206 u10 10) u18 18) u74 74),Z1991,Z1991⟩,Z3054,Z5550⟩,⟨⟨(R u96 Z1244 96),Z6500,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2198,(R (R Z7282 u10 10) u74 74),Z2198,Z2198⟩,Z3434,Z5713⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z5850,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨Z1516,(R Z6832 u4 4),Z1516,Z1516⟩,⟨(R u112 Z2430 112),Z7670,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z5086⟩,⟨⟨Z772,(R (R (R Z6177 u10 10) u18 18) u74 74),Z772,Z772⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7084 u18 18),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5388⟩,⟨⟨Z1131,(R Z6351 u18 18),Z1131,Z1131⟩,⟨Z2021,(R (R Z7223 u10 10) u74 74),Z2021,Z2021⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5597⟩,⟨⟨Z1355,Z6589,Z1355,Z1355⟩,⟨Z2235,Z7323,Z2235,Z2235⟩,Z3572,Z5742⟩⟩,⟨⟨⟨(R u73 Z541 73),Z5869,(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R u96 Z1561 96),(R (R (R Z6909 u6 6) u10 10) u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2478 112),Z5247⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6208 u10 10) u74 74),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1870 u98 98),Z7155,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2887,Z5415⟩,⟨⟨Z1167,(R Z6380 u18 18),Z1167,Z1167⟩,⟨(R u112 Z2070 112),(R (R Z7241 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3210,Z5660⟩,⟨⟨Z1395,Z6639,Z1395,Z1395⟩,⟨Z2295,(R Z7409 u18 18),Z2295,Z2295⟩,Z3758,Z5767⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5801,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1440 96),Z6708,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R Z7515 u18 18),Z2342,Z2342⟩,Z3874⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R Z6048 u6 6) u18 18),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1644 96),(R Z6986 u6 6),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2648,Z5312⟩,⟨⟨Z1025,Z6268,Z1025,Z1025⟩,⟨(R Z1971 u98 98),(R (R Z7193 u10 10) u74 74),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5504⟩,⟨⟨(R u32 Z1206 32),Z6448,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u34 Z2144 34),(R (R Z7270 u10 10) u74 74),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3331,Z5699⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5830,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1491,(R (R (R Z6763 u4 4) u10 10) u74 74),Z1491,Z1491⟩,⟨(R u112 Z2378 112),(R Z7551 u18 18),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4926⟩,⟨⟨(R Z720 u74 74),Z6136,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u34 (R u2 Z1727 2) 34),(R (R Z7047 u10 10) u74 74),(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5368⟩,⟨⟨Z1095,Z6320,Z1095,Z1095⟩,⟨Z2002,(R (R (R Z7210 u10 10) u18 18) u74 74),Z2002,Z2002⟩,Z3078,Z5562⟩,⟨⟨Z1255,Z6509,Z1255,Z1255⟩,⟨Z2205,(R (R Z7286 u10 10) u74 74),Z2205,Z2205⟩,Z3454,Z5721⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z5855,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u32 Z1532 32),(R Z6864 u4 4),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2434 112),Z7712,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z5146⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6182 u10 10) u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1819 34),(R Z7090 u18 18),(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R (R Z2835 u115 115) u117 117),Z5394⟩,⟨⟨Z1142,(R Z6359 u18 18),Z1142,Z1142⟩,⟨Z2027,(R (R Z7227 u10 10) u74 74),Z2027,Z2027⟩,(R (R Z3153 u117 117) u121 121),Z5622⟩,⟨⟨Z1363,Z6604,Z1363,Z1363⟩,⟨Z2240,Z7347,Z2240,Z2240⟩,Z3595,Z5746⟩⟩,⟨⟨⟨(R u73 Z551 73),Z5942,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R u32 Z1576 32),(R (R (R Z6913 u6 6) u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2482 112),Z5258⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R Z6216 u10 10) u74 74),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z7174 u10 10) u18 18) u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2892,Z5429⟩,⟨⟨Z1178,(R Z6396 u18 18),Z1178,Z1178⟩,⟨(R u112 Z2076 112),(R (R Z7245 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3234,Z5668⟩,⟨⟨Z1402,Z6648,Z1402,Z1402⟩,⟨Z2312,Z7420,Z2312,Z2312⟩,Z3762,Z5772⟩⟩⟩,⟨⟨⟨⟨(R Z299 u66 66),Z5810,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1450 96),(R (R (R Z6748 u4 4) u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2348,(R Z7531 u18 18),Z2348,Z2348⟩,Z3880⟩,⟨⟨(R u73 Z650 73),(R Z6084 u6 6),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨(R u96 Z1648 96),(R Z7016 u6 6),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5336⟩,⟨⟨Z1040,Z6280,Z1040,Z1040⟩,⟨Z1977,(R (R Z7197 u10 10) u74 74),Z1977,Z1977⟩,Z3035,Z5534⟩,⟨⟨(R u32 Z1215 32),Z6464,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2183 u98 98),(R (R Z7274 u10 10) u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3339,Z5703⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5836,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1502,(R Z6784 u4 4),Z1502,Z1502⟩,⟨(R u48 Z2402 48),Z7598,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z5028⟩,⟨⟨Z735,Z6152,Z735,Z735⟩,⟨Z1770,(R (R Z7052 u10 10) u74 74),Z1770,Z1770⟩,Z2787,Z5372⟩,⟨⟨(R Z1119 u6 6),Z6332,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2010,(R (R (R Z7214 u10 10) u18 18) u74 74),Z2010,Z2010⟩,Z3104,Z5569⟩,⟨⟨Z1281,Z6524,Z1281,Z1281⟩,⟨Z2217,(R Z7293 u18 18),Z2217,Z2217⟩,Z3465,Z5728⟩⟩,⟨⟨⟨Z518,Z5860,Z518,Z518⟩,⟨(R u96 Z1546 96),(R (R (R Z6884 u6 6) u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2465 48),Z7779,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z5184⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6192 u10 10) u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u34 Z1830 34),Z7121,(R u34 Z1830 34),(R u34 Z1830 34)⟩,Z2840,Z5405⟩,⟨⟨Z1148,(R Z6368 u18 18),Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R (R Z7232 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3158,Z5644⟩,⟨⟨Z1370,Z6620,Z1370,Z1370⟩,⟨(R u48 Z2261 48),Z7384,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3617,Z5750⟩⟩,⟨⟨⟨(R Z588 u10 10),(R Z5984 u4 4),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1582 32),(R Z6923 u6 6),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2487 112),Z5266⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6222 u10 10) u74 74),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7179 u10 10) u74 74),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2962,Z5463⟩,⟨⟨Z1186,Z6404,Z1186,Z1186⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7258 u10 10) u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3251,Z5677⟩,⟨⟨Z1408,Z6664,Z1408,Z1408⟩,⟨Z2318,Z7458,Z2318,Z2318⟩,Z3828,Z5780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25418 ok25418)
