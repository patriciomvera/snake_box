import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s17028 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5682272789415183171592) (lf 90117) (lf 90117)) (node (lf 4228243487) (lf 137450094542886) (lf 4228243487) (lf 4228243487)) (lf 16040927463) (lf 7822131135164449013776)) (node (node (lf 1187857) (lf 666609718583787532) (lf 1187857) (lf 1187857)) (node (lf 12175256455500821782538) (lf 909834881834975282) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1007699) (lf 7896161310237346398232)) (node (node (lf 8191210140627843072142) (lf 9530425358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16174948557) (lf 3211535) (lf 7822239229252087496734)) (node (node (lf 1450033) (lf 909809593067388950) (lf 1450033) (lf 1450033)) (lf 138003542139083) (lf 3473749) (lf 9371909855430677545006))) (node (node (node (lf 1237135) (lf 747672312853348360) (lf 1237135) (lf 1237135)) (node (lf 1564861) (lf 1071947978699030566) (lf 1564861) (lf 1564861)) (lf 132506789159081) (lf 7896107262643771342864)) (node (node (lf 1237015) (lf 111060070252556) (lf 1237015) (lf 1237015)) (node (lf 130306155323595) (lf 1071967769371164722) (lf 130306155323595) (lf 130306155323595)) (lf 1153058409375531192) (lf 7600815248872875294748)) (node (node (lf 125356406538405) (lf 1071934784559497230) (lf 125356406538405) (lf 125356406538405)) (lf 121510330785989) (lf 3277083) (lf 7379481348182792060968)) (node (node (lf 3691421747) (lf 8781713111068560949270) (lf 3691421747) (lf 3691421747)) (lf 14832853205) (lf 3211631) (lf 8855392028460266979400))) (node (node (node (lf 13490135177) (lf 1071931485487251464) (lf 13490135177) (lf 13490135177)) (node (lf 116561924391109) (lf 130855037943876) (lf 116561924391109) (lf 116561924391109)) (lf 9298240007368016167116) (lf 6420178589958019465240)) (node (node (lf 84628054252200188107194376) (lf 1071933685047869452) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8707854109071898083468) (lf 945864781318471750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 115457138711704186634616894) (lf 9297978754052024352796)) (node (node (lf 89464347826477860678565896) (lf 115458653700116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 119311441748167) (lf 3522857) (lf 7822347321140702724136)) (node (node (lf 105015642742935) (lf 1125984577425653786) (lf 105015642742935) (lf 105015642742935)) (lf 14967070879) (lf 3375485) (lf 9298239994716249522262))) (node (node (node (lf 94568470151309) (lf 8560199052099731406856) (lf 94568470151309) (lf 94568470151309)) (node (lf 57729259986953) (lf 127557442535506) (lf 57729259986953) (lf 57729259986953)) (lf 140203773452495) (lf 9297942723055982067736)) (node (node (lf 85837127663781805736280084) (lf 693632415859687438) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8191291231262545068174) (lf 3195139) (lf 9371909845535072895004)) (node (node (lf 59926403915789) (lf 7748326147769501958166) (lf 59926403915789) (lf 59926403915789)) (lf 14564384969) (lf 3162439) (lf 9298122878036193493036)) (node (node (lf 137451571470490) (lf 137449960325156) (lf 137451571470490) (lf 137451571470490)) (lf 1777873) (lf 6420151563962208682000) (lf 7231754255613330292744)))) (node (node (node (node (lf 2483101701) (lf 7453160220494521352200) (lf 2483101701) (lf 2483101701)) (node (lf 12819325103) (lf 1044926379994791974) (lf 12819325103) (lf 12819325103)) (lf 16040911015) (lf 7895963147455695224848)) (node (node (lf 82209907429036952849055752) (lf 6125012663782550487052) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 120410416455883) (lf 1071964470836232242) (lf 120410416455883) (lf 120410416455883)) (lf 16980418741) (lf 9298122867041077215256)) (node (node (lf 270353) (lf 909805195020877838) (lf 270353) (lf 270353)) (lf 1728595) (lf 3457297) (lf 8855337962174994251806)) (node (node (lf 7583703085) (lf 82471291338774) (lf 7583703085) (lf 7583703085)) (lf 122610245066907) (lf 3359067) (lf 9371873831031705026614))) (node (node (node (lf 1630359) (lf 115457848393736) (lf 1630359) (lf 1630359)) (node (lf 2105533) (lf 13556596786) (lf 2105533) (lf 2105533)) (lf 9150634525732254580904) (lf 9298086833846011674640)) (node (node (lf 47832447049751) (lf 130851279847436) (lf 47832447049751) (lf 47832447049751)) (node (lf 130306960629963) (lf 1126015363751493682) (lf 130306960629963) (lf 130306960629963)) (lf 140204578660539) (lf 9371702679952213475356)) (node (node (lf 161631296618535) (lf 7305586274501646270484) (lf 161631296618535) (lf 161631296618535)) (lf 117112149942421) (lf 3490079) (lf 7379517376979811090472)) (node (node (lf 12416622741) (lf 10335174682) (lf 12416622741) (lf 12416622741)) (lf 14832738461) (lf 3342703) (lf 9298239987019668127816))) (node (node (node (lf 5033271307) (lf 7453367386077380771848) (lf 5033271307) (lf 5033271307)) (node (lf 1630279) (lf 115462009143366) (lf 1630279) (lf 1630279)) (lf 9298226494919463764140) (lf 7822131139562495524888)) (node (node (lf 7969822190145161576584) (lf 7231790287708884205582) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 61028197556295) (lf 1126008766682021958) (lf 61028197556295) (lf 61028197556295)) (lf 140204578693311) (lf 7896107269240841109532)) (node (node (lf 97318121808009) (lf 9933078548) (lf 97318121808009) (lf 97318121808009)) (lf 999917878962176198) (lf 3522871) (lf 9371873823335123632168)) (node (node (lf 8120639543) (lf 91270471270436) (lf 8120639543) (lf 8120639543)) (lf 17114587343) (lf 3473789) (lf 1056818))) (node (node (node (lf 1171471) (lf 945830696458010632) (lf 1171471) (lf 1171471)) (node (lf 119310502125765) (lf 137453047332946) (lf 119310502125765) (lf 119310502125765)) (lf 111225898279995991730552880) (lf 9297978751853001097240)) (node (node (lf 8117414157133615939724) (lf 738668412133474318) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1712209) (lf 3293443) (lf 6420223629252828135454)) (node (node (lf 130304007577741) (lf 7305658333195195957270) (lf 130304007577741) (lf 130304007577741)) (lf 16711885013) (lf 3293511) (lf 7822320302841473335342)) (node (node (lf 8389107757) (lf 90167872733220) (lf 8389107757) (lf 8389107757)) (lf 1925351) (lf 7822104113566684741648) (lf 6051171642093026263048)))) (node (node (node (node (lf 4630618117) (lf 6125012661583527231496) (lf 4630618117) (lf 4630618117)) (node (lf 17114325167) (lf 1125991174495420454) (lf 17114325167) (lf 17114325167)) (lf 1621361844068098088) (lf 7822203192758487072784)) (node (node (lf 7674638256168252833928) (lf 91268860657676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 128657491853515) (lf 945864778902454322) (lf 128657491853515) (lf 128657491853515)) (lf 138553767657652) (lf 6715326497336932417564)) (node (node (lf 1319057) (lf 78073244827662) (lf 1319057) (lf 1319057)) (lf 14363033811) (lf 3211543) (lf 7896161313535881281566)) (node (node (lf 11879702701) (lf 882787998256103446) (lf 11879702701) (lf 11879702701)) (lf 120410684874907) (lf 3440993) (lf 9371900852629469298742))) (node (node (node (lf 22541666230281) (lf 9127772168) (lf 22541666230281) (lf 22541666230281)) (node (lf 9445588753034933305504) (lf 15972810802) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846266603) (lf 9298122862643030704144)) (node (node (lf 118208171548823) (lf 891789696731332620) (lf 118208171548823) (lf 118208171548823)) (node (lf 130306155323533) (lf 1126030756914511922) (lf 130306155323533) (lf 130306155323533)) (lf 1135045110511911098) (lf 7895990175650529263644)) (node (node (lf 1384489) (lf 90169885884436) (lf 1384489) (lf 1384489)) (lf 14832804037) (lf 3309861) (lf 9297978760649094119464)) (node (node (lf 846777897163456660) (lf 127553684439066) (lf 846777897163456660) (lf 846777897163456660)) (lf 8523604055) (lf 3482023) (lf 9371909873022863589454))) (node (node (node (lf 1155085) (lf 9224254817156718952456) (lf 1155085) (lf 1155085)) (node (lf 179226167279687) (lf 13288521798) (lf 179226167279687) (lf 179226167279687)) (lf 69826572574767) (lf 6715371531134182948888)) (node (node (lf 10404369013426366930954) (lf 8781316789903305113614) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 61028197523471) (lf 1126010965705277514) (lf 61028197523471) (lf 61028197523471)) (lf 1056893) (lf 7822347314543632957468)) (node (node (lf 128104447385737) (lf 81371779710996) (lf 128104447385737) (lf 128104447385737)) (lf 5973401673) (lf 3440961) (lf 9371900844932887904296)) (node (node (lf 12416524441) (lf 107763145932836) (lf 12416524441) (lf 12416524441)) (lf 778273) (lf 3383707) (lf 966689))) (node (node (node (lf 25840603750411) (lf 5534662810227242549260) (lf 25840603750411) (lf 25840603750411)) (node (lf 114912455598217) (lf 137454523727976) (lf 114912455598217) (lf 114912455598217)) (lf 132507192107185) (lf 7896107267041817853976)) (node (node (lf 34636696870927) (lf 747675611388231694) (lf 34636696870927) (lf 34636696870927)) (lf 7583965257) (lf 3482023) (lf 7822176178857304195102)) (node (node (lf 130304812884109) (lf 107762206408726) (lf 130304812884109) (lf 130304812884109)) (lf 16711884953) (lf 3162443) (lf 7896134300734210031662)) (node (node (lf 12685107357) (lf 1125990074984349732) (lf 12685107357) (lf 12685107357)) (lf 15638241477) (lf 7379400270195359711248) (lf 7748272096877392019464)))) (node (node (node (node (lf 1171593) (lf 7231862342004387381256) (lf 1171593) (lf 1171593)) (node (lf 1056825) (lf 891803993603883046) (lf 1056825) (lf 1056825)) (lf 132506789404841) (lf 7822239221555506102288)) (node (node (lf 98966516727957) (lf 747674511876603916) (lf 98966516727957) (lf 98966516727957)) (node (lf 42336231399437) (lf 108859570569266) (lf 42336231399437) (lf 42336231399437)) (lf 69826975031351) (lf 8855148809891132719132)) (node (node (lf 1315079681447600132) (lf 7748542316153569624078) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 46734814781461) (lf 3408153) (lf 9371909846634584522782)) (node (node (lf 16174686381) (lf 909809596020375574) (lf 16174686381) (lf 16174686381)) (lf 6241869909) (lf 3539297) (lf 7822347338732888768584))) (node (node (node (lf 9740205152083120300036) (lf 909801896485994504) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1459212463588810756) (lf 111063828348996) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16846250187) (lf 7822122132363240767512)) (node (node (lf 1253401) (lf 882782500697964556) (lf 1253401) (lf 1253401)) (node (lf 8117504253868195217548) (lf 945863681806843972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 14020102025498287898684) (lf 7600878299267658596380)) (node (node (lf 57727112241189) (lf 9932521492) (lf 57727112241189) (lf 57727112241189)) (lf 65426781003847) (lf 3260711) (lf 7822320299542938452008)) (node (node (lf 65424633159703) (lf 137449289236506) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 3449251) (lf 9371909876321398472788))) (node (node (node (lf 81000834017446539126980612) (lf 8707754990291166740488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1646665) (lf 129755928952906) (lf 1646665) (lf 1646665)) (lf 1648386740299874350) (lf 9297915701458217795608)) (node (node (lf 119857371906203) (lf 84671925010446) (lf 119857371906203) (lf 119857371906203)) (lf 114912858267791) (lf 2105597) (lf 8855392004271011168284)) (node (node (lf 8560118009301034123400) (lf 8560235087493820203028) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5973385241) (lf 3195205) (lf 9298239969427482083368)) (node (node (lf 67623924949019) (lf 127554355527716) (lf 67623924949019) (lf 67623924949019)) (lf 1827033) (lf 3506559) (lf 6051162634893771505672))) (node (node (node (lf 9961593105863934074890) (lf 639588120819515404) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7969930299079227113608) (lf 15972876398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9445818464106941382832) (lf 7896134288639582126104)) (node (node (lf 7010483411371519295630) (lf 115458251046926) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14027448521) (lf 3211529) (lf 7379481342685233922078)) (node (node (lf 34637770711055) (lf 130851950936086) (lf 34637770711055) (lf 34637770711055)) (lf 104576584825608357357961242) (lf 3342667) (lf 8855392014166615818286)) (node (node (lf 1564735) (lf 127554489745446) (lf 1564735) (lf 1564735)) (lf 15906676901) (lf 8855139796094808195088) (lf 7231790284410349322248))))) (node (node (node (node (node (lf 17314168836) (lf 675614714251886600) (lf 17314168836) (lf 17314168836)) (node (lf 8523341871) (lf 882796790993535014) (lf 8523341871) (lf 8523341871)) (lf 15638257863) (lf 6420223621556246741008)) (node (node (lf 9346855575561) (lf 82472767504396) (lf 9346855575561) (lf 9346855575561)) (node (lf 1486230763086635018) (lf 945863679390810162) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1007667) (lf 8855392002071987912728)) (node (node (lf 270367) (lf 137448483930126) (lf 270367) (lf 270367)) (lf 14027432081) (lf 3244303) (lf 9297978755151535980574)) (node (node (lf 3288719405) (lf 945838390623223830) (lf 3288719405) (lf 3288719405)) (lf 138003542139035) (lf 3490133) (lf 9298239972726016966702))) (node (node (node (lf 1368207) (lf 9127215112) (lf 1368207) (lf 1368207)) (node (lf 1564849) (lf 1125991174495977510) (lf 1564849) (lf 1564849)) (lf 9150666052579048063176) (lf 8855337954478412857360)) (node (node (lf 30238650343447) (lf 115458116829196) (lf 30238650343447) (lf 30238650343447)) (node (lf 114912724082829) (lf 111058593857586) (lf 114912724082829) (lf 114912724082829)) (lf 2056315) (lf 7822176177757792567324)) (node (node (lf 125356406571173) (lf 1125977980356444174) (lf 125356406571173) (lf 125356406571173)) (lf 14832804051) (lf 3391773) (lf 7822203205952626606120)) (node (node (lf 1482805) (lf 1062931983351250966) (lf 1482805) (lf 1482805)) (lf 14832853197) (lf 3244399) (lf 9298113886230101524552))) (node (node (node (lf 900812294652559497) (lf 74774709944328) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 125358017413317) (lf 13154304068) (lf 125358017413317) (lf 125358017413317)) (lf 9298240007368016167084) (lf 6862900447727854010392)) (node (node (lf 84122774184073) (lf 1125976880844816396) (lf 84122774184073) (lf 84122774184073)) (node (lf 1695823) (lf 9224317901636362715206) (lf 1695823) (lf 1695823)) (lf 115457138711704186097745982) (lf 9371765730346996776988)) (node (node (lf 97318121824421) (lf 127553281785876) (lf 97318121824421) (lf 97318121824421)) (lf 119311441748119) (lf 3457325) (lf 7896134297435675148328)) (node (node (lf 104465954168998) (lf 909811795043631130) (lf 104465954168998) (lf 104465954168998)) (lf 14967038159) (lf 3391869) (lf 9372081014206750490710))) (node (node (node (lf 112160656195725) (lf 8781559980984648679432) (lf 112160656195725) (lf 112160656195725)) (node (lf 57729259970569) (lf 129756465823826) (lf 57729259970569) (lf 57729259970569)) (lf 9372022478413690945710) (lf 7379517368183718068248)) (node (node (lf 85837127663781805736230924) (lf 738668407570071566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8781587041621250719886) (lf 3227907) (lf 9298239962830412316700)) (node (node (lf 11068532865974057410572) (lf 738672805616582678) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 16711885015) (lf 3211591) (lf 7379517380278345973806)) (node (node (lf 137451705688218) (lf 882795691481907236) (lf 137451705688218) (lf 137451705688218)) (lf 9445732885817342951584) (lf 6715299469142098378768) (lf 7748263089678137262088)))) (node (node (node (node (lf 4630585349) (lf 7748308125674411048968) (lf 4630585349) (lf 4630585349)) (node (lf 12819325087) (lf 1062940778772709414) (lf 12819325087) (lf 12819325087)) (lf 1071984270166769830) (lf 8855193839290336739344)) (node (node (lf 114908697059469) (lf 84671790792716) (lf 114908697059469) (lf 114908697059469)) (node (lf 1053962173398221003) (lf 107760058925106) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16980287669) (lf 9371909843336049639448)) (node (node (lf 1319071) (lf 945833992576712718) (lf 1319071) (lf 1319071)) (lf 50033618231379) (lf 3490065) (lf 9298059819944828796958)) (node (node (lf 3288670225) (lf 1125982378402398230) (lf 3288670225) (lf 3288670225)) (lf 138003676356811) (lf 3318163) (lf 7896161326730020814902))) (node (node (node (lf 1630375) (lf 127552476479496) (lf 1630375) (lf 1630375)) (node (lf 1515697) (lf 14093533234) (lf 1515697) (lf 1515697)) (lf 9150666052579047833768) (lf 8855391997673941401616)) (node (node (lf 1252047977422454807) (lf 9396207628) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 121509793849485) (lf 1071986461069115442) (lf 121509793849485) (lf 121509793849485)) (lf 138004481663163) (lf 7895981168451274506268)) (node (node (lf 161631833489447) (lf 7748308132271480815636) (lf 161631833489447) (lf 161631833489447)) (lf 14295916693) (lf 3522847) (lf 7822239234749645635624)) (node (node (lf 12685058213) (lf 107762474844186) (lf 12685058213) (lf 12685058213)) (lf 1826911) (lf 3375473) (lf 7896161339924160348238))) (node (node (node (lf 1812062219) (lf 7748515291257270468616) (lf 1812062219) (lf 1812062219)) (node (lf 47834058006599) (lf 127556637229126) (lf 47834058006599) (lf 47834058006599)) (lf 9298240007367613317292) (lf 9297870665461944008728)) (node (node (lf 7969822190145161560200) (lf 7305577264003856629774) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 43435743043599) (lf 945866980341727306) (lf 43435743043599) (lf 43435743043599)) (lf 1153061709118423230) (lf 8855337961075482624028)) (node (node (lf 128104984289445) (lf 137448886583316) (lf 128104984289445) (lf 128104984289445)) (lf 999917878962077846) (lf 3350935) (lf 7896161319033439420456)) (node (node (lf 3825541145) (lf 747687701452734500) (lf 3825541145) (lf 3825541145)) (lf 17114587295) (lf 3506557) (lf 2105394))) (node (node (node (lf 25840603766799) (lf 9224317867551502254088) (lf 25840603766799) (lf 25840603766799)) (node (lf 128106595147973) (lf 129757942218856) (lf 128106595147973) (lf 128106595147973)) (lf 111225898279994892218925104) (lf 9371765728147973521432)) (node (node (lf 8117414157133615890572) (lf 91268994875406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 5436465225) (lf 3318163) (lf 6715371534432717832222)) (node (node (lf 103915460010125) (lf 7748380190965030502422) (lf 103915460010125) (lf 103915460010125)) (lf 14564368537) (lf 3342663) (lf 8855337970971087274030)) (node (node (lf 8389107741) (lf 9224254832549881741348) (lf 8389107741) (lf 8389107741)) (lf 15705358564) (lf 7895891089861657165840) (lf 78074452492296)))) (node (node (node (node (lf 2483200005) (lf 84671522357256) (lf 2483200005) (lf 2483200005)) (node (lf 17114325151) (lf 7748515307749944885286) (lf 17114325151) (lf 17114325151)) (lf 1621357445551554600) (lf 8855220860888101011472)) (node (node (lf 1220629) (lf 747674507313201164) (lf 1220629) (lf 1220629)) (node (lf 128657491869899) (lf 1044943972181000242) (lf 128657491869899) (lf 128657491869899)) (lf 8121147447) (lf 7600770212876601507868)) (node (node (lf 1351717) (lf 1125977980355887118) (lf 1351717) (lf 1351717)) (lf 14631469267) (lf 3277079) (lf 8855392005370522796062)) (node (node (lf 16174686383) (lf 8560181045397803286550) (lf 16174686383) (lf 16174686383)) (lf 138003407855771) (lf 3473761) (lf 9298122883533751631926))) (node (node (node (lf 40133852274697) (lf 137448081276936) (lf 40133852274697) (lf 40133852274697)) (node (lf 1613893) (lf 966706) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 9298239956233342550032)) (node (node (lf 14429659287) (lf 945832893065084940) (lf 14429659287) (lf 14429659287)) (node (lf 130305886822541) (lf 137447141720114) (lf 130305886822541) (lf 130305886822541)) (lf 14020102025499227553884) (lf 8855220867485170778140)) (node (node (lf 26940786663461) (lf 738671706104954900) (lf 26940786663461) (lf 26940786663461)) (lf 14832803989) (lf 3162407) (lf 9371765736944066543656)) (node (node (lf 30239992635415) (lf 129752707727386) (lf 30239992635415) (lf 30239992635415)) (lf 6376054815) (lf 3506545) (lf 9298239990318203011150))) (node (node (node (lf 42334217674763) (lf 7453376393276635529224) (lf 42334217674763) (lf 42334217674763)) (node (lf 179226167328839) (lf 137452242026566) (lf 179226167328839) (lf 179226167328839)) (lf 62129856700463) (lf 7600815246673852039192)) (node (node (lf 10404369013426501148682) (lf 5682272792713718054926) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 100949364644900102929465358) (lf 1126015363751788626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1056889) (lf 7896134290838605381660)) (node (node (lf 8560118009301034123428) (lf 891794097999233044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5973401625) (lf 3522881) (lf 8855401018067335692328)) (node (node (lf 16711622825) (lf 108862657576996) (lf 16711622825) (lf 16711622825)) (lf 663585) (lf 3408255) (lf 1319030))) (node (node (node (lf 43432789794827) (lf 78074720927756) (lf 43432789794827) (lf 43432789794827)) (node (lf 128107668906181) (lf 130857722298476) (lf 128107668906181) (lf 128107668906181)) (lf 132507057856721) (lf 8855337958876459368472)) (node (node (lf 86441664369572614550765582) (lf 9529868302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436416017) (lf 3514795) (lf 7895963155152276619294)) (node (node (lf 846773498580074636) (lf 111060741341206) (lf 846773498580074636) (lf 846773498580074636)) (lf 1794139) (lf 3195211) (lf 9298086850338686091310)) (node (node (lf 12685058221) (lf 11140481062) (lf 12685058221) (lf 12685058221)) (lf 15638241445) (lf 7600761199080276983824) (lf 5534689829625983565832)))) (node (node (node (node (lf 1237129) (lf 747672308289945608) (lf 1237129) (lf 1237129)) (node (lf 401441) (lf 909818392113397798) (lf 401441) (lf 401441)) (lf 136904835915977) (lf 9297978747454954586128)) (node (node (lf 116558702772373) (lf 9395650572) (lf 116558702772373) (lf 116558702772373)) (node (lf 59929625469003) (lf 1126008766681628722) (lf 59929625469003) (lf 59929625469003)) (lf 2039929) (lf 9371657643955939688476)) (node (node (lf 99517413531813) (lf 909805197973864462) (lf 99517413531813) (lf 99517413531813)) (lf 12544200349672429731860) (lf 3424537) (lf 9298239963929923944478)) (node (node (lf 11879653521) (lf 8560235088593331830806) (lf 11879653521) (lf 11879653521)) (lf 8389369941) (lf 3178857) (lf 8855365006862502707272))) (node (node (node (lf 9740205152083657170948) (lf 945830694041829384) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1459212463857246212) (lf 115461874925636) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1941613) (lf 7895909108658213191704)) (node (node (lf 13745439023113) (lf 891789699952721932) (lf 13745439023113) (lf 13745439023113)) (node (lf 8707800064226900869260) (lf 1071964471373447236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980599021) (lf 7822239228152575868956)) (node (node (lf 57727112241161) (lf 107762072190996) (lf 57727112241161) (lf 57727112241161)) (lf 47834326425623) (lf 3309863) (lf 7896107275837910876200)) (node (node (lf 93696104730989123407855638) (lf 909811792090644506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14967070935) (lf 3473785) (lf 9298239993616737894484))) (node (node (node (lf 81000834017453136196747268) (lf 8781541966586139164680) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 44535120453701) (lf 130855440597066) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735783) (lf 7895981166252251250712)) (node (node (lf 119859250954395) (lf 7305604285601620901902) (lf 119859250954395) (lf 119859250954395)) (lf 122609439694991) (lf 2105593) (lf 9371900838335818137628)) (node (node (lf 1417261) (lf 945837293527777300) (lf 1417261) (lf 1417261)) (lf 8120901705) (lf 3227973) (lf 9372026945722454507560)) (node (node (lf 138001394393243) (lf 129753378816036) (lf 138001394393243) (lf 138001394393243)) (lf 1827025) (lf 3539327) (lf 6124949611188743929864))) (node (node (node (lf 9961593105864873598986) (lf 5534689831825006821388) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8560226109437932765320) (lf 137454926381166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1007735) (lf 8855364980474223640600)) (node (node (lf 8191075032088930599054) (lf 127552879132686) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16174948559) (lf 3326217) (lf 7822203200455068467230)) (node (node (lf 61026049777679) (lf 10067296278) (lf 61026049777679) (lf 61026049777679)) (lf 121510733439179) (lf 3359055) (lf 9298113871936450363438)) (node (node (lf 4228309039) (lf 129753513033766) (lf 4228309039) (lf 4228309039)) (lf 1876165) (lf 9297861653864642740240) (lf 7305577260705321746440))))) (node (node (node (node (node (lf 872488965) (lf 7231799291609604079624) (lf 872488965) (lf 872488965)) (node (lf 8523341855) (lf 891803990382493734) (lf 8523341855) (lf 8523341855)) (lf 15638257831) (lf 7379454313390888255504)) (node (node (lf 82209907429036952849072140) (lf 7231799293808627335180) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1486237360156401674) (lf 1044942872669356082) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 679987) (lf 9298113859841822457880)) (node (node (lf 270365) (lf 882783596854001678) (lf 270365) (lf 270365)) (lf 16174948553) (lf 3375377) (lf 7600959365160463040542)) (node (node (lf 3288719401) (lf 1062931982679687190) (lf 3288719401) (lf 3288719401)) (lf 122610245066955) (lf 3539285) (lf 7822347328837284118582))) (node (node (node (lf 1630351) (lf 107761266884616) (lf 1630351) (lf 1630351)) (node (lf 2105535) (lf 13153894450) (lf 2105535) (lf 2105535)) (lf 9150666052579048063144) (lf 9298059812248247402512)) (node (node (lf 47830836387863) (lf 127552744914956) (lf 47830836387863) (lf 47830836387863)) (node (lf 130305886871749) (lf 1126010965704917042) (lf 130305886871749) (lf 130305886871749)) (lf 8523833435) (lf 7895963154052764991516)) (node (node (lf 1368103) (lf 82473304375316) (lf 1368103) (lf 1368103)) (lf 121510330785941) (lf 3490077) (lf 9297942731852075089960)) (node (node (lf 29140480991253) (lf 91269800181786) (lf 29140480991253) (lf 29140480991253)) (lf 14832853149) (lf 3285391) (lf 8855401035659521736776))) (node (node (node (lf 1006739467) (lf 1125974681821003784) (lf 1006739467) (lf 1006739467)) (node (lf 125358554284229) (lf 137452107808836) (lf 125358554284229) (lf 125358554284229)) (lf 8855504637150434525356) (lf 7379409281792660979736)) (node (node (lf 7969714099905612644488) (lf 5534689832924518449166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 44535523139599) (lf 1044943973120802886) (lf 44535523139599) (lf 44535523139599)) (lf 115457138711701987074490430) (lf 7600959364060951412764)) (node (node (lf 101716168335525) (lf 129752305074196) (lf 101716168335525) (lf 101716168335525)) (lf 122609976631447) (lf 3359031) (lf 8855364989270316662824)) (node (node (lf 3825655849) (lf 945840592062660634) (lf 3825655849) (lf 3825655849)) (lf 17114587351) (lf 3416479) (lf 9372081028500401651824))) (node (node (node (lf 112161729937549) (lf 909801899438981128) (lf 112161729937549) (lf 112161729937549)) (node (lf 99135754527527676485877768) (lf 130855977467986) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856946281) (lf 7600878297068635340824)) (node (node (lf 86322065875085) (lf 7231862345302922264590) (lf 86322065875085) (lf 86322065875085)) (lf 8781650092566125265038) (lf 3260675) (lf 9372026939125384740892)) (node (node (lf 97318390243469) (lf 7748371183765775745046) (lf 97318390243469) (lf 97318390243469)) (lf 14564384921) (lf 3227975) (lf 7822239238048180518958)) (node (node (lf 4094074925) (lf 1062939679261081636) (lf 4094074925) (lf 4094074925)) (lf 1892581) (lf 7379382255796850196496) (lf 630578722541502472)))) (node (node (node (node (lf 1409392645) (lf 8707538817509052563464) (lf 1409392645) (lf 1409392645)) (node (lf 17114325179) (lf 1071947978161668134) (lf 17114325179) (lf 17114325179)) (lf 1908841) (lf 9297915697060171284496)) (node (node (lf 7674638256168252850316) (lf 90169349013516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 119860593524939) (lf 1126007667169984562) (lf 119860593524939) (lf 119860593524939)) (lf 138555109966036) (lf 9298239960631389061144)) (node (node (lf 1319069) (lf 1044913185855258638) (lf 1319069) (lf 1319069)) (lf 6107619411) (lf 3522833) (lf 7822347315643144585246)) (node (node (lf 7583703081) (lf 7305793441184017317910) (lf 7583703081) (lf 7583703081)) (lf 138003676356763) (lf 3375457) (lf 8855392018564662329398))) (node (node (node (lf 891803995751956616) (lf 129751499767816) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 2105529) (lf 15570108466) (lf 2105529) (lf 2105529)) (lf 9150666052578913616040) (lf 9298113855443775946768)) (node (node (lf 1252047979033067543) (lf 137448349712396) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 130305886871693) (lf 129750291808306) (lf 130305886871693) (lf 130305886871693)) (lf 1144052860663447770) (lf 7600842270470639566876)) (node (node (lf 161631833538599) (lf 675621315885056020) (lf 161631833538599) (lf 161631833538599)) (lf 14564368581) (lf 3178789) (lf 7896026211044618059816)) (node (node (lf 12685058197) (lf 108861986488346) (lf 12685058197) (lf 12685058197)) (lf 6376087639) (lf 3408241) (lf 8855392031758801862734))) (node (node (node (lf 5033287691) (lf 8781532959386884407304) (lf 5033287691) (lf 5033287691)) (node (lf 1468220762757857351) (lf 129755660517446) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1957999) (lf 9371657641756916432920)) (node (node (lf 1269787) (lf 7453151216593801478158) (lf 1269787) (lf 1269787)) (node (lf 52232104534031) (lf 1044946172144058442) (lf 52232104534031) (lf 52232104534031)) (lf 1153061708313116862) (lf 9298059818845317169180)) (node (node (lf 101716168319113) (lf 882786895388885012) (lf 101716168319113) (lf 101716168319113)) (lf 1777753) (lf 3375425) (lf 8855392010868080934952)) (node (node (lf 12416639157) (lf 747687706016137252) (lf 12416639157) (lf 12416639157)) (lf 778333) (lf 3539325) (lf 14093533217))) (node (node (node (lf 43432789811215) (lf 1044909888260341768) (lf 43432789811215) (lf 43432789811215)) (node (lf 110514274869385) (lf 130857453863016) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107241) (lf 7600959361861928157208)) (node (node (lf 1302559) (lf 747675606824828942) (lf 1302559) (lf 1302559)) (lf 7583965263) (lf 3326211) (lf 7379454321087469649950)) (node (node (lf 130304812884133) (lf 747680009434742806) (lf 130304812884133) (lf 130304812884133)) (lf 16711885001) (lf 3490121) (lf 9298059828740921819182)) (node (node (lf 12685107381) (lf 1062939679932645412) (lf 12685107381) (lf 12685107381)) (lf 15906709733) (lf 9297843639466133225488) (lf 639585917232857096)))) (node (node (node (node (lf 4630683653) (lf 90169080578056) (lf 4630683653) (lf 4630683653)) (node (lf 516129) (lf 882796794349125670) (lf 516129) (lf 516129)) (lf 1621361843598065704) (lf 9297942718657935556624)) (node (node (lf 46731190542357) (lf 7231871351402665394188) (lf 46731190542357) (lf 46731190542357)) (node (lf 1679437) (lf 1062958370958917682) (lf 1679437) (lf 1679437)) (lf 66528440148023) (lf 7822131141761518780444)) (node (node (lf 1315075283132653572) (lf 7748515294555805351950) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 14631485651) (lf 3293463) (lf 9298113863140357341214)) (node (node (lf 11879686313) (lf 8707754997987748134934) (lf 11879686313) (lf 11879686313)) (lf 138003407790235) (lf 3490145) (lf 9298239977124063477814))) (node (node (node (lf 40134926016521) (lf 882780298319118344) (lf 40134926016521) (lf 40134926016521)) (node (lf 11953868503918762827780) (lf 16778215474) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16846282987) (lf 5829873772398985314328)) (node (node (lf 14429708439) (lf 1062926485121548300) (lf 14429708439) (lf 14429708439)) (node (lf 130306960629901) (lf 891820486278299716) (lf 130306960629901) (lf 130306960629901)) (lf 14020102025499227422780) (lf 9297942725255005323292)) (node (node (lf 31338833174565) (lf 91269397528596) (lf 31338833174565) (lf 31338833174565)) (lf 14295802005) (lf 3211559) (lf 7527172394363048755240)) (node (node (lf 65424633258023) (lf 130852219371546) (lf 65424633258023) (lf 65424633258023)) (lf 8523604047) (lf 3539313) (lf 8855401042256591503444))) (node (node (node (lf 24740957921293) (lf 7748524298456525225992) (lf 24740957921293) (lf 24740957921293)) (node (lf 127008023109831) (lf 115462277578826) (lf 127008023109831) (lf 127008023109831)) (lf 69826438094895) (lf 7895963151853741735960)) (node (node (lf 120409073885339) (lf 6124994650483552600078) (lf 120409073885339) (lf 120409073885339)) (node (lf 100949364644900102929432590) (lf 1071986461606002796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056881) (lf 8855364982673246896156)) (node (node (lf 8560081976655523119240) (lf 8707773011286746021908) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5973385289) (lf 3547567) (lf 9298122875837170237480)) (node (node (lf 16711622809) (lf 111061680865316) (lf 16711622809) (lf 16711622809)) (lf 106390194915959185433296928) (lf 3441023) (lf 2105462))) (node (node (node (lf 43433863536651) (lf 7231763265011608305676) (lf 43433863536651) (lf 43433863536651)) (node (lf 119310502109321) (lf 15838658668) (lf 119310502109321) (lf 119310502109321)) (lf 132507057856689) (lf 9298059816646293913624)) (node (node (lf 105014032031887) (lf 107761669537806) (lf 105014032031887) (lf 105014032031887)) (lf 7583965201) (lf 3547567) (lf 8855193846986918133790)) (node (node (lf 1062952877965025420) (lf 115458787917846) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 50033349713947) (lf 3244363) (lf 9371873826633658515502)) (node (node (lf 16980091061) (lf 107763280150566) (lf 16980091061) (lf 16980091061)) (lf 1941733) (lf 7822122127965194256400) (lf 81372987424776)))) (node (node (node (node (lf 1368201) (lf 7231871349203642138632) (lf 1368201) (lf 1368201)) (node (lf 1056817) (lf 1044926380934758438) (lf 1056817) (lf 1056817)) (lf 136904835915945) (lf 7600959357463881646096)) (node (node (lf 116560313385109) (lf 107761535320076) (lf 116560313385109) (lf 116560313385109)) (node (lf 59928551710733) (lf 945866977925742642) (lf 59928551710733) (lf 59928551710733)) (lf 13872528070710259286072) (lf 6715371533333206204444)) (node (node (lf 125905692598437) (lf 8560235084195285319694) (lf 125905692598437) (lf 125905692598437)) (lf 119311307530437) (lf 3522841) (lf 9372026940224896368670)) (node (node (lf 16174686377) (lf 945838393039405078) (lf 16174686377) (lf 16174686377)) (lf 6241820701) (lf 3211625) (lf 9298086864632337252424))) (node (node (node (lf 11342585993) (lf 1044909887320375304) (lf 11342585993) (lf 11342585993)) (node (lf 117111747322053) (lf 127556503011396) (lf 117111747322053) (lf 117111747322053)) (lf 62129722466349) (lf 8855139800492854706200)) (node (node (lf 84628054252200188107210772) (lf 945832895481266188) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8707854109071898132620) (lf 1126007667170394180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445872513899808129212) (lf 7896026204447548293148)) (node (node (lf 57727112224777) (lf 108861583835156) (lf 57727112224777) (lf 57727112224777)) (lf 65426780905495) (lf 3326247) (lf 8855337967672552390696)) (node (node (lf 93696104730989123407757334) (lf 945840589646479386) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14967070927) (lf 3187075) (lf 9372026969911710318676))) (node (node (node (lf 112711552868493) (lf 891787500929466376) (lf 112711552868493) (lf 112711552868493)) (node (lf 57729259987013) (lf 13556957258) (lf 57729259987013) (lf 57729259987013)) (lf 132507192058063) (lf 7600842268271616311320)) (node (node (lf 1286173) (lf 7453178238191565750286) (lf 1286173) (lf 1286173)) (lf 131405532717199) (lf 2105585) (lf 8855401011470265925660)) (node (node (lf 59926672416805) (lf 84672461881366) (lf 59926672416805) (lf 59926672416805)) (lf 5973286937) (lf 3293509) (lf 9372080988917983051816)) (node (node (lf 138001528610971) (lf 130852890460196) (lf 138001528610971) (lf 138001528610971)) (lf 1810649) (lf 5756068777307456864272) (lf 76974940848136))) (node (node (node (lf 13892722831) (lf 81373255860236) (lf 13892722831) (lf 13892722831)) (node (lf 8560262138234951729288) (lf 16778215542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 974931) (lf 9298086838244058185752)) (node (node (lf 8191210140627843104918) (lf 129751902421006) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027448465) (lf 3178765) (lf 7379517371482252951582)) (node (node (lf 1071953480082833550) (lf 137449020801046) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 138003542139091) (lf 3375445) (lf 9371900848231422787630)) (node (node (lf 4228309023) (lf 130853024677926) (lf 4228309023) (lf 4228309023)) (lf 1876133) (lf 6198817656675055681552) (lf 7748299118475156291592))))) (node (node (node (node (node (lf 1409359877) (lf 7305586267904576503816) (lf 1409359877) (lf 1409359877)) (node (lf 12819325111) (lf 909818389160411174) (lf 12819325111) (lf 12819325111)) (lf 16040911047) (lf 7600815242275805528080)) (node (node (lf 82209907429036952849072136) (lf 7748308127873434304524) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1486237360290619402) (lf 1062957271447273522) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16711852213) (lf 8855401009271242670104)) (node (node (lf 270361) (lf 891790796242960398) (lf 270361) (lf 270361)) (lf 16174948497) (lf 3440913) (lf 7822320294045380313118)) (node (node (lf 7583703087) (lf 1071939182068645910) (lf 7583703087) (lf 7583703087)) (lf 138003676356819) (lf 3359063) (lf 9298086854736732602422))) (node (node (node (lf 1368215) (lf 111059801817096) (lf 1368215) (lf 1368215)) (node (lf 1548465) (lf 13288128562) (lf 1548465) (lf 1548465)) (lf 8855486620552901755048) (lf 7822347307946563190800)) (node (node (lf 47832447000599) (lf 129751768203276) (lf 47832447000599) (lf 47832447000599)) (node (lf 112713566560397) (lf 115456640434226) (lf 112713566560397) (lf 112713566560397)) (lf 139105067163867) (lf 9297915703657241051164)) (node (node (lf 30239724216359) (lf 7231799298206673846292) (lf 30239724216359) (lf 30239724216359)) (lf 14295916741) (lf 3359007) (lf 9371729708147047514152)) (node (node (lf 12416622757) (lf 747682203894595610) (lf 12416622757) (lf 12416622757)) (lf 14832804045) (lf 3309935) (lf 9298122893429356281928))) (node (node (node (lf 1812045835) (lf 7305793433487435923464) (lf 1812045835) (lf 1812045835)) (node (lf 125358554316997) (lf 111063962566726) (lf 125358554316997) (lf 125358554316997)) (lf 9298240007368015970476) (lf 7600770210677578252312)) (node (node (lf 7969822190145161576596) (lf 666610813532012558) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 44535523106831) (lf 1071965570885075014) (lf 44535523106831) (lf 44535523106831)) (lf 140204578824383) (lf 7822320292945868685340)) (node (node (lf 128104447402149) (lf 130851816718356) (lf 128104447402149) (lf 128104447402149)) (lf 118211661586583) (lf 3424567) (lf 9298086847040151207976)) (node (node (lf 3825655833) (lf 1125984577426210842) (lf 3825655833) (lf 3825655833)) (lf 14967038111) (lf 3441021) (lf 1318962))) (node (node (node (lf 112161730035853) (lf 8560235080896750436360) (lf 112161730035853) (lf 112161730035853)) (node (lf 114912455614661) (lf 14093828178) (lf 114912455614661) (lf 114912455614661)) (lf 111225898279995991998988336) (lf 8855256894083166552088)) (node (node (lf 8117414157133615939732) (lf 8781388847497343172622) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8781650092016033906830) (lf 3285391) (lf 9372080982320913285148)) (node (node (lf 130304007577765) (lf 738672810179985430) (lf 130304007577765) (lf 130304007577765)) (lf 14564368585) (lf 3260743) (lf 7600959373956556062766)) (node (node (lf 4094009373) (lf 1071946878650040356) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 7600743184681767469072) (lf 5460875831733246869512)))) (node (node (node (node (lf 2483134469) (lf 675614718815289352) (lf 2483134469) (lf 2483134469)) (node (lf 17114325175) (lf 91267384360998) (lf 17114325175) (lf 17114325175)) (lf 62129453998121) (lf 7379481334988652527632)) (node (node (lf 7674638256168252850312) (lf 7231862344203410636812) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 128656686547147) (lf 909835981346619442) (lf 128656686547147) (lf 128656686547147)) (lf 136354744402100) (lf 9372080980121890029592)) (node (node (lf 1319065) (lf 1071934784022134798) (lf 1319065) (lf 1319065)) (lf 119861130461395) (lf 3277077) (lf 9371873817837565493278)) (node (node (lf 7583703057) (lf 7748515298953851863062) (lf 7583703057) (lf 7583703057)) (lf 138003407855819) (lf 3408225) (lf 9298113876334496874550))) (node (node (node (lf 1122313) (lf 130851011411976) (lf 1122313) (lf 1122313)) (node (lf 2105521) (lf 15838576690) (lf 2105521) (lf 2105521)) (lf 16040960235) (lf 9371900831738748370960)) (node (node (lf 1252047979033116695) (lf 882782497342373900) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 114912724033677) (lf 130849803452466) (lf 114912724033677) (lf 114912724033677)) (lf 1144052860663447738) (lf 7822203199355556839452)) (node (node (lf 1035927981531660455) (lf 84672327663636) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14564368533) (lf 3195173) (lf 8855256902879259574312)) (node (node (lf 12148056213) (lf 115459056353306) (lf 12148056213) (lf 12148056213)) (lf 6376054863) (lf 3457393) (lf 9298122896727891165262))) (node (node (node (lf 5033385995) (lf 882780301674709000) (lf 5033385995) (lf 5033385995)) (node (lf 179225630408775) (lf 130855172161606) (lf 179225630408775) (lf 179225630408775)) (lf 69826572574799) (lf 6420223625954293252120)) (node (node (lf 10404368998033204142090) (lf 7748299121773691174926) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 61028197556239) (lf 1071967769908330570) (lf 61028197556239) (lf 61028197556239)) (lf 1056895) (lf 9371846795140289593372)) (node (node (lf 128105521160357) (lf 945837291111596052) (lf 128105521160357) (lf 128105521160357)) (lf 5973401685) (lf 3408193) (lf 9298113868637915480104)) (node (node (lf 16711622837) (lf 11006263332) (lf 16711622837) (lf 16711622837)) (lf 778329) (lf 3359103) (lf 14093918290))) (node (node (node (lf 43433863553039) (lf 5460875833932270125068) (lf 43433863553039) (lf 43433863553039)) (node (lf 128107132035269) (lf 15570223208) (lf 128107132035269) (lf 128107132035269)) (lf 132507192107217) (lf 7822320290746845429784)) (node (node (lf 17044242358287) (lf 8781397854696597929998) (lf 17044242358287) (lf 17044242358287)) (lf 5436465169) (lf 3350935) (lf 7600815249972386922526)) (node (node (lf 130303739076749) (lf 10066739222) (lf 130303739076749) (lf 130303739076749)) (lf 14564270233) (lf 3539273) (lf 7822347324439237607470)) (node (node (lf 12685107373) (lf 1071946879187402788) (lf 12685107373) (lf 12685107373)) (lf 1908965) (lf 6198808649475800924176) (lf 7231763262812585050120)))) (node (node (node (node (lf 4630814725) (lf 738665109035188232) (lf 4630814725) (lf 4630814725)) (node (lf 466993) (lf 8781541983078813581350) (lf 466993) (lf 466993)) (lf 136905372803303) (lf 7379517363785671557136)) (node (node (lf 10182981059645284720644) (lf 7748380185467472363532) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 59928551710789) (lf 1071965570347876402) (lf 59928551710789) (lf 59928551710789)) (lf 8523800631) (lf 7895918118056491204636)) (node (node (lf 1315079681179164676) (lf 891790799464349710) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 1744981) (lf 3326231) (lf 9298122870339612098590)) (node (node (lf 11879686289) (lf 891795197510860822) (lf 11879686289) (lf 11879686289)) (lf 8191345281055680184474) (lf 3514795) (lf 9372026953419035902006))) (node (node (node (lf 40134926082057) (lf 891787497708077064) (lf 40134926082057) (lf 40134926082057)) (node (lf 1459208065542299652) (lf 108864805060676) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16040943819) (lf 6715317487938654404632)) (node (node (lf 963870386419859607) (lf 76973733199884) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8707854109071898132676) (lf 909834884787814468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 114852675792889672121417788) (lf 7379517370382741323804)) (node (node (lf 22542605918217) (lf 747678909923115028) (lf 22542605918217) (lf 22542605918217)) (lf 1761367) (lf 3227943) (lf 7600959370658021179432)) (node (node (lf 65424633258007) (lf 10335731738) (lf 65424633258007) (lf 65424633258007)) (lf 6375989279) (lf 3252619) (lf 9298122900026426048596))) (node (node (node (lf 42334217707533) (lf 8560181037701221892104) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035945575865450695) (lf 127556905664586) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1648379043718479918) (lf 8855193843688383250456)) (node (node (lf 120409073901723) (lf 82472901722126) (lf 120409073901723) (lf 120409073901723)) (node (lf 114912858300559) (lf 1126030756914577518) (lf 114912858300559) (lf 114912858300559)) (lf 2105599) (lf 7896161312436369653788)) (node (node (lf 8560118005452542083208) (lf 909808496508747796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8120901717) (lf 3178821) (lf 9371909852132142661672)) (node (node (lf 1531963) (lf 115459727441956) (lf 1531963) (lf 1531963)) (lf 1827037) (lf 3473791) (lf 5534653800828964536328))) (node (node (node (lf 43433863667727) (lf 7748272099076415275020) (lf 43433863667727) (lf 43433863667727)) (node (lf 128106595131529) (lf 137454792163436) (lf 128106595131529) (lf 128106595131529)) (lf 9445818464107209818288) (lf 7822347312344609701912)) (node (node (lf 122606218076303) (lf 111060204470286) (lf 122606218076303) (lf 122606218076303)) (lf 14027448525) (lf 3178761) (lf 9297915704756752678942)) (node (node (lf 1433647) (lf 129752439291926) (lf 1433647) (lf 1433647)) (lf 67626072629275) (lf 3293515) (lf 7896161322331974303790)) (node (node (lf 12684992669) (lf 108862791794726) (lf 12684992669) (lf 12684992669)) (lf 15906676933) (lf 7895909104260166680592) (lf 666607514997129224)))) (node (node (node (node (lf 1630345) (lf 7748380183268449107976) (lf 1630345) (lf 1630345)) (node (lf 96718788214909369626001440) (lf 1062940779444273190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136905372803273) (lf 7822320286348798918672)) (node (node (lf 116560313417877) (lf 108861046964236) (lf 116560313417877) (lf 116560313417877)) (node (lf 59928551661581) (lf 1044946171204288562) (lf 59928551661581) (lf 59928551661581)) (lf 16712016089) (lf 7379454319987958022172)) (node (node (lf 125355869667493) (lf 945833994992893966) (lf 125355869667493) (lf 125355869667493)) (lf 14564368595) (lf 3244315) (lf 6715398561528040243240)) (node (node (lf 16174686353) (lf 9224317875248083648534) (lf 16174686353) (lf 16174686353)) (lf 8389369885) (lf 3309929) (lf 7896161336625625464904))) (node (node (node (lf 11342651529) (lf 1062924286098292744) (lf 11342651529) (lf 11342651529)) (node (lf 1026937276964864197) (lf 129755526299716) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 132507057627309) (lf 6198817661073102192664)) (node (node (lf 84628054252200188107210760) (lf 1062926485793112076) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8707854107422429315212) (lf 909835984299442246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69827243729007) (lf 8855256896282189807644)) (node (node (lf 89464347826477860678582280) (lf 111060607123476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 103367511432038939215052822) (lf 3424553) (lf 9298059825442386935848)) (node (node (lf 101717107859607) (lf 84670314594330) (lf 101717107859607) (lf 101717107859607)) (lf 17114587355) (lf 3219847) (lf 9372081013107238862932))) (node (node (node (lf 112711552966797) (lf 7748542312855034740744) (lf 112711552966797) (lf 112711552966797)) (node (lf 40136939708425) (lf 137452510462026) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031) (lf 8855220865286147522584)) (node (node (lf 15944730714125) (lf 8781343811501069385742) (lf 15944730714125) (lf 15944730714125)) (lf 122609439662223) (lf 3162371) (lf 9298122869240100470812)) (node (node (lf 59927477723173) (lf 693636809342795798) (lf 59927477723173) (lf 59927477723173)) (lf 14564384981) (lf 3342661) (lf 7896161321232462676012)) (node (node (lf 104466222637210) (lf 11006820388) (lf 104466222637210) (lf 104466222637210)) (lf 1810641) (lf 5829855753602429288464) (lf 630578717978099720))) (node (node (node (lf 927837191354318991) (lf 666609714020384780) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1663051) (lf 891820483057057842) (lf 1663051) (lf 1663051)) (lf 974899) (lf 9371873814539030609944)) (node (node (lf 8191210140627843104910) (lf 130851414065166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027432137) (lf 3244301) (lf 7600878300367170224158)) (node (node (lf 1071961176664227982) (lf 882787994900512790) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 121510733439131) (lf 3424597) (lf 9298122879135705120814)) (node (node (lf 8523341879) (lf 11141038118) (lf 8523341879) (lf 8523341879)) (lf 15369543845) (lf 7379409277394614468624) (lf 666607519560531976))))))
set_option maxRecDepth 524288 in
private def p17028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16fe0cc84768a9b1534261459b802a16fc2cd414f829e2db60d3851896d709dc59c4b69862e0c4a1a0c31306220d045a74b67896212bc107810c8b270b2c2c94241852a09022c9c593049d09ae1f8826b04852d4e2df823a864b0c941894ae987f62ba25a8c373066e0c525a7c37d070e0f8a5a2c32706212cf62df8236965b0c0423b4b21886a2cb2232c46508252c5e0dc812c95d709b41224599826e1662554c2f704852a9e1b982868e670fc41f545bf8aae000a2dec373050916e613082508b630b2c579828283b7076c2d845b7834e051428c45b183ba08c22d7c3710139169614b800b046d16760d1848e8b370a5c18c8aea8b33002408a4551830e154202cc083000a138c27c80588b2f10d42038b1a8b270a0c12c8295048516461788add04a1036e07280da853b0a74141458f8596094a2c5c4670aff111c1ea40e3820a038a26bc4d70b5d038608280e086cf0d9c399456d820a2c820e8c35916a503260e880c8896f134425b44d389aa2d3a260c4cf0981130e26784c2893b134c24e408982120222042c109010911ae26a846a8183041c06040bf820e02fa25ac4d1096912e626884b889671344259446789aa119a2a5c5970ad914a62cb852889b3152c26c45178a96145a27dc54b09f514562c585148a8716c42a145478b7215fa290c5b90a8d143e2d2852089ff169428744f98b6e13fa276c5bf0b3913862df84f889bf16f42cd43d58b260f5226ec59107a9136e2c783d48007137c00144d989da000a178c4e10005021e084808681e7040c079411185e22d42086c4d7162d042e26a8b4481230444048408f8222023a073c10d01cd0236088808c81d3043407441018216040207ec10b01f911e626e847888ef137423b40cb821e032a062c10f0189031e08780c6899b135c26644a189b6128207dc10b01f503fe08580fe8997135c26544bd89b212f213ec11104f9154e0fb8b3c8a7f16e429f421f843e0f542cc85528aab087c2aa855285cf0b8c1738ab3090a2b4a173c48109062a9a171c47d08fe11ec554417f85ce0f6c171417d82fa088c0bf45038096140a297cadd0a5d1396272800296932d241274b65802e08e25b1c3ef07d52d8609d812a96bf0e441494b5d802e08ea2d1c5b70b452d6e0278377050d2d6609684e9800613a429d4b5784a6158e00185630b7e138225fc4bf08b116862df85a096ab2c3c0964aff84ba08da281c0ef00f6000c57f850296a7041404a81cb01812d4626a818d081e11aa58bc3bf099917461e28348819300fc064427d860e067c047427b84f60f8413e42ff85fe0e8c1f1446989aa11a2075c10d01d512de0f584b68b5f0f2c10984cc8b1b0fc42d743f787ee091a15ec3d707b60af22b7c36107860be41f14463885e118a284c3d50b1a03ca05ec3d50a1202f229ec53d0255143628685550add14ae2d9850b8b2e142a292c3fd162d038e1cf80e30a4a12e2070c39f03d612e407085258b96165c29244f589ea14aa2c1c3ff0489112e083844a8a3716e428d45518aa2087a283c51b0b72141a279c4f30b05152627a85488a8b17442a24b4f830e11aa071c1eb01c52d361fa84428b1b149c2c645098a3616e42c844f189e214225a1c5ab0a4f174429345c5968615fa225c0c10896038a2d7c2770485148e27a850c8a330ff4090444b8a46171428c444789e216ba216c44b07ce111a215c42d07ca10aa2a0c4f50a812d2e1288b4984722d1e2ab8560968b063c17a846a8b8717142e14b13962604aa2aec58b0ab92d0e2dc85c68a3b13d428e4b418236054a59fc04d05052c3629984f78b7a13da29ec53d161a09423b3c4d707920f8a320c311072d0d9e037806d0c8109a617c83bd0ece09a41f1828906ce091a3b3c3a10746091a399c64700d619722a7c54f043d1c16232845684d30be413483e28df31c14037806d0df11c16382806b0ecd15362a6821e85c303944a4426984d20b822ccc4f50b311c7e39982030e3d2cf608683a900be03a22cac4f30b2a0f522a6c54d0b9f17442e74b3b85120e5a288c5bf0a212ce61f88244966f10c42244b35832a07cc08d8172966710141f54b3187da0faa3e5c2cb049d144e3e587c70461139e28984e70ace0942597c32706252cb61fd83ea86df043c1b780c89657043c06440f98216082c07c45018a0216fc2b94b2183d62c82594c5370b6e140a262c4cf07621312593c32b06252c9621a83ea9647133c2624b2189a20e7c10f80e30a9e17142914b1f86520c4a2c4c3d50b1217442c64b1d84d6095a58dc3fd07d5161e2e88586963316ac2bdc5d10af52c5e0d781228a7314e458ac5a50a2515a62c5856896032c0414344e389c6000a589c52d0a65147e00680d181a2000c57f851e89d7000c274c4eb09d12c46578824e89df13bc29e4b0f8a7a094c586c4ef0ad52c2e2df85008aeb16dc2ba4119802e0462584c2a7048d2b860018ae10231034606f80d0960f05ec0964b0584ba093a296c5bd0a5913f62de84fc96070a14580c0030aea2bfe2db84e295fb005c08a45778b1615da57dc29705092be6027828695ef0b2457ac28715e7094c578cadd0ae52bbe142823b15db15c42abc5bd0aad2bae00a823a95d30c9c1234ae7837204aa572c11715c7000c570c52d0b7a137a56fc29704752b762df856295b70d1c18a45358b7e14d256cc2c904a5) (ReplayFast.packedGroup 6 0x272e4e5847f1399315e1318b3c91d311fc47442b585620ad262ac04f14512efe1318bbe985f0fd46174c5388fe29d2628c47f143d313e23f8a5c989b11fc4804c4b88fe2522624c13d1821286e23f8a1a91e311fc4784a0189062802623c4831295311623f8956988711fc52842df89d22e5216cc2df05b208c2620c9a908fe26da61fc395052130f623e8aa298770a7c0228b52922311f44884c3988fa2a62069c50f01a530de0d98b06975f0764529405982c2016201dc261017604ec01d4afb809e0dd457d4705809e0b2c1988bae8b47168c3824af585962bd261ac485147530ce5768afe9863008c47e4c2f87de29aa588cb11050530b62bc8b7e9857097452b4c278022309a614c04916a5309e12e8b3c984b12144a04c13890a304a60cc0ef1831308e5cb81390a6714cc2968c10911b058457044f9808e13e2442c88d0022274243dc87b00220034493487b910a005443d451d8a3a1732610c13f0a8216d260fc29f15fd307602284ea98370b440bd850297e70c5c5f94c19867a02ba498c0151261305e1ca8292982b11fc4184c1388fe299a608c013034a045a5c2c25f170927c64f889ce981f301c606ca67181711fc5154beb834a2b825d2c25d0ad6157c1278ba517d530261688b56972f06cc5cb4c07890a301623e8a32970b2e145e049f188fe120c4f84c03890a300623e8a8a976b093c5da84649227244c491c47f0906248a489c91308f624425ffc90b17fb11fc48f4bfb88fa12144884bf984be093a5fbc37517d22eba5fac25d170a2faa5f9c25f16911fe600480130ff10ea619d825281cf0974296855709be2bf45f5843d0825019603080650752039a15ac2b50461236602788d897e3039404d4bd184ba2f425d1c10317452fbe1f0834a83e303540f842ab840e078a151c2a305552eb612f825083e307c407348df85262f6c5d648dd8abe08e207dc3c101f5236e46e88df0592236a0b8c17102d2078a1d3c3a1074e0a425f4c04f09b12f9612e825097c71584128434386860c425ecc38f021e2d3e5a7829296070dd40278b0297a3013c2c842ab855608c22c9c04d0b252e8e2678ba28aff13542bf458b8212162a5dcc04d17a116c602685b081c707ac0714467831e2fa20c3c18717c5038626880e084570bd4233415787f60cd4122415582ae08ac0aa427384e62f625d3c3f31771043e21c8ba68193043c06444b7873e12da0fbc3f917c903ae0fb80ea97a70fe45e940c783aa031a5e1c20d17852fb61ff8242892b125420a4beb84ba2e725aac2d102f62d525f4c2f5010a14ac2334be78b4614da5f2c16f023d2f8e229846897c300445a944b9873e12e22bfc2f50afe042a5efc42f17211cce200873296eb10bc5ba4467831e119a2c5c18f05ea162a244c433055a0a421d2c151023d07d624481f4840b0ee410241bb8a8a06ea074c3a501d1132e26584dd099903ae02f80ea8123065c048433180961362196c32d066208c203dc2cf02f601ea5eec1f303612f6e14882f70525117621884bb09610bee22e82fb08f12f060058bc0975f15e4143409f862e027a5a7c2f7169e0c545d7831297b30c7459c4bd7828e109a5eac4f700052f4e0b7812296eb0fb45ba4bd185962d5a582c2d11609141e0c782f508d105b6283808682d701ac10080f281f303e410580ff068a0f0418a416782da059c0f1416582ca05ac0f14bcf88662e0a5e6c405084d2f2e17e83bd05c92f26156816f00c92f1e1ff8120921324245e2cbc5059e0b445474bc595420b2c54b490f84260f2c07f4909921e241c164890897870efc25484ca86d30db41b4858286c30eec1b040eb875203aa549c08300712a16182847887bf2f0c01c42bf9526097c54242bb857e0f7c15d4bc389f6157a5e0c25f046d2efe05d803a977b2ed420a4bbb871e0c521b0c36105fd156e16782868a03156c2ba8b3e80f70a1c280807a9773051c2028428976f0974209824f176b15a42cf4bb387d20f942248443060211e25d8c3c701f5145e05782530a2e15aa5d7c35f175b0f0c1184bab84160f0406b80fc892b14d456e8251092a04aa5c6c1b317192ea61b184a089bb10d42008b62897b0a9426e40cb86e2075406540c786e2031a0fac1f507d610d425e4ba7871e0a425a7c3a3074e0c4a598c06700c6065c047422588622cc20c8c22503210d0611283408adf08945a741db844a076a17fc22505fd0f8e112856e84d308941344231844a0f8a0f1c225046107860f0822103c52e9614a82c3051d081610284c297470ee4102821e8d231a5c051863a8c6f1a44052863697430e4c06c453d867a06e429e4b9f8de61d0c0368608973b005c11b47d581ca019a289c0e5013d08be09b853c845b0a9c147422985962c4459f4225845e08b411482250faa11fc2894b9b827204a25ccc0ef00f52e5e09c812a972b05ec0944b93809613aa5c8c3f507d52e3e2e184da80b3011402c4b8d89d204aa2ebc4470bad2e2e2188b1a971310cc156828e970f097411b8b85968e093a5c1c3f907d51376219828e87ab04241ea84dd09e2146c043821701812e061c983128ac7158c1274b7f85920a0a2a7c5c30a9d2df614b823b050a2dee18b8373062513e606f805b09f2138a5bcc06f010d2dde18b831096eb10041f54b73862e0c3a5b8c39306292dbe272850f019d06460f981910461)) (q (ReplayFast.packedGroup 6 0x5bc5e482dd04fa11125aac1b516a914e60228538966715a42bb85928ab701342ad40d1808e03422e2c25f167912d625a85c5063507360f681cc865b0ef417b823085230fcc599423d88720cb411e838b05212d0e14f8bc082530b3c14c8b3e807300e40944b139626045a58cc139036a2c4c3e34abd866e2ddc11c4229852e08a2295c2c9052e2e1a1eac39107aa0c52283c329170113d6241847f15790f9e1958b8087ab0f9c1c883a70625098e131813d01ce2f8a01cc06f0071084e1c7831281fb084c07e438188720e021aec1c5024e06f205ec107073a025405e4321822200d42078c20863b0ee403b845509e9061e0c3807704022d0a16ac2ed08a6061c58c82d483fb07f41db80f2817f00cc0e3835d017d087619083128433141c295831c82db0f5410c821d018305b40604b2b802230a225cc1eb097116561da82eb0b292a16082839f171e12da210c19d08422a12396c49f04610bbe08182ef00da1bae1db8508879707541b88b2a8203082c08040fd879603f21b7c04106dd19461818cb28c7f18fc375865501521942375c0a3014a1cb231fc6f30c7e029c375455189aa154218ec2f50639332e0f6820903c502b60dc833d015932be1938cae8fb3002c00887d8991b10041f68c8c999306e44214b43968603ca663c84308fa20ea662c83504ba20da4c9c835106e097441e42bf857e25b6130826314fd201e4c6899304c6201a4b4c96912da0ce44b54cc3942a11fc5014cc186560c42299c533025532fe242899c87030e041484cbd802e2b7a65dc485104532e62428a689553222c0b089b2874300d4044436194b20a6451f431d831e021a16cc32906c109a61de83a1063a0b641188269155114e600680df16dd09be0968539015d090e1378242996f0c9c1b0c361062132d65878128892307b40f1436189220d821d3c491074d32be2488cae969f12445a741cd89220732640c49119010ad624882b485b3124416c4bd989222f62151c491054505c62488170865b12441964165892205920b3c49102cd06462488190868312441a0456f892215ba0edc49103b50bfe24882fe87c712441f14269892209a23b3c4910ecd08c6248823083c712440f14cb380ba02425e3c26d178e0fcc5f68245087e32c6243842a963b100c58e46918d221af264ac2cb167d320e14a8b0297ab0a545a94bbf882e128259bc3f5166d0dde1bb80d296df03bc5b7429d80920a725dbc32906212e465ea803895df0b3c0cd464f88022c92301c7210c0600cc32747d38e4a1d1c03b86f68fa3005426c47cd968a0ae23e3c017022d175e14a8aee8b770fcc6414543801204dc57244ab85922c4224ec4311721124e2558b62825f051c202812e89231f1c23f87d288d3090c12c8562882b10bc5c143d38862319a1e8c0370bd10e9660b81de83a70fcc64a419583a606540ac436b84ba2d2a1b2c29915dd0d5e1b2836b0621047608d811d092109961f983a48437092c132421587a6086c10a83d1089e11a42eb84c286470f941f4844084db0ffc08f40cf86ea033a0f2c7cd08fa1f420c4c26d02ad058e191831280a704e400b825d17ea2edc5df824f169215842b5852d09be13bc08b8415025607940e483570ac6014c0b185bb092612720b1c1890a86058a5dfcbf5087a2eda155c13b04c214f20e6c1cd05552c365b0813b161a2efa46fc40307d50e9e1d388de8bb70c1c23c45498a92176a657c31107f60d82598c491091a0db417ec1cf0941018e03182fd00fa2cc25a7c3e9169e0a4246fc35f11bd32b6130856286c30d8412245af8b5e123a655c04905320a12654c9f3194f11fc4ff4361848e0d841894ca5854e090a651c17b146132862018b628a3306bc28c422f84be08ba01dc00700752bd60268af4983f004460f457f821215fa2c5c4d50b1501ee026807a9563271c5584bd988722f62071c4d101c5236602688d8830f0bb40c34c9f965602720f7c1ef03bd327625d84ac9527098c09e8a9280af015c01c4c7f827231fa182c3050b7d326e2028c9988722d8a64bcae30b3132560a88120966f12ec59b4bf7809e0b245fb4c938882116c2564c3f887230fa60bc439182d30e62428c3899030484091814502c922de64088b6992310a40ce847691bb136446e4af982a207da0cdc37515f1023e17e819b011d323e25d845d095e2ecc111810c991b11b42134bbf802a2efa645c213099913a62748b0698cf12ec633845c991312ec2484c87836a2c1a642c0bb0159320e0a3811e9233013c025891890d7120c4354c81826207da63fcb13022931760258c5c98fb31d45154c7b88fe29f263cc47f1332255c6118acc9437286c5034c75982630122cec04b01de31d427240d3809603bc06984e48937126c2ce4c7788fa2aba63acb15015d31ce21c82929647121451844f5964603cc27a85da98e3121461e4c6f88fe21a2565cacb153931b63fb8ad788fe1ffa4e3c47f09062b5a4dfc9bf08fe120c4e34c6b88fe29ba634c47f090629f2552caa508f62a8a633c4ad18cb08342664c638356048a5d4c1cf1751312e625893898c328cc507c47b1469262e4c4847b13152706508847b141d26fe4df847b13812ac6557847b1561317e0d98b5898bb04e416f4c5b88fe25ea62cc48517f9315e2428acb88fe2b2a2d1c47f13bd14de61b817b0b4614da4e6c00b18ad) (ReplayFast.packedGroup 6 0x6bc0b9805100ba117c35d80e30f1d117e05481c50c021a5438a8713031e15b21dec45f0e961cac37880a90779117e22884c10ba617642e1852906da1d5439886f70fa61d1c05481fc88a31d5c3ae87490eb61aa41a784d108970bb454243bd8ea21bc4391831d0e8106b6082867d0cfe1974332867b03d611440c281ac8743236c06f887280d71a4c2f9806b0d59028e074809501450e0e1a7830086e30d54542436d873612ca180c4d107360c021b4c3dd07c20ae21b3c3a3072e0f6c15c432183e605bc0d8430189b6170c25942fd82120d444a8422787ae0e8c63342058152061a101c211032107b60e28127064107a621884bb0332076c0f184b1095e131c264838303d20f8423984a083d31cb423c41e7886212ec257838507460f0406b839683bb0e8c1dd823083070e1422e84c90921028e05181830e1a01ac3b7418380da01bc37d40a38c4e028c30840e986ce179c2ef80770bc1029e34886370152029c31a4055980e0152069c1570b0606c202ac3f508620fac21883f50976110c246841700aa12c45e184ae80ab0fd425d848d0862110c20b81d500aa0cdc0698311191206bc0f683f5097612342188443082e2cdc18081cf034610ec25181e7044608340ee820b08f20bec1c2866b081212841d1815707b20e5c15680e9040e0cdc05b8183130625944cd899d12d62c644c741e7991207b41fa84bb091a10c42218417039e078c238845f191e077a0c1c34d06da079a0a9c3a3077a2cea069cb3719120fd425d848d0862110c23a81ed03ae105c02a8337039e06c40a983d906e20da40c184710812101c0f181cd03b6082c05b811f02b20c4406941e783ce02a405386470c8a18d40c9864a83cf18dc0f383b3014a193433186650cd2133c1758a8483cf1bfc37e870303270ebc17584d11509034e1d18373072e0ab400c819303ce2ae44ad801501a5079e19e847f1521064e495888712c221ec06840d3923e267406989c483070e8c1808479033a07dc15c83951975054e64483f5097612342188443082e0bf202acb3708620fd425d84430602123464481cf02a611d41d1805504620efc25781ed177e060a02acb3708620fd425d844306021234644849f00aa089c0f68479095e116c1f5405599120fd425d848d0862110c0a98475039e01540c1cb8b036101561fa84bb091a0d8c1b68371093e0d3459b83a30862110c1808c89039e10ec2518bc3095e07c402a81e305f607346658479041611340c987b70f721d7c3bb879f0d021b5c3d5878b0e2207ac0c1839f03cd064e666820503261b7c37086c90c761aac35886d30d7a1a5c0f4818303cf0bac0e38ba28327041404a86710d161a2433c84cf096616542e54055830206740c9819f0a9a333410187a70ec21a243aa86310dbe072c01b805503ce0254225420389a212cc2e385c90b9a151c278831b074218ec35586a50d62041c0f481cb0aaa080c37043a1812a19c432d85eb0caa015417983a08a9b1edc31787b90ebe1d2c3bb86810dae13440f481cb0406153c25b4475839e10c41c2845d041a07b40f1847508e2117e25083d918cd054e0a9834d1699054e5bc8152835b07142a64153991206bc0d68093166e10c41fa84bb08860c0424681cf0876128c5e383a30462127c1b8836306220fac5e184af191e0e5c65d82ad089a1024238845f01d2054c0f181f9041619241028ccd873a0e6c36f4205840a0c6a324c7770c921edc38887b90e961a043af818503d20ee40e5854c840b15f427985cf0b9612cc38b82050f8532ee23c822303bd323e06a809a978710c41fa84bb08862f0c22d8c8e978f32240d6843107ea12ec221848d039e0e1422e820d03c611c42664b7987b22d3621883f50976110c2468c89039e2efc1f5403d83ee00f45e44b0d84be0b242b143df9782002c1ef492984ba1192403c1b316191ce60a88277178d018607280608e4f06d4095466b89ba2cc227ec36d04f1129625d8b4c8477129422c409f821e10e41c7829505260b0c5c3405b89fa155c02d823b01ba027a326c66b015219322a4c9290e4e24b217fc7390e82201c3a541bd893207fc0e380a705fe15240de42ff89320bfa4a8c2f309b5201e125880690cf1aec36b84990db51c9e19c892a8e3f256c24289508c93040c08386488c5f042408285f4863b080418e4153833a054a30cc18500622de22f4cc0710cd1536267854c87630ebc1d8874883ab0dc40ea84a083f71c7c0ff81fb0e4d0f462f483d10c3d17a601a80310cdd028e31786010bd2186410180a30639131609b813910550bfe0ff84c4857b0bfc1c582bc994b0f141c24af395fe2d1c5f242f995e60a0211ec485105108b621c822d194a2c2417c823c99130fd46444c9d82722c4a1c2c43119390b061c283db07ae2d7c1468433058131be2418832832b06bc2928519032a123a636c3f105b1026607280988a3f011c28f4c29906611ec4184c2182de0ac459b470586ea1c121e3c3fb064e0912126c25f00160934143833706e62dcc11c4101878e040255ecabd04a1033e0828103019d2f8e5f1800b002e20525d8cbb106292f8e0058be3184220ec0058c6e9843002c65d4be385ba2f8c61083fd0656123a610c1af05b92f8e16e8027035e0f2c195809c971f11f43f24445982a208a13ec42f04f90b7600a800b18d909f61fc8b89055a))) (q (q (ReplayFast.packedGroup 6 0xebc1d986ee821304241c187470eb21cfc39287d304960b52084c72b0de21c8c3a082050e99040e08181090bf9064604d82e90322017c64683f5018212ec6448431091a073c5e680a3081a110402a843b094612bc08380d503f607441d883bd032613440ef84990d3a1ca41b8872a83bf11443a841d18e861d5c39d874b0eaa1d4c10a83b503870d54180409b80be32341fa84270182026c0c884bb086211040a98c89091a073c5e680a30806127c02a843b094608c41d583bf071a12bc2a9810703f60ef415c805100ba0c8403f809303861d0c23f89088387064c07186a909321a720c9c75d09321cc204dc4bb191210c41fa848d039e017c5e68c8d0146110402a8b6b02ae194404d419180be32341fa80c1097610c42208153191212340e78bcd014601541c2845d18ce08341ed818302e2065c15c8b6b02ae026e065863f0135054e2188226818312ec21883f50882135c18881e681472d9c10381c28137029402f83f5084e100c5e684bb0862110402a848d1912073c21d84a3016e03042578385074603541888107013601fc46b409b80d22e7c04d83b101d21f4c051835309a20ba45428460820f08240c840a3973e03a43e980a306a6024c0ab846101c6037e02882b881830c4464483f5097612340e78055040601fc05b805f084e100c5e6849f086211040f9843b0946026c06081e309920ad40b981af01d6028c46b40c18976017c1fa8c89091a073c02a80a5086211040f9822302d2132c1eb83db067d029602f83f50976123424f84310882322402a81f305420aa460b823107160e1422e84c903bd028e0748b9f06a615242308193012a05ec391409b91aa25a45cf405f897610c41fa8441191201540f9848d039e10ec25184a103aa2ea459883e107b20d3405182030136017c1568bbb182e154c06080a5166a11840c9844d19161334111820f02e602dc31f81af124a220c06f895c81fb20043eb80df0fe502962a98131008602940a98107006e03f411582c703a20ebc175830105de18ca0e8c6d503a21eca177c107075e0c043718783073a0254037816c858f1b743e081d183a2147425b422b8c561b643dd87b50f5a0bcc26882c681fb00dc07e41538262010c0a982f3045618e434186850d0219dc26a82c7875e2a12115c2f302120b1c3468687045619ea163c03501fb103c2f440a58aa602940a9866f0cea19c4339866d0212112a060c197058d029608385530922029407e8021121d029606087a10c3e1e7c3cc87a30ed21c1c26a839f014903061ce80950182188c3d287a90f361dac38484d1014b080405282ee81831354060860f0c3a17fc176820100ee188408383af014a1422060c18d039600c437c82f5018112462f886cb0d8a1b2436686c708970bd4115c3af070507b633a80950f45064e23081930c0a1cfc39d873d0e6e0e7c0f641938326112c17984d109722a142e4844704561d4c1d787448327182430381930c191186350869f0bde1a8c35286a7075e0bac084830088971d3c3aa87470eb20e740f64369875e12421aec5f9012a18aa144c4b7012a1eea0f6c3af0b15054e2f585dd0bce17940c985ec81370fd425d8b31191212340ea81cf094210c4220815309620a2402fcc8900aa07cc1fa84bb091a073c069836902de017c04d81b082a7028c1fa84bb091a32240e784a107b20834266846117bd028e1fa84bb091a32240e784a107b20f841ee8b31175210c4220838506ba07b405182890f9a054a051cc8907ea12ec24681cf00aa10c422084a1095e2cc41ae844b0145130635b84990d9d124617583828147028c64483f5097612340e78055086211045d484a107ba0f64257838516620d740f680d506e6075c0ea81f303c6073410580b702e6034c0d7836917761244053847f098211f445980df129d130623e89bc892312444af848512c1124623e88870a3e24aa051cc8907ea12ec24681cf00aa10c42208ba909420f741ec84af070a2cc41ae81ed01aa07540f980a30896078c0e6820b016e034c4c48369177632fa225c22303dd0d761c284bb086212bc644805503e60fd424681cf072a076c069816906d1035606a8552814712ec21884af070a0fd42468c89039e12841f083dd16622ea40ea844100aa07cc051822302d207bc1ca833f81a60ae2051c4bb086212bc1c280a117560f641f083dd191201540f983f5091a073c0ed81cd014e034c0f680a3058f32cc046c019011907b61568640814712ec21884af19120fd424681cf19960e145d5807f00aa07cc0e681db02e60da40d78bbb0e3e028c43c80df11c103ce1a7836d0b82173c29385450b0e13040f6844b020602a40798301067e0d7416387748897134434d871d08961c3a0f6c4d10f121b0c2258796808307cc0e781e303f2010405081ed06da17042e7852709821ec438c878100ee03ca0f6c77f0e2e1f0c18e87ae808307cc06383cb012606bc0b9805100ba010404286310efe1e9c3e08793031f063c0f6408586da038c2e486d30d6217dc34b86c909e201dc0c282f30109117e0f981cf03c607e423a845f0e221edc3da878b0dae040c26884b9031a07140f5854e88eb11d40e2849109821b6c3be87bf0f7a07ac1ae8521020a1542248c5d30baa170c290835d0d5e12dc3bd44758f221c043b2831d0f09117e0f981cf03c607e405080c70126) (ReplayFast.packedGroup 6 0xfac2028b750146106c46f81090136103421d80b1070a07741dd82e905420d241a58b81015203560b38bdc81a71de404a865e819b0a2425c868c8183135406680a7020a16cc2d685c30972071c07081ed01c602541ce85950d1d02a60508107094607e410580b3010a0304035c0e1096e17042e48527088e029c0354085810a02a436685fb0dc61ad40c786c0818301fc04a80e90742191c0d683b90cfd02c61e28c648083017c5ba8431008202c41c283c518cd02c602083f50976123464481cf00aa07cc218844100be127c05e80a5020e01741f5840516ea028c20d88df0212026c206843b094607741dd84a901aa0ba41a4834b06122e0405080c101a6071c070839d01be02c4071831b0b0a16042918447014e18cc3c186190d19038e1ac83550ce9037e03f80de81c31e8c3dd878f0c5a063c3bd40df820a0e7406f818d021616cc279831b06aa1db40e1862481bf1c6c3d486330f061f14100806d06aa133c37540d3814210ec1cf84b70b82171c2e485270a8e111c06980a700d60c6c1e783550c461dac0b5870880d71eb4389878d00d618aa069c20b03dd030605080c10162082c07c81e300d2060406686d50dc61b9436585f90db218f41da8355006a0e6c0b640cd88d616ac2d985ad0b9e142c2e180d306da03340e340d38bea0f4404340cd8dce1b040ff83b5089e130a060c07f010a02a40e385fb0dc6070c35a40a989660db41e686d90da21abc0c38694810b17042e48527088e0214053c18d08d5021636a86bf0d3217e4035c06d03f901061fa84bb091a32240e780550862110402f80bd020e01741f5840516ea028c206843b094602a402082e907b60a841588c6709520354035808510ce0db42e484470c82076c0c0846b0dca1afc24c86dc810b12ec21883f50882017c05e805500ba2dd402082a107b6319c054843b010901ae25d843107ea1104246805f093e02f40528c89039e015402e8b75018201fc63383eb080a028c46f810901360a5421d80a713fe01ac042c0e1019a1902035c07f00d6245c55f8ac702f60b3c356406b80fe02145678921059601aa042c08512360b2402484ab0be61b5435c818f0d59029e07188c1113222ec43c808582f60b44356404187ea12ec2468c89039e0154218844100be127c05e80a5020e017405483eb080a2dd4051841b0212026c21d84a304620eac06f8183077e0e2c06a804116d6010c15c805102e205a40fc80a708be03cc04240a781c61344053404180aa12ec21883f50882060c06a805f017a123424f823107160efc06f83ab1912073c052810700ba02a426883eb080a2dd4051841b0212026c21d84a301a6055c15c805102e205a407181f9008220c4053c86706da0e6c04285c90b861304223811105fa17e2020c0a7014202dc0c9847501e601020c9c0e310ce0db404285c90982111c08880350bf1029e071807f0796029c1e888d7010a03cc07480370981034e02a84bb08620fd4220818300be02f4246849f04620e2c1c6856f1912073c0f983eb08360c840698366830712ec21883f50882123402f849f017a32240e7805504620fac20d8385030613240b4819316720ae20c9c4bb08620fd4220848d00be127c05e80a5191201540f983a4832304142688a8507060d443d040df96ea135c1e0838480bb0c0c0cb8cb300ba0232054cc8907ea12ec24681cf00aa041c218805f07d610145ba80a30836110424f80bd014a042404d843b038e02a411883ab01bd02a621d84bb08620fd4220848d00be127c05e80a519120154084809b07d6106c0e7840516ea028c08381c711be103417483db0542319c06084a900fe06443e087830f2a1c6c3e280a909320c720c8c18d032611ac2d9854b0322070e229806f0386086447781af026e239a0e3c79d0f0e1dcc314818f0f65037e02f83f50976123421883eb0836110424f80bd014a042404d840d01be1ea431987c10f761e0c1aa82eb006a062c037821b0a1a021a06fc4bb191210c41fa848d039e017c1f5840516ea028c20d88df0882127c05e80a50212026c206843b03262ce406f41c388a601bc46841938c4a18c430d86150496049c2298a1681bf063408585b30a9616ac2bd82ed01be06463bd877f0eda0d3c01a821a81bf0bb4229806f05a6119c13f80de82a712c41df84ae82170bb4235410988620fd405fc41d07d502f65ba8152814b0bdc19687670709026e1fa84bb091a017c24f840d08621104644805503e6073c21d84a301360fac46f8b75080a106c0518153021212bc1c2810701aa07741dd82e906060d2c05080a50162082c0f18181017e042c3a7875d0e7e1cc43538659099e0d540e38747076a02f2085c36d09721a8a05fc5c70b92146c223846b0e7a195c30580bf0e5d0426206843b0946135c10183c50ba208c41a58b8105d20c0c0508553014b02941e681090b5a170c2598747076e1bda084c109076e181c085874482131bd426986e8814b029435087370c0e1d143a08747073e0d542bf40a5821202943ac8725030e1bda084c6f10e46061c3a640a582060db418085c106aa149c376872102d6181204dc05f07ea12ec24684310136106c1f5409b814a12ec644843107ea12340e7805f179a3234051840d0882015421d84a30182026c17483030322080c08181090e861bcc39d874b0eaa0edc0e141098212)) (q (ReplayFast.packedGroup 6 0x241c41b804b04cd09c623f885c84df2f64606426d809613a2133c009026e0b7a125c017001e227211fc2c916ae0c34580422d865600b2115c32715d5089e0bd84be840f2d141038b2e843b2c9c1038cc084370b240fc421986460dcc2eb42178092222a10ac25f03fd08461e38259006d083e14a8ae884170fec19a8157048e082612c82951621081e19b837315ed08161fd82d8840715e4655420185922fd20ffcb49049e0c5c2b283130aea2a9a0fecbc115da32520fdcadd17f107e65ab8b51160107ce19b85b883e30df419241ef809a01d20f6c009027a2b920f5c26105922ed20f4c4ab00022e1a0f3c4d91859077e09c80fd89d62b9429d80fc83070c9c0c18340828b0cdc0a241dd85322f820edc3391759075e168817b1969075600a88dc820b097c5b240a3820a126c05141d1862e2d2a086cbad0a5e04320e7c0bb0159034606889ba839b0df40b141cb84ba08a20c0c2750301071e19b8b44838b06e403841c3834a24da0dec13914dd06c60d981a0835b120c4be41a1961e04aa07dc0fb1761067e18983a7062906662048bde832f250400989d683270e141e483d28323013c3e840c586ae03120c7c3fb064e2d141f1823e81c30b5c070418d86f608720c5c8650176255a0c3ca27175e26b20bac1f302e906160cc842a8307099c122418184e208c20b9c20d03dd05c61fd822c82db100c112416b87760f0c1454169864e00b20a9c2310ade0d1418a414596fe2bc456c40738af201ca0a1c33b15e905061c88b4e827f002464b412785520a841184117822e003c0028818822f223c00487e0822312144d7410d826e1f1a085c143028a0ff464081098356078a051c0a30a5e16e2083c5690aba03fc1284105827a09845de85b88207013427540ff866e2ddc5b24037809a00da07ec1a1025503e61fa88bf08fe22d2079cb45165e03a619b837315e903560bd8c3716520352071c25f0ac5010e05c804280ef005c03ac4e309b215d4039c55f16f901c6038826f015e145c58a807509c901c6038856b04a601dc0398b5880e313bc26c80710259038616d823081bf277c23f89ce81af11fc4f640d580962e62069c009001e1f7a068c47f1385033e23f8a42819b04e40098ae31821032e6008a82818f06d405340c19922108a05ec317005902de2038bde8153098409d84ed0929029e00481371625029602482991399028e09e8009022d026e0258b6e812b0cbc2d7409184be0f7a046c00b0b89021e4b68cc4810b013c067407f880a2f5a037c0170fb101b6159816f17a609b41ff83f717da122c2168449085e1082035c1610b3101a662688f280bf224c23f889880bb0584539405588fe21b2020c19f0bb500de1658562806b14bc08a4033809a28a2018c56f062900b625d83f50862123402a8031033200b41f5841705f500b66448055006206641fa84bb091a073c0f981e3006e0734105820d070a07a4019802d060e127420b84a117520f741ec803506420234048403387ea12ec2468031083e2cc2016c055006210fc1fa823f191207cc25d848d039e06640f18037041a0e141b981d7086201740f4843b094600b403f805f0082118c2048407094207545d48b4107ba0f641a6863f008602dc01a810305fe0c840f8887b08c203f4301803300d22e7c3e9806f06d21812034c8c510e2034446940338e6e181c019865280bf322402a81f307ea12ec24681cf006206640f18037041a0e1420b8492806f10c41fa84bb095e131c01b405d84220824257402d8262015401883f5191207cc25d848d039e06640f1807f008211b426384630812101c0ea8ba90059010602a803107ea322425d848d039e0664218803787d6105c23c83e1094100d60f981af062205cc5c483968063322402a83f5097612340e784310876128c220805f081a127c05e80a50212026c1f588df16ea101420d80a3006212c4257815309ae080c086823100ba07e417480690ba20d2c1848b810142154c042806b020a01b40498095018e03a401b8041096e085c0e285c9006a178a01bc1c70c961a3401b866080db0e7404381c701520c6c2be85810a4e111c053871b0f2a07f4036863281530f3c1aa870b0f52061c3b64087873a041402081eb096e071425a85c1079e0d5429386170dfa05ac3b140698976322421883f5091a073c02f83eb080a2dd40518441017a127c0188153096212bc086822300aa07cc052820300ba0ad426b841b11be042403480c7035e05ca034c07f005b010c05b802c808313440f584b70b9217342238555014e06140c58612806f0edc0c34031897632241fa848d039e015402080930062083406a403589e2111c04380a7006a19ca018c0a919120fd425d848d039e01540208093064210c422081f300be127c05e80a500ba0fac2028b750146106c084809b081a0e14063803105d208c41c5833e8063024c07581cf020e07cc21d84a30196063405380c10b6a16b403485410b86034c07481cb0362044c0a083d1006e00c41b68624819703340c5818506ba1782063c0c70036032a069c3c10416035c07f40cd81be033406986b2819b071409380cd0dba1b54372863d08aa06f2066c0cd0b8e14fc09f83d1012a1a1c346867b075e064206fc6670f1a025435f40a999120fd425d848d039e01540208093064210c422080eb00be127c05e80a500ba) (q (ReplayFast.packedGroup 6 0x26c12480ab0152163c3e58337176e0afc12489928157012c178853509c213642b58c6d015600e40c48a808157012c0c488388137012c17885350136289c09b80290301026e137807900a6018c04d804b05e214d406a409b80960bc429a8c6d0136065c09b80ab02da00a40a1807515162b9c4bf4143930a2b9c55640ab815629fc5ba814283770aa403a8a72832f31b404d804b106e20d40b68075107d05e641280751059026e02582f10a6a20e409b8a8f005226045738aa280c7018c029809b009605e40c5c13701f905e6025847f10da03343ff409b8096026c03c818902f2289c014804b05e214d409b818194662b9c4b7417980960bc429a806300a6035641b883d027200a40958cc91005026e1378063013502a602582f110722a7c0548aa28137012c0dd8a2880c7014c025807904de018c06a8189013503560318079032e035206ecb9503ae14ec19b8577062a0dcc2ad40d580a61374025826f061a09bc41c406380a601e413780630136037426e8183005205b4025847f02f201d44c880d5157505e6025817901aa2b5206ec4dd009611fc099409b8096137404d886504ce0c7204dc2f10a6a321c18e406380a601e4137806301ba026c0c0818387e2060a0c0c07900a6060426e804b0552012c03a816d1559060603c805309ba05b4025818102f201d44b8418180960bc429a81b915ce04dc1634179901a099c4d040dd8052026e04d83f10c9e0372099c85d04ce2b1a06ec05301570a2454b409b84de01e4029813300c7012c547802900c605e44cc80ef09ca2c540558311062a2a041f882691639018e014840302da012c0bc818101de0cc4272855f162a02ac188831503e20c5c1b98b6516ba026c12c829501ba095c03188a081570cdc0c580aa83e30c4418a831706e630ec29c8954830300a44cc417980962604178853515ce04dc41c4053809601e40298179043e07c414d801704d60b2c00d847f05420ca458f831106e60e1c19b82f903020902150c2cb132203bc0d981c90a2d0a6e0bc804b00f20624135c05308fe007c528421f80a6087c23f826a8363250c49d89250272071c0d8426b809609aa136c01f1279087e10f8013002e05e4029801b127624941f880d50c9e251a06ac2cf01a9087e0bc8053009601e410f818908fe09b402582f10a6a0a6c5cb80cd12590a6e00f8ac484db012c23f826d019a00a44a9426d80522b12135ca6f019a252210fc04b0312006c02582f10a6a087c61b801f09ba293a10fc47f003e265a0efc2ff03930cdc66041bb85e214d41a081390e4e03344ab417980a601ee1378c4e80a703c403c826f02f2014c00b82051449014e137807901e205e40cd807b145a00d45128329163e03a4188403582720b2c12e8053006a1f2a03dc04b18da006c4b7807b18362dd4518419b84de28a20bcc1790096062451441978596012c0fc4189859607e20bcc0131271057e1938b6a8267012c0998a7f028701d454a4133809613642d4826f16ea2a645e28a9702f6116424b826c81e3007c513408580e628da03dca2500ea28ba03cc07917fe2fec03cc079010a0024414826f010a01e403d8017147629540a182cb01e2299408a813314cd03c606a80f08287021403c8017147604d65248189032d04ce1658a6102720684078c01b12e901ee042807901e201ec1378a9d05960004105819681e301e404280091076007c548407b802e2a0a03cc08500f20cb41ba814308fa00244bd801b106101e603c80851872101c590807a811310d46504079810a0cb4591848500f101ee00b8c0280f30dd4004800f00022bbc0bd82cf00f615cc07780f1161614d42d08079172a2c1c22b82f5026a04cc044847d03761412042c085181905765308a2b0642299a08ac4350e6502165fd826f010a1c146384085822a02145ff411584de021448c81151456077c53041159232292417b8267003e20a2042cbfb054209ac61c804b09b215e4272850f09d6167c29d853104de0cfc0428aef05be0c940cd82c5059a2c0c14d801f098a04540ae815f087a0ae45cd81df0822104c09581790f920d6c0e4821e864b0c9453942df84de0cfc02584d90af20d1457d82df14490d160258a6b03be28ba19fc04b14ae077c514426b98720cb419f8c8304d50cfe02584d90af22bbc1a2804b09b215e4577833e868b2bec16a433f89ba29ca196c26f18e10a86137832d18720cfc02584d90af22bbc02580b7054229b21a0c47f15990cfe52b8c5d016e296a196c16d18710c962038b20864304e4393431d88fe2b3a18dcabf08fe2a3a02dc05b00050c361338aa0860f0c5c181c02d14c5080e26c820286030a6418c8b2a85ff06cc2ce42558786095417242db803220a2151c47f12cd06860dc833d03410a4e21c82db051e0a4c1c582a285b70b6c07082a307010bf64a080cd14c10bee46780cd12390bde26e8a6485e7004c49d42ef802e1fe2176c01714490bae0d2888c85d3226c23f88aa827f006c4b8404384b2010a02bc00f05e2138409b825f027e015c04642df83be28f216bc8a318da21f216ac4dd14810b4e5d68b47020900e600b813717f2097c01c42c784da20ba02dc05b15c10ae62428a2c80b7068c02d42b3817a2d4a156c403193109be603826e85532094520826711e90a8609c8c5d09d629e4518853b0e4d0a2e2008ac68513) (ReplayFast.packedGroup 6 0x4c00080b50596082c0048013015a006c3fa40ad8596004c00b81b1002625644958b970a760fec59940998026003c43e85071145024e03d80531882037401a815d01320024009809300d620a40298c4101ba00d403d815d0132004c004809300d604d204cc013001e11fc44085071179024e13687f480e300d406e826f00a63104038807b090a004c00782d7016a11fc0048013012620a463687f48127163414a80ad0b6101ee01a805318820574009800f002e227449d806b147501c601a8009002603740ae807107e211fc03d8093030621a2049c7fb05b2215203dc013003e01ea038c15d006a002400b80dd00a6310423f817d022e1fe4035884a806b01c401a80dd00a63104242806711f101c60298c4101ba01c4242847f012602b45dc409384de297203dcac118da254a038c0dd00f601c4026847f037a03f2038c03501ba014c620848508fe01c40c18a6680e32924033c327170100e6465801f0fcd00d601a803880af121448a4039989a037201ac0dd019e09bc0298c4100ae037401c8071090a013401a8093034a033417e854308fe2dc404c83371772292a01ac1030a7614c4242804d0202068c01a80e50a260c5c5a9829500ce056c57e813907ce298201ac035172e250a038c48500e202d201cc05701ba014c62080c7009a13642b58039034a11fc2a18485013229442c780ad866e2dc45334099803e20c201cc04d05e2144400184f709b215ac081853b090a04040d180db0b1e00e419b8b71128220a404c80c3017225d40568a6681b7068c02684d90abe040c298840d01b603942898099062e2b7c5ae8b65185e0a5412c806702b62bf409881190806007c01483cb085104661f38a488203013426c856b094611fc570854302b604043e5858f066e2dc44a087d5052a06045a9410192921f5414a8b53062e2e04414801f1491036e49e801f09ba1fd41338946818f09bc0298c4101ba036c038c1a5090a29545b8833700e2209c0638a5c80e3007c00d8a4712e606cc03840db80ae09bc0298c4102ba02d649f8a5500d703941c98b711742036c05a810080af037402b807b009a03340818531034a09bc0298c4102fe28f408c806a82ff0374137806b01ba015c03d804d09b215ac0818531034a11fc0298c41023205740bf8a370b1e0cdc5b88ab882ff06942018ae1044a058451f415d890a037208cc29902322d4c0b0831706322e04183407b80f6037202bc0dd04de015c035c89d114201ac4528139009a03f2035c04d090a228c03a80f9114e193c0b688a90436227a02bc05704de014c62080dd00d6307429d817f02ba28f409c87271485057660e853b008a310414c8b53062e2e04242815c82ff0374067826f00a6310406e806b008a13642af84a305322e745a98317170205fc0c0c1e506aa13642bc82cb1772096c14083ad06160e641bc87cf0b1105fe0298c4105322d4c18b8b8101ba016c0b08485149205b4531406b87ce315a02bc05701ba11fc440405780ae060201ac035032d015e0228c1d000614c427b806b1276015c549894302fe24f20c0c0dd04de31140c08ad6806b24ec01a8942832f24f44a08925068e2dc20c0c0dd00a6310400f893d17720cdc5b88c2482ff100c112894481bb014c62080dd002605fc463891107ce242a0bfc26f01ba0bb40048013127228a40bf8a2d0272208c00d801f12de289c16581a1146505fe1f882d9104628ac00d801f0b1a25bc5138295067616c20bec01f1569037647980dd04de014c6208a29180a28bc5158b81009a0c9c03a8a24828b0b3c1b98b0081bb03740298c41028a24345fd890b17020c5c5b88337072602c405b8169120e0dac4824145833603740298c41180a28b40c08a2b016e05a45128035144d037626e81450336014c620817d11e630145188a2f14562dc406e8337026e16c44118295052e1634512417d91e6066c0a28c05194601345138a2b145e28cc0c18029144a25bc03984ef162d051613780531882066c0a283ed0c9d05160a2891102f2242a0a2c145049205fc0be818182f228aa0beca31024a05ec165817d14660ce457a877106e602c20bcc39316e202c622e80b1070905161f6843111be289a0a1cc3d153904ce14a85bd062503a66388aca81ab0b3c59f40ab84be002426c85910abe02a619b8b770209026e16481fe810b0fc42c682730c9e0a5415788d1028a00c203cc0090315014e029806880c72c9c0748cc080ab087426e884c80a70154029807900c6081400480171049018e0298055002600243fa405580c6014c025807904de13642b5809b00aa021405481c90b1d02a61788535015204dc39384e109b215ac01c8ab706520c4419b85b9159902a60c482f10a6a218409c872710c9021602582f10a6a138426c856b04de31b4042813700721c9c0c48ab6810b012c137818900960bc429a84dd10c6321c43240558136014c04280550096062a02ac04b05e214d4054802900aa04e45cb8727101d02a602582f10a6a215c09c872710b9021604d804b00c6014c03c826f18da02a413380ab010a05b426e81ba810b0bc429a81370e4e099c145822509b2021452640ab809609bc054826704de137452d40a998da012c05480ab02da05e2055c2f10a6a211c03a885916ea216c64381328153214c01481df1011026e02584d90ad6018c029807904de))))) (q (q (q (ReplayFast.packedGroup 6 0x40e17989d08053007c0148a25019e00a601481030016208a081c00b182903a616e8835000e2532072c2dd100a001c49340db85ba2094003893a805727ac0048850800b00ac40e80051129035e00b89308133026400b800b102d0286412800913a102664f180091069025e04b87e9002e1fba04bc00900162392044c089109e00443f24089800a002c45c402b801600445f187da805300a44798c4d0053025c04c8169014200ac06d808900522a2c07281168053028401580db009a035c014897a81af06cc2748a78814311fc06b802b01b6040c05085a70052261c167817b092e116206bc02b0372036c23f80a1820614ec06b409981b6028465780e90131045e01489888133013426c80990af200a406a89a3052e2642074c0db011200ac02681030a76026461b80e51515028665780e90052013405040e981b600ac0dc847f01d1036e04b85970111028623f897f00ea261204bc0a1012e2b6c1b9804d09b215e42ad8ab081430284634898a814300ac04b80a1009a136408b81b9155e2acc0bd80da822f013401584e91561039602684d90af2040c29d80e501ae06e45578129116e2e52072c04d00ea08cc07481b91559035e651812c81430284026815d0055025e04b80cd195e13d204bc0d7141e08cc0268407089a025a06bc407009a022420a807518a5022601580af006a0224471802b015e00d44748089805602240578035009a035c072896713de051456d40e5806a273c02681b509d2277206bc02b011202bc01a804d01ae00ac05780890372013401a84e908fe279a06bc9e9022e27ba044c0af005600d4072802b011202bc01a802901ae057c01a8163006a101c59089e282c706cc081853b13b22d8400f881482bf0a8c4b140d7805602bc01a840703de127406b89e481130224057415d835a271c08bc17b18bd02de14b80b681d301342748aab00ea2a2206dc2cf0af216a411d855a808301240268872805700ac0204097812e01d45454099957601d456a4097955e2f7c5564041808601c4026804109b215e406d80991406165c574809714190266020807101b6013426c85790b2e11fc50a80991441036e038804113e6013403a84d90af2165c23f8a21143e03540948295113205bc59b40b78a0208da04ccae9012f0a5406a40418086272c06d804101d2025c6578a02812f013423f8a15022e0fec41082d9038607b2020c041008723c44764041939627cc0ae807101b6013403a8041045a3142020c04d020601d426c84e50a62157c27f847f143e24dc01680b707ea06946088317013207b40988b65012e0104021882082bb036c074413587e606bc0a7832b012a327a06dc02b015e060c0b68135188205b40c1804f13f627d406d88ea826b2e0418b89fb13ea23ac14b804d16a504661258884822f0fec115410d809e085a037c06f022d040621884a481fb00f413e407f87e601fa01ac113006903de1fe819481e30a6459540ed80162c32074ca0908fe2872038c0e900e22842074c4831381039647488e281b70cc403940af811629f423f8a34811711ec2418a3280f729c423d8a6e80e311fc511406186fe058a02bc84508f6210a02ac007102d014e0d4836e806b018402a80350012004c00b8053040a036a02ac05700e20154635405780e211fc02b8035004225ea030cc1300e1015e0388055006a09bc0508b970a76018402b80190ad231e40128827148e07cc660405780ae01860388b970a7614540d98c9d034631fc0ad8139171a308c603803504de013c0248c4100c22dc419b80af01da2e8423f82e107ce21f2030c9411146144c03087d501ca0cbc1998335011601ec15b407180e2037663e80cd995e2892038c071019a0154516813904ba14f451940db80322092066c96f004200d2038c0710069031e24e84bb08de0c8a061c0491149024e52e847f0335015602a8c0f07ce01546078393165e030c02a8c0f16e22e0419b8035018e024c60a8137004203340d9822f0a6624ea066c971124a069408640c7862e289400c82d31045030e01a8025006a310c03840ad890a217a03dc2b5071a03dc06c4071804a289a02bc26f01d1015602b8c07006a01ec02a83f1196d01561378035180e015c03d8009002e000403880930ff201544244071803201c203dc00905b5015e03d8c41018602b4137803500ae013c1f8864f0436033202bc3f105b228a449f81a502be209c05381b300ad02b603d80c304de060c620831b009e289c0af80ac8187301c1378c41006a006452a804f1456062c414407b8186303c03d8c4104de28e4027821b05a9030e607807b1882030c027821b00ea02ac04980c6819b28c423f8a78818f20bc5ba882c818709bc05a40b9808e228205acc4f145102a62b4855d01522eb204cc431005a12ec18b8bd5088101ee03d8025006901ee04c8c4100f6289c02780ad831609c204cc03501e200946214093803200d2042c4d90af20a646558b7b16a501ee1378035004a291a038c025108d015e010897280a700643fa4039808a228201ac26f00a6310406e80350002004c004807100f6015c01c806b02ba2ff201cc8cd0fce00e40428caf090a0bea042c085090a233a02bc013002e2324035805680f701c401a8013001e005c06e8053188221d44378507090a21da038c07b04de014c62080dd006a01c40ae80930132) (ReplayFast.packedGroup 6 0x114115810504920354065825f00b22f145a4831717022a9202cc43300b22d7c2ac82c303f5032e0658a8081ab012c41c80cb8866067a041c1050106050c02b83f5048d020e02b8045020a012c1158cc70106097c06582e681072a0406a8082819709240168107062e2d2202bc0450456041402580f3009a0b2c06580570222085454341118456012c082804501e6032c02b80771449015e41a883f052e32542b88557197a0c5c5c0805681970b2c0268cc70196038c54340cb80ee032a079c105009603cc08b81111451045e082814301e60114082822b00960b9c26e8c17187e0b0c14a8a25170e28b2079c045020a08ac025811701e6208c0818391062a0cdc0b9825304a20b4412f8a8882e715842ab8059144903ce4118bd901e5045e1738045020a012c1158249020e208c08b8aa11512065c61f4117845628a41248107193630fc15f821f145a0a542b0813d170e137c2328a8681e7068454040458456011407981f304560114082804d145608fc63b40458096011419381951702040a022c2e7020a011411541078586305c5e24045998e050c64d8171145a011444d4105820a012c115810718b2045c4894157833205e208bc7eb034223d2083c105020e0c9c0258b811225041e62c81058456304c0558c13009608ac2418105020e055c168811714bd055e082810702060e441898a4517e620ca08bca7b02230f54123410797b208ec51c4105832a0c9c5c0809281ab0fd41ca8c17048e064a05bc48510d502ae165804d03f101661c88b690209012e02c804b013201540048205198d028622e8173070901de165825f016d012e02c89a900b223cc02c822b00ee012c51482cb0142289407188228143028419881c70af228c40ab81f1146902863828a2a80ef08ac02c882300ee28940508a2b009602aa050c077144a0cc42b581db146501de1fd8c051456091c0e38a30808b0984022405980b20024009801701421fd4102823c80bb00240078171042d016602c822b00ba23dc3f588d90006155c24288f901aa23d403b892281ab03b412f88ff0b4a066447e407783e2086c47f405d80b208ac02e8923071e326c59788fb013e23d202ecc5900b308ac02c8c4100ba0cc42af85790096041c03b80d502ae20cc12f81c90b4a066453b40d580960cc404980778af215ac08882cb01aa06d4417819900ee20b206ac1bb160a03544158297035220b2088c0ab104d041e1988579020e024c0ab82111489041e19885790096041c1658111022e07c426e8825195a28f208bca41041e0a0a088c04b0435041e51c81c703e2296a02ec22b00b231041988579020e310402e83310abe315c242882904be04142d2830680bb0cc42bc805d020f315c0ab8cb880bb315c02e8c3503e21c14532405d866215e42b58bf714760fec2c9405980ba016411581111356045c409825f086e066412589b31362098c08383370a6233040ef4117902626d40dd89bf0ac20e3c64d852d164e077a088c20503160634497811715522faa02ec22b0096016408880ab00b90726198856b0376271a02ec22b172614c4198856b00ba095c5208437049628f462485b9039224ea12bc05d00960b446568a3d193613d202ec04b040a062c1fd818d038e0174123c409086e0faa02ec9471152069402e8ae0838f012c0e38c08808b04f40224111822220941988247105e102421b8b63174a20aa123c111104a0cc42b58b051056326c6374111809608140c5818d0fea1f74175882c80b3016408841bb85a22fe202cc0590456012c19884e50ad62c540138485048e06ec046829517f20b9c1618439051d06ee4c781bb1571091e40581bb10d1016611e8257066a0fec5848247052a0a9424288a300b2298a12bc23d02222e4c2988485128231245308483193629a2015c4830055085e5c7821683ff12140ff424f890a1fc20abc2cb16b5014e19a81570a26014c5f84083951a12045414045808a020c5c8422b84560936513822b02d9092e2028b6284870a5c5bf424195b20944417825f148108ee0d08826846f0e440ce422f8052289a115cc0f044f00a4621421f857e093a103c21f08f6210c004809b040e2a2a10fc8450012081c422809b151908762048b248343097c0d041ff802e07fa10bc00f00121f8a101c01300121ff20ffc009109507ce2048b2105cd07c62048b2083db026411f41eb862e04120f2c47b14a102e602780b883bf26c44d4892f1892204a0ebc4e7190904ee09d81ea82670c9c0998ae883a3097455e41c3855e090a0cfc391033d06f614b8b84837706dc60c41b58ad615e42af824c831f321c5f3818e83630c7c1a141a9880a089204dc25f0135068e1c88313062a0d7c1a583c30581067618a819d062506865b88b81033b0cdc0e840c184f203020cdcc17187e0b0c0cbc2951709063e1688226831b0a940c6818f097906561c88b2e83170a9c574418384c216420c0c011040505fe4ed803514ed05b6602816c82fb12140b6417b980e05b60148c0b0052299a0b1c011001a25320afc04911210576024889c810b0044042414980220d92058c0b1062905160ce8bb2825b052408f4029804a00a2094c0cf1449045e022888a805300a4630802918d1040e5528093890611fc568402997b200a404940d781ae040a02ac0550fee0024499405580260152014ccaf0051)) (q (ReplayFast.packedGroup 6 0xa4c1c7810f07ba127c18f8c73061e0a54596848f07c610ac098811b00ca11fc040809114a1015e0678045807e24e45128a2712de208c12f8a3303720272019c0250042006405e803b07fa05041c8803306260c54091831f090e0d2c1ed80c0806701841c880f501b20c4c075831f006500de01b8a6f08fe28b201bc037182602bc5ec8006806f05b40038037146600fc49c8015144e11f4515809f141d00de0038009006e033c0b880ae806f001c0048a25146605c40c582e2806703841464009815a00240578007011a0034015838f18f900ae1c2820d08b9003604783fd01c500260568009015a05b463e800d000e0234132815b0066289401b889b145e00ac4d440378036068a019c0cb0119003600380af007e32bc06a8a25144e027c5164007800e00fc6254009807e24e2003c17b000e313c5148007801a0ff40578033000e10c425d81f702de110c20c849c800f001c62180370012001c02b8067008a013400c8c4c80cf00540674057815e00dc0048007007e036c022804f182611fc521883100ae26da022c4d908fe314c2bc8a43048629e201dc14f07fa059403581230296042201bc0af00660ff43274033800e310c0038c130012001c00680af0066011401d8019006e28f45358a6d11f6005407c403780ce005412e803711fe14ac47e4067947e23d452080970a6e04fa01dc045007628f4535882b01fa29b201dc03f01b6011401d80670042020c0ce804b0726236426c404587fa011201dc06700760a5c416880712ed00ee57f8b870ab20b24270882f007625e2033ca3f104a04ec52040338012001c00680af00660064036806718d501b61fe8b25086a12ec016816f1842110c18f845b0ade0e12033c47f148629d40e58900806700fc09280db0066019c010847f148620c453a80771201019e0798c6b08fe20c4403897a801300240034033886a0ff40194045886212ec5c581f702de0514221403389762f4c0fb816f0886069c2388158800f289c00680af008a001c512801500ce09940b78a2f052e0ff43278019146223cc01981e680cf0ff400680af008a001c5128c7d1046193c51880ed18aa015c4d4400780da04541fe81c3010e208c5188007059202fc62a804d135223cc010896f00ce28ac1d48567162a073c519408784ca05440e98b6b04ee16fc6584045944e01140438a2d144a005412e8037003223ca043c045007e03a407b8a2d11e6021c01b40f7808a28b44118a2518fa008407b896e808b041447980330596011463e4105803228b44118a33055600844b740fd859206f207cc297009a079a07bc015007613ec025400d815a0032071c16718c6038a006ca27015a0032015c29f0079003651480ad01ee00fc00680d50056226c0248299056602ba07bc00d144900ae056802a81a70c5c11a402b805600340698a87060222d2069c00d113601242cd8a24805728bc01f800d01aa226c02484d90af200ac0468a2b003201d4482400d801a02b4514400d801a11f40568a32801b02b444d800d0092136407b808d07fa034c51540f78af204cc173408f829a2db202ec29903f900f600684f8804b00f402e8bc903ee2e24012808e81c70fe407140f3948628f44b882ab1049038e0f18167025903761c780408123024441840d582c621fc00a88ae815b05f41fe847f007e02b4625800d115502b604680af015a034c60940ad88fe22ac23f80af182629445ec808d08fe032406a8a4309b2157c06e8317005a02b414c8c2714dd03760ee8c2b04710356064847f0c9e297453c81e70532290a069c16915d20c9c1228275057a0c4a065c73902a209940e9827716d605d424381848193006401c408d8192023406e40c9801211fc0468a42817f0b240f3829508d102f621b840116350236046824d02fa11fc528808d888a023417440b9890611fc461408d817200fc16e80af00ae032402080c904be08cc05f808d127e0a7c1b080bd03a9032612f838f033902fe14c84d90b2215e42af8337195608d41b98b72817300fc1738c75017e0b7452a88a3128220a4024825f017102fe01f82e718ea0b7445189411052066c12f89af008e02e60ea8b3d062e0a7c181409d867a075a041c25d010500fe01f809587fa02e419581af0a320254064809c81730cac0d78cc10166027201fc03f05cd020e12f882a807f0ff401f407d84ba07a201fc125181e0cac28c81af010603dc01f809c80bb01745c4807d179102de5128a4111ea2d5452140ad94b2295c4508c1f147102660248084812f28e41648a4081070cac59385250a3206bc08e848f094e02fa037c297053203e2035c165023d017607e8b8917922f2c2444041817204340684039808200e447b4059959211fc54d40578016068202ac04902910006011800080a72f540b5404b8abe15ac0e840018002037a022c3fb064e2ba4104824480570b2c14e4001803a0002004ccaf18250006022800900021fb404b8caf049d0006022804b0002026402a80d3004e014a000c045002e012c000805700de0bbc035802a80af32bc000c00103fe0112000c22b00ae0b2c0228001090a082c1014057808a002405b800900ba02b2022c10511e6015c0cc822b00b202ac115804b020a011402b805901060b2c02680e3009a2a240f68a8281070134420823f107605e4103405980ae0664025808300ae) (ReplayFast.packedGroup 6 0xc4419b8044807f00fc0278031001e00d4000805f008e07340d880b102a60e3c02e8a1a80bf019c620403f809e00d4018800100ce00b40e681b1062e054c1ed846f0066040450d803f00a9013e000803513e900c606f80350002330c06f800100ce00d400b8c41005a073418f804f046215bc6528030809f0f6c0198a1b009e017a019c02d063e12ec24e838f024e00cc058405f80ba031c158805e80bb00b418b84bb093a00a420580b108e60862026c11300020124653403980720126003809701bd00ee1c88a5e8073329c01bc027000500965ec80ae800711fc00580010006009401b8147024207dc2dd848314fa051c20280290c9e02cc243849f06260c441c3834a806f002c01180690906002c113801d006e32bc01c8bd914f900e601c84d901822b3400f8ab68073013452e403788fe002c5f18caf1485000e001800b08fe007465780888007000c017ccaf019d009602e800a800700bc012800b006e00e400e82270006155c005803b104e2d0c52c403b89c615d414c8c9500ea30c201cc00b044e00dc0178025003a11fc0cc8a5d09c615d40018557053201245bf8373105e0c4c12f80d2806f00bc012800b044e11fc00f80030aae00045378405003a2f3c4188b4314e900be0178bd918d100be0058023007100960128caf11390096012802f114a089c12e8483033a22b41c980dc805f002c113800118b600743ee8caf026a227443e825f00d622aa012c0b90016089c0008caf113a007c45283f3003a193c5ec87dd115203b4450401f89b2012a005c00b090609bc63d400b801600a4012400b994e002c004803b195e120c52280171066007c00c89028017316c0318013195e00bc00581b3006e04dc299812b0a7615a42ae8241066e330418881eb1275002e65789f513fa097c00580ed013e057c4d2806d126a01ac4ff4063813a286c62d81b3195e037c09b812b0a7602a451c406197b201c202cc063000e32a201fc373014100566288a0a802701cc657806f00b201cc00a80ab00c232bc06b803f005201dc01280770026280426e806716e227e44fd8337052e2bca009c03b002606cc0d640138076311c01d8309034a029c2418013185101de05e89f280df27d4512803b09e9018600a80730156016401f8caf164e01b41b9811900de01845128049113501be0368029003203242718b010aea0a14037829911ea0b2c51b406f8052227c165887280c32c9c1b9803f00da0164030809100921f72030ccc1066e00fc036832b00e60164657802900c20fd45ba8087014601da030c03f164e0e24660833700da0cac039801500b201846578029057601bc1f7840106960d8c04c81f5091901be65781190052055413d808700ee028c09e826103061cd4037815c80ef27e4061807880e7000400ac007002a27cc031c3fd043a02ba00ac09507fa001c00a8935043a311a00ac3fd007e005410e8c68802b001c657802913ee27d4038801509ba2dc45c089f9066e0c5c1b5405980b20ff404e821d020501665148001143600ec049403f817e001c02c803f0046286a01fc0bf012a018c02c8007195e01cc011803f13e901ce05f8059000e008c4d24063817e001c03b802300b300a40318a4700c602fc1fe8caf0052236402c8199043a00740c3809500d201cc52989ad01b60dda039ccaf005226344ca80e500e9016602c8063817e001c6578073016e01a44d289f500c600fe49a8015032200fa05bc8d9195e007404a80db016d01ce07d80bf07fa001c50d88f701a225cc10e80ef003a078404a8a5f104e0314514893f03b202ec321403f807e01ca02cc02900b100962418024817f000405f4073943627ec0278be900e502fe0558ca9017b00d405740ab8012272202cc1e50049015e09c825d01ce24a42b0859f17ca157407f401f806a02ac52f4013806a004c05e8057003e006c05f4057806a00a402c8057003600d44be4057817a025c0098057006a2aca060c2cb009a15ac2bc858f16a20a1a05fc99f1586015c56940bd803201a205bc18900d102ce5d38305084902b60df81c103c501de0148076814b30cc141409f809e086a03ec2c900f9026618f848f06c60c4202ec3fd0001001600280670132027c382805c8133029404c87da814b0b2c026821480bb204402e8888813f207c509805d112d02760038a1a811b023401a8c60812f11fc241803514f902466578824811f089c1174081934e011c44940678102019c654408d800e273a03fc07f09fa1092043ca371496029444f408182ae303a03bca1908fe2812036cc0f06562fc466080b3164e0d5c1dd8029069500ae0058076801b00ac006406b867a06dc0eb404980920602033c007006a037a012c02513ed01961fe85b7021601aa02bc33d038901165048a07140a2f44501403f96ea012c4fc403b806a00de00385a280670fa41f28c92804b001c4e9803514a5002606f8007801200a40038037055a0b9a004c0250012304a012cc7d001300940038009006e00ec05e8033007e02bc21c8b63071e043c5ed8c73052a0b0c12a82e5061e1324256848b08fe074c5288b85106100fe0038009006e00cc05e818b146e290c05b88f51482063c19b8bbb148900ce0038a3308f62f6451a4025804a304c63e8025801200dc01d82230442001c01283fd007e062c05e8021003200cc0228057015e))) (q (q (ReplayFast.packedGroup 4 0x26dc1c88a5c803f0e3c4dc4011802200e40578b811351006e1c9803a8027001400a40118022004c01c89f2802300e40028a2f00362f6414f801f0072011c0088a2d000228a405282c900b228c200fc01b0072011c0088bd9000228a400e8291104610d404d8a30803700e463040138116001c009801b13c209bc4ea401b8116006c14f8047002200d40b0803d00b6252a00dc007000a05fa009c0470109003e001896e801b01c400389f0800b02bc657800480170f6c5f74005800a0074006800b08622e0c014805908150036002800b15f206a40078007005a0034009831706e6286c00d80550006224a002c02d063e002c0098059000a02c4610856e80270e3c5dd8ca500650016033822d000a000c0168317001e0b740058007086200a402c804101620dcc0098291003e22c402a8a8e803f000c16e801f1459004e50d8a0d043608ba002c02d063e0734007800b000e00a40a983db184200cc0138a1b004201a400289f6801f003c01380031449003e0058007005e280a005c0df006201440008067006a003c027803f001602040298a1b00260894200802d063e01742b780b08027013c0188001006a003c01f806700a2002c040805300be011400983730161014e21880291776084c1af831700a60d2a022ca1b0016003c0148055062e) (ReplayFast.packedGroup 3 0x121c056800b0621000e0018029144e089c001ccaf0252000c00689f9000e037c01a807a801b000c009801f004623ec114801d0105000e00a827f04ba000c006801d17c6006a006cbd904fe003412e80170037012c0ce83310035000e00a8bd90026009400180df18d227cc02b8a308007001c02189f30042000a012c02300d1005612e8013002a008c05a822900d100560128297005a002400a89fc805b08040268a30804b286c0248a28802b0a5c03e4013802a00140098037145d004e0038012802b00140008015000a0124517401180220c5c0788025007228a200fca5717b201ea00dc02d08f6006c00f80d0805b)) (q (ReplayFast.packedGroup 2 0x37c0058039000a005c0068a0b141a004450d829703de0b240218b850032206a008c00d00160182006c007017a037a003c00b0072001c4f9400b995e004465780030002051c1f98405000a00a403282230b760484059800b08ee0032008c08f00722894008889a801b051c00e83f3080a01fa005c0290356) (q (ReplayFast.packedGroup 1 0xe40028a2f146227cc00e8001104604bc0bb8023004e32bc479800f144a00ac1688be304be28a428182371351002e01c808c800f00e4066808f000e) (ReplayFast.packedGroup 0 0x6078003007200044f94003817a0022000c00100b2002c0038003011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17028 : (runProg 6 (evenMask 217) (s17028,get4 s17028 0) p17028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h67 h85 h89 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s17028 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1580 32),(R (R Z7577 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2602 113),Z4777⟩,⟨⟨Z353,(R Z6915 u123 123),Z353,Z353⟩,⟨(R Z1893 u33 33),(R Z7689 u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u57 (R u49 Z2910 49) 57),Z5036⟩,⟨⟨Z775,(R (R (R Z7116 u21 21) u85 85) u123 123),Z775,Z775⟩,(R u112 Z2070 112),Z3384,Z5251⟩,⟨⟨Z1201,(R Z7345 u89 89),Z1201,Z1201⟩,Z2329,Z3712,Z5576⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z6816 u123 123),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1643 96),(R Z7628 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2673,Z4862⟩,⟨⟨Z512,(R (R Z6974 u21 21) u85 85),Z512,Z512⟩,⟨Z1953,(R Z7708 u89 89),Z1953,Z1953⟩,(R Z3103 u123 123),Z5080⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7168 u123 123),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z2167,Z3446,Z5330⟩,⟨⟨(R u57 Z1258 57),Z7388,(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u112 Z2375 112),Z3820,Z5770⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z6835 u89 89),(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7648 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2781,Z4923⟩,⟨⟨Z591,(R Z7032 u123 123),Z591,Z591⟩,⟨Z1976,(R Z7780 u123 123),Z1976,Z1976⟩,Z3234,Z5136⟩,⟨⟨Z1015,(R (R Z7231 u21 21) u85 85),Z1015,Z1015⟩,Z2217,Z3515,Z5390⟩,⟨⟨Z1403,(R Z7443 u89 89),Z1403,Z1403⟩,(R u112 Z2431 112),Z3873,Z5858⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6857,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1828,(R (R Z7667 u21 21) u85 85),Z1828,Z1828⟩,Z2830,Z4977⟩,⟨⟨Z694,(R Z7080 u123 123),Z694,Z694⟩,Z2025,Z3319,Z5182⟩,⟨⟨Z1114,Z7300,Z1114,Z1114⟩,(R u112 Z2273 112),Z3642,Z5497⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R (R Z7511 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2481 112),Z4737,Z6721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1600 96),(R Z7582 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2614 113),Z4793⟩,⟨⟨Z379,Z6933,Z379,Z379⟩,⟨Z1899,(R Z7693 u89 89),Z1899,Z1899⟩,(R u122 Z2990 122),Z5045⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7120 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2083,Z3395,Z5273⟩,⟨⟨(R u32 Z1216 32),(R (R Z7351 u89 89) u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2334,Z3733,Z5686⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z6822 u21 21) u85 85),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1651 96),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2678,Z4881⟩,⟨⟨Z531,(R (R Z6978 u21 21) u85 85),Z531,Z531⟩,⟨Z1958,(R Z7717 u89 89),Z1958,Z1958⟩,Z3147,Z5087⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7179,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2171,Z3465,Z5353⟩,⟨⟨(R u122 Z1349 122),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u122 Z1349 122),(R u122 Z1349 122)⟩,(R u112 Z2389 112),Z3825,Z5784⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6840,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1765,(R (R Z7653 u21 21) u85 85),Z1765,Z1765⟩,Z2785,Z4930⟩,⟨⟨Z616,Z7043,Z616,Z616⟩,⟨Z1989,(R Z7796 u123 123),Z1989,Z1989⟩,Z3253,Z5151⟩,⟨⟨Z1027,(R (R (R Z7236 u21 21) u85 85) u123 123),Z1027,Z1027⟩,(R Z2236 u123 123),Z3579,Z5396⟩,⟨⟨(R u32 Z1420 32),(R (R Z7489 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2435 112),Z3877,(R (R (R Z6451 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z300,(R Z6867 u123 123),Z300,Z300⟩,⟨Z1846,(R (R Z7672 u21 21) u85 85),Z1846,Z1846⟩,Z2865,Z5000⟩,⟨⟨Z721,(R Z7093 u123 123),Z721,Z721⟩,Z2030,Z3325,Z5194⟩,⟨⟨Z1137,Z7323,Z1137,Z1137⟩,(R u112 Z2280 112),Z3649,Z5544⟩,⟨⟨(R u32 Z1534 32),(R (R Z7520 u89 89) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2511 113),Z4744,Z6734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1607 96),(R Z7587 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2650 u50 50) u51 51),Z4819⟩,⟨⟨Z405,(R (R Z6959 u21 21) u85 85),Z405,Z405⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7698 u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u122 (R Z2997 u121 121) 122),Z5061⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7126 u89 89) u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3424,Z5292⟩,⟨⟨(R u96 Z1229 96),(R Z7360 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2339,Z3760,Z5692⟩⟩,⟨⟨⟨Z158,(R (R (R Z6827 u21 21) u85 85) u123 123),Z158,Z158⟩,⟨(R u96 Z1658 96),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2712 113),Z4892⟩,⟨⟨Z545,(R Z6983 u89 89),Z545,Z545⟩,⟨Z1966,(R Z7729 u89 89),Z1966,Z1966⟩,(R Z3156 u121 121),Z5109⟩,⟨⟨Z989,(R (R Z7203 u21 21) u85 85),Z989,Z989⟩,(R u122 Z2179 122),Z3495,Z5361⟩,⟨⟨(R Z1354 u89 89),(R (R Z7428 u21 21) u85 85),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2407 48),Z3830,Z5827⟩⟩,⟨⟨⟨Z247,Z6847,Z247,Z247⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7658 u21 21) u85 85) u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2796,Z4940⟩,⟨⟨(R Z643 u9 9),Z7049,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1996,(R Z7817 u123 123),Z1996,Z1996⟩,(R u48 (R u32 Z3280 32) 48),Z5165⟩,⟨⟨Z1031,(R (R Z7246 u89 89) u123 123),Z1031,Z1031⟩,(R u48 Z2247 48),Z3616,Z5402⟩,⟨⟨(R u96 Z1456 96),(R (R Z7502 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2460 48),Z3881,(R (R (R Z6485 u21 21) u85 85) u123 123)⟩⟩,⟨⟨⟨Z314,Z6885,Z314,Z314⟩,⟨Z1857,(R (R Z7677 u21 21) u85 85),Z1857,Z1857⟩,Z2870,Z5015⟩,⟨⟨Z738,(R Z7105 u123 123),Z738,Z738⟩,(R u48 Z2047 48),Z3335,Z5201⟩,⟨⟨Z1141,(R (R Z7333 u21 21) u85 85),Z1141,Z1141⟩,(R u112 Z2287 112),Z3661,Z5560⟩,⟨⟨(R u96 Z1548 96),(R Z7566 u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2551 113),Z4758,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z6796,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1638 32),(R Z7603 u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2661,Z4842⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6969 u123 123),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1931,(R (R Z7703 u89 89) u123 123),Z1931,Z1931⟩,Z3018,Z5069⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7145,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2145,Z3433,Z5302⟩,⟨⟨(R u96 Z1242 96),(R Z7375 u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2349 48),Z3764,Z5761⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z6831 u89 89),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7644 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u113 Z2724 113),Z4914⟩,⟨⟨Z565,(R Z6999 u123 123),Z565,Z565⟩,⟨Z1972,(R Z7752 u123 123),Z1972,Z1972⟩,(R Z3184 u58 58),Z5130⟩,⟨⟨Z993,(R (R (R Z7227 u21 21) u85 85) u89 89),Z993,Z993⟩,Z2203,Z3503,Z5375⟩,⟨⟨Z1380,(R (R Z7433 u21 21) u85 85),Z1380,Z1380⟩,(R u48 Z2411 48),Z3861,Z5842⟩⟩,⟨⟨⟨Z270,Z6851,Z270,Z270⟩,⟨Z1818,(R (R Z7662 u21 21) u85 85),Z1818,Z1818⟩,(R (R Z2813 u51 51) u53 53),Z4950⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7070 u21 21) u85 85),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z2010,(R u112 (R u96 Z3306 96) 112),Z5174⟩,⟨⟨Z1040,Z7272,Z1040,Z1040⟩,(R u48 Z2255 48),Z3633,Z5413⟩,⟨⟨Z1485,(R (R Z7506 u21 21) u85 85),Z1485,Z1485⟩,(R u112 Z2473 112),Z3885,Z6717⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z6899 u123 123),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1866,(R (R (R Z7683 u21 21) u85 85) u123 123),Z1866,Z1866⟩,Z2891,Z5030⟩,⟨⟨Z771,(R (R Z7111 u21 21) u85 85),Z771,Z771⟩,(R u112 Z2061 112),Z3352,Z5225⟩,⟨⟨Z1165,(R (R Z7339 u21 21) u85 85),Z1165,Z1165⟩,Z2318,Z3670,Z5568⟩,⟨⟨Z1572,(R (R Z7572 u21 21) u85 85),Z1572,Z1572⟩,(R u113 Z2555 113),Z4764,Z6754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R Z6768 u89 89),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1581 32),(R Z7578 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2604 113),Z4785⟩,⟨⟨Z354,(R (R Z6920 u21 21) u85 85),Z354,Z354⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7690 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u57 (R u49 Z2911 49) 57),Z5038⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7117 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2071 112),Z3385,Z5256⟩,⟨⟨(R u32 Z1203 32),(R Z7346 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2331,Z3713,Z5582⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1645 96),(R Z7632 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2675,Z4864⟩,⟨⟨Z518,(R (R Z6975 u21 21) u85 85),Z518,Z518⟩,⟨Z1954,(R (R Z7710 u89 89) u123 123),Z1954,Z1954⟩,Z3105,Z5081⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7172 u123 123),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u122 Z2168 122),Z3452,Z5333⟩,⟨⟨Z1307,(R Z7390 u123 123),Z1307,Z1307⟩,(R u112 Z2376 112),Z3821,Z5772⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6837 u89 89) u123 123),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7650 u21 21) u85 85) u123 123),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2782,Z4926⟩,⟨⟨Z593,(R Z7036 u123 123),Z593,Z593⟩,⟨Z1977,Z7781,Z1977,Z1977⟩,Z3235,Z5137⟩,⟨⟨Z1016,(R (R Z7232 u21 21) u85 85),Z1016,Z1016⟩,Z2219,Z3531,Z5391⟩,⟨⟨(R (R Z1408 u89 89) u123 123),(R Z7466 u123 123),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,(R u112 Z2432 112),Z3874,Z5862⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6859,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1834,(R (R Z7668 u21 21) u85 85),Z1834,Z1834⟩,Z2839,Z4992⟩,⟨⟨Z697,(R Z7084 u89 89),Z697,Z697⟩,Z2026,Z3321,Z5188⟩,⟨⟨(R Z1119 u21 21),(R Z7309 u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u112 Z2274 112),Z3644,Z5522⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R Z7512 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2487 112),Z4739,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6772,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1601 96),(R Z7583 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2626 u123 123),Z4795⟩,⟨⟨Z383,(R (R Z6934 u21 21) u85 85),Z383,Z383⟩,⟨(R Z1918 u97 97),(R (R Z7695 u89 89) u123 123),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u122 Z2991 122),Z5046⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7121 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2084,Z3397,Z5275⟩,⟨⟨(R u32 Z1218 32),(R Z7352 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2335,Z3756,Z5687⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z6823 u21 21) u85 85),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1652 96),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2679,Z4885⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z6980 u21 21) u85 85) u123 123),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1959,(R Z7723 u89 89),Z1959,Z1959⟩,Z3151,Z5096⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7181,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u122 Z2172 122),Z3467,Z5356⟩,⟨⟨(R u122 Z1351 122),(R (R Z7424 u21 21) u85 85),(R u122 Z1351 122),(R u122 Z1351 122)⟩,Z2401,Z3826,Z5817⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6841,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1770,(R (R Z7654 u21 21) u85 85),Z1770,Z1770⟩,Z2786,Z4935⟩,⟨⟨Z617,Z7044,Z617,Z617⟩,⟨Z1990,(R Z7801 u123 123),Z1990,Z1990⟩,(R Z3260 u123 123),Z5153⟩,⟨⟨Z1028,(R (R Z7237 u21 21) u85 85),Z1028,Z1028⟩,(R Z2240 u123 123),Z3613,Z5397⟩,⟨⟨(R u32 Z1430 32),(R Z7490 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2437 112),Z3878,(R (R (R Z6452 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z308,Z6868,Z308,Z308⟩,⟨Z1847,(R (R Z7673 u21 21) u85 85),Z1847,Z1847⟩,Z2866,Z5001⟩,⟨⟨Z723,(R (R Z7095 u21 21) u85 85),Z723,Z723⟩,(R u48 Z2035 48),Z3326,Z5196⟩,⟨⟨Z1138,Z7325,Z1138,Z1138⟩,(R u112 Z2281 112),Z3651,Z5547⟩,⟨⟨(R u32 Z1535 32),Z7530,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z4745,(R (R Z6736 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6781 u21 21) u85 85),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1608 96),Z7590,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2651 u50 50) u51 51),Z4822⟩,⟨⟨Z459,(R Z6960 u89 89),Z459,Z459⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7699 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u57 Z3003 57),Z5065⟩,⟨⟨Z883,(R Z7127 u89 89),Z883,Z883⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3427,Z5294⟩,⟨⟨(R u96 Z1236 96),Z7364,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2340,Z3761,Z5696⟩⟩,⟨⟨⟨Z159,(R (R Z6828 u21 21) u85 85),Z159,Z159⟩,⟨Z1712,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z1712,Z1712⟩,(R u113 Z2713 113),Z4899⟩,⟨⟨(R u67 Z547 67),(R Z6985 u89 89),(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1969,(R (R Z7732 u89 89) u123 123),Z1969,Z1969⟩,(R Z3179 u58 58),Z5111⟩,⟨⟨Z990,(R Z7204 u89 89),Z990,Z990⟩,(R u122 Z2181 122),Z3498,Z5362⟩,⟨⟨Z1374,(R (R Z7429 u21 21) u85 85),Z1374,Z1374⟩,(R u48 Z2408 48),Z3831,Z5833⟩⟩,⟨⟨⟨Z257,Z6848,Z257,Z257⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7659 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2797,Z4944⟩,⟨⟨(R Z644 u9 9),Z7053,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z2001,(R Z7832 u123 123),Z2001,Z2001⟩,(R u48 (R u32 Z3283 32) 48),Z5166⟩,⟨⟨Z1037,(R Z7263 u123 123),Z1037,Z1037⟩,(R u48 Z2249 48),Z3619,Z5404⟩,⟨⟨(R u96 Z1457 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2469 48),Z3882,(R (R (R Z6486 u21 21) u85 85) u123 123)⟩⟩,⟨⟨⟨Z315,(R (R Z6889 u21 21) u85 85),Z315,Z315⟩,⟨Z1858,(R (R Z7678 u21 21) u85 85),Z1858,Z1858⟩,Z2878,Z5017⟩,⟨⟨Z749,(R (R (R Z7107 u21 21) u85 85) u89 89),Z749,Z749⟩,(R u48 Z2048 48),Z3337,Z5202⟩,⟨⟨(R Z1142 u85 85),(R (R Z7335 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2295,Z3663,Z5564⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2552 113),Z4760,Z6748⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z6807 u89 89),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1639 32),(R Z7610 u123 123),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2662,Z4847⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1932,(R Z7704 u89 89),Z1932,Z1932⟩,Z3052,Z5072⟩,⟨⟨Z920,(R Z7150 u123 123),Z920,Z920⟩,(R Z2159 u58 58),Z3434,Z5308⟩,⟨⟨(R u96 Z1244 96),Z7377,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2360 48),Z3793,Z5764⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z6832 u89 89),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7645 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2734,Z4915⟩,⟨⟨Z567,(R Z7007 u123 123),Z567,Z567⟩,⟨Z1973,(R Z7764 u123 123),Z1973,Z1973⟩,(R u122 Z3189 122),Z5131⟩,⟨⟨Z999,(R (R Z7228 u21 21) u85 85),Z999,Z999⟩,Z2204,Z3505,Z5376⟩,⟨⟨Z1383,(R Z7436 u89 89),Z1383,Z1383⟩,(R u112 Z2428 112),Z3862,Z5848⟩⟩,⟨⟨⟨Z272,Z6852,Z272,Z272⟩,⟨Z1819,(R (R Z7663 u21 21) u85 85),Z1819,Z1819⟩,Z2818,Z4960⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7073,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2018,(R u112 (R u96 Z3309 96) 112),Z5177⟩,⟨⟨Z1095,(R Z7276 u123 123),Z1095,Z1095⟩,(R u48 Z2259 48),Z3635,Z5414⟩,⟨⟨Z1502,(R (R Z7507 u21 21) u85 85),Z1502,Z1502⟩,(R u112 Z2474 112),Z3886,Z6718⟩⟩,⟨⟨⟨(R Z326 u3 3),Z6901,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1867,(R (R Z7684 u21 21) u85 85),Z1867,Z1867⟩,(R u57 (R u49 Z2904 49) 57),Z5032⟩,⟨⟨Z772,(R (R Z7112 u21 21) u85 85),Z772,Z772⟩,(R u112 Z2064 112),Z3359,Z5228⟩,⟨⟨Z1167,(R (R (R Z7341 u21 21) u85 85) u123 123),Z1167,Z1167⟩,Z2326,Z3680,Z5570⟩,⟨⟨(R u32 Z1577 32),(R (R Z7573 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u122 (R u113 Z2556 113) 122),Z4766,Z6755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z6769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1582 32),(R Z7579 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2605 113),Z4789⟩,⟨⟨Z377,Z6922,Z377,Z377⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7691 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u57 (R u49 Z2913 49) 57),Z5040⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7118 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2073 112),Z3392,Z5269⟩,⟨⟨(R u32 Z1206 32),(R Z7348 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2332,Z3715,Z5680⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z6819 u21 21) u85 85),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1647 96),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2676,Z4866⟩,⟨⟨Z519,(R (R Z6976 u21 21) u85 85),Z519,Z519⟩,⟨Z1956,(R Z7711 u89 89),Z1956,Z1956⟩,(R u57 Z3117 57),Z5082⟩,⟨⟨Z936,(R (R Z7176 u21 21) u85 85),Z936,Z936⟩,Z2169,Z3456,Z5338⟩,⟨⟨Z1315,(R (R Z7411 u21 21) u85 85),Z1315,Z1315⟩,(R u112 Z2378 112),Z3823,Z5775⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6838 u89 89),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7651 u21 21) u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2783,Z4927⟩,⟨⟨Z613,Z7037,Z613,Z613⟩,⟨Z1981,(R Z7785 u123 123),Z1981,Z1981⟩,Z3236,Z5149⟩,⟨⟨Z1017,(R (R Z7233 u21 21) u85 85),Z1017,Z1017⟩,Z2228,Z3572,Z5393⟩,⟨⟨(R u32 Z1418 32),(R Z7472 u123 123),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2433 112),Z3875,Z5871⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6861 u123 123),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1843,(R (R Z7669 u21 21) u85 85),Z1843,Z1843⟩,Z2841,Z4994⟩,⟨⟨Z702,Z7085,Z702,Z702⟩,Z2028,Z3323,Z5189⟩,⟨⟨Z1133,Z7313,Z1133,Z1133⟩,(R u112 Z2275 112),Z3645,Z5525⟩,⟨⟨(R u32 Z1530 32),(R Z7517 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2506 113),Z4741,(R Z6729 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1602 96),(R Z7584 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2628,Z4797⟩,⟨⟨Z403,(R (R Z6947 u21 21) u85 85),Z403,Z403⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7696 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u122 (R Z2993 u121 121) 122),Z5052⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7122 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u57 Z2095 57),Z3399,Z5285⟩,⟨⟨(R u32 Z1219 32),Z7353,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2337,Z3758,Z5689⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z6824 u21 21) u85 85),(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u96 Z1654 96),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2680,Z4887⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6981 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1960,(R (R Z7725 u89 89) u123 123),Z1960,Z1960⟩,(R Z3152 u121 121),Z5107⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7186 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u122 Z2176 122),Z3488,Z5357⟩,⟨⟨(R u122 Z1352 122),(R (R Z7425 u21 21) u85 85),(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u48 Z2402 48),Z3827,Z5819⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6844,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7655 u21 21) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2787,Z4936⟩,⟨⟨Z618,Z7045,Z618,Z618⟩,⟨Z1992,(R Z7806 u123 123),Z1992,Z1992⟩,(R Z3262 u123 123),Z5155⟩,⟨⟨Z1029,(R Z7238 u89 89),Z1029,Z1029⟩,Z2242,Z3614,Z5399⟩,⟨⟨(R u96 Z1440 96),(R Z7499 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2456 48),Z3879,(R (R Z6465 u21 21) u85 85)⟩⟩,⟨⟨⟨Z309,(R Z6872 u123 123),Z309,Z309⟩,⟨Z1848,(R (R Z7674 u21 21) u85 85),Z1848,Z1848⟩,Z2867,Z5013⟩,⟨⟨Z724,(R Z7096 u89 89),Z724,Z724⟩,(R u48 Z2038 48),Z3327,Z5198⟩,⟨⟨Z1139,(R Z7330 u123 123),Z1139,Z1139⟩,(R u112 Z2285 112),Z3658,Z5549⟩,⟨⟨(R u96 Z1546 96),(R Z7559 u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2549 113),Z4749,(R Z6737 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6794 u21 21) u85 85),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1630 32),(R Z7595 u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R (R Z2652 u50 50) u51 51),Z4824⟩,⟨⟨Z472,Z6961,Z472,Z472⟩,⟨Z1924,(R Z7700 u89 89),Z1924,Z1924⟩,Z3009,Z5066⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7130,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3428,Z5296⟩,⟨⟨(R u96 Z1238 96),Z7365,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2341,Z3762,Z5703⟩⟩,⟨⟨⟨Z160,(R Z6829 u89 89),Z160,Z160⟩,⟨(R Z1734 u33 33),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2718 113),Z4904⟩,⟨⟨(R u67 Z556 67),(R Z6987 u89 89),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1970,(R Z7739 u123 123),Z1970,Z1970⟩,(R Z3181 u58 58),Z5113⟩,⟨⟨Z991,(R (R Z7215 u21 21) u85 85),Z991,Z991⟩,(R u122 Z2182 122),Z3500,Z5373⟩,⟨⟨Z1375,(R (R Z7430 u21 21) u85 85),Z1375,Z1375⟩,(R u48 Z2409 48),Z3832,Z5839⟩⟩,⟨⟨⟨Z261,Z6849,Z261,Z261⟩,⟨Z1808,(R (R Z7660 u21 21) u85 85),Z1808,Z1808⟩,Z2807,Z4946⟩,⟨⟨Z654,Z7055,Z654,Z654⟩,⟨Z2002,(R Z7844 u123 123),Z2002,Z2002⟩,(R u48 (R u32 Z3284 32) 48),Z5168⟩,⟨⟨Z1038,Z7267,Z1038,Z1038⟩,(R u48 Z2253 48),Z3620,Z5406⟩,⟨⟨(R u96 Z1458 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2471 48),Z3883,(R (R (R Z6488 u21 21) u85 85) u123 123)⟩⟩,⟨⟨⟨Z316,Z6891,Z316,Z316⟩,⟨Z1859,(R (R (R Z7680 u21 21) u85 85) u123 123),Z1859,Z1859⟩,Z2879,Z5019⟩,⟨⟨Z764,(R (R Z7108 u21 21) u85 85),Z764,Z764⟩,(R u48 Z2050 48),Z3339,Z5204⟩,⟨⟨(R Z1145 u85 85),(R (R Z7336 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2313,Z3665,Z5565⟩,⟨⟨(R u96 Z1558 96),(R (R Z7568 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u122 (R u113 Z2553 113) 122),Z4761,(R (R Z6752 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z6808,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1640 32),(R Z7621 u123 123),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2663,Z4860⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z6972 u21 21) u85 85),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1934,(R Z7705 u89 89),Z1934,Z1934⟩,(R Z3075 u58 58),Z5076⟩,⟨⟨Z922,Z7152,Z922,Z922⟩,Z2164,Z3439,Z5309⟩,⟨⟨(R u96 Z1245 96),(R Z7381 u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2361 48),Z3794,Z5766⟩⟩,⟨⟨⟨(R u67 Z173 67),(R Z6833 u89 89),(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1749,(R (R Z7646 u21 21) u85 85),Z1749,Z1749⟩,Z2750,Z4917⟩,⟨⟨Z588,(R Z7020 u123 123),Z588,Z588⟩,⟨Z1974,(R Z7768 u123 123),Z1974,Z1974⟩,Z3208,Z5132⟩,⟨⟨Z1005,(R (R Z7229 u21 21) u85 85),Z1005,Z1005⟩,Z2209,Z3506,Z5378⟩,⟨⟨Z1385,(R Z7437 u89 89),Z1385,Z1385⟩,(R u112 Z2429 112),Z3866,Z5849⟩⟩,⟨⟨⟨Z289,(R Z6854 u123 123),Z289,Z289⟩,⟨Z1821,(R (R (R Z7665 u21 21) u85 85) u123 123),Z1821,Z1821⟩,Z2819,Z4971⟩,⟨⟨Z671,Z7074,Z671,Z671⟩,Z2019,(R u112 (R u96 Z3310 96) 112),Z5179⟩,⟨⟨Z1108,(R (R Z7295 u21 21) u85 85),Z1108,Z1108⟩,(R u48 Z2260 48),Z3639,Z5417⟩,⟨⟨Z1508,(R (R Z7508 u21 21) u85 85),Z1508,Z1508⟩,(R u112 Z2477 112),Z4733,(R (R Z6719 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R Z6905 u21 21) u85 85),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1868,(R (R (R Z7687 u21 21) u85 85) u123 123),Z1868,Z1868⟩,(R u57 (R u49 Z2907 49) 57),Z5034⟩,⟨⟨Z773,(R (R Z7113 u21 21) u85 85),Z773,Z773⟩,(R u112 Z2065 112),Z3372,Z5248⟩,⟨⟨(R Z1197 u85 85),(R (R Z7342 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2327,Z3707,Z5571⟩,⟨⟨(R u32 Z1578 32),(R (R Z7574 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u122 (R u113 Z2557 113) 122),Z4768,Z6757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z6770,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1599 96),(R Z7580 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2613 113),Z4791⟩,⟨⟨Z378,Z6925,Z378,Z378⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7692 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u122 Z2988 122),Z5043⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7119 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2076 112),Z3394,Z5270⟩,⟨⟨(R u32 Z1210 32),(R Z7349 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2333,Z3716,Z5685⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z6821 u21 21) u85 85),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1649 96),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2677,Z4876⟩,⟨⟨Z522,(R (R Z6977 u21 21) u85 85),Z522,Z522⟩,⟨Z1957,(R (R Z7716 u89 89) u123 123),Z1957,Z1957⟩,Z3139,Z5086⟩,⟨⟨Z941,Z7178,Z941,Z941⟩,(R u122 Z2170 122),Z3460,Z5339⟩,⟨⟨(R u122 Z1348 122),(R Z7412 u89 89),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u112 Z2385 112),Z3824,Z5777⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6839,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7652 u21 21) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2784,Z4929⟩,⟨⟨Z614,(R Z7042 u89 89),Z614,Z614⟩,⟨Z1984,(R Z7792 u123 123),Z1984,Z1984⟩,Z3252,Z5150⟩,⟨⟨Z1019,(R (R Z7234 u21 21) u85 85),Z1019,Z1019⟩,Z2230,Z3575,Z5395⟩,⟨⟨(R u32 Z1419 32),(R Z7488 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2434 112),Z3876,(R (R (R Z6450 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6863,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1845,(R (R (R Z7671 u21 21) u85 85) u123 123),Z1845,Z1845⟩,Z2864,Z4998⟩,⟨⟨Z720,Z7091,Z720,Z720⟩,Z2029,Z3324,Z5192⟩,⟨⟨Z1134,(R Z7318 u123 123),Z1134,Z1134⟩,(R u112 Z2279 112),Z3647,Z5543⟩,⟨⟨(R u32 Z1533 32),(R Z7518 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2507 113),Z4743,Z6731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6777 u123 123),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1605 96),(R (R Z7586 u89 89) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2647,Z4816⟩,⟨⟨Z404,Z6949,Z404,Z404⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7697 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u122 (R Z2996 u121 121) 122),Z5056⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7124 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2130 u97 97) u121 121),Z3417,Z5291⟩,⟨⟨(R u32 Z1221 32),Z7355,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2338,Z3759,Z5691⟩⟩,⟨⟨⟨Z141,(R (R Z6825 u21 21) u85 85),Z141,Z141⟩,⟨(R u96 Z1656 96),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2708 113),Z4888⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6982 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1963,(R (R Z7728 u89 89) u123 123),Z1963,Z1963⟩,(R Z3153 u121 121),Z5108⟩,⟨⟨(R Z984 u81 81),(R (R Z7190 u21 21) u85 85),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u122 Z2178 122),Z3489,Z5359⟩,⟨⟨(R u122 Z1353 122),(R (R Z7427 u21 21) u85 85),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u48 Z2406 48),Z3829,Z5826⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6846 u123 123),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7656 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2795,Z4938⟩,⟨⟨(R Z640 u9 9),Z7046,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1993,(R Z7813 u123 123),Z1993,Z1993⟩,(R u48 (R u32 Z3274 32) 48),Z5156⟩,⟨⟨Z1030,(R Z7241 u89 89),Z1030,Z1030⟩,(R u48 Z2243 48),Z3615,Z5401⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2457 48),Z3880,(R (R Z6467 u21 21) u85 85)⟩⟩,⟨⟨⟨Z310,Z6884,Z310,Z310⟩,⟨Z1856,(R (R (R Z7676 u21 21) u85 85) u123 123),Z1856,Z1856⟩,Z2869,Z5014⟩,⟨⟨Z735,Z7103,Z735,Z735⟩,(R u48 Z2039 48),Z3328,Z5200⟩,⟨⟨Z1140,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1140,Z1140⟩,(R u112 Z2286 112),Z3660,Z5559⟩,⟨⟨(R u96 Z1547 96),(R Z7562 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u122 (R u113 Z2550 113) 122),Z4752,Z6738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6795 u89 89),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1636 32),Z7601,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2659,Z4839⟩,⟨⟨(R Z483 u9 9),Z6964,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1930,(R Z7701 u89 89),Z1930,Z1930⟩,(R u57 Z3012 57),Z5067⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7143 u123 123),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2136,Z3430,Z5301⟩,⟨⟨(R u96 Z1241 96),(R Z7368 u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2343,Z3763,Z5704⟩⟩,⟨⟨⟨Z161,(R Z6830 u89 89),Z161,Z161⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7643 u21 21) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u113 Z2719 113),Z4909⟩,⟨⟨(R Z561 u73 73),(R (R Z6990 u89 89) u123 123),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1971,(R Z7746 u123 123),Z1971,Z1971⟩,Z3182,Z5128⟩,⟨⟨Z992,(R Z7225 u123 123),Z992,Z992⟩,Z2189,Z3501,Z5374⟩,⟨⟨Z1376,(R (R (R Z7432 u21 21) u85 85) u123 123),Z1376,Z1376⟩,(R u48 Z2410 48),Z3854,Z5841⟩⟩,⟨⟨⟨Z263,Z6850,Z263,Z263⟩,⟨(R Z1812 u97 97),(R (R Z7661 u21 21) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2810 u51 51) u53 53),Z4948⟩,⟨⟨Z660,(R (R Z7056 u21 21) u85 85),Z660,Z660⟩,⟨Z2007,(R Z7851 u123 123),Z2007,Z2007⟩,(R u112 (R u96 Z3300 96) 112),Z5172⟩,⟨⟨Z1039,(R Z7270 u123 123),Z1039,Z1039⟩,(R u48 Z2254 48),Z3632,Z5407⟩,⟨⟨Z1466,(R (R Z7505 u21 21) u85 85),Z1466,Z1466⟩,(R u112 Z2472 112),Z3884,Z6715⟩⟩,⟨⟨⟨Z320,Z6894,Z320,Z320⟩,⟨Z1860,(R (R Z7681 u21 21) u85 85),Z1860,Z1860⟩,Z2890,Z5029⟩,⟨⟨Z765,(R (R Z7110 u21 21) u85 85),Z765,Z765⟩,(R u112 Z2058 112),Z3351,Z5206⟩,⟨⟨Z1148,(R (R Z7338 u21 21) u85 85),Z1148,Z1148⟩,Z2315,Z3668,Z5566⟩,⟨⟨(R u96 Z1559 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2554 113),Z4762,(R Z6753 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z6811,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1642 32),(R Z7625 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2671,Z4861⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z6973 u21 21) u85 85),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1943,(R Z7706 u89 89),Z1943,Z1943⟩,(R u122 Z3092 122),Z5078⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7156 u123 123),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u122 Z2165 122),Z3445,Z5328⟩,⟨⟨(R u96 Z1247 96),Z7382,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2364 48),Z3799,Z5768⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z6834 u89 89),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R Z1759 u97 97),(R (R Z7647 u21 21) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2776,Z4921⟩,⟨⟨Z590,(R Z7029 u123 123),Z590,Z590⟩,⟨Z1975,(R Z7774 u123 123),Z1975,Z1975⟩,Z3222,Z5134⟩,⟨⟨Z1014,(R (R Z7230 u21 21) u85 85),Z1014,Z1014⟩,Z2214,Z3510,Z5380⟩,⟨⟨Z1394,(R (R Z7442 u89 89) u123 123),Z1394,Z1394⟩,(R u112 Z2430 112),Z3868,Z5852⟩⟩,⟨⟨⟨Z293,Z6856,Z293,Z293⟩,⟨Z1822,(R (R Z7666 u21 21) u85 85),Z1822,Z1822⟩,Z2820,Z4975⟩,⟨⟨Z676,Z7078,Z676,Z676⟩,Z2021,Z3317,Z5181⟩,⟨⟨Z1113,(R Z7296 u89 89),Z1113,Z1113⟩,(R u112 Z2269 112),Z3641,Z5488⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7510 u21 21) u85 85) u123 123),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2478 112),Z4734,(R Z6720 u89 89)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6906 u89 89),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1871,(R Z7688 u89 89),Z1871,Z1871⟩,(R u57 (R u49 Z2908 49) 57),Z5035⟩,⟨⟨Z774,(R (R Z7114 u21 21) u85 85),Z774,Z774⟩,(R u112 Z2067 112),Z3375,Z5250⟩,⟨⟨(R Z1200 u85 85),(R Z7343 u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2328,Z3710,Z5575⟩,⟨⟨(R u32 Z1579 32),(R (R (R Z7576 u21 21) u85 85) u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2558 113),Z4774,(R Z6762 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17028 ok17028)
