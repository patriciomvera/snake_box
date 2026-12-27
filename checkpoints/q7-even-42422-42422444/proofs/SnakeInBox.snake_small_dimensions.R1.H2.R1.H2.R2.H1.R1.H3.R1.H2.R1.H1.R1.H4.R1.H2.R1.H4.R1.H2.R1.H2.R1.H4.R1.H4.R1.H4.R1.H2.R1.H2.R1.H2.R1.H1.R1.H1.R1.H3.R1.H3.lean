import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26319 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8781451894593591590920) (lf 1138823) (lf 1138823)) (node (lf 1062946280492531852) (lf 9224416980828165046342) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 100344827939109294114947084) (lf 16712130743)) (node (node (lf 113809185431687) (lf 97866064740366) (lf 113809185431687) (lf 113809185431687)) (lf 64325524299813) (lf 16174948553) (lf 3424531)) (node (node (lf 32437673631771) (lf 15570108438) (lf 32437673631771) (lf 32437673631771)) (lf 103916399583387) (lf 6241869901) (lf 9150296712871999160344)) (node (node (lf 100616656707719) (lf 108863060230186) (lf 100616656707719) (lf 100616656707719)) (lf 116561924391109) (lf 68177238007884) (lf 88521021014038))) (node (node (node (lf 39585103151113) (lf 9224479997138087886856) (lf 39585103151113) (lf 39585103151113)) (node (lf 131403519221931) (lf 130857453863016) (lf 131403519221931) (lf 131403519221931)) (lf 8707800064226900869260) (lf 1121531562716496056)) (node (node (lf 97316511015053) (lf 134149948997646) (lf 97316511015053) (lf 97316511015053)) (lf 9002857885867424759972) (lf 1098999269653250196) (lf 3522881)) (node (node (lf 981886983952621706) (lf 8781451904489196240922) (lf 981886983952621706) (lf 981886983952621706)) (lf 4094124061) (lf 14832738461) (lf 9297996768450533867548)) (node (node (lf 57727112224777) (lf 9003056036550084984874) (lf 57727112224777) (lf 57727112224777)) (lf 1646665) (lf 132507191861423) (lf 909820594022334506))) (node (node (node (lf 10403045515) (lf 9224173754562449391628) (lf 10403045515) (lf 10403045515)) (lf 8781505959783715618958) (lf 114912858300559) (lf 68727732084797)) (node (node (lf 5704458261) (lf 8560090972305744085012) (lf 5704458261) (lf 5704458261)) (lf 1107989974287311026) (lf 8120901657) (lf 3506545)) (node (node (lf 52228882915343) (lf 111061680865316) (lf 52228882915343) (lf 52228882915343)) (lf 12819325111) (lf 14966972575) (lf 8043681222930297585694)) (node (node (lf 128105521160357) (lf 8560199075189475590194) (lf 128105521160357) (lf 128105521160357)) (lf 128107668906183) (lf 1085498367650955440) (lf 76974940848136))) (node (node (node (lf 10537246859) (lf 801718802353143822) (lf 10537246859) (lf 10537246859)) (lf 16174686353) (lf 5436465229) (lf 16040845503)) (node (node (lf 3691241495) (lf 801731996492808214) (lf 3691241495) (lf 3691241495)) (lf 16711622825) (lf 67626341195803) (lf 7822104113566684741648)) (node (node (lf 1319069) (lf 108862791794726) (lf 1319069) (lf 1319069)) (lf 1564849) (lf 62129453998121) (lf 8043735281518988918842)) (node (node (lf 15906250923) (lf 108864805060676) (lf 15906250923) (lf 15906250923)) (lf 120410416455883) (lf 68177573347380) (lf 9002749773083725561864)))) (node (node (node (node (lf 13355786375) (lf 8781532959386884407304) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 9224480031222948347974) (lf 1433647) (lf 1433647)) (lf 121509793849541) (lf 16577650871)) (node (node (lf 113811198828687) (lf 9076599803072016171022) (lf 113811198828687) (lf 113811198828687)) (lf 101716973740181) (lf 64327135043605) (lf 3473693)) (node (node (lf 50031738724379) (lf 16509747222) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 6241820701) (lf 8043618169236979400728)) (node (node (lf 95668787273862) (lf 9076689890457726533674) (lf 95668787273862) (lf 95668787273862)) (lf 14228750533) (lf 16980517101) (lf 1056790))) (node (node (node (lf 110511187370119) (lf 9395421196) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105904807) (lf 130857722298476) (lf 105015105904807) (lf 105015105904807)) (lf 1695823) (lf 8322506842)) (node (node (lf 7674638256168252850316) (lf 9224480000436622770190) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 65424767508519) (lf 135804250415303) (lf 3457359)) (node (node (lf 85837127663781805736280084) (lf 127553684439066) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107741) (lf 6376087583) (lf 8855419025868775440412)) (node (node (lf 97318121824421) (lf 9224480015829785559082) (lf 97318121824421) (lf 97318121824421)) (lf 40136939708425) (lf 62129856946281) (lf 11946696754))) (node (node (node (lf 13624369291) (lf 127552744914956) (lf 13624369291) (lf 13624369291)) (lf 3288670225) (lf 131405532717255) (lf 139104664527037)) (node (node (lf 46732801155093) (lf 127553281785876) (lf 46732801155093) (lf 46732801155093)) (lf 3825639465) (lf 14564384921) (lf 3424633)) (node (node (lf 122606218076303) (lf 134151425392676) (lf 122606218076303) (lf 122606218076303)) (lf 12819292335) (lf 1827037) (lf 9298122870339612098590)) (node (node (lf 8560118009301034123400) (lf 127555295051826) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906181) (lf 2007219) (lf 8559928836122088685576))) (node (node (node (lf 13758603405) (lf 1125977980355657742) (lf 13758603405) (lf 13758603405)) (lf 3959857203) (lf 7583965261) (lf 135255903944894)) (node (node (lf 13745439023113) (lf 1125993373518610454) (lf 13745439023113) (lf 13745439023113)) (lf 67624059232299) (lf 121510733373595) (lf 8043483056850111528976)) (node (node (lf 3489988645) (lf 127554489745446) (lf 3489988645) (lf 3489988645)) (lf 1548449) (lf 65977744687144) (lf 9298113886230101524552)) (node (node (lf 12684976269) (lf 130855037943876) (lf 12684976269) (lf 12684976269)) (lf 113263389532298) (lf 139104933028021) (lf 6567806576947399835656)))) (node (node (node (node (lf 891803995215036551) (lf 9076707886164538376200) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 34637770743847) (lf 134153975529546) (lf 34637770743847) (lf 34637770743847)) (lf 121509793849485) (lf 66528440295481)) (node (node (lf 7600842271574581174410) (lf 9002893891570336563214) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 134702322573477) (lf 134704738771093) (lf 3391797)) (node (node (lf 6107389979) (lf 1126030756914511894) (lf 6107389979) (lf 6107389979)) (lf 138001260109995) (lf 14832853205) (lf 8043492070646436053020)) (node (node (lf 26940786663461) (lf 9224281857446180896810) (lf 26940786663461) (lf 26940786663461)) (lf 5771952199) (lf 1957999) (lf 10335035418))) (node (node (node (lf 900803498022609030) (lf 91268860657676) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131404458746027) (lf 134156391448686) (lf 131404458746027) (lf 131404458746027)) (lf 43435743043599) (lf 2072827)) (node (node (lf 221205) (lf 9932292116) (lf 221205) (lf 221205)) (lf 65425170161703) (lf 135254830145734) (lf 3440993)) (node (node (lf 121506572230797) (lf 135250265948186) (lf 121506572230797) (lf 121506572230797)) (lf 1548469) (lf 14967070935) (lf 8043564129339985739806)) (node (node (lf 97318121824393) (lf 7453376416366379712562) (lf 97318121824393) (lf 97318121824393)) (lf 99135164195684672269221896) (lf 111225898279994892218925104) (lf 13556596769))) (node (node (node (lf 42333143965709) (lf 135249326424076) (lf 42333143965709) (lf 42333143965709)) (lf 11879702697) (lf 131405532717199) (lf 1139544861982818492)) (node (node (lf 98966516727957) (lf 135249863294996) (lf 98966516727957) (lf 98966516727957)) (lf 12416639157) (lf 16711885001) (lf 3539321)) (node (node (lf 999903581619609754) (lf 93469628776486) (lf 999903581619609754) (lf 999903581619609754)) (lf 1564847) (lf 1810649) (lf 8043618178033072422952)) (node (node (lf 376875) (lf 135251876560946) (lf 376875) (lf 376875)) (lf 7969930299079227113608) (lf 137455464251570) (lf 9224011622776840503304))) (node (node (node (lf 43433863553039) (lf 84671925010446) (lf 43433863553039) (lf 43433863553039)) (lf 12282405043) (lf 7583965201) (lf 3449251)) (node (node (lf 101715094446217) (lf 11945787414) (lf 101715094446217) (lf 101715094446217)) (lf 67624193450011) (lf 138003676356763) (lf 8043618164838932889616)) (node (node (lf 12148088997) (lf 135251071254566) (lf 12148088997) (lf 12148088997)) (lf 855787295642878112) (lf 136904835670185) (lf 765700456734605324)) (node (node (lf 15906250917) (lf 111063962566726) (lf 15906250917) (lf 15906250917)) (lf 59928820162635) (lf 8054038614) (lf 9002776794681489833992)))) (node (node (node (node (lf 40134926016521) (lf 134149546344456) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 9224416983027188301898) (lf 61026049810447) (lf 61026049810447)) (lf 130306960629957) (lf 136905775456441)) (node (node (lf 82209907429036952849072140) (lf 8560199055398266290190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 134702591025301) (lf 134704470204565) (lf 3408193)) (node (node (lf 837756402579759242) (lf 93468823470106) (lf 837756402579759242) (lf 837756402579759242)) (lf 9224227824150620029082) (lf 14832804045) (lf 7600896313666168111132)) (node (node (lf 31338833174537) (lf 134151828045866) (lf 31338833174537) (lf 31338833174537)) (lf 117661570236615) (lf 61580100878382) (lf 11006910500))) (node (node (node (lf 9597722763) (lf 8560090967907697573900) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 137455329034356) (lf 131403384938639) (lf 131403384938639)) (lf 61028197523471) (lf 16846119099)) (node (node (lf 417819) (lf 91269397528596) (lf 417819) (lf 417819)) (lf 135802102669479) (lf 5973385289) (lf 3539297)) (node (node (lf 1302559) (lf 93469494558756) (lf 1302559) (lf 1302559)) (lf 4228341815) (lf 14967038159) (lf 8043618172535514284062)) (node (node (lf 128104447402121) (lf 9002902918560800620594) (lf 128104447402121) (lf 128104447402121)) (lf 128106595147973) (lf 132507192074417) (lf 15972966510))) (node (node (node (lf 5100503053) (lf 81373390077966) (lf 5100503053) (lf 5100503053)) (lf 1450129) (lf 131406606491791) (lf 16846151871)) (node (node (lf 2080579607) (lf 891802890870751254) (lf 2080579607) (lf 2080579607)) (lf 12416622761) (lf 67626206978123) (lf 3473789)) (node (node (lf 270365) (lf 9224173768856100552742) (lf 270365) (lf 270365)) (lf 1056831) (lf 1777825) (lf 7896125297933001785398)) (node (node (lf 11745452171) (lf 8781713126461723738162) (lf 11745452171) (lf 11745452171)) (lf 50033081294923) (lf 68727329169461) (lf 84671522357256))) (node (node (node (lf 42884040736783) (lf 6567806580245934718990) (lf 42884040736783) (lf 42884040736783)) (lf 1482805) (lf 14027448465) (lf 3457297)) (node (node (lf 972878685320454292) (lf 13153894422) (lf 972878685320454292) (lf 972878685320454292)) (lf 67623924883483) (lf 1126021967399051418) (lf 8043483061248158040088)) (node (node (lf 3087335463) (lf 8560090984400371990570) (lf 3087335463) (lf 3087335463)) (lf 5100863557) (lf 136355079848104) (lf 88520618328084)) (node (node (lf 15906152589) (lf 130855172161606) (lf 15906152589) (lf 15906152589)) (lf 59929625469003) (lf 2040055) (lf 7453286321284087955464))))) (node (node (node (node (node (lf 1130630) (lf 9002812823478508863496) (lf 1130630) (lf 1130630)) (node (lf 1062952877965000844) (lf 9224434995226674561094) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 114912724082885) (lf 136905775308983)) (node (node (lf 96217938911367) (lf 8560090969007209201678) (lf 96217938911367) (lf 96217938911367)) (lf 64324987297813) (lf 14027399313) (lf 3424537)) (node (node (lf 50029859676187) (lf 15838576662) (lf 50029859676187) (lf 50029859676187)) (lf 138001394393243) (lf 6241869853) (lf 7895963151853741735960)) (node (node (lf 100617059360903) (lf 8560181056392919564330) (lf 100617059360903) (lf 100617059360903)) (lf 116561924391109) (lf 8322416749) (lf 107762944606230))) (node (node (node (lf 84122371432583) (lf 6567680478356856487948) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524477583) (lf 134155988795496) (lf 97318524477583) (lf 97318524477583)) (lf 8707854109071898132620) (lf 1121530463204868280)) (node (node (lf 114908697059469) (lf 135249460641806) (lf 114908697059469) (lf 114908697059469)) (lf 9002857885867424759956) (lf 1761367) (lf 3547567)) (node (node (lf 1286173) (lf 107762474844186) (lf 1286173) (lf 1286173)) (lf 8389107771) (lf 1826911) (lf 8043699236229295472668)) (node (node (lf 57728185999369) (lf 9224416965435002257450) (lf 57728185999369) (lf 57728185999369)) (lf 44535120453701) (lf 16040714415) (lf 11408850977))) (node (node (node (lf 11476787339) (lf 107761535320076) (lf 11476787339) (lf 11476787339)) (lf 3288719401) (lf 131405666967751) (lf 68727732019293)) (node (node (lf 3557007381) (lf 107762072190996) (lf 3557007381) (lf 3557007381)) (lf 1107989974287311014) (lf 14564384981) (lf 3539313)) (node (node (lf 52231030431771) (lf 127554355527716) (lf 52231030431771) (lf 52231030431771)) (lf 12819325103) (lf 1826975) (lf 8043699237328807100446)) (node (node (lf 128104447385737) (lf 8781560004074392862770) (lf 128104447385737) (lf 128104447385737)) (lf 128106595147913) (lf 1085497268139327664) (lf 5460875831733246869512))) (node (node (node (lf 112710479093899) (lf 9529638926) (lf 112710479093899) (lf 112710479093899)) (lf 1466419) (lf 5436465225) (lf 137455464202430)) (node (node (lf 5838725143) (lf 891803990382395414) (lf 5838725143) (lf 5838725143)) (lf 16711622809) (lf 67626072629275) (lf 7895891089861657165840)) (node (node (lf 1319065) (lf 8781541983078813581350) (lf 1319065) (lf 1319065)) (lf 1564833) (lf 65978214719560) (lf 8855419042361449857082)) (node (node (lf 12684976293) (lf 111063828348996) (lf 12684976293) (lf 12684976293)) (lf 113813212455051) (lf 16712114357) (lf 9224110701968642834440)))) (node (node (node (node (lf 11208351879) (lf 108860778528776) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 127556905664586) (lf 26941189349415) (lf 26941189349415)) (lf 130305886871749) (lf 2039929)) (node (node (lf 6420178585566483398790) (lf 9224173755661961019406) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 103915996995749) (lf 12544308438262711230484) (lf 3522845)) (node (node (lf 3959676955) (lf 16778215446) (lf 3959676955) (lf 3959676955)) (lf 138001528610987) (lf 8389369933) (lf 9150539907251877609496)) (node (node (lf 100066833784966) (lf 9224263843047671382058) (lf 100066833784966) (lf 100066833784966)) (lf 1630279) (lf 16175177933) (lf 765700457674129434))) (node (node (node (lf 110512261111943) (lf 84671790792716) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 134156257230956) (lf 96218744414351) (lf 96218744414351)) (lf 44535523139655) (lf 8322506810)) (node (node (lf 7674638256168252850312) (lf 738671705165316116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 135804653068487) (lf 3391829)) (node (node (lf 86322065875085) (lf 129752707727386) (lf 86322065875085) (lf 86322065875085)) (lf 12685107381) (lf 6376054863) (lf 9150566931048665137180)) (node (node (lf 101716168335525) (lf 7305793456577180106802) (lf 101716168335525) (lf 101716168335525)) (lf 44535120453641) (lf 62129722695729) (lf 13153894433))) (node (node (node (lf 13624500363) (lf 129751768203276) (lf 13624500363) (lf 13624500363)) (lf 7583703081) (lf 113813078204559) (lf 1139548161054703804)) (node (node (lf 117108525703317) (lf 129752305074196) (lf 117108525703317) (lf 117108525703317)) (lf 3825541145) (lf 14564368585) (lf 3449251)) (node (node (lf 122608365592731) (lf 135250937036836) (lf 122608365592731) (lf 122608365592731)) (lf 12819292319) (lf 1827033) (lf 8855419026968287068190)) (node (node (lf 8560118009301034107016) (lf 129754318340146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502109321) (lf 2056439) (lf 8781289765007005958152))) (node (node (node (lf 918820095555379338) (lf 6567734522651896659982) (lf 918820095555379338) (lf 918820095555379338)) (lf 3959873587) (lf 5436448785) (lf 1056893)) (node (node (lf 84628054252200188107210772) (lf 882803388063301654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 67624059232283) (lf 138003542139035) (lf 6862900443329807499280)) (node (node (lf 327717) (lf 129753513033766) (lf 327717) (lf 327717)) (lf 1515697) (lf 136905372803273) (lf 137449759055994)) (node (node (lf 15906349227) (lf 134153572876356) (lf 15906349227) (lf 15906349227)) (lf 119860459298954) (lf 1135043461982617780) (lf 7453250292487068925960)))) (node (node (node (node (lf 1122313) (lf 127552476479496) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 135253487173706) (lf 25841409253391) (lf 25841409253391)) (lf 130305886871693) (lf 113643749955258445950812216)) (node (node (lf 7600842271574581174406) (lf 9076680867865308987406) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 134702322573461) (lf 134705007206597) (lf 3359031)) (node (node (lf 120407060603019) (lf 90170288537626) (lf 120407060603019) (lf 120407060603019)) (lf 138001260044443) (lf 14832853197) (lf 9297870667660967264284)) (node (node (lf 31338833174565) (lf 127554758180906) (lf 31338833174565) (lf 31338833174565)) (lf 5772001351) (lf 62129856700463) (lf 10805788698))) (node (node (node (lf 900812294115631238) (lf 93467883945996) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131403384971407) (lf 135255903092846) (lf 131403384971407) (lf 131403384971407)) (lf 61029271330891) (lf 16980599003)) (node (node (lf 417813) (lf 84672327663636) (lf 417813) (lf 417813)) (lf 65424633159703) (lf 5973401685) (lf 3473761)) (node (node (lf 8117288054694580748428) (lf 137449289236506) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685058205) (lf 14967070927) (lf 7527091324072197799966)) (node (node (lf 128104984289447) (lf 108863597101106) (lf 128104984289447) (lf 128104984289447)) (lf 99135754527527676485861384) (lf 132507192107241) (lf 13557047370))) (node (node (node (lf 1879179277) (lf 137448349712396) (lf 1879179277) (lf 1879179277)) (lf 11879702673) (lf 131406606491847) (lf 16846348527)) (node (node (lf 116558702772373) (lf 137448886583316) (lf 116558702772373) (lf 116558702772373)) (lf 12416639145) (lf 14564270233) (lf 3391869)) (node (node (lf 999903581619609742) (lf 7305712385186817523750) (lf 999903581619609742) (lf 999903581619609742)) (lf 1564831) (lf 1810641) (lf 8043618181331607306286)) (node (node (lf 475179) (lf 137450899849266) (lf 475179) (lf 475179)) (lf 8560262142083443769480) (lf 2007157) (lf 81372987424776))) (node (node (node (lf 43433863667727) (lf 8781343811501069385742) (lf 43433863667727) (lf 43433863667727)) (lf 12550840499) (lf 14027448525) (lf 3482023)) (node (node (lf 119307280490633) (lf 1044932977064558614) (lf 119307280490633) (lf 119307280490633)) (lf 32439015923739) (lf 138003407790235) (lf 9298113855443775946768)) (node (node (lf 12080971941) (lf 137450094542886) (lf 12080971941) (lf 12080971941)) (lf 1613893) (lf 136355549880520) (lf 10805673996)) (node (node (lf 15906250893) (lf 9224281872839343685702) (lf 15906250893) (lf 15906250893)) (lf 44535388921869) (lf 8054038582) (lf 9224137723566407106568)))) (node (node (node (node (lf 21991843299337) (lf 135249057988616) (lf 21991843299337) (lf 21991843299337)) (node (lf 61026049777679) (lf 9003083075740035301450) (lf 61026049777679) (lf 61026049777679)) (lf 121509793800333) (lf 136905641238745)) (node (node (lf 82209907429036952849072136) (lf 127552879132686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 103915996881045) (lf 1098999269854716100) (lf 3440961)) (node (node (lf 981871590655615114) (lf 7305712378589747757082) (lf 981871590655615114) (lf 981871590655615114)) (lf 9224227824150619963546) (lf 16980353237) (lf 8043618171436002656284)) (node (node (lf 57727112241161) (lf 135251339690026) (lf 57727112241161) (lf 57727112241161)) (lf 113263121064070) (lf 7449722926) (lf 11140382753))) (node (node (node (lf 10403029131) (lf 8707664920497642422284) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 137455463252086) (lf 131404458745999) (lf 131404458745999)) (lf 100949364644900102929432590) (lf 2072701)) (node (node (lf 1234013787435221012) (lf 93468420816916) (lf 1234013787435221012) (lf 1234013787435221012)) (lf 105015642841255) (lf 8120901717) (lf 3408241)) (node (node (lf 34636696870935) (lf 97867541135396) (lf 34636696870935) (lf 34636696870935)) (lf 4228341807) (lf 1827031) (lf 8855274911780210950174)) (node (node (lf 97318121808009) (lf 9076689894855773044786) (lf 97318121808009) (lf 97318121808009)) (lf 110514274869385) (lf 132507057856689) (lf 16375881844))) (node (node (node (lf 86321394720907) (lf 8559955861018387841038) (lf 86321394720907) (lf 86321394720907)) (lf 1974449) (lf 8191291231262545068174) (lf 16577847519)) (node (node (lf 3691192343) (lf 11006148630) (lf 3691192343) (lf 3691192343)) (lf 12416622745) (lf 51133398212635) (lf 3506557)) (node (node (lf 270361) (lf 107763280150566) (lf 270361) (lf 270361)) (lf 96718788214909369626001440) (lf 1712289) (lf 8043681238323460374586)) (node (node (lf 102266259726474) (lf 9003083062545895768114) (lf 102266259726474) (lf 102266259726474)) (lf 5235114059) (lf 68177774944340) (lf 6567779555349635563528))) (node (node (node (lf 96216999387275) (lf 93468018163726) (lf 96216999387275) (lf 96216999387275)) (lf 33538661834789) (lf 14027432137) (lf 3490065)) (node (node (lf 972878685320454280) (lf 13288128534) (lf 972878685320454280) (lf 972878685320454280)) (lf 94905178124558541550665754) (lf 1126020867820175514) (lf 6862900447727854010392)) (node (node (lf 3624206375) (lf 8781451913285289263146) (lf 3624206375) (lf 3624206375)) (lf 5637734469) (lf 1117024664621220008) (lf 725164212334313492)) (node (node (lf 15906349197) (lf 134153707094086) (lf 15906349197) (lf 15906349197)) (lf 59928551710733) (lf 16712130775) (lf 97865662087176))))) (node (node (node (node (node (lf 9597689991) (lf 9224173752363426136072) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877562298508) (lf 9224444002425929318470) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 130306155323595) (lf 2023639)) (node (node (lf 113810124955783) (lf 8707664921597154050062) (lf 113810124955783) (lf 113810124955783)) (lf 93089501971846011145191444) (lf 16174948497) (lf 3490073)) (node (node (lf 3959660571) (lf 15972810774) (lf 3959660571) (lf 3959660571)) (lf 105015911276715) (lf 6241820749) (lf 7822230218754297856024)) (node (node (lf 819750800968704134) (lf 8781541985277836836906) (lf 819750800968704134) (lf 819750800968704134)) (lf 13691846853) (lf 7517085772) (lf 270358))) (node (node (node (lf 110510650499207) (lf 78074720927756) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403519221927) (lf 135255500439656) (lf 131403519221927) (lf 131403519221927)) (lf 8707854107422429315212) (lf 2056315)) (node (node (lf 97316511015049) (lf 137448483930126) (lf 97316511015049) (lf 97316511015049)) (lf 9002857885867424645268) (lf 65426915254343) (lf 3457353)) (node (node (lf 15944730714125) (lf 108861986488346) (lf 15944730714125) (lf 15944730714125)) (lf 4094074909) (lf 6376087639) (lf 8043708243428550230044)) (node (node (lf 89464347826477860678582280) (lf 9003083058147849257002) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 48933166964805) (lf 131957436039342) (lf 11409825834))) (node (node (node (lf 13624270987) (lf 108861046964236) (lf 13624270987) (lf 13624270987)) (lf 3288719377) (lf 114912858267791) (lf 114852675792889672658288700)) (node (node (lf 5704687637) (lf 108861583835156) (lf 5704687637) (lf 5704687637)) (lf 3825655861) (lf 14564384969) (lf 3375481)) (node (node (lf 86441664369572614550798358) (lf 129753378816036) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325087) (lf 778333) (lf 8043708244528061857822)) (node (node (lf 128105521160329) (lf 9076707909254282559538) (lf 128105521160329) (lf 128105521160329)) (lf 128107132035269) (lf 2023669) (lf 6567680476157833232392))) (node (node (node (lf 13758472331) (lf 1044913185855029262) (lf 13758472331) (lf 13758472331)) (lf 32439284441139) (lf 7583965263) (lf 137455464071358)) (node (node (lf 5838921751) (lf 11140382742) (lf 5838921751) (lf 5838921751)) (lf 1531963) (lf 12765696389844770185242) (lf 9297843639466133225488)) (node (node (lf 1319057) (lf 111061815083046) (lf 1319057) (lf 1319057)) (lf 1548473) (lf 65978214719528) (lf 9150566947541339553850)) (node (node (lf 11476967565) (lf 127556503011396) (lf 11476967565) (lf 11476967565)) (lf 120410282221707) (lf 16980549845) (lf 6567788562548890320904)))) (node (node (node (node (lf 13355835527) (lf 111059801817096) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 129755928952906) (lf 26941189349391) (lf 26941189349391)) (lf 112713566560397) (lf 66528440393833)) (node (node (lf 7600770206283894702214) (lf 107761669537806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 103915996995733) (lf 134704738771141) (lf 3522847)) (node (node (lf 6107160603) (lf 1099005860212703254) (lf 6107160603) (lf 6107160603)) (lf 138001528610971) (lf 6241755165) (lf 9298113859841822457880)) (node (node (lf 100067236438150) (lf 111062083518506) (lf 100067236438150) (lf 100067236438150)) (lf 47834058006599) (lf 16980484301) (lf 882794047985975322))) (node (node (node (lf 110512261243017) (lf 6272631652368769122316) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384971431) (lf 135255768875116) (lf 131403384971431) (lf 131403384971431)) (lf 52232104534087) (lf 68177976049722)) (node (node (lf 7674638256168252833928) (lf 747678904554274836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 65424633258023) (lf 135254830153943) (lf 3539285)) (node (node (lf 103914386186389) (lf 130852219371546) (lf 103914386186389) (lf 103914386186389)) (lf 1548475) (lf 6376054815) (lf 9298140883638609985564)) (node (node (lf 92919941079177) (lf 107764085456946) (lf 92919941079177) (lf 92919941079177)) (lf 57729259986953) (lf 111225898279995991998988336) (lf 13154656324))) (node (node (node (lf 7453250302387237781643) (lf 130851279847436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7583703057) (lf 131406606491851) (lf 1139548161054572732)) (node (node (lf 117110136316053) (lf 130851816718356) (lf 117110136316053) (lf 117110136316053)) (lf 8120639529) (lf 16711885013) (lf 3473785)) (node (node (lf 122608365592719) (lf 137449960325156) (lf 122608365592719) (lf 122608365592719)) (lf 1564855) (lf 1827025) (lf 9150566932148176764958)) (node (node (lf 1400875) (lf 130853829984306) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 2023603) (lf 9002650693891923230728))) (node (node (node (lf 1171471) (lf 7305604285601620901902) (lf 1171471) (lf 1171471)) (lf 31889461510195) (lf 7583965257) (lf 1056889)) (node (node (lf 84628054252200188107210760) (lf 891810587452260374) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638576115755) (lf 138003676356811) (lf 8043492064049366286352)) (node (node (lf 3489988645) (lf 130853024677926) (lf 3489988645) (lf 3489988645)) (lf 1515681) (lf 136905372803241) (lf 639585916092006408)) (node (node (lf 15906201741) (lf 135253084520516) (lf 15906201741) (lf 15906201741)) (lf 119860593516682) (lf 2023543) (lf 93467615510536)))) (node (node (node (node (lf 22541666230281) (lf 129751499767816) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 137452510462026) (lf 61026049810471) (lf 61026049810471)) (lf 130306155323589) (lf 113643749955258445145505848)) (node (node (lf 7600842271574514024582) (lf 108861181181966) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 101716973625493) (lf 121510330671253) (lf 3522875)) (node (node (lf 120409073885339) (lf 6567788572444494970906) (lf 120409073885339) (lf 120409073885339)) (lf 7010609527555859234970) (lf 16980353243) (lf 6715398554930970476572)) (node (node (lf 22542605918217) (lf 129753781469226) (lf 22542605918217) (lf 22542605918217)) (lf 118211393167559) (lf 7517102158) (lf 10335821850))) (node (node (node (lf 900812294652502150) (lf 7305712370893166362636) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015105872015) (lf 137454926381166) (lf 105015105872015) (lf 105015105872015)) (lf 52232104534031) (lf 2056411)) (node (node (lf 221207) (lf 90169885884436) (lf 221207) (lf 221207)) (lf 93696104730989123407855638) (lf 5973401673) (lf 3490145)) (node (node (lf 8117414157133615939724) (lf 91270471270436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548445) (lf 1827035) (lf 8043600158137004769310)) (node (node (lf 101716168335497) (lf 8560181060790966075442) (lf 101716168335497) (lf 101716168335497)) (lf 114912455614661) (lf 132507192107217) (lf 15972810785))) (node (node (node (lf 41783321034765) (lf 666610811652964366) (lf 41783321034765) (lf 41783321034765)) (lf 16174686383) (lf 122609439662223) (lf 16846282975)) (node (node (lf 116560313385109) (lf 747682203089190934) (lf 116560313385109) (lf 116560313385109)) (lf 12416639129) (lf 16711884953) (lf 3416479)) (node (node (lf 1318945) (lf 97867675353126) (lf 1318945) (lf 1318945)) (lf 516153) (lf 1810593) (lf 8043618184630142189620)) (node (node (lf 3892690987) (lf 9003056040948131495986) (lf 3892690987) (lf 3892690987)) (lf 8560262142083443753096) (lf 68727597867093) (lf 801715503818260488))) (node (node (node (lf 25290780835855) (lf 90169483231246) (lf 25290780835855) (lf 25290780835855)) (lf 12550856883) (lf 14027448521) (lf 3514795)) (node (node (lf 119309428007061) (lf 1062947375842476054) (lf 119309428007061) (lf 119309428007061)) (lf 67623924949035) (lf 1126021967399051466) (lf 9298275985030361579536)) (node (node (lf 1368103) (lf 7453286339975785627690) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 136355549880488) (lf 9529729038)) (node (node (lf 12684927117) (lf 127556637229126) (lf 12684927117) (lf 12684927117)) (lf 59928551710789) (lf 65978684325942) (lf 7231925392399170682888)))) (node (node (node (node (lf 39584029343753) (lf 137448081276936) (lf 39584029343753) (lf 39584029343753)) (node (lf 97318524510375) (lf 9224444004624952574026) (lf 97318524510375) (lf 97318524510375)) (lf 130305886822541) (lf 136905641238713)) (node (node (lf 82209907429036952849055752) (lf 129751902421006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 134702322458773) (lf 1098999269854716052) (lf 3473729)) (node (node (lf 981886983952629915) (lf 97866870046746) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 14832803997) (lf 8855274910680699322396)) (node (node (lf 26940786647049) (lf 137450362978346) (lf 26940786647049) (lf 26940786647049)) (lf 117661167575174) (lf 16175194319) (lf 11141128230))) (node (node (node (lf 11476770955) (lf 8781451896792614846476) (lf 11476770955) (lf 11476770955)) (lf 7010555477762724118670) (lf 114912858300615) (lf 68727732084845)) (node (node (lf 1220629) (lf 7231925398996240449556) (lf 1220629) (lf 1220629)) (lf 135802505322663) (lf 5973385241) (lf 3457393)) (node (node (lf 52228882915351) (lf 107763145932836) (lf 52228882915351) (lf 52228882915351)) (lf 4228309023) (lf 14967038111) (lf 9150422816960100646942)) (node (node (lf 128104984289445) (lf 9224263847445717893170) (lf 128104984289445) (lf 128104984289445)) (lf 128107132035271) (lf 1085498367919587504) (lf 1099008062255956076))) (node (node (node (lf 9731940491) (lf 9076464695083194810382) (lf 9731940491) (lf 9731940491)) (lf 11879653521) (lf 8781650092566125297806) (lf 16577847487)) (node (node (lf 5838675991) (lf 1125990074983677974) (lf 5838675991) (lf 5838675991)) (lf 16711622837) (lf 67626206978075) (lf 3539325)) (node (node (lf 270353) (lf 8781532975879558823974) (lf 270353) (lf 270353)) (lf 1564861) (lf 999920078052524192) (lf 8043699252721969889338)) (node (node (lf 11879669925) (lf 9224443991430813040690) (lf 11879669925) (lf 11879669925)) (lf 6040420427) (lf 68177774944308) (lf 90169080578056))) (node (node (node (lf 113809185431691) (lf 7305712371992677990414) (lf 113809185431691) (lf 113809185431691)) (lf 64324987412517) (lf 16174948557) (lf 3522833)) (node (node (lf 7969822190145161560200) (lf 13556596758) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648939) (lf 1126021967331803290) (lf 7526983234382605828120)) (node (node (lf 3624255527) (lf 9224173771055123808298) (lf 3624255527) (lf 3624255527)) (lf 5637767237) (lf 1941613) (lf 765700457271476244)) (node (node (lf 846773498378748044) (lf 135253218738246) (lf 846773498378748044) (lf 846773498378748044)) (lf 59928820162573) (lf 16712130743) (lf 8560090965708674318344))))) (node (node (node (node (node (lf 11208302727) (lf 107761266884616) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877964951692) (lf 9076897071433748742214) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 114912724082829) (lf 2023607)) (node (node (lf 113811198697607) (lf 8781451897892126474254) (lf 113811198697607) (lf 113811198697607)) (lf 101716973740197) (lf 1744981) (lf 3522841)) (node (node (lf 6107144219) (lf 16375513110) (lf 6107144219) (lf 6107144219)) (lf 105015911276699) (lf 8389369941) (lf 7527091320773662916632)) (node (node (lf 100067236446375) (lf 9002902914162754109482) (lf 100067236446375) (lf 100067236446375)) (lf 14228717765) (lf 8322392140) (lf 1318934))) (node (node (node (lf 92919001325703) (lf 81373255860236) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221903) (lf 137454523727976) (lf 131403519221903) (lf 131403519221903)) (lf 8707854109071898083468) (lf 68727731871803)) (node (node (lf 7674566190327676371080) (lf 8781695092272004923406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 65426780905495) (lf 3490125)) (node (node (lf 51129237069837) (lf 111061009776666) (lf 51129237069837) (lf 51129237069837)) (lf 8389107765) (lf 6376087631) (lf 8043744272225569259548)) (node (node (lf 89464347826477860678565896) (lf 9224443987032766529578) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 57729259987013) (lf 1974385) (lf 11409563690))) (node (node (node (lf 11476885643) (lf 111060070252556) (lf 11476885643) (lf 11476885643)) (lf 7583703087) (lf 122609439695047) (lf 114852675792889672121417788)) (node (node (lf 46731190542357) (lf 111060607123476) (lf 46731190542357) (lf 46731190542357)) (lf 3825655833) (lf 16711885015) (lf 3408249)) (node (node (lf 105014032031887) (lf 130852890460196) (lf 105014032031887) (lf 105014032031887)) (lf 1564859) (lf 106390194915959185433296928) (lf 8043744273325080887326)) (node (node (lf 6789194545579406164104) (lf 9224281861844227407922) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 114912455598217) (lf 2056437) (lf 78074452492296))) (node (node (node (lf 13758505101) (lf 1107963581577740302) (lf 13758505101) (lf 13758505101)) (lf 3691421747) (lf 5436465169) (lf 137454927200446)) (node (node (lf 1253401) (lf 11408850966) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 138003542139083) (lf 6862891436130552741904)) (node (node (lf 1351717) (lf 8781559997477323096102) (lf 1351717) (lf 1351717)) (lf 1548465) (lf 61579698176040) (lf 9298140900131284402234)) (node (node (lf 15906201765) (lf 129755526299716) (lf 15906201765) (lf 15906201765)) (lf 119860593524939) (lf 139104933028053) (lf 91268592222216)))) (node (node (node (node (lf 13356032135) (lf 9002920909869565952008) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060971) (lf 130855440597066) (lf 61026184060971) (lf 61026184060971)) (lf 130306960629963) (lf 66528440295513)) (node (node (lf 7600842263877932630150) (lf 8560172033800502018062) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 99517816152213) (lf 119311307415701) (lf 3424553)) (node (node (lf 50031738740763) (lf 1099009158747635734) (lf 50031738740763) (lf 50031738740763)) (lf 102816351084699) (lf 8389369885) (lf 6862900449926877265948)) (node (node (lf 1384489) (lf 9002920928561263624234) (lf 1384489) (lf 1384489)) (lf 5235081287) (lf 138554573168844) (lf 909815645750247450))) (node (node (node (lf 756688309946753158) (lf 90169349013516) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 105015105904783) (lf 137454792163436) (lf 105015105904783) (lf 105015105904783)) (lf 61028197556295) (lf 8255127610)) (node (node (lf 188437) (lf 909808493555531796) (lf 188437) (lf 188437)) (lf 65424633258007) (lf 135254427492550) (lf 3539291)) (node (node (lf 121506572230805) (lf 134150754304026) (lf 121506572230805) (lf 121506572230805)) (lf 12685107357) (lf 6375989279) (lf 8043537107742221467678)) (node (node (lf 128104447402149) (lf 8560172053591711318066) (lf 128104447402149) (lf 128104447402149)) (lf 57729259970569) (lf 111225898279995991730552880) (lf 13154394180))) (node (node (node (lf 1155085) (lf 134149814779916) (lf 1155085) (lf 1155085)) (lf 1450159) (lf 122609439694991) (lf 1139548160517701820)) (node (node (lf 117110136348821) (lf 134150351650836) (lf 117110136348821) (lf 117110136348821)) (lf 8120639513) (lf 14564368537) (lf 3506553)) (node (node (lf 855771900802187406) (lf 6567806593440074252326) (lf 855771900802187406) (lf 855771900802187406)) (lf 12819226783) (lf 1826977) (lf 9298140884738121613342)) (node (node (lf 3892690987) (lf 134152364916786) (lf 3892690987) (lf 3892690987)) (lf 128107132035209) (lf 2056371) (lf 9076437670186895654920))) (node (node (node (lf 43432789811215) (lf 7453178238191565750286) (lf 43432789811215) (lf 43432789811215)) (lf 102816619602099) (lf 5436416017) (lf 1056881)) (node (node (lf 84628054252200188107194376) (lf 909824986230177814) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 67624193450027) (lf 122610245001371) (lf 9297978747454954586128)) (node (node (lf 426021) (lf 134151559610406) (lf 426021) (lf 426021)) (lf 1450145) (lf 132506789159081) (lf 725164211797442572)) (node (node (lf 11879620749) (lf 137452107808836) (lf 11879620749) (lf 11879620749)) (lf 1679437) (lf 66528440148023) (lf 8560054936911655288840)))) (node (node (node (node (lf 40133852274697) (lf 130851011411976) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770743823) (lf 9003056054142271029322) (lf 34637770743823) (lf 34637770743823)) (lf 114912724033677) (lf 113643749955257345633878072)) (node (node (lf 9346855575561) (lf 111060204470286) (lf 9346855575561) (lf 9346855575561)) (lf 134702591025317) (lf 134705007206549) (lf 3375425)) (node (node (lf 120409073901723) (lf 91269800181786) (lf 120409073901723) (lf 120409073901723)) (lf 9224227824150620029098) (lf 14832853149) (lf 6862972507520915324956)) (node (node (lf 57727112241189) (lf 130853293113386) (lf 57727112241189) (lf 57727112241189)) (lf 113812943986823) (lf 7517102126) (lf 11006148641))) (node (node (node (lf 900812294652559497) (lf 97865930522636) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131404458746023) (lf 135256305746036) (lf 131404458746023) (lf 131404458746023)) (lf 61028197556239) (lf 2056379)) (node (node (lf 417815) (lf 6567788569145960087572) (lf 417815) (lf 417815)) (lf 101717107957927) (lf 5973401625) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 7453250307880231714852) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 2072765) (lf 14967070879) (lf 7600896314765679738910)) (node (node (lf 128105521160359) (lf 8781541989675883348018) (lf 128105521160359) (lf 128105521160359)) (lf 119310502125765) (lf 132507192074449) (lf 15973228654))) (node (node (node (lf 5100404749) (lf 5682263785514463297550) (lf 5100404749) (lf 5100404749)) (lf 1450153) (lf 131405532684431) (lf 16846282943)) (node (node (lf 116560313417877) (lf 10334978070) (lf 116560313417877) (lf 116560313417877)) (lf 16711622839) (lf 1794139) (lf 3441021)) (node (node (lf 270367) (lf 8707664934791293583398) (lf 270367) (lf 270367)) (lf 516145) (lf 1777873) (lf 8043618185729653817398)) (node (node (lf 12550791339) (lf 9224416969833048768562) (lf 12550791339) (lf 12550791339)) (lf 1663051) (lf 68727597867061) (lf 9126985736))) (node (node (node (lf 42884040622095) (lf 91268994875406) (lf 42884040622095) (lf 42884040622095)) (lf 102266796671155) (lf 16174948559) (lf 3547567)) (node (node (lf 828750302635262088) (lf 1071954575231434774) (lf 828750302635262088) (lf 828750302635262088)) (lf 67623924949019) (lf 999920078253801626) (lf 6862891440528599253016)) (node (node (lf 30239724216359) (lf 97867943788586) (lf 30239724216359) (lf 30239724216359)) (lf 46184589230149) (lf 131957033337000) (lf 9530515470)) (node (node (lf 15906349221) (lf 129755660517446) (lf 15906349221) (lf 15906349221)) (lf 42336231399437) (lf 7986659382) (lf 7305712368694143107080)))) (node (node (node (node (lf 39585103085577) (lf 9076897037348888281096) (lf 39585103085577) (lf 39585103085577)) (node (lf 97318524510351) (lf 129757942218856) (lf 97318524510351) (lf 97318524510351)) (lf 8707854109071898132676) (lf 1121531563521802424)) (node (node (lf 79724190736521) (lf 130851414065166) (lf 79724190736521) (lf 79724190736521)) (lf 6936804533563976614036) (lf 1098997070629994644) (lf 3506497)) (node (node (lf 981886983818403978) (lf 8707664928194223816730) (lf 981886983818403978) (lf 981886983818403978)) (lf 4094124085) (lf 16980353229) (lf 9150422815860589019164)) (node (node (lf 31338833158153) (lf 8781695107665167712298) (lf 31338833158153) (lf 31338833158153)) (lf 117661570228358) (lf 16175194287) (lf 882798996258062378))) (node (node (node (lf 13624254603) (lf 9076599801972504543244) (lf 13624254603) (lf 13624254603)) (lf 8781505959783715651726) (lf 131405666967755) (lf 68727732084829)) (node (node (lf 1946361877) (lf 97866467393556) (lf 1946361877) (lf 1946361877)) (lf 855785096552530086) (lf 5973286937) (lf 3482023)) (node (node (lf 34636696870927) (lf 108862657576996) (lf 34636696870927) (lf 34636696870927)) (lf 4228243487) (lf 1827023) (lf 9297996769550045495326)) (node (node (lf 101716168319113) (lf 111062620389426) (lf 101716168319113) (lf 101716168319113)) (lf 114912455614601) (lf 1085498367919390896) (lf 6051162634893771505672))) (node (node (node (lf 112709673787531) (lf 693632409685639182) (lf 112709673787531) (lf 112709673787531)) (lf 16174686377) (lf 8781650092566125265038) (lf 16577716415)) (node (node (lf 47832447000599) (lf 765703198936973334) (lf 47832447000599) (lf 47832447000599)) (lf 12416524441) (lf 67626341195851) (lf 3383707)) (node (node (lf 1319071) (lf 7453376409769309945894) (lf 1319071) (lf 1319071)) (lf 1564857) (lf 1908841) (lf 8043708259921224646714)) (node (node (lf 11879669901) (lf 9076897060438632464434) (lf 11879669901) (lf 11879669901)) (lf 6040436811) (lf 65978550091828) (lf 8707601867903835865096))) (node (node (node (lf 87420906365063) (lf 7453286324582622838798) (lf 87420906365063) (lf 87420906365063)) (lf 64325255864357) (lf 14027432081) (lf 3358995)) (node (node (lf 2080612379) (lf 1126010965704917014) (lf 2080612379) (lf 2080612379)) (lf 103916399648923) (lf 6241869909) (lf 8043492068447412797464)) (node (node (lf 100617059377319) (lf 107763548586026) (lf 100617059377319) (lf 100617059377319)) (lf 117111747322053) (lf 68727060930637) (lf 10805739540)) (node (node (lf 1062952877965000868) (lf 137452242026566) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 59928551661581) (lf 16712130775) (lf 8707664918298619166728))))))
set_option maxRecDepth 524288 in
private def p26319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb040c34b7b83a208245564b798b52159a098c11b02c204c42ae4b77879a0e1a5bac00f16c52dce1dd83868a170ed41cd43b187720e6a191c19502d5083e10c81d0834716a40e981d10b06161419d820f0a160c8c1f886a10d3e184435285630aca068c1d84b71885e0e4a5b7c3db0b2616125b6c07f02a52dae1098b69856605f25b3c4c50563195425642a985620aa43504b6588761aa434f4b6387720e7235dc387070a130c28c855c8497092c32285070d752d8613e816e96bf066c0bc4b5d832a05e25adc5cf16152d6610981d096af0eb41c84b5587360e845844b5387aa1534256457f87de0e241c28487074215fa5a8c60d0bbd2d3e16982c094e70c0c5a74297852e29ca5a7c30d06e12d360d582c096970b940e94b49835206225a3c41b07112d161a5815296870fec5a0c09700ad2cfe2188af8967707441048b3a967b0e4c21885c70be218343e64b3b801e2ab6556818c967306840b54b37831e05aa59ac429073d2cce1fd8b18966308e40c44b2f95660e6a58cc1d107b616141048b18965b0634595c20903a12ca61d0842907352c9e10485a70b492c9616d837096470fd41ed4b2182d607440c7820903112c7e1968202963b0fec2c3457f8c1a176c2bf856295db10a41ed4adf87b60e8456ec3ef07091b7e01d812b023d1b2e1dd800900611afe1fd83da8d7309e40b746b388620e4a0abc12b01ad05160ab81448cf30cc456f415b82b619e225dc66b09751ac625e8aec81f70b7c07d46a38cd62b7230ac66d0c2904a60ac81288c2719b4309409d82ba027204cc15d013103be0ad80ee81d7056c07540ed82b603b2322c66b0c89191e33586468b5b19bc2d646958d461a52345c6a30d151aa635f86a88d031b2c34040bb8dbe02ea2a3c6b90a8d1a7e35985468d3b1ac42a3435b8d3e0d6a33fc69d06b502ee33f80ba8d031a0405d409b82ba026a575c16515d52b960b28ae495c70cb45714acb82ba2b2a33bc5030ced16c633785b0951f132c5474a9385b22a4a53dc2d914f502b60b280ac814f059405340ab82ca02aa054c165015104ce0b08132826b058409a415382be054a0a8c15f02a1092e337824a81fb058c07e40f982c603e2574c16515d12c6e02583ec8d3716941cc85a70742158a0d2c1a506b61a6c347c6cb0d1d2c662d386ab88521692350c35b0a8e1aac3504b0b9616272449d8b17832e05aa34bc69706b52c4e1ad86a30d412c2e5858b12962b115c006839e9627250c588c1d3161f09a40b74b0d832e05ea585c2ad016e05ec0cb88da96130fd41bc4b0784de0342582c0430456002c04a4ad380862b4a581c04716030c3c0ed4aff8456002c0c64afd8456002c13a818c95f70a9c0be416984fa05a257cc4a707252bde30685f495eb066c0bd4af38012000a578c3f507b918b631e862c95df138c1ef406f80de01c43984aed82b2031c16580ee95d7096405440fb804e03ea574c48504c202aa573c47b0a2615722d7c66f0b5d2b9624180a8826f058409b4ae383ae2a42570c25904052b7e1b8828703f92b76194864695b715242a6842295b3131429c868d88ea157233bc159064204240944145828a139433b868c95af16341c44679859e13042a3867901d5029600280a5037600ca56ac21114c92b4e11581da95a300f40014acf881a2b3601f806a8d6f1b0433dc6b70cf52b2e126847101312b2624c8386958f0eec1c24ac588960fb2561c2f903a52b060208a48957f011400146838d961a0a55ec69b06b51a4e36f869295771b3c342c6b70d092ae602286bc956f0fbc2c74ab5874e0de2559c3a106f12ac62a380990ce61aca33cc6830d961ac2339c6730cf119de33b86ae955f012c0014aad854e17da555c1ad02e52aa602e8002954f00fc0014aa5853a034401381728dab12641c446d3879a0e1233ec043147d0a9633b867c853f0a7c2e482a48d8f001c00146bd8016000a353c6730d791a9635f86a48c2f0124001406580ca000a2d8c24d08e216c2283c6d50da512ee2ea84bb0a0e185c24586a70d8d1a1e33b86869547010c0014aa1861e09da54fc04700052a760208120953700ec0014a998082000a54bc28302dd2a5629f855c9527095c0b881c6951f11ec5474a91849e080a547c37f07a12a36265849c88b711d42998a8508b615741f08a8b89960e22544c4810b852a1e2a78370950b144428983888d331a641ad4a838b52166222dc47508b61572364c1710395116e1db845a872f0e5c00146b58b9a0b0a355c6770d7119c633886c8850b0ce414246a78daa1aaa33ac6750d6a151a348c54b08b50b1635b86a6850b0c7c162826506b60a1434886d50d312a06268862094ff15c43114a7d883a07fa53dc17114f30cc415040f782c603da53bc00f000529d614a8a73835605ca537c0d114de035a538c2df14df133c5344a6d851e03423bec77d06e129ae0b184d301f529a60b180fa94cf10c44f0414f82be0d140a74a658cde16bc1ad86bd0d7e1a72531c66b0cde160a530c3b90731297e10981d494bb10c41ef4a5b881a0e2252cc3b90ae5295e205858e94ab065c0b64a53843605f2528c3fb07b9293e04f8005149b00e40474a4b807229260068002948f00e404f808e948b0acc0bd4a43824a0162520c039147f00140014a3d8072000a2b0c3f506f911b610a81d4849711b412585610b5d) (q (ReplayFast.packedGroup 6 0xeb444f8387070a205c020808f0a3211fc523842288ab10c41ed44459666082422284db08aa084c54c8a9b1049136e59485c70c1a2a6c4274455953620c2222ca9b10910fc654d8844863b08240ac831d06ee136c3db896d0426227c1f883b116c60ee422284550d75136e0ac86af0412136c10984ff0bda1eec44644db86ee256c1fa8b1888cb11dc1cd4377835e062218ec377063a0fc627f89e8863b0ddc18e896d0426227c10483f107ba0f6c21485270f7228843da838b0f3224b41cd84db07420eec40b819b0ad2159c307846516c90fc61fd8a3d10990c761bb8a21041205640c4818d031e06a40d583f107ea0c744f443f187b610a41cf84a316f50c763dc87b50f6e0fbc1fc83f10afe0e241c28a3103a6132c24983a1076a0cec2ae85690ace148c308860f048e1a8418e82e7150e0aec4e64377841217b42e3837702ea084c2ea87bb09ca226c4508b230c1a10a434d84a30be117562be8b1907de0e1445385a508ae226c2bf88a086ef171c5a68b8b07ea2c8c214839b073e16941d084a30b4e0ddc2f88aad0b0217544b74b4d82b2171c2f68b190b9e195c5c78189169a06325c7c96f0afe25a25c5c95b13ca2e2c4f54b67875e2c22453c25b15111eee22b839b16ce0e7a3ccc5ed07b610a41cd839f07760edc3cc8041012a14f42564799914e1f2c0cd817b055a173c4434797824601622b1c47f15d510ce24485608347070c1e1857682b3068c5c781590f7624d410a8b9d02f9068e5c78159034624fc2178b230a5224f20d1cb8f174605645c7838b0f2e1e641b98ba10d5e250c2d48599085210cc1cd81a30742183c2b14ba182b22e3c5d08935041206240c6818f054e2e9425185f6974b2d8c1ce894316f30e845bc4ba389fe24f25d0c159173f08540e84b9d855a2e462e7893a971f05640e8821504322e3c5cc8b91001622545cdcb9710c52e465c88b99801e003443b4b97885e2be25cacaf911f12e4e44a8a3d10892e464b0842f15f223925c7c15903a22dbc1fd8219042a2c8443b8b8d947a20c25c5c60d16512d56221850a94c70b5c30f424b88860ef41cd415982b2092c4a38a63127a2c8c2148b330f7620bc5aa893f086221d411c8a470fba2e261d48b08967b0e9c5844b0f92262b7605a88da94c7171c4a48b33105e1eec56e89430d5e24fc294843114c52b7656e87bb8016003c43a893f167e236a125c6250f762c3c12589e8961f1eec590800b001e227c4fc8809886214a23ddc6250f762024125816f04fa173c4d648098f76189412585c713d51eee3dd81d1163208241f78809152e2d8459e8b0f0b9e1ea445f8389070a123c24a83c50caa157259ec60d16722ca400580070fae129c59e4b0f8b9e2722404c1d30b8e173c58789ce8f77173c3dd8809170f26cc5adc0b711f520260078b350d5e202259dc0b3104d2cd60078add8c1a07441048b28901327240078adc8f77171c4fd87bb1012003c5ba83b90736110c22986ba9653063415385f295bf24a405a890095bb2ccc4248a9b017224a2404c5c713f6288c0078b3b1672128c40c83bb073914a656f838e82b32b74404852902b224fc5918b29165f0acc46d4b298bee0e345844add901214a40ac893d127e2b741d085cf070a24ec1f782ad07b62c2e1c685f695bb0e4425388da8a530564404852907ea2c8c2148b0b165d13fe1fa84fe8a53056456e8808828b14a40a24add927a2b74585c00d10ea2dac46d4add95ba0f6c214839b073e0ee425189430be218342e3894895bb0fec41781d10426298e51e88749013056449a44ff964610a459741598c4a0564125c3f507ba161c2c2837906fa05bc0b584ff064e176412546a586f22ca41ed419390ca02bc42d415982b21a940e8880914c60c8c1098add03261394002880695bb227c002881694c725b40c9895a90132d6c4b08b25000a21dc59f88e48d4b00340048695096b12d40e8469591ca173c292c0b712a912d610982fb86461f1a0acc2fb02b21a521d9c2e10c3d05662af81d303a2298c104833b101227a4272895b0f562784191820b1632201c0ac83f907e2210c523842907be0e4c1c784b50a4a0ecc352869e9013074c0e8833b0412064c4b683230426082c40b889f02b20f344268add15da291a0c9c5cf03260c8c58c83ef0da62c443fd4193962225520acc3fb00b2015c58e816b07b616140ac832908ce065c0c98a648f871f3454b87c28d2b0bec34a8b5b12b51a564048b5b12c207442be8b1907de0fec418838504120e841c784290862169443b8a890142293217dc2fb0d2a2c2c4f486af87720e6c21486ae96172c641f785f10c162c2c1918b35073616742b94b3587720f0c4034b0b92b625761dc83848d2b202434a895d0736173c585895b07762c964b48b390fcd257622b83950852074427286af95ba0f6a34ac39f073a1abc5b186948d5f0e741cf82fb0d5e20265ad896c8d5f07442f88457164a183444d821312d11a561e186af0d2a0742357c95d0646202234ac45709cb256c109888c85f7128c17d8b3507b50bee1fc84a303a6074419d8625073e10a41ef8525022205bc272831f04d21abc34a82fa964b115c59283230426171c44883bb0f992c962e3896e860700ec09586df0236034c06b8303061a057c5924b85885e0f6a5c1c47d0b7d2e0623b85be96ff0dac11281b316fb) (ReplayFast.packedGroup 6 0x145c09b4c69878600241cd4c678aea15dc26882dd0bc6187c2e682a2840b00bc01a848315d50806100836704093196168817298c700d401784c509061572258c24d08e216ba257c4b10a9612ba34ec46b0a0a1a72630c2d304a205fc0e44c5f8a86054a62ec4cb09860e7262dc5490aa6117262cc51709f1315e0fb81f106e131560f781f506e1314e20583850712163c1db83b50a3617940fb855d0c9a111c31983e698a3011422583e895b30e5456c83850a320e1a232cc1d08ca1702544ca8908ca170a627c00f18420e7c26283d497cf09545f38c1d18412cc60058b3095af2b5c2f54c4d88a20fa2574c1af188e2ba405384830aed312e0d78c4715d207bc2bb84830155312623e8a86988f06b40038377188b05cc0c5834905a21aba4dbc3d5073921f643e89b7086e10e44d849b7938610c44db4bd983ba2f62621c1db03c60774114837090fb221c43e842f10fd31060d782dd02e52f660f181af03ae061c1a0817305a20dc228fc51f17b130fe1a88347176930f626884cd070d30ee1a48341176930e629f8c37869a199261ac53f068e1992619c04b0d1a304a56ccad90a720e1c261855c8d1b0e241f58385099614cc288868c9863304c58d8c2f87360e7c603c531180d30b623f80ac98570fdc1bc4c298626047a613c521026d309628e8136837f06fc0b94c23875e0de2610c00f0735307e04b801e983b12042e04c1b835a305a60cc00b047206324d7c9b5075226ba60bc33102e53056007839e9827012c1f4442588e61172210c4250aa61082608c3a906f12c6629f8b18981f001c0da8184981b03a40104c018456002c6008ad298170cb40ed4c0983722d32603c4c515cd2ffe007818917fe076a602c409076e1572601c00f176a30060c48bff86822ff61698bf697f715040a94bf9868a054a5fbc257065a0dc25fac2d306e12fce244837a97e306bc2bc4bef89020f4a5f5c16502c6001c5f54bed82be0584187811897d706b40174be982ca057c5f44a6d82c2058c5364be98456022a5f3c4770b4209542e04be5845a076c000818c97c70d1429b811702a117be1c885ef02f5180e3018a6297c3131c3104bdf898612b253fc2e114fd2f7629d834d0c1219925edc40b07d12f6619b858d0c9d2f5e0cd856897ab171c3284bd3883a0e125e8c351179f16cc2d24bcd80d609640554bcb81ae034c16d8a6897930fbc21483e8978f2f043a7472182061c823aec429071d1c8e391874302021d72344c6730d112f1617c81d4978708240be4bc18ece04043964bbf808e04825dec3f707b519c6338869c9777003c0c54bb984f2055a5dbc00515312ed602581da976700fc20683e8976308e45bd4baf801e0e725d6c2af0be92eae006839a97530bd40ea4ba7832e05e25d2c28302d92ade55b83da974718342f84ba1843605e25cec00907392e560258a489727011c18981da971f0f8427a4b8d801628f25c5c21502f12dee0d68b4c96df0fbc1ed4b65807e104c1f44b4d800e0622594c3a7071d2c662d186689613000405480a704ba00d2099c133026a0ccc06a4aad866a080a543c2550b7d2936007818c948f132c261839891ef16a42c245658c1a1592272c3a10aed129612980ac85cf05cc1988a90812b051c11a80948423000c252821103a22dbc1fd84e500720b9a272c20f09c912960018211094a02e40e88b6f07f620ac10881d116de083c1fd80411049129605c820f007600e443842a9894a0aa2453c0b511ed1eee1c484870bc11ee6096811c8f6f095c10147b585c22a023ccc15101291abe198824f06e118462e789b28bbb1e4c1b8421184220742222c60d0ad10fc630685dc871b11f42e1431d87de2b1a108c1590afa0734104831d071a0ddc10889f912da084c44f83f113d22c241d083a9102e070c019809f0889183e26780f887e3056418e838d042208241bb896d13f215f448284a705660e442fa817b0742182c0c783850af611f4166c25b0b7d09b605b8904842308241f8860f0422084c105826d05990fe605988c2859b0fe42fb82b305990fe625382cc85cf173c41b42cd96320fd447c426d8b9e05643078b330a5210a42d285b904da17dc15682cc84db14a4215842d094a09b4166c881147a20da136c57d039a0ab42f9817b0cda063c166817304f20cc41368b1904060b9c1fc86a1147a1dd2307c15906ee183c43b8b331719183e2188b231012256a1f8c5cf13662ccc05c83f112491756147857f838605ca291c18f09b7182c2bc444582e60cc4570438d863a08240ac84450c222ccc26d85d5071a084c29184290afe183c214857d1612210c52680a30142170c2d2452396462e521c6c5d50a462ab40c4818f035a0e3459188070d370eb41c745d593ca175459184311135136e10489f5108a2784591842909b606242d2818f035a169c40583af0acd184651089f9167a27a2307c3a7075a210c52388068bab279442485d5164610a4523438d88520e342d285a70acd17564f28b89102515fe44d8b3d1119148e4ad8b3d12d1136e4b08213112a291c5b3880a888b111426d892d0172173c4e644db888a0c7459984db1012148c2e78a3d105602e441b452390e202e4272c5cf1101136e599820913ea136c4b082131725136e59485c70c1a27ea222c31d041215f41eb8445144227e448284a715f20e4421484310742))) (q (q (ReplayFast.packedGroup 6 0x43e2cf82f680df057c08180ff02021bfc03784b709821d1c165814280df057c08180ff02021bfc03782c7059e1cd41ab814280df05940af810301fe040437683210dfe055433f835b0d4e03bc152810f024e040c07f810102be1cbc3a081650dda02742be855b06de0ca42d682490ade17042ce859f00de1d12194c54f06c60bae2c882f6824f055407f8321054a2c4c36e867f0d4e19cc0b2815f02060404376809d0afa153c0b08363024e02642a280510e4616342c581a70492191c09286250b22199a152c16502be040c07f81010dda02740b0846b08e21c8c2c58248824f19fc3508673024e026207fc10302be03fc39c424982be058439481010e95050e08181430ec9069e081815f02c22f1a0a1c15f02c214b20a0c45f07cd04fe01f83ea827b173430f413b88a20fb2092c24d0b59042e01f841307d5040e0af8161023a040a04ec15f02c2047404e810386c60da41b6836f0bb9031e2e58b18813b031c088809c818f02740af8161018e041c38740c7821a02760af810b0e72040c3b1809d067e0bac3a9409d82c2042c38d815f0e72040c3b1812517820ca428781630e1202743b284c1059e031c2ad836f0b7e0594378815f0e720554175859d0ea61d7c122852f08ce1a82092c3690aaa0492081c16302161c2404e8765018e058438d81650de2057c39c815506d215540818bc1024b2f543274103849a130416783290206050c0a0813d06b619ec342864282070ca42878471049a130416786a10a8e04fc09d82a5159604940ad409d818e042c0b18709013a0b1c25e40c78216057c39c810302c20da42aa866b0ed62f545e0409d82160cf41ac824902c61c240b0871b02ca1bc40af8739020615641b6815506d20dbc1ad8699157a19ec34280ef0a0e1a3c3ad80c70ea20054358876108de188c2af856b034e1d8c0b38471013a013c10340c782160cf41ac824902ca1bc4081856d018e11c43b1433d82be1ce419e84bd86ae1d5a1acc16102161c6c0af873906d2155419283290eaa0d645e040c782c61c240b0871b02ca1bc40af87390ab205541ad86990d0a141c077875b14fe11bc3b08509097a031c350813d01d503be342867b097e03ba237c5d30bce2f042878644849305943788249049a1d442b68762859715642a7836d06c617fc64b861e856b057c19c83570e69043e1658249002a0d6c087867b05690d662f4865086af15642a783630c02325c53142f78cd2172c33342eb8ab60dbc2cf85be81df005c23780ef056b049404e410b820a042a087c015049231c4077410b82be0584084c10b0e21040e2a783630c4a19942fc855506d21894327815f02c20ad4081810f0212189c38941038c4a153c1b186650bda199c0b281610d260bac17b835702061b9c23884670e3a167438c42f785ee1304167855506d2189432786870cd6138426e816502aa05842ad836f0ce219d42af86cf0b86184c32086a106b2040c373824d0e390d660b2815f0dd6093439d42eb8aaa0da4312864f0d0e0bdc2a783630cce164433285ed06b20baa349c15f02c21cf4081871e8d0f057c0b0872086b305940b0835702060cfc373871708e2167c38e435782ca057c375847108ce1cec2ce873685ef057c0b081630dee040c37d42eb86ae0d541ac84e109ba057c0aa81610ab60dbc26086710cea157c36786c10b86184c31e85ad0e76040c38e42b58c4a153c1b186670b2219942f6855506d2193c0b2815f02aa156c1b78163056a170c34982eb0e721bc43b387090eca1d8c3358329059e1304126847105ee0a943438b13027e04ec321cacb024a03aa175c16502be055417582f10dfe04043a6874f0dda190c3a5469382ca05540b081630e361cb439586e90df21ca417582f10c8719ac16784c1049a11c458982f78da21b0c309863d0b590ad6312854f06c619942f686670aaa0da4327815f02c2157c39f82f705d60bc432182b50a5b1cac080874c856b1bfc2f6816502aa058433682cf0982185436286cd0da21a4c3538b130f7a19c465281010a5e14b409e86e90e4a1c9c15a82450b46182438a4ca58b2205940af86ed096209143a5859f0e611ef62c8816502be1ef408086ed0962119c3a5859d0e891ef62c8816502c21ba425884670e52167439246438aaa0da4312864f02be0584651872d0c7e190c2e287bc99470404287874e8dff057c0b081630dfe040437c46718cda0b3c26086710c291cfe2c8816502be05540b081630e721bc43b3871b0e121d94335850f059e130430a86cd0d9e1a9c25887630b3a1d7c29784670ce915b62ad836f0ada170a390c7210e7d328662e855c993f02c445a4c9d849e081a4dbcc89136d326e1d3839081fb0b6c06684cf01f932661158188992f171c3324c9580d2309a649c25901593246267849a991f1234249855c991b102c1f54c8b8466076a644c39d08ea0e7a643c337049e07f25fac3eb08e60fb25cec3bb17392c061878047051e09dc5808173049e0d240f18bf4990b121c06b4c838a86199210fc22f043e0dc25fec34117fa05ca640c3b7070d31fe5ed853307d531f61dc857698f706bc2bb4291852205ca63cc22d0b4931de0b2815f001a112c0464c75855605f2639c63d0b0d31c63418abc81930dec064816c85ab0b540c54c6f85b20b440c54093851e05ca048c0910002024a636c11918d7) (ReplayFast.packedGroup 6 0x3525ffc0d101aa147409a41b3844a06cc0c34bed819a03e25f5c871112e138c4524221846208825f4c92313de138c4f14afd92262534271894095a72bf45694bdf9942117a543c04b060a08a40ed46978096310a2d0c973122e138c4b2447788ee168454341018d2e04025eac58b05992f1e0238335023110d6288843509392f0645c848912dd1c2654284f88d2f13e42898c12863f022c384808e85930c7c164869684c309840544311860a0c4433240c9832a03240104255869209541b84bbf80d611e40408bcc975b16cc5bdc58f169f0cdc28dc51b0c992c6628884c30a621572589c3f707b92ba618b834502352b9e29c845c959714dc08f48df929e02dc46f4a7f881a0e124bdc213043225b2437c24f0f6921b6109821b12f521ae10a817c8f7b0a740b9471988960bc2350c03b0d41016e261805a89fb001c27e40fb8aae03ea37cc0490e310bc602486f885970bc400582ca813f027c00280328f6b0484360c34f04811a8636084ef0d41119e26984668ed70f045734767825604623b2c2db05411b0635084e90d811d8e27986de844308841b84725801e0b2c02187248ec311241cd475f875e068460f475b88920e7a3abc4810599191e0dc86468eab08243a9c429179d1d46534855102690926022844b001a0922389c0450e251cde39b84e48e9f16cc2b944e5871e13940bc474d8c6a0fb237bc3a70ded1d2e2fa84db8742136a3a3c1af03151d0e23e87428e8b15e43a1c25f0b7d1d062288bce8e7f154421a473d8c1a176a39dc5b30aed13960c784e48e73084c44f47378b4e166239ac1e314ea0dc228ac5150b1d1cc610c81d48a0f0d8c2aa83690632141a157c2ab055e25c2124c39b04920e7a396c21516d113f65f5872c86af08b41ab42498492112c27e8c508e5f0a740b985870c7617ac2e285710f691cb660d8b7b035a062c0b9824f069231bc1b8472b88ae31a2394c377035e3112393cc6f0d5d1c9611583568e47086c03c47218c1a2eb238fc48911751ab634586ac8e3b10dc4fc471b88a60e7a38cc4f307d51c5e10a8ba68d430fb435083ea8e270924389471587da0fa41f0c3e11842301c60a471398a2112c61084fd18291c4618581da8e1f1d7452747098a82054237fc3ff00b1170e12d85c28df70ffc55a46f989e60fb237bc38f17922ad2378c2ab16190bce17981d28ddb0ea41c746eb87522fca374c48914551b46368802e8dcf0ea440946dd832e06843f346db84a60dc236cc34f02a11b5e116818c8da303dc07c84d300651b3e2518c148d9b0e842148c208d8b0e842518bae8d8704ac06946c1807e14342ae843d07d11ac62a9851917991a8e1f683e90a62144c27c46a1888e143234ec33103fd1a66150833301a5016e00084c9098a034c02d80308d2708940c3468f889a1992346c3e90a6613e2343c1b7030d1a161d481a48cff216433dc0af10c519d620f8bcc8ce70d041b8450d880e1432338c3a9072119be0c68b4f031119b61a08343149919ae2a98c5b189d19a61fa8b848ca3138c1ee464f86860632323c0070315191600381b50315190e4378873085e21b2311c1870c2b0d3c0a945b5888616d42d246138412061a287c50f0c07218405a886a8c0302dc05988548bdf08b460545e983f607cc1b845e7816e22022eec8810b6302dc43145af845a06222d6c44907da30bc1f445a385f211b22cfc3a906f5163610a887a8b13093c120456d8a2214641f5424b832e291207dc44304960ef42db8c6901f629a4171857a887f00fc21f840707d115ae2148c688a8b0a9c0bd44a180120f0c1ce449f8942154424f452f84122e9a296c2f503a5143e05c88708a1b10442ae450789f2005227ecc0707d913ee43884bf816a218a25ec85909122282237ca47093511ae5348a6b08cf13241cc44358a9613e2098c03b026110060ae869c86b72ba40b28c4a86b30ed4602435797fe29321aac68d07d1056e336815a820711cc0814099849a026219fc2d318c90cf62058c7e867308a40c4432998062932028c4c100a10c860058c9885e3300460c42eb8a622f7a165c04317d10b161878bbe81f7058c07d42b5866a3252152c043191509260228c76834f0d4c641415586a6317a0a1cbeb188d049e0238bec824b134453f4111898e180a087c5ef0ad104361d7837a8213012c1f541078b6615d2081c4750709026623880990d6e0492080c4fd0a9213ea07fc4a7072103be28a864c81db093c11e409d848e16ba037c251069205fc11e4051859e185200ac103002a044400a8103020e040c00a815f02c20434387401582c2005438d810302be042200ac103013a15f40af80ff0dfe040409382a500de0d5417882b50286130402881a719461a8c36b8683002a02d40764015820603fc080815f02ca1bb437f8127054a01bc1aa809d0afa0bc40288ca3034e1a8c36d80ef0e821b64353833b0e620ce439a8013002a1cbc630855f0ade16c41244051820603fc37f8101024e0a9403782b5028613040af833b0e620594376809d0afa153c0aa855b021e0924238858d0e86014428682cb0d8219ec16286750132100421a806d07ae1d142d1845c859705940af86ed08e2153c1b182eb0249043e2a78363021d0a960af810301fe040404e866f0cd609242c4874e824f05940af810301fe0404376854f06c6091412687310492)) (q (ReplayFast.packedGroup 6 0x218a668c19704cf099c0bd4ccf90c6242c52fc2f514bd333605b8ccf149a082466888e7199a09ac0ea4cd1801e2a7c65f4ccf816e003c65f82a7199a2a7c4734ccd816e074c17a890b0b9624242e38907199718342f94cc986c60a6c0968a6e998f02dc46b4cc5870a0e1c239878699870e84010467998422ebc2398678998310c41c74cbf816e32f605c88d684cf099c0b64cbb87fe0df234cc69901a92fe608d8bf9023d32e61b3836b054132de18982a4996b10bc1c74cb396462512653c3ff06f13296178842916512f261c78bc906f130a602484f31851322e1d38c8a991f24fc13e89fa99170ebc4054c89875a318c1c74c87816e23f263fc0a300d509a631e862d04d21782099c13301a5318e038801e98af04ac5df4a6794ce2232055c0b3016e22c2012c483004a02aa263c557098e2ebc22f4c5584a602a2629c3510cc93136643858e8d6f0d042a7424d89621adc1264c4385c20d8a619c32d06c60c2c101456f84be15bc60e4c3187920e1a26ac119023a012427a42e385c613545344029805229aa310c51908f60da20afc47f02bd11c626a82e30c3d0936238824c824b15c409285c50c4125ee43b897b12a130be195834306c5193e0b982770c9e153a600c00f03122eec0b98bfd869200521abc04706ad2fde0b6837b04f230025efcbdb191a0dbc6574bd985e2031c5c9469783ba0d8c1848696978f2c745a3c62703a52c6600083e906de0faa583c40d06a92c0623c8c6495b310e410d8076935f134423a83688feb1fd41d387f68ffb26bc3fa87f7074e1ff24d7c9af159b0eb41d789aa95531e1c1c3444388860da254ac41d07110266109821501311c7e38f897e849b093404d4a7385b603da3d6c533073d1ea660a8c890a660da23d2c30f08b62ed23d0c11b065e0c5a2cbc301178d06d62d48596836306c40da83628f3f11cc3c9c3c507091e3e00481c315521e361e1800900651e2e1b282d917fd1c9e49982f51239005600a87268db7005436d4221802a088235dc0150d751e1e00a8ca484ab005412a4783802a2d1a34bc0150d2d1e0600a8b188ce70054339477d802a31fa3bdc01517bd1de600a8c8a8ed700543b546a1802a1a8239ac0150e691ca600a872886af00541ab43e1802a0f8238ac0150e29143600a850c8b5b00542d645e9802a17a23b9c015191d1dc600a8c2e8edf00545804761802a3152399c01518851c1e00a8c568dfb0054631421f802a087a357c01517f919e600a8ad886b700541ad455d802a2f622acc01518a5153e00a8bf68a0f00546194359802a0d6227bc01518610ca600a832886ab00541aa445b802a1aba1cbc01514e50dc600a867886df005422d436d802a2a521b4c0150ab90d8e00a837082cb005418a83b114c200040b24315876a100c1c2416596320fb20b1c40b00022f6c1cb838482c3102c1c4413b808a04ea0afc0671925049e1c2858b0aed0366022833c802b049c0af80d90f5205840b28015159e1cca06cc0d904c6141a093c0d90f0e049c3c6415f82c6036201ec42f15dd005600a85590f5900563d68015007a1be406c403d8f02057c0b1876f007a13da0b1c77b09ed057e27b877b0f021e3c1fb8778802b1e0400a86fd002a1d843838ca702be049c3b7803d807a32ca0afc16502c20c543b84015802a03663c08792802b329c383854f024e1e843b083f7002a135c383854f194e049c027815e802b049c3c3836d02c20da41b7836302c6005405780d9160e1df22a7c707194e153c09387a48aab0114626454f8e0e153c2aa87810f1613e40844761994e1c1c3cf81270f051c1e383804f039a329c399c36906de1d840fe4707839a13dc37ecacd0ee5057e3cf877116261e8206cc78702be058c37e873301b21c1a37ec78702be058c07080db0df92b360b28161159932ce0b281611965141e0af81610092141c08d4cb38ab201aa2ebc5d70e1932c60ca816c8a0f13cc2834caf88160e123bdc0470ef51dfe1dc83868a0f141c0af816106d20d8c3bf831700920462283c54f0a0d32b61fd8c72995708642cd4ca9835e061a5ebc60d17ad13de27b8761194f1e1c3c6c0b70f511dfe2a783690aaa0d8c18b84f5002913de3bf836f06d207f40b28161062b01ac01d854f0aaa329c27b83148f071e3405a87828eff15641b7836903fa07fc20e87ac8ef7153c0af81610aaa046c08c831309e91de63bc816102c61dea2acc3ef02c2058c2ac877b81a6121c1be47798efe1de405a877a94db012c001817500211e0605a87868eff02bc05887808ec329b42ac455b801e1d822acc787015e1dfa18ac5590a9e057c1b4855b06c600540988314994f15642a7815f06d2156c2aa83630b9e13d400a813106352d1e6528b4719021572652c48f092a1572651c0f501a9328612b81c8957f001455f4c998a32127264bc1ab050e05ca64ac5390959322e128818d069e0dc2641c1bb04b200da63fcbf702e531de266861e98e313445314251831609440c64bed899e2fb2632c25d01590a7e1af835d053d31864f889ff09c6249262fc33503f91b6e1a486da8227044c0014c4b857e17340c482c2988f14d427a46b586920d040ed42bf83120afa242c6b5057d09862428260955b095c5564c458a3a1272603c19b148919ce16886729693002c1118b48980b06bc0b94c0380420dec0738c01890e) (ReplayFast.packedGroup 6 0x19c2b14d598276155422882a504662f8c0afc15f01212d360d88b4c9aaf2a8c54d476780761d9a6aac3af183d354e05a891299b7003c1cd8cdb0739354624c80d49a9f173c6a6c93b1a9702dc46d4d4988722be228bc2b706c5069e0d381190242145c6234d4797ea0fac20783688837113c1b442d583362e2a07bc0f705be0b521c1c41b0705351620686f89507086c5414d43987e199a07ec0fd14e60a5453583868e8715e43a1857299f3066c5d047458e8a15ca679c36b06ca081a672c19b075e300a66fc0af1175328e05a89188c1318241cc410f875a066c08746f38a2231743794c57835e2eea5f3c00f177f2e741dd850b19be0e6a285c1030a152b361b08cf8898f134426342d185a233ca1a8c1e306a12a8e01d8c568feb2b343fa47a9801a2a8a39ac001177d1bce00787a88d930a5465142d985b21b2225bc6f30e690b1e25b82c68d6f0b4c35b445788ae2eaa39ac51319c9188626586208c3b077439a41b7836e18742ba48f597ce348a12ec0b511e900c612e80309a8312a41b4425d86d2132412e46fd917e12244d6425d8152029c12e86fc859f11441784051859e014269fc8e512e2129c4b04d3d92120ab447848d58172235269dc4f106d1217e42a80b110bd34e61a1845a8d93095c3644abb957602dc69bc0b51239170612d85c09a6b144c29883689a6702d44964d31816e26ca55dc8b109cf02c446b44c1816a24c2075c53309ce10f41b4405180a2130455d80ea819b0f345bb857f0386033401b4d2f87960e1c2678030825b04b417f81189a5b0af415c83629517102c5458cae9a57102c5ed833d0ef52f5623e8bd49a53011400685ac98c70fec47b477b87120e1423a878682c72e540258163062a323419e8bdb02c2318c288877a9a4f00dc5f6c2db17d934962668c308907120c1c24d23801e0622690c1c3079a049a687c2ad02f532161dc8573099a1dfa5fbc2b314a511ee23d84d107a12e3e01080e717ed1b66223843d0f0e33141ac8388811f0ee4687408d811a1b64047476980b20df40918c848e1b241c458848911f11bce2a58551171d005e3b4870d002e1bca68fc3e707d2012427c47ef832a065c3f746dd8dba25a268ec8fd1a3702dc4df471f8e3e266268cc40306d1345e1d38bf29a2b15e412f81c69a270364022877308822f6a617c3a701fd0946128818d18de30ba688c12b01a10e4e21c83929a1f0e741cd879f19bd32561ce8c95073534362a080890c29342e20187869a13315c1f44d07831e05ca682c03f160d110e22984429a0714641b44d01835e1ef228ec51d093533fe60b820299fb062c0b986538ca6062267dc3410696046267ccc2f069e046267bc1ab0572061a67ac3f508a933ce160835d054533c605a88f899df02d44734ced816233ae05a88b099d30a1c22d4ce7886231565b783888d23155c3484ac5837231523d2c045158919ce14487a4858f0b1c06f80ea86570cac3394ce58a6611cc1b4435183ba0d8c1a3835103b53386268861e99bf14e435d44c389422ddc5638c690986146429c879f06d131565a68007079a1b4c019847f0d8e01ec02f8c5499bb0ffc2c34b6396c60ec41dc8cdb8a723312197c12102360cbc6134ccd87fe3042652c10b16ca14cc2098caf02060e242658a8506d1318e22484f697fb10dc5de4bd783c605cc12b83628f73318c0bc472f82e600d45f683868ca7060c5fe4269855a2bd20adccbf016602dc4588ccd11f6337446d8cdf0fae0eb465288f902b623f413483ef0816100c481865312161d74178465380920e3c21483ed09de1e1c1c3872f07b331cc4834269997e02dc0ad88fd009232941aa88f882b7157c65f80b3016e22c46668cdd11b6337c65288f911f61f5c1d6815b07de0e141c48499091e241c1e98475090232d448282690ca624245eb88e514ea195c2d28239044a18d40aa86370f720d8a134c0b70abe02cc4588ccd19be329447c88fb0fae0eb40ad83ef071212644838385091e0f4c240848712160e3c1ec826916f6240a0adccbf016602dc6668cdf11f61f5c1d68cdb121611541ed8863085610b454c800b11ca066c0ad41c985be07220adc3dd09b200840ad856899b702dc6668cdd11b6337c47d87d7075a098c2e389070b9624243068bd711ca336c65a890514f62cc422a886299b705cc0c78568994b329405b8ccd156a23ea652c3ef19be02cc05b88b119ba236c66688fb197e338447e8617194a242c66d801119c614b44734ce394ea1a5e0f1869699b72ae42aa88e5120a2e7c66d4ce187ee0fd441481f91205337e05b8cbf19be2edc4314cdf816602dc4588cdd11b6333447d8cbf19be10a421888fd00920bc4363890b07d223941f78a5f11ce079c4818c73156a241c47c84990e5e2b2266fc0b3016e22c466e88db199a23ec65f838f07420e9c47c838515920fbc66f88e707b623f402480b70d8e2d644724cdf920e0fbc0f3890307b623f4639890b17b330fc5ec4cdb91ce079c0f2890310521bec2d488f919b6161266eccbf016e2c444738cd111ca335c59c87d699af011c3634ccd816e33344728cd719a2236a66bc0b719ae239c65f804715e61f5c00181e7001a240c43181e51052025c66c88f91682336e1f783fb0a0e23f266cc3ff00ad21ae10a81d504d621aa66bc0b7199a239465f8cd596b22b044314cd396b2)))) (q (q (ReplayFast.packedGroup 6 0x10a459343c787960f1a5e0c4731a05018e29080630269254e2178bbc8f431e8409048e392a602dc4714b6b8a720da223ac47508b52c7e271891c856b14fc15a4a0580922f6c19e808909a9280e3f38813032e1f72220c481195d106e220841a94030e141c484fd0e52132c1e9458d8b2216322deccaf0b7916364bd821b0b191e662a4854b09391e06609836f02111dc631e88a08ed70cc4101475b93fe0be449247158b9a27f237acd250bfd1bbe1b082068b53280c50285a914011b9612b8b1e8d5b2a1c1b146a3882e0e1230dc5a90b2918262a98557093a0ed41c34607895635022ffc3b90e890f1e1e38368894b023405684a506c21e622f3c4091a3103ae60980eb02110e560b0840b062a1e041f38395195d143620a83c707091316356812888d710e41c7444987762b221f2c04909d20fb215ac607186d034e06b846b01a5005e224801707da00041cd83a107ce0fbc1bc82b4802f112400b800107361d6c29884c5095a005c02485cd07c30e641eac0b9078302d44784399998e2472175cc171af503ee4e580b91255005e15a837308920fa41f78513002e291c24d85c505d603ea0ccc99d0c7a266200bcd89056a11241f483ef002e1a8c07d4017856a34a46c484490e2a0f0400b819907d20dcc28983d507320f8423e84270ba213bc350876b0c3615e40c783e50a1a239c4a885ad948a266a286c051042612ee4318a451145119e48180b713950f960bc8050873311241f483e509de1dac302839887cb11246cb83e88333362415a83c1002e11241f4851307de1c541b98d290b9217341f0847d084e066427c836908ce1b0c1b9837d097a2f045ac871e802f005c0cc844907d2144c6c483e509f1066615a844907d20fbc0cc44a9816a245a00bc44907d20fbc15a8017033314c407dcab30731005e2248715002e014629288e4802f11241ea83e90ed60e646c483c10a3e157c28985ad00120ad469481991216218c3eb890311e212ec1568d3d0b8a12a4483850d06d2356c31e882901f6005c04b84890dca17fc02886f48977362415a83c1120616b400487d708920fa428f83d50a260dcc25d83e108fa109c19181e511b512ee2d680090fae34a44318d89121611241f4876b0732171425489070a1a356c31e8829012e1824377419988920f541f4876b0a260f0469485e708920e64251855f07d20fbc2d68009056a02dc4e587fb06fa12ec4e882b3033112ee15a83ef06e6171425489cf0a1a0da437e883701f6034c04b8b6a833316b400487fb08920fa41f783e113a2169c52285f5015e16040cc84ba87ab0f0422483e907de16b400482b507aa1dc429a8d1e9a6b02bc4644d1f9a3e3624224838c9a3f173405b89c88ee3112415a87150b5a00241f483ef07aa0f0468f87e71a6a08243b885a49a6b2da40be881b055634d23b8c47d0b850f563eb8c2312010f0622483e9056a0dcc2d68009078210141ea840f0ee212a41cc83a11af30fbc1bc4d358b9a1fea68fc2b508920fa41f78c22964f2d7c593891496d7048c02a43d58a9614c41ea83988ee311241f4858b07c1156e05b893a87c3362422485a51afe314a1acc63d19b90ad6224835907ce36241f480010eb614c468f8511056a0e2447c4359856a11241f0875b0732000447c83ed0a6a0d621f0c2b511f20c541f0853b0d750ad622482b50782365420589e50ab630543ad895b0012201c0cd817b05660aac3b889ec8ab70ad46ca840b089210142ad8d3507da01246c3455b856a365420584490782279426284a90ab60e6c4f6895b00120acc57a8806881f103c2028368856b11246ca82b507da0004024839b0eb636141f0c53b06b10ad66ca8d890892144c6cc84ef056a0c546bc835906d20e64254838d98a619942d2836107190ad66ca83e11a5222344ad82b512fe36745b589ec9b3b02dc3b8c5cd13590ad66ca82b51b310f962778d890b9a314c58142b588921dc4004880709de0f9469482b5061e366e05b89ac856b22341f78bb50462054c08c82b502562d044214d999b2a365e2898d890a6a13e26cac44907d201246c2844907ce36241f480010eb614c402487089b2702d44954d918162248a6c7c7d901621f4a6c6cced1165362e05784e68dd3232c37489e69b1311241788d829b0f23e46c2c0b51245360e65f8d818b9e253a69bc0b711c9328e47380b712ed25e665188e6929f34dc47849158336159a3f4c8e1016a2452235c2db08d51d364bb80b9123118c64bc87e916be253a1e0c449179e16cc6bf8d8118a618c43a6858f00021014207839b07820da26c0cd810c0a1d6a6c0c4491afe00041f683e90ed617e43a74d7f889214ec29a875b00020fb26bcc3b91af20e1a6becb19070935ee548820304b616926bcc44902c935de30c81c5020d093612685849aeb06a40d583629ae735b44e94d7191a635be057890a9adb02dc4854d6b926635a605a890a9a2701142058a8b191a0e245428d1309392b6604b8ad88223044416b8ce107391b1622286c515ed32661c38c990709310e12b8c4288b715b42658368845f08bc22d4d6789c618b2379c00f0de5359607180789ac703740104ae5819e309228ec2fd04a707841b1407b81aa034462e851c806b000401a802f00f6094c5724d61861e0a925eecbdd18720e7a6afc04909e604826aec12314dd356e23f8d348ac7) (q (ReplayFast.packedGroup 6 0x5662e781590c232c5c4e441598e2e37041cc8b910b9e1ed40ac8b93041218446f985cb11122da44304df38862272c19187fb16460f6c64289ac8c232e4c10489cb13662d743fd8611001213fc4d641598f6a173c5c88df510f222140ac8df29beb173c6f4cb5912ed2ace19187fa8f6b173c5c887171b820e643da8ab3110213944bb8b9303d608c46f48c1089cb10c42d9821309c92ace2e788810e2e37041cc8b910b9e1ed42d985cb1366171c63e89ad16b225dc5c981ed03d608c441b8c1107ee2aca3dac7b5110121be023831310de2e4a3dac9cd173e05d421b8977008e0c4c5c983df049e135c3da406f80de142a5c8c717172137ce2e588889be310dc1ed4855816a21526f7c36719722ffa6f6c4c3079a2b244fd4611898618426f5c19708891c46110871106c537a61d08cc09bcf086c218859a9bc310e410d87369bbf0acc4784d8388521afa6c0c21b16b9280e0ba81951405304639d8c430e9d2e462e789be8e2f304438b8b909823352c38bcd831b02377c38b86f9081a0bc41f7844b148230446e6c323100d30465ad8c11191f02dc3eb47179bbe13cc6e68d83008a0b3c6f08c8f0e2e32345ec82008e2f27a438b89e49b9b323c6f08ddf05e21be46c1844f059e36046f385e7079233140598dcc9bcf21ac4f44de5973e27e2647cde11bbe0bc437c83ef1b06112c1678d81008a171c6478c11147e378e5cf8816991f323c0b74de19bbe2f646ea8d809bbf32fc6c0cd831b020b3c2e789cd17b225dc5c58195157e1fea6eec9771bb72d644404d839b062f642e78ca31bae37665ac85b09baf173c65188f11102084c2e58b6913a1375605b88e698531be40348c289243246c00b892091b302dc46c416382c603aa6e9c3ad122903ae22380ea9ba30ea45e440eb8bce03aa0b2c1650efd373e5b488a29b9b23345c58195157e1f4a04cc099003d2a0e21c8a829b9720941ff889c9b93065437683a90f71371e58b889a82c7155c00b81630de9059636c81649b8b10345d9813f06de0e126e1c3a10889344e0228d2b1a25023623f808c888f111c2768b1a9b83173c1ea4dbf80122a9a6dec0b50fad36ee05a89049b7302d447d4db7816a23b26dac42f07bd36ce0ca8a449b2f0eb465a4d638436166a42bc0af10ad35066108c950a72155c22e4c35801e1eee3dd86d697cb08b43c78bcf186a2f9266dc22903613156007808e8c870eb40d08d6316ad0e666cb83988843126462a4399873224c432189270842244c49288d7094e2e5c359892d10e22dbe59b8b308c8724c43218bbf122610842e4892f19b62dbc3ec88b3125206845d24b6f924e003c1dc83b1085235045b783809a83003c1dc8c5d1929336e0078b6319b61f6449483a10ad318340d08568878706e460483c318d211dc2bb46a5851a09da321cd970842249c3218931122624a449186a5124a0e9c6a046a5801e248c6d389190d4a0fdc568882a9b4f003c5904d4181fe235a56bc219086e166a439c2a715ed190e21089271a822b5c4988923124a24cc439892b07ea2d1c608845512321f6443882cb0c8521ce4928da7125a235c25380ff0742331a321c1b918120c8410486430b3621ca6d8c3a901fd2b5e6a08421124e003c4918ad709fe24aa6cacb370b5d2f7600784fe95af003c5ee872510e22b5c4968437177a36525eec919001e2f746d7c00f165936b6172816d04f209da6d3cb9711ad2b5e56b86d69b4b2eb41c44da3801a023a6d0c2ab18e103261d480c89b3b0e9c65a44218842365e2e683989b2b07b44154421922e10844984d7f85ca09da1d9c3870e9e1cec24783b2990b0fbc3694421922610846a08da30732249c4998c850b9224bc4928d97125618f419187d9079a2ddc369848707de176c2c0860b0b4e15ca5a3cb4707b9321626187d9032a368263ecc7d14b232141d94bbf80122efa210c421124530e661c8bce96170fdc3524421884224c23acc2150b35108648b8d95124e108415389131b4e31c43ec8d7f124a05ec0c7875912560fd422a837910e20e8404f882b16162ef23accd9d03da24b44a9882a884336946ca8927122635fc4928dad12560fd460884550fb221c449288d7095e129c1598af916d21d642148209149e10826d6c9251b2f235c1598b971b2d35fe6d6892b1afe235c1598c7115e61f626d6c8d7056631c43ec81ed18d210a45de882a9b570fdc6d4c48906f936566ca8da5122d369e58689289b4b244c6d1c929032e368652288d69b3f0fdc55a4d959a8236526cbcd9d1259365648b89271b2e36544898919124a36144968d9d1b3336640e84d9d82f617ce0c781070c1617ca6ccc17702d5365e48c8b5910e2003435283f7147a20aa6cac933123224ac6c4c3f515e22d1e5a385869b0b0854217859a9aff000427f4d5b8742027a6a0c5cf073134a60c7873a9a4b09f46584d1f832a343a638c19502f52b5e116878e8f77003c5ee478f856a2f3a33cc67907091e3614e849915ad1b3e0c781068d7706e41e1873a8a3b348c5dd8209054e166c2fb84290d9d142e39d8c71020d12ae14e8ac9005a35421cecc730c7a0fbc3dd4261877600241ce850b09561aea0d1c3050a3901f60e18c690f1e068c3c6807d04c134661b28a6e879f0f3c2db857a9a070a540df4cc78e9e182c2f843bf80120da422183bf07352f6e21b8b22964f) (ReplayFast.packedGroup 6 0x31940a88b049d5f002c54d4ead9cca321a379c6f312753aae4f0880716ae2792754c14909e93a9e59b851c9d4b366c4584ea3901a278c6d88a129d4302bc47e4e9f99da24ca74ec9e9120a205c6d88a329b7736ec4964e9b920a02dc4e64e9991f602bc462474b894e1d2c07f4e459c8a15da04ac00b01293a5e0ad89b29d2b056c70c43e587ca109c1f4448d891a0e0237dc9c9135a272c37d88369d2702cc70b449d8aa6155c24e4e8193922ad44d64d9b815e02dc45f48f59b3623e228bce810fb913de0078329150e13dc10e80151a1a2a842cb85168f5b001c55347a59ce624fa0a8c54d02a1097e00788f504be1192379ce6512810406006844b0f4a1eb408041039766040c22f4395872a323437981609d173a1474546ef8dde0c62739ce73128d3a461048b029ce7353473988db016a244c2e6894b160608242cd8b69087224d456988749d1f135c4374523894e148a746cc9d16053a2e64e8207176a0d8418c4e898aa2152c27a4e8797b232fa742c04b06ba0d9c1208c0a9d07304c58d84ef0bcd3a06520882e9cff01243634e7d875211aa739ce73128d39ee56e83989ce739cc6a5893b0b9a236c5cb894a9cf3002c54c4e739282352c739441b808a106c1f64e739ce624ea73bc63d0b0522ae455893a9ce717347394e75851a29ba739ce75157224e473989469ceb24e44a3893512961cb446d4e73995621d2738c30704ed32ae21c8caa9ac710e46b14d57881a355c5d942c3960608c464e867306ca0b0c55044f98816323419e84f90ada0e22587cb0f12811ee61d6819b0f720e3a587c93b128624d47388b0e964f0eb4593838e9ce339bc49c8e710fba2afc5ac88749ce3236c60385cd129539be2e68b0312960824736cb6911b539ae1f78c729cd322d405788da9ccf011420d840f07d1399669e8d4a9cc700040474e5b928a38a60f6882e8c0b110c3028a609a7b396c1eb82631a7a02dc71487d69cb7056c72d8c551a6d396e69b8e5b1cba02dc39288629cb7396c69b4e61886e2bba72dce5d07ae38d472d8e1e9cbb39746a54e5f882e1e1a72ece5d1cbe02dc71488e49cbf0f5c1318d3d191d39766d38dd49cb70d5c72d80b7120a2ff44144e5b801e2b42729ce53137e396c72983d50012000c48e80470082377272dce5b1ca62f9c4aa4e5b9ca625544d68e5307aa247400486cd1cb32a6c41b4e57964225da729cc871a7b34f4261815a80630eec0048b9d00620e6a728c29d1c8534f67288e1f1a7a0f547298e5700122c2a72bc009000620ac0208e5596b22092729c009153632fa728ccbf1ca2375269ecd3d1a6d00c629c8c950aae00c269ece1f09fa00241ea8399153634f4366882e9a7b387c27e83d5073200245908009153634f4728c04715e534f63668832806313242a88030855f0abc69e88e49c9f02d447244a587421292291c2b30bed12961598a450a4617d2046c08d094939366298bce96f3063c5bc4e4b891232ea724c58f03ee03ba723c0b9124d235605b88d4887b012c57943bd887a0ef46104ba9865213dc10484290b35244605b8910924308645d448a7914e2482722cce10ae932861558a528d470ed43514b0985662bda42bc4e305f218b2365c0b510ad11fe650817280bf00241dd8ac70d96000c23f805f1611390e55680d69c8316cc63e4d0784f2341a556caad02e523ce14a81728e4710dc39148c1918223ca455c0b7016622aa71fc1f3004917ce15985f3148938f630585f49c77011c7164c6d87ea31ca5a6c30f008e1dbc16281e318d9247e1b18225169923ae19f82c284bb097448f48bd91d622f2366c3f707b61b341bc4c1d801e06340c482a7031e1b12326c5b30b1e07dc32642ed87ee194203ec00900fa000a0a2c2ed028a01e2327cc970c9d280e0b38a0287672b241d947818f020e1237ac5570de92d9e2058b7a959b0d7c566478b85be1e2a572c403071116f660e85bc898f152c26347ad8a621eb2255c4ab0f7924561998ae482b3059c0ac412585c2049245bc0b506ae0e6235dc6bb116d23864be80b711d1237627182f90c5d22b605a88dc8d7702dc05988ac87871aec1e148b791c202bc45b46758a9a19d204cc19b075e2d9c5af80991229353e0ac8d4e9c7308245c98cbe85330a640144e378086076a71ac0b90731230605788c09c67212452088129c6302bc45f4e2f8b962742716c0b5073138ae2e48a109c4f0c8c4064e03885e1cda6e0c0b3118923ae05788ea915f02dc05988ae82b305646e08e031c4e38a60ca82669c4f010451f8c8e9c0705646e08041147e173c2e58e029c4b2334057890490770fdc41d4e2381661f4a710c7d3015e1f5a70fc0b711f1387602084f10292046a5dcc4871771386e0558e1884d70754135817c9c3322fc70bc0af11e1385646380b3137d384e70788269c0f381c45d4e11815e23ea707c0af105138364618e0b815e23e2704c4d70f2f1e5c08f4e07815e239a702c8fd015e231a701c7fb13a236cc47845b98b72081a6e0c7171b820e62700cb2b179d37f60068b629bf72f4c20e8dfc82b305646fd4dfd878a2f320accb5902b1056e05b815b120105660ac87171b820e646fe85cb1bff02dc4844dfd855a37545e18b929bf716c40ac4df9816e24026fbc4311646240a6f9cc6d02412e461898b930dbe1d9c27886148f6b055c688841d1921))) (q (q (ReplayFast.packedGroup 6 0x27b2160c5cd0289097e10781cb94422ce440b41b5801e051412f85e5154e080412f85e509ee0ca410481cb016a241448081b51205072e4968929036a24aa0dbc5cf0289063652b84410b8105a66268eb6828b35340a288810b6205160a281b7000e05a40c686b71cad06360a2894e82d305140e5838b031a21f457f81b7135a273459489c9071e06e460483a102d106360a281b70d8e012c4e6820f12ed05160e581b70b32335c05b814511fa10c40ad81b90c8e30242d9810706920b5c48f85fd0c922ada0a2c1cb036e166466b80b90732321c21880b71242063459481450c8e30241a4824f047d05164c981451441063605980b7000e07ac0f0815b0372191c0c6833911620b045de80f118de3444414492195fe387a0a2c921028917a60dc864718121cec08382d704120d241d085e918560744419418d9a5a001c0c58cdb031917f60dc86471bf617f40834df780961b1a35fc4310d7d32e60038b208b3337dc57f81b70396166476489ad1972272a764c9ad139625dc3d6883707fe3a0473ecb2b1811166657f8df7036e072c4d689cb0b3232e667a89be8b33001c65c89cd087211ac59483a1139206e46048169841205a42cc4df799ae2bfc0e580b711f237dc47e4cd7836e39fc65f4aff95fe220473e8aff036e001c0e58ec919ae202459089749d9306dc73f8e7d929e2bfe0db8ac502b5009620e8bd300762bfc0958a9b022a00940354b8f883a3692285c16b03a2063c104850b030d06de0db8b8f110136d60aa8766971f072c0db8b8f1b6a1fec4d684310dd936d65c781b707c2072c3fd89ad1d9a26fa35bc0470d6d2e3e5c785c5039606dc5c78db515920e844e880ff11e136d60db8e188f1f08943c781b2971f072c40481b707c22e3c4df8d9b80922f7a5c7c1b713962e3c0db83e1139e26fc4e980490c7a161c1f788f107d60fa46cd84ef0ef535f66be858687fb074c0b58c731cee0ba4177819f033a0ff453246878d0e0d8a5f2c3a11cd60e125c7c1b707c21fec4df86f907de10345a0883696ff0f246624731816e21a20e7c16b039e063c30945b78f8e374444641b7836e16c2280c5c51475051610c843107b636d43988501028906de58881b688430ea45c741b7816e239c05980b71d920f840e580471daa10c476b8421045a17bc0ed83090b8a056c4588b7f06c62f940db83db040e16dc1f7812b1799108605b84210fae241405b8e7c884302cc05b8431084222c276bc5c71d913b561f08047016e3b240e5838b1daa3b5c11685ef0fae076c18485c502b623f45bf8be5040e374408188f89daf011c05b8ed70fae39f45078dd113d139f673e88f89daf02cc05b8ed70872241276bc38f07422b244584ed597b223f2769c80911f93b4654d8ecf88263422766c0491ba13b2e2968a2e9d932d8475a4dc39b862d022b4c3ad0ad11bbe37781da9d8f10c45774eb78f1e0632756cdbf1ca5072e0e58d4c8ecb1b0c3b281568397072c75689b285331264564815705321b0a756c1cb16b51ade11685af0dae1adc0ed4d09807e342268ccbb50dbe1d9c2778614997308b436b85af0d6e2ed234ec1ff0d3a346208ac36b197229ba081c03f081a2ecc3638aa71d5a04fc39a8533022a040c1168bb49d5b00fc2068bb30d8e2a9c09f87350a6631626e1c3ef0f0136de26983d29adb012c5ef41cb9ada072c0e6800f1cad35b66b68db70396003c76381cb137e003c41b8c5516163ada6b6c1cb1ad936de0e58d6d1ca6072c3fd8b39139135b6007801712ee2ea44e641cb839616c2626c5b31899072e7568db70396370c4908d6c9d83003c5d44db79cca36dc6434dc3802e09b26dbcec11ba91796205816114ae17945bd41cb8396353248dcdb7123535f61f78d7c8397072c6e189b28397369c0e54ec791e22a6c7164ec580922bca6fdc1b90a16191a622c03b17a610746fd83c9071204ac6224dc39b862d6a761c157099e3442743c40b0df139761ff8b409b87072c0e68e5d190e3b0c65f4d95831e370a573c00f16c62dd41d8860915cd072e74389b31d0e072c4bb88811d8a003c37989bf1d8e36544e64ec7935a10dc5ed89cb177a07b441b4ec597b2253a0e5ce87039625da761c00f0c2d072e49d8ec11ca6171c4e78c551c5e27243fd81a1001e1b145d28c1d054e22fc10e8bbb15a22a7c0e54ec1801e2aba75ccced12393a1e75c893911b23a1c3794dbd9b7a1f6238ec71d1129072e3c581ca9d7f13cc178811b0a822fe275ccdd5016e23ec2e38e871cca3ae2073c48701ae035409180e700aa0dd400e4ebd887a394a75dc3f70ed11c9615a85a482d3169c2bb415182a2173c0b482490de61c946d3831e9d732d845084eb793c639944d6416982a2173c0b44eb18b9a24225b7cdb9124905a6758816916de24ea677c903015e232a0b4cd4d1d622cc40c78cef02d23ad2758c1510b963ac275ac0b7120d3ac655c8eb113663ace4df89cd13a22e5c4784eb1957239e471a4669945a28cc33489ec9ad310bc35f4cef8b8e054220dc4ed083517062e08a5698cb233c582c0b1125d2c064cd84a701fe326c2fb83a913260a9c32387ec95ff107436a43218b92266218fc9771cca2632115ca151cca274a0a8ce79001608ac0218ad115fe0c8451f86b502a108ae73c8ab9073233bc73c8ab907322b0c6b44151808608ac005831f1602) (ReplayFast.packedGroup 6 0x1f5c604890081b7006c482820f0036241400d88e71d8223ea00dc103028a006c06d811304320872089c0db0b9e044c194421d8b9a28ca089c5cd0092266c0da830f160613bc27486151ba2135440d80070225036e1b985ed01b6086465c8e9c81b7036c2f683731a92265c54381b5160613bc10e86150b2e0d8c15b86451d39036e6a48d328037051400d80db0b9a083c51940db8e2a17344cd84f70981006e00d820f1b4e27e200dc01b13f2265c27b8d328037006c4c08a87016a24940da8b0309de087430a859704e1006e007838d09ee14740c78e7f154e1fb441980970036036c06e85f6871b166400780b517522462194c5cd09810b5e2348a6484e30d8c0b782b7042f09e455041b596060b146868b1a820705140da8103042e22342e688f913da2cfc4f1426f845a2c0a10bc103036a051444685cd13da085c4f488f904de25fc1c584a701fe02d41d089231cfe0e34755426f845a2c0c6c3421793da0e4c25388f882d3129c3eb4103836a05a40814201958621c20e7c0ff098106c6404898c82d306c40b48cb910f506c60a285cd02d205140d88ed3000e0ec459682bb056e05ac0e8818f0412312a0d8c169000e185c65c897882d305140038a9f036206dc0b4889f114a21c401e8aaf112d05a60db8007153e37dc26d8398820705142e68145036a040c19485cf039e17240b487c710f62ce4285889a82d30ca40a2816912121724473850b0fae241c2b4890082d30e2c1948169028a1724100881b016a2ce41cc8a250f1e2e3c05788d118be07f413884408403129c59f880d01fe2d5c1d08cc7141505a60a285c902d20b5a0e7c145036a040c19482010f8e21ec451816b031e06840b7889b04f2218c3a582a71afe073a100c1b5020605142e782011da60ca447381450b92164448187850fae242c4838b391b8a0ff44144201836a040c0a285cf040217240a284db07320ca42c883b1042e206c5168a1316722d0c51280af10a209bc4684217894e1acc50a87b1101a283450881d101fe2ce40e9816b1cee085c10683ab05d2067c53243b193362cfc4c64201836a051408183290b9e17241008a2d147628dc31e80b5126201241d8420195f210a45d9820086530e2c0a285cd045a173c1948b03073212fc2e784db816a23f4763890a8397365c44d4103836a040c3e381451672226c0e5825f8b9a228a0e5c16b031e218c25380ff09b617c2081c1b50206051427d85cd0396097c4cb8a33078703fc25383c284bf083c12f4219843210e46b2839284bf35244cd41cb84be10e40e5425f84be1fb434d899289f7239c1078904820706d40a281030b9a35b427d88970b82227a27dcd6d09f5040e0da8145020613ec44f88970b9a17065cd88a28b5f12fc1cc44fb828a1734769848d1012284a246c4a71a921acc5074103836a0e2c0a285cf020616bc2e6848d09f516be0258145061e2c0c64e83310b2e0cd45508acb168912361c58103091a20a46e187d6891b02d44968d49126106c656280070dae16bc2e685cf057606c40f58c37056a15342e18c7887870e841c6429985322a6a1d8cd7d00050e360e9816b02de0b940c7827904ee15e41538e3c86730fb41f48535071905a60a285cf1b8a2f7c000816885af102c1c4838515162fbc5b341b5836a0b5c44a432980960f0a16bc1b505ae05142e681b7186a369c43d42d7836a22340a285cd05ae0ca419c42d7836a05142e682d70f8e2ce444d42d7801e00c41dd8b9d154e35020dac145036e06d41d889e10b9a27fc0a282d7158a1704000848d11f6198c2e4878f016a249462280af118a317c0fe832d066209c413b4663828a23ec05a89250cc61a1e2e489fa8cc70514000848d13ee23ec562880b0c7a02bc4628d7d13e22d0c422826f8256186c15d82b714de09bc3b386df0c9314dc0a9461b828a06cc0ff85fd865a0cc413b4271856e09c453745c191f617044c085fd13ee1724037ceb700de2cb22fec8fb158a202c05a8925153621145a1861713e10b5e4fa85fd000e0b5a2fec8fb0b82179659089808b831adc2ccc0b5124905a6205816889f314dc27a44c798be07f41b28e74891b08b42f781db060a09d40d986868787051411681db060a17bc581810309f2081c12d868f18f10ec60a285cd036e05140da848d18aa0f0c40383b1002e278c00788f9016a0e642e484c71536210a263c97f16862cb44f384ad80de30e2246c3b1091a369c4bf448d9b4e05144c9899b001e239c4bc8a9b106600c43f685c90342025c4cc801b01b61b12220c2ff0d490ec60da800f036e05142e687ba836b06d41d88441036a0ec40db814513f227c438e83bd8b360ef41ef43b1828a17340da83b1036e05145438662888327e44f88ad713010ef67488c60876327e4190c20f13010b5e59c880a836b05142e681b506420b5c19cc00f07620ee45ba8ae70a72109424684ac864305142e681b506720c84509899b15ae28ca190c3211b4e265a190c145077a10dc56b859b1326082460e8320877b083c4c64339836a06dc0a28339002a0e6405a88fd072b2414730890a802b003c0f58b0303c208a400a8363056e2a8219cc33911fa24044818905086e186a19cc00f016a2a7c1cc41b5836a0ca44f48ec1041e25fa194c3bd001e051473183b1077217341ca8c95098e1d120dac1b7036a0b0416bc9e91d4e)) (q (ReplayFast.packedGroup 6 0x38fc035402582560454012869c85af181c53042c3883212541c442c192ba1dfc63e8adb08fa1e1a15bc01702c2102c5b3895d0b7a06341b3851a833b0674138cd4b0b9224ea10ec271043906760ce801b1a9e24d213ac54b089a3a0a137c7811a160e1a0cecd4b033a173449d419d833a06de00d81b71269067600d819d07ae2c3c1378949129a252c4a28275085239ac609427595f2236a137ce73020608244a5801b04dd09c622685b3020e1cec26889af081e14546a3426f9cda24d210ecb1b0a6a39320cec19d003608741378e73126a24f44a08939086213945948942843b067410e826f927a250467a8944843b067449e894108620f6c1fb8e28833b006c49a819d036d08662018409039f1e1c6188368836f2d6449c419d9ce6006c0ce83d7161e044c3c083ef034106ce00d82c2834325244a68c731289067e1538276833b20244a04145993e0e62089c40b1b49040e5e7844d187e199203ac4a7094a03fa00dc1450036173403a40e1894e2d5a00dc01511b600546a980150036038449f8017128224f40078a9b161620ba070c015127a005446d80151ce60514070893904de354a070c0150582252c2538c9b128603fc1d48e7d0fb901d600a8875002a01d44a580e111b6005449f8b3f1281038600a894b00ea236c00a893f016a244c02486c70fba02bc57c88b50852355c1f4882f01b70fbc5a04075803600540a2800f18aa2f9c4a587dd1286036c54d882f012e236c2e48949183a082403a80e101c62bda06dc015002e39ea00dc01510ea0054739893f01b6006c0818113002a251c56b89408227005449c4103801e2a7a06dc00f0c2e006e00a891315ba005600a88630036005444b8103028a036c12f84a701fe2dc464d83a9016a227c44d87c710e23024137820903a221ea06dc015112a003c00d8897036e040c58588251536225c452839917d62374578887b03da227201fc0af10b100560a285cd002a00fc4844015828a17340a2801b007e036c081801500de10c405a839919ea28b41378b290dda28942f4881a81b700fc00a801b0206051406d85cd1466044c10c8b00822728cc08981ed12a62142089c3730cd1036e0378144807f005400d8103007e036c0db88fd0862044c5918b290dda240c48085e90fad044e0a2826f12162bbc1cc40db802a129c35980150bda006c081837301b6263465c8ea281b700fc00d819d028900fe00a803f01b6087447340db802a040c00d803f11fa24144a98bdb105207b4481403f802a006c2464015828a00fc38a803f0036051400a8eb10b9a003c45b80da802b05142e6803f121200fc0a280150b9a003c06dcb21133500560a28103003600fc03785cd028a28cc21b80b5073200545918a2c80df1734509403f807e23ec0a285c901b6006c0db803f11fa044c08185ed11ce241c0378b35120101be4738bdd1206003c0374113801e17b43dd40db803600fc47e80db11ce2b5c48240db801e0514081801b007e23f427f8903002a06dc00d803f11fa0e541cc403f828a172401f81450206006c0db80db022606744c080b5124a179400381a113ea202c00085ed015e23140cf89f7095a06cc0d381fb04e60c1c0ab8c11151e2eb20cfcb430ac205bc5dc8844833b09bc716411393f21c7456b83bd130100fe06d801b007e02d41cc8da706ae003c0818a9b161620ca01fc00f01b62c84007801b0206051405a8399022600fc4cb4113801e005427f8ea71451036e00d89f101b6044c6d3898c822722dc4f840db9d4e283a01fc437177a20cc54d89788037040c0a2801b007e097c00b8895022621ec06d8cb90f8d036e1d480ff10c500fe0a2803f1d62051401f80db0b9a02d473f893081b7051400d80db033e00fc2e781cd033a17240e785cd095a1e3c05788d1165a02d44988ecf098d073e2e6881b0c8628920cec1450b9a006c081819f007e206c51683a9015e234405a8ccd12622144024812b087e35e45e6403f81b632e40e781450036036c2e785ed039a164401f855f0b92067425686b903fb2d2c13b419d8f0a242c3eb8907033a240a01fc1cf020600fc0cf41cf81b632e408180db033e05141e184a701fe326c373403f8fae24046e8875f007e20a20cfc01b002e051438a801b002e23ec00d8017033e02d473f8924833f006c00b81450206036c0d089f5015e23140cf81cf016a249476881b3836607342fe81fc839f006c06d81cd0c35067e00b85cf13fe06844fa85c913f602bc46285ed039a0adc25689f70c7a02d44928cdd108a04ac35c8a6e833b074c0b58e7718e60ba4177819f033a0b5a0d0c80b19160684222868681b7051400d80db022606e62e6899a81b7051400d811311ce0514081801b01b6044c0dc84a7039e264c32386710fd9073e25385ed074e2d5c0e78e7f0fd906e625385cf06e60a9c05a8919009209c46e88c9b0bea1fb44c9860b15f21eb40dc83cf08520f92138c4a70bda17242568c9b1325044e1168113166e061a089c22d04ea2ed206dc017130209bc5b7401b8036051412f801b10c6006c06d88950206129c07f85f719360ea4153889b0c8e1f1a06dc01b028a040c00780db164221ea06dc89f00963b0444a85cd10c6228c25383730bee16dc64d82a70c8e226a00dc01b01b6044c10eccab1209044e06d801b0206241421c88e70b36012c6e88b290412) (ReplayFast.packedGroup 6 0x11fa28bc5dd09822294450876f051e2fac2de81728a2b13040ba80630a2a34741e181e31bfa05d40318b870a2e02dc65f850b03ca24146b488288a2f23c405a891d0a1607944e68d69106d1456260817500c6177226dc1c3079a0014397406383c60a3c0ee876f02e607943c58363060a09dc1a481db008600045b18062898315f426d85171ae615c42be84db0a2e328c6b98515016e273c4df863d09822c7414a88370b8305cc16f8d108a2f05d42e6828f063605cc0dd8a410a2e21ec2d4c2011149145e54d80271a21136e26d8d731946145c2b8ccbf05ad145e26d8d730786145468d80b7098322044e78bb70c7a2c7441b812b14de09e407e84c10bc1145629688f089b70f0c2be85cd051e17540498a6f031e2ab409584db0a2a23f45228a128a2b145c5228a370a2a24c228bc90711ae1456271859889b7242c5228a3a8983121c361448d82f614540e944418e62222a16bc977139e26fc48e82f9163e18b2134c27105ae09a40ce8949129a1e947358554876319f46ac42d784e209a40ce83b105ae25344a589491286250449f810f0c7a2c7428b43b184d20b5c4a5893f00ea236a16bc5cd1a9909a60ce87a9033a09240ce800d15320e6457e8a3d115a09a4561893684d30f741fd8ac310590986036819d05ae098422085710b5209a425585d084d316a45ac817503920ec41eb850707de123463984c11446136c134881889b7207c3dc8a06898326e44ea89df021e200a246c4c1144e1234134881c891b20843dc8a08876316a45ac83b102ea072426d89f114161234087880c891b1ee440843b1876212322d4c76f051e05cc0f2818f0f162f5c18285458a8a09da2b8c26105ae1104036819d16b2328c2be8175051e0c6c0b98571005706ec53f802b154d06ee0dd828f0dca080c13b835d11d515c65ac85c31319110613082d700da06740ba84410a363af40ba851b0392174228dc76f051e05cc0f2878b177e11fa22dcbbf063511065df844083931ef41f28257039111060ba857d00da067416b831b16b209844c98977133609a43f6431b851e05cc23f825705a60b7c1af8365040609dc688831a84c30b5c036819d04c2110428d85c50ae2116c2e0850707de12b66398a3111ee288a22dc1e300da116c2568a0b13e22c9c4064571888217145ac85a90c3615c454189968ae3261c2b889848c3726842b8899e8bfb05d443686308b532d6428d85a9131a196c2fbc5f5070a0e2424a83c68beb102420185e5878e2aa22d4cb591326260459387ec8883146c2f285f5088217dc28383ef144e15f42c285a9150624422fbc9f314322a0c50e444180da110422dc5070096196c201826f0bce116c26980d5052a0d422fac5cd00da275c4e389bd1506141c4ee83ef0812100c206865b06d2210413783cb168220122f2c5cd16b2238228dcb590a360ec2256cd030959146e2e284da895b077432e8362876320244ff426180da067416b84ad076217942e2851b0bea17342e282610bee02dc2fe850707de243447b890e8bfb285c50d8cf9101d17de40189d519f2276a2fac0171421146e28d85cd1a39179613085cd16b2056c26043b184c217145ac83b10bca263c4d087f1002e33e44d245e58ae226342edc017132d0ec61c589910762268c00b819b1742269a256c06d033a17142e682d70bb612b42f28eb5139d17960f285cd02b632b441b45db8b9a2d6465142d780da06742be8175094a0b5c1ec85e500da176c2528b59131a26744cc85d10be315f41478093031e05ec63982a707de09dc1c286e516322a9a2f4caad14dd0f6625283c30efe25741ec848f0806005c30f85fe8bb715f4252806d02ea0f5c1ec85db0bcb1744031c1e3019a0f0c3b7828f03ca00445378bff0006018c53583848bb715f403683d707b22d642e1c809130116f60c7859982f618b428ac2a71afd0f6606684a507861dfc4ae8c7d092a11f4211840f051e01a453742d780da06742528b59095a0f6416b85150b3216f42e0850707de31cc4fd8de1146117065078571142116f60f183c309aa142c72345b7809613bc18481208b332d6425284ad07b214544c68999017224640248c7307de0d5228ac5cd0a2a13544df4571974214760c7817304f20e7228dce6b0a0d14562e6897685af0f641e18b591cc60d4416b898c87b312b425285cd16b20f62285c221008e13fe0ed84fb83ba13de184836287b30f6426dc809130227ec0f28cad10890f6626d80b712ba0fbc1ec44db92ba0fbc63989ce89ab0f0c0258350898325f44e388050a0e07941f78b41108112b62e68d72819b1b4c2b180cc894b126456487bd0daa0a742b8851f0bd512364e38441816e23fa16bc77f092a0c5436c82d6887f37e44e4440f87722b242e842af84c60aba04ac04101290ff60b38d3c87cb0a746a843cf82a224d21e1c1c111e50d6e1ad801a802b059c00a415182a2006a1dece87140905760ae8ab0824b134409243b1931609843f943ab894e2c220cec19d10e90e565e78bd101d906de30683f1018a176a0cec1b71282067400d8935127e005c4a383951276328446d4395927e005c4a385cd12962fdc46d41b7833a006c49a81b707ae39ec49f83d71cde1bca1c6c5490ce90d9e21b875886af005c36a84991902172400d804b1d0a1b64695840d1d063274377432995362f4c20e812b0076))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc55f839c8b5b0c8c3fd84698a5a207218fc02504d20c7c1918815157e130218fc31f0b922d641918819103a1f1c63983ef0aaa378a18fc3cd0da60fbc2c281990b4e063c2bb41b9863e09a2012c02503720f8e1348b17132506e6134802503722c5c513852d139106e60dc802504d20f8c58b8a1e87c717240098b590332065c5138a2311360f8c6568e3287c7286444c8ac305572edc49341b9804a0e0c134419982f6074c1538dac804b06e413482ab079a2b245bb8487004a26544bb8199133209f42f042ab804a06e413489770fda31c415588e685e721e44048974837306e40128466837300940dc83cd15921b4c1f7839d000a2a641cc82f31586274a0dcc269004a11a42e286d507de06e451689cb1a3e20520dcc323103a2d1c406413d87c62052012c2690b9204f401281b90da60fbc4ca81990b0d06e60dc89950c6226720dcc3230fd500962e4813d004a06e452082468373172409e82690fda239c0ca8a450371091e4c0898d101221ea09ec24708d20f343698b7715b6123c24a81cf08fa15dc2b981c5027911a6123826908d20c8c40a446986460f8e3e08819103a32b44064247804a09a41238a410da60fbc1f1839d96b2190a123c247064620741ce8ac30731091e12383e3941a227440489f6873b2d2c36f8767150a3aa2123cb9f0abe2d6419187cd0fa21db473b8c73073a07442348247050209fc56a431f91ce264c3788976804b0c7c01282690c5e0e6c3f7816a873700241dd8ac715e60f8c1cd431f8b5a18bc18f45ad8b9216b43178995133a2634318c999195a20ca317c269004a0e0c1dd85f108ae181e5cf8b17144117c65ac8dc68063173401845ad84d200942f885ad1325016e02d8af28b5b065c2e685ac8bf7291447345f1949609a4012838315e6016c5ac83bf973e227a1c1ca0302d5016e1dd800916aa0e6c5ce845300b61e1c1c183be804b05941dc8ac9098637f40ba85f10bf6009418f8399158608aa2fdc77f092a0ee4564895d15b6108c662847d14c229642fd8c7c8be31dfc24a848f07722b244ae85f106d6173463e847d1706073c221853b14c117c62e684c3077231f430f8d148ab714a406c8e968a5317341478173031e0c6c2d644c78ca228d2207c8fd0a2a241218dc28f081d036609282c307b2073c18d80d9081632bc089838916f615bc0498ca316b21772256c5cd0126266c0c78a4486370f0c09284ad098e0c6c68e8e9b0a2b10bc29444c7970e12b669083c303f20b0c147809314de063c0fb8707026a0c1c2a2445b96b22252207c173031e12321ecc4150f250c6e2e8865d0e0d049656487bd024a1e32015c02b08cd06ee10c838507120f143c3402b82ea06ec015831b07860f6402285f087b305d40dd802b06360f0c1478dc50bd106ee2e6828f02e605d41ec831b0376290426343d98baa0f0c147825d14de2ab4034876102560e141c48a2f078a1e1c3308a29141a27dc01e892a84bb09741ec840b0daa0ada1ecc17504ba05941ec8249132a056c25643d98b920f6415b845a84bb103c12e862f0c62003454c874d058618bc0ba8e53039214543188607001a2a640ad855a8c0f003430346318c62056c4bb463182b6376a317cbbf051e05cc0c785cd0c5e16b62d688e68c5f0a3c0b9817508fe0b4c0fe45158c5e14540068a991ad5181e58a8b550c0e174228ac8e102b61452317c1f902ea0a3c317800d15322efc2b8462f851e17340b9818f0c5e2d644748a45135118be4348a4511510976207817508b6131c0068a9902b60972207c3b90efe257456483d9081e10543c385c312ba0fbc6fe862f0b6202dc47e80b71be22412317c881139a37c44df440f87b21dfc24a895d081e18bc211879f08fa29842fd8a588c5f0f0c35187830cbe1d822e1c65b1c810f661dc8ac912ba37f42e683d90b1631f22adc9cd0b46247228bcb590f8a221c16a88828a2b2d6444544c7932a13065ac889c895b2d64442436d84d20db446d89430ab6067402185cd147e252c60387dc86db0db40ce8269029a25143d28441846609c21b6c19d0f5209a2138c2c3179e11643cf8b7f06d909a60ce814d04d2344c4a24269929a09a40ce82710f4a250449f88db1272250c2208afd176e2c9c3ee444187ba0fbc1c283a101fe252c2e6862f05ea24ea138c19d001a2a6473d426984e235340a68945033a37f43d2826185862e3c2e683b3078a0f341e484c706d2089c22c8bce829b05d413082690a2a13040a684410a2e141c2de83b107de12b40ad89d711ee277228bcabf02ea15f418d824902b6328c5c387fb13920b542e14441829a05d428a84c10a2e141c0f1840d08821dbc147861b155e05cc0138bfe888305d428a84c10a2e141c1f786310881186e3b7828f0ae315c40b944db973e221a015c5cd051e00ac0b9414d82ea145426083c30c36141c0f1821903ba0d8c322821f089e053426d815e8c8b05d428a861b0982141c1f78643914a18c663988a08c370f0c0ba857d0a2a130428b804509b617c46b9857d0786011426d85f1194614b44e78c73173e0fbc2aa89cc8be30a3c5378b071559145e0ba851509822294450887b0be214b44404515895612940e444c18982145428b81750b7a34740ba85bd0f522e1c0ad89c90c3619f43fd461b9b2e170e59389cc8b7b010c3b7828f147e05cc0f285718f16) (q (ReplayFast.packedGroup 6 0x12c19181b3947e202a065c02b004a00dc1b6817506462afc06587d70b9a148c40d4037806e00ac1b681b304de092c1cd838284e32134424884b15062092137cb171442240444d80e587260394529424b962e27d20d9c0250056012c01b8d2b06da092c13885cd0365092e58b8ade8373364c4814037805600940b28a6d004a00ac3c0822b0a9615246e2804b1a5605d41e680370b9a06e47428e8d026a1d0c238861f05ba034201bc0250056012c1158dc51a5605d412580371d15092e3c083ef04ea32fc10cc9cf13a631cc4e541c78812012c69583cd0432071c6798a6b0265076622685c5067104fe2068bb3027e2afc56887351a12113c62c40cb8196071c10c877b1825071e2a5844f1d05032e1d88249009634ac67981d908060864649854b089e29a458d853701221a646f78c49151e071c2bb403780960f343698b770456100c24784ef15d63a0c2a085b70242046c0658037038a153a115c2190f0107660848c13089e1c220d9c30f1a3206ca0dccabf079a09bc037c44d0a6a2c6a015c1b906da00ac03785c9049612645bb831d08921b541f78ac9074208ac3288399176e076218ec9cd120a1bc4510424b804a0db403785c90daa0fbc015824b063a2b241d08cb51366202c6d088fa863b0ff46f887a91101092e40b8905032a29142e28a3283b337c465a889480df01bc0dcc02b06da00945078323101a19f444b821b174e282c26183b280df0db4015824b004a06e433e802b06da092c01281b91ca63a6c18f806f03b210fc0cb8ba10bb906e674d81b90086292418e80b70ff626cc63880e516e10c7648387d71a4a23c20dcc1b9016e22046c087fa84970db4015824b004a19f418f839d063a11040378b971012097a037c71d00de0f6c0cb83ef0da627d2220c8fb1012218a18ecaf3008e0e6418e8650873b00ac12580250cfa24141f1839d13f10f8e71d8af2863f28d4452843717420f6c0cb83ef0da6289a125c02506da00ac125804314920f8c19187d710162e5c17ac5cd1035092e0ba824b00222a7c6dd8e2d0371092e1f1824b14062e8417d424b92ba0fbc1918df10f8d06e63eb8d8110c501be4fc8ba1112900ae0dc8d1d005606e4505836d11fa092c03741b980560db40dc827084c31dc444e425d86123444078836283730974130802b004a0db433e82f503720e6440484be85eb202444d426980222a7a130c25d04c2394c5c3426184ba00ac1b68bbf13ea065c0bd85cd11f60acc4fe425d86da00ac1c141b98a5e2c0a015c02b15920e8424c8b770efe17242e2836d03722ddc12e881b01fe1f5a12ec32306d906e640589fd1a3e26ca015c02b0372130c4f888fd00ea284c05b85cd137d06e61b6802b1c4d036629f8bce805700ac06c81b91ae6076636983ef0ca220241cc8bb70bb906e601285cd0cfa20244318075114503661b680d9064620645b087fa81b300ac1c5802506da05d40dc80d90882369400883ef00060f6c0ec875281b3036411982a516060b941918399102a359c40c41b9864620720ccc3d9039d036640482fa805703641e686d3098637b41f789ff11f634c40158c7313ed036606c85d103322e1a06cc02506da173412e80d913f606e440540d98b9a1dfc4ae8c7d01b2123c24a83ef08fa110c3c18a610a6214f41628651073109764858a3b1b6620720dcc19513fe2d74104816d160609e41cc8c610b322bbc3a989f683331dfc24784950c09036672082c0804b06e46518025033215f412e80d902b60664012857d04ba156c0dc80d9139223c46ed80b5123a2edc3fd8b5701ca2bd20dcc529033306e46518269004a098418f8261004a102c36a819884c306e4134826104e108ae1158a15146a32d44ff42718c2233446fc42618372098417a8da308da14b4138446d939a26fc6c289b285eb09840dc826905ea34721d9cde113e10bd617a827086cf2e7c4e642f586ce0ff417a83b308da27e21b3c9cd06ce2202138cb9f146909860dc802507b20b0c0e7817504c209c433082090cb6150c29a85d1098e14045e283988a0301043d044c793a614041cac2ad02f909861ec82c3039e14fc1ca41b98b9a06e413082691326266c0cb85fa863f344c2f84261837209a42f88b17144e05ac5618a03176e24a2123c8a11bd6228a0dcc0250b9206e42058d13194a0adc08986d3048e26044cb883310f62b643f64247804a06e420585c903331b4c0898d13033209a20dcc02503720c7c123898d0a2a265a123c38b0b920984123431f837209a418f8981132e37f4261887b1b021fb218fc0250b9206e41ec82c3039e170c4c041b9804a09a40dc831f076616b43698bb707de0e645cf84c7141d16b65cf83e38646205a1d9cb9f073b283c404889e863f17240ba826100560e843ae8394837300940dc83cd098600ac6f241b9804a09a40dc82658646202a0dcc3d90586073c2e48dfd0b8606660cc81951bc506665c58b59113d00ae2e683b2804b00940b3814d005500960128995004a06640dc8025033209a44bb83230fda05bc1e6827d159226620ccc199004a0f8a0ccc0250b9209a44ce8999064631cc64287ec804b066418f802504d20e0c5ac8265157e226a132cb59161a29540e98265157e22020ccc269004a0c7c1c18abf16b206640cb889a863f0e7418f8ecb13950e7618f802504d216b41e686d31592) (ReplayFast.packedGroup 6 0x8564f1801713d10766031821503b2018a10ac249001a2a6472341d9816e239c5cf8b59113e005c44b413f931a2d6444b408d888e012c628867d001a1c642258ad10119018e031815a819b078c0ee8d0306c5018e06681e7019a078c1e1806f03ba0d8c18585cb00c604fc5da8209072a27f2031c0cd0786078c0ee806f004a0764025871100c632fa108c0b90fb1076606683c303c607741b185cb00de009432b81d904220ab405c817d04122e4c495892719ea21c2108c1e503b228cc4518a1317fa21420ecc9e9111a379c4f140cd96b603340b183c3016e172c4848d0f031e305c0ec8429071e0e842ce857683b335ec32b8760839f37646ea41b1841208ec113817906c6063c60b4165804a387a0b1c3c30297195c38340eb878608ec38340cd9baa2e7c136406389e61be402482f117ea117c2a08549023604ac213402580c6353c01240638296033401285cf00c607640a68249002e2efc075816280c700940a580cd0b9e018c0b289b2829700940a581d90b9e394c2e580cd13921fec4e8819b1bbe05ea0a5c1b1004a03342e385cf00c6172c0a589b2836306c40e780cd004a173c03182150422172c1158b15029a172c158422b936a1fdc4dd819b148a23b210ac0051ca62a6448d4211839e033401285cf12ee27344e482d50ff5076606680250b9e018c4d941cf8362033401285cf00c637f44d941b1819a375c01241638a2e17f443c414d891e32020a5c1e518fa25740b1858b058103f6006814a819b056c06683b9078600942e380fd0efe123c30f8579031e343c6ff414b953232fa09fc17503ca02e44f8884513ee2494528850b1d1d03360318b5a8197085439c4063804a353c09f8063004a173c065814b129d032e03180cb1a2603f401285c70b9e04fc4e789d1137e14544e680cd13920eac47840cb81fa05d401285cf027e018c1c581b100de032c759804306aa1024201814d03ba17d43c383871b6e035414a822f186638da065ccb7019506c601285cf027e018c41b89cb12ee2e7c4e68b33137e05b6167894e829b152c20d413f804a05641318d4d027e018c0128cbf029704ac70e8039176e00ae3c3802a807300e420b8c7e827f098c01281591a9a018c012813f00de056a09fc02500c632fc0a5813f016e056c066840e8297010427986f905e22fd4204844f039e056a09fc0fd197e00946ea80b711fa240c414814d1211033616183d90caa073a065c04303c607743888d03029501be0f183c303ba087c1b1830b1c6d018e0128159033a018c2e780cb03ca35140378ddb05e501be0128063019635140ac819d03ca01bc2d840cb82ea00940ac819d00c6173c065813f0626011c0f380cd02da208c442887f14a20fec704416d82ea00940ac819d00c604fc06680cb0b9e20244df413f804a032c2e7813f110105361088a5103a60fec00084d705ca1e5a09fc025019637d2066c4f3027e21ba065c15b00c600940ac819d071605d40668269004a05640ce8063071605d407e80cb00de053416183d9039e225c4518515055a227c5e180d8829b05640ce887b077e209444b889d11460fec15683db02f610a40c782ea81970334008861680df2d640d84063804a173c65f8881004a05640ce85cf197e018c0f28de880c700940ac819d00de05b402580cb00de00940ac819d02da079c65f80630b9e05d40a688811392076467c89cc83b3200454187fe82db32fc012806f0b9e07640b6897716b2136a0ecccbf004a018c2e78977110227241098b5f0ff5071e0f8836282db19542fb414d83ba012c0f1871102970a542b8406f997e00942e789bf1012180a031c06300de01340128159033a03340a5800281fb172c012406f804a05640ce81bb09da01bc1d080fd081604d63ae83e681fb00940ac819d00c601bc0dd84ed019a0e2c07e8e43151e14fc1f340fd804a05640ce80630b8e0f0c2e581bb0a96187c14d80fd06c2080a037c5c70786172c0dd854b0c3e32bc037838481fb0d8c0de825b0ae901be32a874280c700940ac819d019a0f0c0f184d501fa0f1403183890f0e05640ce81dd0cb20d8a031c0250b960f0c2e38ce107920f140f1817500c60e2c547806e81fb00940ac819d0786171c2e584d5070e0e1424784950c3e079c211847d0ae501be03782c3026a2f2a037c1e3078607741b184230a42195c2df857514f6035a015c6c301fa055a012c02b004a05d4037814d00c616f20a6c02b004a079c0b6406f8056059c0a6802502ea01bc0e381e7141a227440489f70a36119a0e3c0250056079c0158175004a018c0b6c167029a119a0a5c17507160042037c02b02ce0534012817503ce141c206806f01f6186c44e89cb102a287c0cd8cbf174228a409fc5070806078c13a850b0bce1e1c36440fb8096032e681835080df009401581dd03ce078c0b3814d02ea0f0c03181bb06c603ec01bc14b0b6d00ae015802506da00dc24c8ac90daa296c0378abf038e0e0a037c0250056012c69580370daa147c204849915ca1724564836d06ae04fc0378a0307a613442f5827902d901be1b6802b004a012c69580370932296c56485c90daa10241ab813f04ca0e840ba822b186201bc065413f8742296c025817516ee0f2c1e3824b03b2032e745875d1d0500de012802b006e04fc0158025009600dc124836d04de032c51f838284df))) (q (q (ReplayFast.packedGroup 6 0xab60208e4d0a92052429a832f0c9905e601f851516b20e2c01b8175055a1f1c44f85cd1146043c44d817908521a441c783a119310ab654c8e21120a1734484810f120238042148459010a0e3c1428a9d07420bfc1838c10806700cc002823c807f00dc01f82ad05630ac46768926856333b4499892f195a24aa156c84710a6213c4258857105509be3728172807f00dc1578275050a0ab408f80411caa381401b8b59007e09ba157caad066609c2156c27305fe1edc0b94285950a13d213ac79915b60e22138cc25184e0e22137c90b120609b61fd8bc707b909ae31e85e08497223c44883f1112500ce6908032847b070c2bf83cd0da62ddc2b18d268067070c1e68c1715c200ca11dcb5910b105e65e78bd10e0e0dac11e413b82761d04104853518a617e43678178843310642498388839f102c1aa40fd806e02aa066c01704921f2a031cb811706304a01bc0fd00c6033401b828f039d03f60318269006f009447a803701fa018c14780cd039f05cc0b1c305031e151207ec06304d200da065c871174224b201bc03707c10296438882b1256249435f892680ab3744492403780c6029433e81e5006e018c0f181e7014a3af4681850b02c602dc11d89be806f018c052804703c6079c0668d03061200dc065861504120464091805502f2063c3de80fd016e272c41b83ff043103f641486ff1205029603181e500c6079c05287a901f9058e4318829120a2ff447e40fd839e272c3fd88371cba2202052c06303ce029412580fd02ea058c0b9847f05be0354243837b06fa322c50583f5143d058e0b1806281fb018c0f181e7008e05d4557801101fa092c14a817304d60b7c06a848706f632ec6458a1e84d71f046e8884481e709c4422402d80120a3c3b781e50b9a078c0b98bff01e600b464a4269851e07943b781e304ca01be0378bfe84cb0a543c581728497078c1e180fc814b02940314163852a0a6c07ec21f008613fa065c4fb176902960ba826881330044001408d96b22232031c06301fa0232031c09900c60e2c00b824902c6029466980cb16b2373a052c8e710f6266c5fb80ea80c7023404c80a50baa2afc0b1806319a6116c5ac889b185e228a031c98111ce018c4c941638b9a0232052c08d014a17340b1880b13fa27d460388fa82c7058c40d8813185e1f5a0b1c28f02c60ea467280ff1449058e1478ce51201034e40c8907146e301c51140a5811a034c1478099004a024c2e6818f16b212ec5c580a51d3a27e2069c4ad11cd029655f83c314de0cd42aa845101a601a46bd408d814a0232075c5db1301029604c80a5002e03ac1b3897681d7029404c80eb00aa092400b80cb18ea333a075c099014a092400b899710f6328447340a5813203ac55f8ddd01d6026455f80a51ba903ae04c80eb12ee26cc3fd8b59110201146e840eb81d62d6c04c8045016e37443eb40eb9baa015407589ff14be2252075cdd5013203ac3e380b91ba2012443840eb842609aa069c0eb0e81026606985c91946015404c81f9004a058c4df89ad13a636244e5416399460154069809903ea0a7405c81d305ca058c39341b1903a28bc5c489fe82c7055c0b68767092e13e2069c24b063609b40698d1d04ca058c0fa8055036207e44e541b195e206c416b426d849614b4132c0551ae5092e069816303f2092c4c6899918da2652125c055133906c626b816d825600ec57486de81a7034c0b181b102da07e40128167017a27ac3d587af13ca279c31e8165135a0a3c2e6817313da063c2b283f102f6074c2d5828482db06c40698163004a05944d6828f02da2b0c49141b1804a01544f7416d82560f0c2bf8a6e82c7058c18d809882c7058c04c828f10663aec4c64163813203f618d80d3804a25fa04cc0d300aa02640468977137e274c41b89b307ee376c56086511239034e04c808d00aa00944bb8b59137e274c41b8881173e0fdc1ee89cd1d020f6c5e383c30852272c0d88bce813302646ea80a501fa2d6a052c055016e333a04ccdd5011a02dc643882910d602dc5ac83f7185609ac1ed83a107520824214886302b624143eb81c3179e029467f408d804a05944d6406f8ea229ba02ac5cf00a9018e617899a80ab01540128063135a01bc4d9809912ee079402581e7011a20dc4e5888107fe2bcc5a087fa8133018c02a806f1366005c1b3406f80aa0094031809903ca078c02581e700de27340ee871107861bea037c02500c626b404c81e5106e079c4e583ff1d02172c03789d111022fdc478409980c601544bb8b9f139a05b40318ddc80ab018c4df8025135a02640f2883702c6394c3fd87a91102025c0f383f713962c8c65d8429090e015409180d282c726fc0f2883707ee26cc0b1806f03ce272459e89ca82c726fc4d98b85139a22042188b29164627240b189ca8133018c4df8025135a25dc04c89b316b222040068a4b161620da04cc02500c626b45cf89cd049627241d38b2916b210a44408c2b106e099404c87fa84cb340c0d88a4e8497018c01289ad173e27341e18ddb02c6272c5c48b23166606c43fd8429149e20da11dc87d07b62c8c41d422b9d8a394a113c1470ecd076639d8ce1020d073e05b81cf1205018e03185cb02ea0abc71c817c839f02dc43188291cba1f5a031c06303b2292c0e741d982ca018c0ec81cf001a2a6405c8b0b1055) (ReplayFast.packedGroup 6 0x794019813d006e026446180b11246032e1878b4d160608241a7817d19d2067a04cc0330096078c0ba850703ba032c0e085cd06c60c145da8221043e2f5463e8098819700cc28383ef02c6066c0ba847f02e60b4c550818f006e06dc0e18101002e032a0e1c9ff13ee31cc4fd41b7836e058c2e681cf01a6289c6398a1e836f35641c58a6c833700cc0ee850707de078c1438363060a2ed4104822f16be21245a0889a82c7206440a8c73103904f601b8e0d0066058c09e81e5006e0bcc0cd413d8066079401b817504ea04f40e1847e833727c44fb89fb108a32b44ff4179861e075209ec179006e0a2c138828704ea0a1401981dd027a0d8c18281b703aa066c5af820903b6010c065cced01950756023811e82f300cc143828b0a1600dc109416382f2070401981d502e606f40f1816306c507561458037006605e40ea817503ba2a4c6338b830eae0e12109c2b11c2507560bc81c1006600dc0f2821302e606f40f183630a160c140ea42138066079401b828b04e6142c0eac2a50716029667680a482f300cc01b817502f2079423f827503870d7c2e6866482f300cc0f28179038506de0db88488387070c0e78a0b109228846b48a1e839f0eb40cd8b5f15ea374c5ab838f0042164c06f8904838720343e088171ad220520bcc03303ca05e4152813d03862c9c0dbca0b036e288a0e1c847101220920dbca27195a287a0bcc2870516050618281dd06c500ce0198178827f102c0c68b4f071103062428276807f0e1454683888067172401f8033002e00dc06088cd0b9a234439688b0818300fc0198017065e02c45cf892c806700fc019803701822afc11d40c1957e0c7a019c033007e00dc0608e9f006e04fc459813505f201140ea821310b104fe16a8b050dd60cca09ac7d31ba22312060c033007e00dc74c8049006e37447104033806600fc68281c2806700fc1eb8037018200cc00486170152248c10a85a313dd02a6004831507762afc5b98c991a5e133c64180a8806700cc01b8d70806700fc01b8033119e230c1678d13047500ce0a080c11b2200fc01b8033027e32bc2058d1307420e2422d8435026904fe2e68abf027d050601f80370092050446788c3039e0b3a0a0c0c11c1600fc55f8049039e00cc2e6813f96b222844518261036e226a060c03f006e050406088cf11860adc16740c19ade03045ac80b1049221c2060c0c1056e382a060c049027e0f5c0608b9f0429050601f803704d6233c46182cf039e0cd40248140859f00dc46988cb16b221646398b9f07de1554466426b9ade00dc01f82cf066609ac18e8d910283044c20583d91a260e243cc843502810c7601b8335063a27aa19accaf08162a2c1e983890aa62a32199c0b10fb10b3e01f8049059e073c70542cf807e012409f826b815e030447c413f900e20640e7881518e62d645cf83ef0f8e155440b403f82f2172401f408b828e022a01fc13f04d600fc01b8b591496216201fc03f027e09ac75081c304da0b3c197cac1063f2d6433d42cf89120df41fa81f9016224aa135c26b006e233c136c0af120d09ae1678037027e09ac1368827006e2c2c006823a84db12241be83f71c1d09ae01f81c3806e383209fc03f006e09b413589e313e2284446384890dd60dec40683a1074e282c0e1809f027d09ae01b826b1186234c46781f918da232a185c287037d09ae13589eb147207e46c48a2a84d7382c244830b063e070c2bf81f904f209ac2b08a2e84d707e4135837b16b2356c44e431f9b520fd418f8da907ea1bac0fc8814861736a41fa830b1a2e0c7e0fc89f6861707e450f42ad89120dec645831b102509b601b8e05006e00fc13688d313de28e46d5885284db0c7c01b803f04da231441388c3119e32b41fb88cb0ca236141ed837d116623342148431055a12f2136c31f007e00dc18581c30afe305c19789eb13f6213c1fb8b85146209b42d98c6684db213c1368a2a865f15fc13c8e0b091236a41bd826b0bbe2e7c1fb83a10c16212c3a7884c861700fc18f8037061627ac4fd884f10320fdc582895308aa0f6c51888a108522e2451582ad8b9a0ab2185c30b1c1636a4375832e83830a1c0e08172863f00dc01f8333118a209c18f88c286670ccc4f589fb109e367c5114333866621246d589e48667382c6d48d17065f0fdc422431f9b3e232218ec0b1124a1bac491431b93ea1bac4f2430b900e36ac3e0403f806e00fc70342f38c12368c1dc877f12ba32643cc8519187a291c211874f08490b7669a890085ab02c4492403f807e00dc16a88c516b221645608d8c85ab02bc47d8cd509cd00fe0bc85c9007e07e401b82d511a6233c46588b10a3a00dc52282d78b9a234216acb5903f202bc485820b0fae0306057890712061474060826b04f21232060c4870182330c1c3420b9482218a01fc5c9007e05e601b8e06807f05e401f8037118e04fc05882aa807f00fc0bc803716b2082c4698859000a2a64154cac31165082e154800515322c141548005153234842e682d5016224cc3c887951262082c49442d590a62b0c41542a996b2348445288250eee1dd4450889b0b9a228c105c1b70c7e19040e981d10c4e082c1ee83df1746332c1f9842d055105e60bc82cf806e38120bcc179006e0b066c58d8c82f300dc0bc87d30b9a23444588c0700ea23220bcc0af02f1)) (q (ReplayFast.packedGroup 6 0x81616d82df02e5070e0ec8161038507ae0ee81e3192e1ab20ecc151009608b42f78bb5187e0d4464b8318838b325c0d5829719ee29d40c382d102e5070e02581c3045a30fc1a88cf70cc9040e02581031aee07645da8c0b01b1040e025810303b2071410e41d9846207ac12941d583c21b046f940d9868e094c0e281070c3203620d1c1a303d6087c5da40c78c6e18d406341cf80661c5a0e4cd131ad9070e165801a838313f400d40f38da208140798aea837b172c0de41bf89fa05420dec1af0b8e041c62081d8836f086433c800f16aa0edc1b4853b0e3506c611b8706834306bc0b98127020e31042f18ce0833f00cc732819f02b200cc3d2419f806605640ce83d704662e4c71a419b806624e206cc0d90cc906461318037133905de63e85ff0b7e0dac37a861e82c7234c01289ee82c3113402484ef07d9050625581c8827b04d445c413b8066353a09bce4f122d04d605788e48253334401b410f91aa1fa2063cbb5163630fc06341058d1a0faa080ce6512c9034e43b8d4911c9033618a82b7067a1dcc0b040cb979e16e42d240a9802e394c3fd408d9c5a23e201bc0cb006e02345ac8017077d023606580a9011a00dc5ac80cd02b200cc452889711ba0e6401d8af305f5033619180d300122d644128b0b112d032e01b8a4b006e02a404680cb157e02a40468037019600340668b17173e2c2c505872b141d033601b80a9011a032c5cf816b109a065c395884881970034036832301962e7c06640cb8f820326585880c811b00dc05480c9011a032c5cf89e8819702342618606819300dc054808d0b5a02a2046c0cb01922efc04640cb896a032622b80c90e560eec58b89e48193032c0128dcc815300dc05480bb806609240ce40a9806600dc73480331282009449e819d149620bc0068b0a80eb0ffc1268cd8806f00dc03a809f82b2074c5ac83230eb622545db880a80eb00dc019893e80af1314245403780ea00dc02b8ddb008a28fc5594057817602a401b807500ae043c3fd8b591102366404f405782b2015c4e38b5906462b0c43f82ab0ff1015e05e8b5900ae20da05dc0371c3101d6019893b006f02a401b8075019202ec019871716b216a205dc0450175032606480490b9a1bdc0b58b5903a2063c451889b10c605dc3a540d396b21f1a064c049017728fc05d40c396d21f5a05dc5cd0dee3744082409b8d96217a03ac033006e1c5c1eb80a902ea06747398b0f008a11442aa85c907de28fc03a8dd116ca1f843f18c730fbd01d60198e73033a011438b8dd10fc21f8c3df813b06b21f7a01bc101006e026c05e81590b9a28543d887b3162e282c509816b03a601d4561816f03220bbc05d82c8813700dc08088c7152e38aa01bc0a9020200dc2e480c90136173405e80d3021e04a40618b591146226c03a820a81873614061412996b20e9c12340d396b2015c412409b8b9a026c520810f01a60412087c1950841041640d881300ea1f5a069c55f074e065c59c80d3088a0bd204dc0bd00da015c2e68b17021d015e0b58bbd07ee015c02c8b1303a60c8c0b781910856026c0828503064a1a24094410f90a2212403a882881930324260815916b2362445240c98b9a032452081590362362451688151b62240a064c15902de09e475d884b1b12214a01bc0a90202172401b40c38f8e204c2728816806f00dc11d8b5901f100de08780c301922c5c5cf8bbd03a223243aa80368193209c1b982d714821f4c0ca859f148a1c32061c0c9026a0fdc02c80c302dd032606480af00da082c7104135952e213a087c159021e232c6c488d2821f043c6c48a971455043e5178433147104060198941015204042e780330b9a04d44178033129604dc0198e730fba1bb408784291c02250a09bc033033a2cbc04f4135833a30ac58983a915fa2edc3ee41018b9200cc05489410066251401985cf07ea0682054c0a9020226b2054c0a9011a02a45ac8025006606742e4813502d60c8c0c787c3079a2ddc64c84cd0af104d6012819300662c5c0ce410181522d64012867e81f32a5c45040a9815226b40128e18815302a407c89e10b9a27b447c82b3161a01d44f240fd80660e6204fc17b031e05f404f820907421c3a07cc033127a02a605480f9176e056401285c918ca2a5c15488d281f30094065c3231c4102a601980251cd100de5188a97119900ce07e80371c32173c019405f80be204a04cc1bd04b6391202fca2306362322019c5c90065015602a8615160501562a48537026e05e2019c03303ce017c019803700aa026406581e5006502660f2814080ab017c019803703ca026402a80a90197032c05888cf104e234c1ac88ca819720ac459892b1c9624ba054cb4d16060d3c6748aa1168a13bc0da405580660264025803700be02a40808055016204d202ac0550fb1026601b803303ca017c04c80a9806607940654099813202c4463882705da234a04cc1b9124e22cc219892e80bf0264019805f03ca05040548d8681e7155c07c40a980660c2c0f1803703ca050409e8221043e0824054823d0b9a141c1f781e5006e03cc0528a4319d502964988b6911ad017e01981e5013200cc0a0805f17d2210c4f18a5113cd017e019803702c6050418580a516e6183c02f41638cfa00ca0a0c1dd169a078c581834f19d206fc1b1413d83c605045da40998066) (ReplayFast.packedGroup 6 0x7a4095803b02be1b7c08d830903ae05241b182db01ea055c10583690a3201ac03f8ad08417052401d80a300d62f0423e85a50ccd057e008812b02be3a245e5415f8022144462341178aa214645e54011825600ec0af80110dbe046c58d834517f500460af803b09de004408b820a80231d9c184859709d2057c6148aa703ca077c00d836304a600446848d570d4212dc07a86c3092211ba129c7670b2e077c0af81e5033a1ae412e415f98522a9c095803b157e342412984b704b21d9c0eb815e84b3020c5f18bb484a7046c0428b1a822b045434e421383be13da098c317059102060958081061e05e413e87670a6e2ed455380830c29020616982130076094c1448131051a09e401d8253059604ac5b28413154e01ac0408258851b094c095803b1a220a342098aa700d6008c684428d84260b4c168896485130094695896484a7084c12982d506ba0d9414682ff0181094e129813084b305bc0ce425384a61d9c17a803b0256046c27485cf05f61d9c183803b0256046c096828906c6096405084b71a72024212bc15719223442129caa7025600ec12b81571a22133c2e48253093601fc208806a84af0b8c361821305260a3413c82d30596098c0ff82f904b2095c12d84e90a6e126c31084cd06090b8e10982cb051a0a2413c8aa705a6098c095803b005207fc17c836104ae096c5f182c9157e0b8c182c57b02de2c3a17dc1571a22133c2e4849a85f32a9c01d812b02360be404283ec85f31b7c17f82d505eb00ec2e4827304a50b561698213059600944b2840d05a90b4e1eb85cf15360adc172821305a609f4179c1d312a10ba601d8a7d00d50b5e0958bca85ab09640ff42d387ae0b4212cc12b00760962168c0250261096612c806a826304ac01d85cf0b922a6c15b8273060e055c68884cf093615242a985110a3204c45b6806a856f04ac01d86df0ece14dc27a85510a22144c361806b00462f2a13ec12b0076173c18781790ece14dc27a85110d86055c16d828d03be0d8c5668b0284270b2c757801a83932a1469d41a5840a29a20bbc80910ed044e0bb81a50ba625cc1e789610fce15a44b4821312da044c0e4896a842725cc0e4896b04262a5c45c4213842625446898243841e21da0e4c5ed0ba618f4639816b02de160c31583ef031e09e413e85a705ca0e141c4895504ee132c531857482ef06942f685d3002e0c5415b83cf0fce05dc59c8968834b25cc1e781a512a207244b58c7307de23946098ac708522be44b041a58f3a1e6c00985ed16c2074c0b5895505ca0be417782e902de074448b827904fe090c7628277034a34fc43942cf8b8e1292165c03b02560a3c0b98d1105be1d841838cfb04ed0b2608f864902310ad614a80d085530aa44b242b18562257c21b8962856310e4218896685570fe445e42a987ea25aa148ca4b106109560198af30fcd072e19d82431579070600b8e528033072c44a8863003600642e681c1180a095200cc01b0382218c1478a73039622542e684af0f8e2164451825501d2129c1ad81af0dc61c0c00c8390850f155c30f8bf084ab1f1c44d80e11145092e64b86db0311072e00d85cd0396325c27e85c91142095413c828f05160a1c12381c70496228a123c00f035e315c12383768497226c4508b51097a1ba431e824a850f006c147800f0cf2300404783a1031e0a1c14884450f92303442d42918f9e303442e425580360954600818f0cf20e842e488a10b9a0a4422288a28523003c12a808f11350a1e433844510c9095600d85c90396325c12a82bb0ec2223445081c7113a372c63942558036003c327424d936e2d4c64a420197c22a045d741cb8b9e229209fc66b001e313c22e854b16d626da04dc01b013622840d7813e838f177404d824c827f0a443de8e1a813708042e9819304c2026c09f88970326071c04d81c10395026e00d85dd192e08040fc81af0e52024c0b98c1700021c1c13882bb19522b3404d41cb913e072c3e34201803613f400d81f904022232123c2551c8908060e3826100361f1c4528825075230ac44b81e71ba221ec0248200838f006c44a85d3038e003c67e81ab0e0e0aac44a800f003633f40b8864f112a064c14b801b035e079c11ec23d1775071e0c985d30b96071c2e78296847b006c691834903e208fa0e3c00f003606bc0f38c5706ee04441a4823c8327064c44a82870036071c0d7818f09fa1f1c44d83ad0ace169c355838e844b172470d41c78562006c0fc82a9038e061c0f3822502e60dc412341c780360ac460b833f038d0ac600d81f905520d7411b818703120aec1a58341000237cc28742a98036097c00d8261046e0aa40c387bd05570af415d85d08553006c0b881af068e0d3413b829782b6220212fca750e0d064e00782970cf22d541db81930586110c1b4853b1829064e00d82971802063c0db88a10cf20e8413a824704be11140c94297803609d413084fd050e29342da82b5189d0a1e11b801b0e0e29d464b824684eb003c394426b8cf2365460042618b9e1772129c12b02ae3444267849b0a9213a45fc424d8b922282123c601110103ce64b81ad000e2aac14780f2847b08fc2dd8574847707d40b6422f806605640ce422d80de088615d8e70843b0544007821c843f19641b4421d8e52056a10cc173042b07dc6ba4213809634aa105c61503b5)))) (q (q (ReplayFast.packedGroup 6 0x18dc6f9403f8b9607e42e38e7901221ca40d783d9000207c40fb8173024e0f240e4803f0712162c6338a751c8900fe1bf891501ea047c01f8a75072d02460488e79038e3a1c27e80ad071607e406980db07120e1405183a1099602541e9818f0a9a2d1431140db9d0e07e40698847012239e40e384fd01b602b2069c0911cf220240e340a381460004048838b09fa171c1c284cb07a61274240825f0b1e0c3431981208147173c74a8cfd014608540c780911cf2071c74384fd015a07e4069838719ce0e8404a40d3882a19643c340a399fa063c04885cb03f23a1c73c81c70b9e171c27e80ad070a0e8405140ad81a62024406409189fa173c04880ad0e52003c5ad87f6815b024427e85cf0159034e73c81c6815b056c3fd409189fa171c0fc85cb0b9e024400786791802023c1d083b5031e06a4056821500820984051c09b0143056c4e7409b983e056c41f84451071025660f884681170d741a587788083010411a808a81233a1c4f881e713f20244394800b0642026a048c1e70b9627e427e85c71cf209846f883ef07120e1424384cb07a612042c7863b041e261c4c1873d131102162e78e9481070ed420a83848103129c390407f988215d2035c8e5026a22e43b78524807301440358917049200e42e78972807325941768651007220c2035c373172a00a4033c8b9152e00aa014c95b12ca004402385cf106225cc014896115e61f9c1fb8b0b16822e6201dc5cf12e6393c48b876f0b9a17244b8896f022600a6014895a805717244b740298052259401588310102245c328803983da0aa2015c3f705da11545c2891710ee35844b6402991ca00a404084a88053012c6e887e7147e239405a86f71792245c4b483a10ede17340da8b03079e25c42778615049e034c0b5812d040e34a44b6402383a22b0c34081ca80230044040802b06ba008c36f830d02d9008e014802b007214dc29987670686008c0338091033a1ae4008802900fe135c01183ef00560d741b081ff083a055c24383dd06fa278a011c02b007214dc3b382e50a9615340148011007604ac1af808100d6020c688808500462f32042ca4114d1020e13c808303a605bc0cd408382a2074c46f4039825600ec01c85510a22144c361806b05ae008e0118a9a807301fc014801100560d741b081ff00720c343b381470652171c1af835d00520204150825680ff00a4008802b06ba0d840ff835f010204ac01d8aa70216104c5b284e909de01ac551847900460da43618d11092229e2015c011010204ac01d802b05920cb418b8ebf0106019c1f7802b00520544040812b00760b241968011062e08bc43b80ed12ca0f7426b811b17f2150403f832905320ba408a825b1d5a169415883da80ff04ac01d802b01020044014815105920cb418b822f01060fbc4b283dd09ae2fe42a5854900fe107c0f985c709360c0a041c07f005600a4095803b033a01ac5e68a9b00461ae4688407f80560204095803b05920cb400883170a9a18e45fc40398022020427a816c805700a4040802b04f2075a015ca4100520044040812b02ae3b0c015849714de0dac1b281ff0b8e0c5c3b3815f0292399a015ca4100520044040812b022a07ec01581170f6900ae0ab8011010204ac01d806b014600ac54d878700fe387418b8766805700ec095806b02ae3b0c24d8511023601fc54d4029825600ec04180290236051c3b082950b8100a601485370ece0b9429984f1010600cc008808103ea0c5c04a82f28053020c520812b005215442888bca8053020c01580a1007200a427a83691d860a541cb82270ec100ae01c802901062904095803b00d607e4289802b083d00e60418a41025600ec2a985570072028c0358473179603c424d8d1114e21ef2014c083025600ec04284ef0052101c63f4029805202160418aa700220204095803b023608ec04282f08053020c5538a4109d20da46848083157200cc761829d12de13cc04084d703f22a9c25b80f100fe1d9c1728d37005103c6095808300760a543b08147159a0242041c0110102020c0fa812b007604c41a38db4810704ac01d808302aa01aa041c03b0256020c2a4851317f1020e1f781ef01e22a6c0958aa5006600ec363808304ae0a541cb86df0ec6135c1ee896482ab07bc0788a9b0256008c15a83971b6903c6041812b007603c40aa85510aae2f345fc84f303f2107a0aac0f1010604ac01d8bcb17f2144424d829d0f7a344416f8a6e81e3020c095803b09e2046c2a082f103f20e32041c08301e200ac2a584f10dbe0c340d28d11052a1d82015c03b025600ac20b848300d503c66818761061a1b7c27584f1078e0e1c72f8384810707d4008808102da020c6ab84ef0bed020e008808103ea05b429a82848053255c3168958802300ec0958083023600440788029092a1d9c1898c468107020c0aa402981e22a6c361815705b600a41c3408381e20044095803b1482020c105811b03d23a2424a8bca841700440788a9b01060adc1808299025600e404081490f0e07943b241e981060044095803b188e046a078c0f11a2209e404081e503af05bc6a640f58a9214445fc40f1802203d45208a9b01e22e440f48213056d03d6008812b007607b407a8b91071a2fe427a8e890d622f2a0afc6df0ece144475440f581ea020e5c983130ece020c56840f583be) (q (ReplayFast.packedGroup 6 0x2cc46041058aa6101408240fb8582000c0ba8e85018e07b4025830f03aa2c0a063c003006603ec5ca819d01f60484001803302ea031c6df8b951d0a051a063c12101f6000c0638175172a3a140a583230fb22c0c09f81df187609020a5c0030066051e74682c081f703ec74c413f800605d4742812100662c0c7468aa103be0a7c120412181f62e1c09f81490242000c019819d00062c5c46041218292019c09f81471c4a000c019819d06461714090814b043622020a5c00316d2166c2148c690fa9051e0a4813f00ce000c0198147033905260598066827f03ec0338249016626ca07dc0fb000600cc7398067027e17140598147952e273a0a0c0030166184209fc0fb026f000c03380b30242148c47841218166274207dc003006639cc16080cd960608240be82a7042e05ba063c0b100cd0286025800306620bf4605827704122bea04dc04b14fe10345d98a5b15a22c64227847480cf019c2e68ea480cf234400180331cd2233404d88c700ce232404887d30142216410d8d630b3615ac46240a18006092446285231161026e0338003006639a404d88c9119a234405088c5085e2be445840a18142230c04887d300122b4406340a18006130c066409b919a000c0198e690136028403388c9000600f445980471bc2216451f80cd86461f4a063cb0b104d028600180331cd223141fe85cd117d026e00180331cd20564469409587fe32ec0b785d90b0d0246191800280cf000c0198b171cd1015619586ae802720343e0881318561b346454003800602ac0018e190006019c0f282c100262b4c03381e300a901fe050813e80df23bc3fc89c1138a03844d8400380ce0794001406b822a01ea001c013000618740334003800600040098067000e0d741af822900d60484037406b80ce05c40018001002608a40ed8341030d000e001804700ce004c67e826503c613f40b8806e80cf0544009406380c606bc7228757050e0b32031c07f18821d5c5f840558ede0152016c34f1be500a61678140802700a44ad802d002625940bb88e5005a004c4b280b5122e02dc4aa85cd061e25c41528b9712d900a609e805106e600a201cc5cf18e625ca016c01312ca00b44b0809b007200042e788e5016a245c18785cd034d00ee5a0812c8073393c54f89168053004c0148136805b25840098135117201ac0168e528027018c00988310072004409b403980c604f2009c0630072004c03388b9009e02444aa803b12c2005c5ca8e851d1a04da009c06300ce22e404a801300d709a44aa80b900d6245a04ac06301f61f9a033c063026900e6031813700c6079c5ec83cf0096019c4b08017019a256c01c809112aa2c0c0f0816f048209e461d8aa08123018c69b406780c601440f383cf00c600ec033406382a2079c03180c70385018e0a881dd00c6024404a807f0d2d02460a881eb0122338c74a407f835601fa048c09102a103061ae83650662030209dc12d122d04c62188bbc825b20c400888b8825705840dd412183c613fa08ac11514d1022e1af808a823f00cc4b2411b84c600da02ac0551699045e49f803312c1045653584c9175d042e0b886530315034e06987a481eb0dac078c365040503b62a0853d1829036e33c8b791801034e1d8819c813739944aa409583ba012c0f380c703b2018c0d785750aba3104399409183d60f82042c03312b5020e5d68a8f0e9e1cec1708c7680831ae475d403f8276021401f85cf0136079c0208083012a06bc0de81f9136626b411e8837001e1c4c58589be808302441c5809b0276021401f85cf12aa26b40de81f90082273441b8953137d02461c5809b010a00fc04881bd03f2010405b88f9015b23f448289531051028e51b89ed10361bac4684041810a050c01f86f90b16010204dc13b02a234dc2e781510276255204ac13b0b9e020c4aa4085827602142e78955010a024609d8d36810b02440a881f1010a29d412f839706a6357a048c5c7012a054427e8090812b173c0a881f70b9607c401f84fd001e087404d8363049a39e42ab8095027d02862ab824c813706ac60040918b9e05d40a881f9012200fc0ad809a812300fc2e780830121026e41b89ad137e367c4e44095846e38bc4e48c1d014102464da8835135626c43fa8c2a81072d6c10e8d36808306bc63d847b0ae900fe020803f004a05642e788aa8083173c01f815100a100fe019803f0122028c0208083013602544b48033015a2d5c2e58d3e815b00cc3f3409b858614342f24095807e00cc0208960810702440418d030cb21c1a041c041014600fc0198e8712ca173c32a809511c5010604882c3029a020c1b485430c6e00cc01f8091158221dc041814d0392173c2e385cb1d0e394c051896f00220484000809b11e6063c02085cb1929026e056870680830e8404d8040815b02441618083029a087a051c09107861c1c1618659033102564b4896d1b2e1f9a048c03f0066173c35d404182b61f9201fc03f008202546004041807e010432b825e80830244243803f0b9e172c2e381a10cae086413c80411b8226e44dd8b51136901062e785cb007e02442e3849d00823a1c051404189fa002c5a48239140219bc20e8c2d0081028e0c988091c29024601f8091012b06ac0a540918712105454a838709fa172c0d08b3119fa300460b800107a6195c2a5825f02a6) (ReplayFast.packedGroup 6 0x80a011cca30b9a00c4011887b02ce054400a8abf06461fb2011c8e702ce054401580230062059c0a8801511ce266c1598b17132620cc4bf8bf701d6265c0be8af90be601c466c89948063059c0a888e70056239c05780b701ce25da015c0af0281008e4bc88e70022337a00ac051004600544b2800312a2005c4b682490485008e2e785c912de25cc2e6800312a200544b280750056256c131804510ee25c43cd879d02d605bc0e981d1004609fc14082ef041a03fc2538c9b0d0900ae01580150226259200ac03912b6010403a803112da000c4a883d702ce173c0588ad715820052018c03112d617342e48bbf1c822c92020c8e5006225ac01c895b07ae01044b685cf0b9a25c40b580ff1012063c1d080150e7603bc36e404187162dc42e68d3e8047000c4a8879b0f3a098c0b58a9703a605bc13f82810b9e008c4b9403982ce0f5c01c8041026a04b2020c5c912de2a5c02088b88073393c1cc40318062027c4ad4031806203cc03a815f0006059c4aa8101002e25b4124858d03a100c608b896502be03cc03a803912d20744018800312da25ec6318290806303cc03a803912d204d445c8b390fce0eec02d8030807300e4079808f00e900e607980750b9225bc094895d07de00e2094c0f300ea002459241178b92045c4b740f381e625bc1c580510b9a173c69f897317ca0e4208bc0510227059c2e685cf022625c2079c5c900a1027e472809f016a02bc09d409f80a20254015404580ea01146e8806c80eb03cc08b80f3127e027c03a411782a22582079c0f3022e2112079c03312c22e1c09485c90b9e325c03a89fb13fe32b44fb88dd124a1c1c15d83071d320a3c13b4005800a03ca094c12913e1061602e86d082f3325c3b0416987ca1b5456484ab09a6105c1e94157835e305c0fc85c9192e173403181570ec104a670888c507ae04a44058db9124a0044422803312c239e444a8097170e014c64b828f1ab901d603a8980825301d40b48179130227d401b8033025223620bcc1bf12c105a60b4818b12c105a60b4807508b626020b4cabf13e1045e74c801116dd01d65ad89b3000605d408b80cd16dd01b60368179030a1f9c3fd880b101a054403a8813035e024c7104075903605a403a881682d3206c60c85c9054e20640b48af6830b06144aa89d1136626fc0a881ad1762050c4e689c91cf210bc48e8aef13a62ca44d6817304f206341f78389090e171c5a889ce831b05444df8bb1170a2732002c00502a106162e780ef976e000c058800512a2022448b4005861600140d6813318361b44077824b030902c6001815107322544044cac312e501b601b806d0fda2edc4bc406d82f2010c0368a3f0ff501b6036818d0cfa201c0128089102e0a941878d8e8113202c40d8075885e2be43eb406d80da19f4405406d831a00cc03687dd0f4a290403a882f1b3e250a03ac2a504660cb40658459062101b62e7803300da02c40578399061e0a9403a8089102e2904426407592a62412036c06d0cfa20743e981910f822ef44a98d9f0852205c03a881304662f3c40a419180220e642718af103da20520c6c043147e20320bcc179008a28fc40d417982f2011455f86bd0fcd062e0a1815082f305e402281b282f3011451f85230fad021e1d8808682ef09d40a8416d82a206bc6918c2108ee31ea0afc00312a1055e15d815582a2006c654414d80220f8200dc2370035052e11583e0826705441478aaa80d7003c0a88c970b920a3c035407f82a2003c394824d00fe154462e8617026503c60ba800301e100c622b803081eb0544012800302e60a3c07a4125804a000c24c81251ca105260a88a7504be0bdc00d829b0bd104be1b48787025e2f2a0a3ca5b019e2b3a085ca77001e29d427e810b00c229ba073c97912fe263445d801110660fdc073895102a20a3c5558c050fda308c4c940e792fe26344bc8033127205640c888bb028e004441983f70f4e1e8c5de83dd06fa0de429384d908c612e434f86a901ce26041d484310fda2edc43d40e7806624e45de83f706f2118c1ee852706fa0e2c585843b00121fb4658809704f2039a0a3c01110660fdc4a98bfd177a0de44c0887b08520e845d54141917600944a8413f930222ec4a885c9051e325c0078aab00d504de43087c511120384441401b9832006c6ba869306c504660058746802b005443b409d88722ca203bc09d096201da02bc50900ad041653a876081eb03d40b98c170ed62a441b08b7c81f72cac65440ef844608d41b140c799a2000a044c0031b3a17245818209152e380c5114087800600cc73480fb172a04fc0438137170d021e2e480c701f6068c1b281ed0096021c1f58c2702f20b02043c08716060b02043c067018e07b407d8b9501de02240d181051826021c55741058006162c54b810502d6065c511410586ca0d7c2bb8c430ae502260d1836518d6041454b8bb50742012c16081190112304c1f7837913d504160258003039e0c3c082873f0cfa0f42077c0c701f6068c1b2800300ce07b402581cf191a0cf420585c918d603bc0c68a9702820e041e48e6709d22c120a0c04b191a000c0e7856d086a0c3c1de8b02827f031c001804b039e04fc19e8d42827f17140a48067027e17344e782830dfa177c5d2860b031e15e41d08bf3055504fe2e6814081f7052407d8e188243))) (q (q (ReplayFast.packedGroup 6 0x25ac1f783eb07d213a421480510c4a00cc14785c90b9a05cc4b78e4912e2063c2d3856512d219342ca896c804b009401988b9006604d2012c0330f3a1e6c05e8023025a0fdc5898c2b06fa0f6c26c84df0972118c2a3868b004a19dc02c402583a6000a011c003006600865618916803f0f3c006c00302363532004c1cd0007002400680230006007c01289ad0046000c0048165003f02ac70c800d8046000c019800d0f52067400f8009004202444034021803e008c0018033001a0084004801715e6011c046402180460084021801f000600cc004893d012228fc40340218046003400f80030066002449e89e90b9e27bc4468ba10646065c40389e5087a31a425089e318b614e43918e6109ea04e41628398803f008c0068003004a00cc5df87a90b92067404880210fa500362e4801f004601d42e78009007a00bc1eb89ef14ce22347638a5d001a135c16281391d2201e2017c0230006007c01e802f001200cc0ce8a9713d500be0178009007a278a017c023003e002401e804b005e33c402d402f800600cc0ce80570d7200ba02dc0091245015e0018b03041208c43398afb1541012e00488c2807b008c001801f004a00f402b806700b60b04050804b0006009418781611606026c30a8df280b7000c01288c680af000c019819d152e09b201ec3d70046000c0128033003e067403a85cf007a015c066839880af0024011800310aa3b1c0b1403d800600cc0ce880901f1008654b8818803f01d4011805d003e000c0198021061e0a941918e72804302440018025010e00cc0a2401f80ba008c00180090066024449e400d804603f400140098046003400f803d0006098c0198009033a016c0018033033a010c579400980ae00f40108075000600cc00483e311f900260048ad10006173c0198af3008e0e6405a890b05da20a2010c05700420e2c02ec26300b7173403640218042000c2e78033073202d46b588631d8e23f202bc5c9007a016c025800300ae10f403a86f71792017405a890710c601946b1890480cb015c05a88630f121e14480843d00ea0e8c1d280030066067401085cf0b22040c0dc863d00ca135c26e84e11636042434f842907de1a9c03b858080cb18f4314405d807a000c0198057033a10f403a80210096016c37b85cf125224bc43888d700ba20ac04a80e51256040c496405d91ae21c449780750142000c2e781ed0c9624ac31e85cd095e0294498820915f2129c5da8073029e1d2202dc0030066015c0ce85cf004235aa02bc04b147d00f66de80030b9a2c0c40d8209018500be023800302ea2a8435a8589160500860668002803f003401180210ff6007c0018ebd00ea00bc55f89cd11020394478402f9c32007c0018ebd00ea00bc0ac89cd137e274c2178bbd106e00f4008891c805f000c0198e730fb63af403a4021804600340018033004206740218a3f0046000c019800d0fba008602e801f191e00847298075016e02b2010c003009602dc75e8a3f10c6241403a8b170872086c39b8900803f007c017805b0042000c059816f16c202dc13d80331cca01d405c882907ee30ac02c837d074a015a02dc02f003e0f5c010800302b200cc05980c700ca016c52087d303222072032c0331cca01d41eb80b9198233d41cc8267074200440c788c90e76232a02dc3d7000600cc42c80110b5d00be00f8021005e016c02ec0b3016e22c40088cbc80b7070403a80c7190e012c05b8bc9074224040b5818f0006056408185770b4e20a402d8902805f007c017880d0006008400b804b00ea031c5e483a110261f04133818f0aee1cec2d3881500b70ffc2c2402f803e08440088e228043000c019819d076225040018033033a0a9419687a900ea08cc0cf87dd148220bc1fb8ab51286032c06c84291965007e001803312760084152832d0466000c0ac8033162e007c3fd89c91482036441b80cb1b06272a010c021003f000c054807502b21fec4df89d300961bdc4e481031396007c41b83ff18e632ec0b7858706f20f5406284b9064e015c37f401f91e202d400f891c804302a403a800300660f5c4408131106e0f044788399003f0044718400d8046024400f8075000600cc0ce800d149620bc0108b0b1281008600f80750176000a00fc00300660e2c1d4801f01a625041bc83f707ea396a00fc6ed08520ea4001859f06f20fbc609850508c206541c88dc90042007c5ae817b096614ac06f82450f12057420083f70d063a84163402399461724473802f06e6008c49c805b0066254403a813f017a003c2e68c9713321c7c24f805d132601f41238c570fda0454145811101d21c1438583370bad01760118939006625442e6899b133200bc1b9805b027e02f438f8b51021a09e455587ec80b7239c017805b13260e9c2e680ff1335016e0118939006625440d780931c0d00be651805b005e264a02dc023127200cc4a885cd133625fc39481af0056049c00788e7074203fc03a402f804624e401989510b9a266c4bf85c9133200bc3f6826b00ea0384473402f80b6008c49c803312a225fc55586c7035a001c032805d07122fb4017405b804624e40198951000a328a02ac169024901161168218808330040d581a9001e19b402a82510ef900e600780ed0116054a018c28f002209bc06087b6805705440d78c17192e17342e481570132) (ReplayFast.packedGroup 6 0xc0a880110032001c00280fb0036056c3ea401b800605440088019001e001c00280fb00ea1fec40988190102206c2e584688033054414780188023054400881bf000a386c0ab801900060b6430981d0803300140a8804b02e50046002815100221b1c0d68035008d00460088e79058100460028151002201d400780391c36193c2e7828b04e200aa008c003002200140a880b71c3203ec2e6801c8023004400c815100360b640ad82c1004e386200dc15103ee0064002815102b60b0470c802d060e009200cc003000a05440d7811900ca305c0e38155041e3892008c009000a054400881af05ce32a2008c2c11cf2056c0028011149a01d470c801b003100460048151000a2b8c70c827705162a42002c005002239e41f0400582a200445c68e79000a00bc16040118012054400884fd00420aec0bc802d005e00e415785cf005700ac160402182a20044007872902b60082015c15114ee0104024811d050a14c42998c1480432204010820f00050086010801102a2003c0858a9b1d710086021803d00860044010815109fa00ac4ec88011686270a015c0090022003c0a88729180206a45448a77004201340bf8679076a0edc02084fd0055010e0048151002229dc010804d180206ac0d4800f0e5200fc0218465036e174415e8706808700440a88c0102fe1c944e6403d8012004400781510e5230040d48a8914ee0084026817f0cf20ed41db804109fa20f4015c5a506de114c09782af00720472010ca770716005c024802102a2300433c80170ade15640078729110a220c06d88868043000c10788a6802306fc004807502a200442e682bb003205e4016802f0056006c00ec2dd1c4202bc1d680ff11a1006e48087d7116220a41d68097003a02fc029401180ea00840a880110e5206bc1ad80010306071400d8c1702e60a8c4408003001205cc404820f137e273469581470376113417540118012000c0108011057a0ae40a88e1907c2097c01e8cc90bd206a412782bf0002074c17282c90246033c1c483ef00b220da00dc01b1c3500460108075026e202470c83e100de00446cd8617030203d201ec10502a100be004815114ea0a3c15d804502f217a2010c00300ea02dc05c80ab02b6218c46b820f120a04ac769401b82a2340402a4013803e0084017801300ba01d4021803d0b9a172471083a906f61c3407f80a280270084007801f0e52007c010802f00ae006c0098043009e017c709404f803e008401780570036004c021804f02b622fa027c00f058202cc72c40138026010c677804300c6013c11288ce809f018c021803d00c2003c15381771192013c64b85cd0402234401c80f711622bdc30680e301ba1c02027c009038e013c45f86cd00b622bc0c780170479018e021803d00c2071c04b804f00c6174c244849f016605dc70b800f0b9a03dc1268557014e1b84074810d1201018e74985c904d901863e38003001e0184107881680c3005c0644013808600f42be8063074205b4030804f07fe019c40988f7102e005c0094067875e0b72030c043001e00f4031857d074205b403087c1075e2122031c043194e003c1608a9b1c25018654d82c080bf0aec0bc405b9aaa2cea00dc01f004200bc02b805b00ce006a02dc003003606bc0c78043007a00646d7800300ea0b747108c8903a1012e001817103f9006e030801b182e017464b85cd0b920554031401b8096016c0c38c170035016e01e804300b62eec74a8075003201ac1d3805e80d701d41c78439119a0ab451840618086018464b8e9500cb00240d5836b06be31046548107047d018602180650b9201c40fc8bbb00e601ac3a38ca9180a00040fb87071a720d3c030406b80ea01ac0e340738362061a035ce25013a01aa038c1af00ca016e2e4805a80d704844644067835e016a032c065035e010c74a803d0086019c01382c080cf06bc16c4065808607e40b98c17054609cc3838025058101866f98aba80af008400f8057005d01760218e1a80b7010c74a40579cf2010c160404b8086325c74a403d808600f40a18e94808f00f460d82a3155500d61028035181d010e27e80030086011412f804b007e011c0d787bd0ba20af407d404782b6010c022804b0022015c73c804700b63002023c047137d015e30b8049001e01d43fe8bc88097010c1f0804584be0d7453a8133051e07e402240438012000c0218c9702660a3c2f48761057607f2023c7fd185620da021c04b00ea052c0258075029a015c53b81150086011c56083e0808f000c0258075001e053402b8115008e01ec14d805d03522cac0c4405d80ae04541b1805d1a5a016c5dd405d80fe08dc691805b831e056c14b87fb1392355441b405786d603c2025c04707c2056c00886fa808f1ca400780750316011c48187d711e2333465f80111051011e05a80b7123a1fec4e58011199a20da017c021003e00bc706404380120a7406880610bd100be47a85cd02660a3c4f68807180a23e44f280e1005d00f664b8007035a00140c286c6805f01ac03a402d992e1c1a013c2210431009667e8187000200b2010c021010a007a010c01f004200cc4b9802380661a52010c01f004a047c019813d0066014400180230066008414780bd006604b430b848701aa00cc0b9818f004e1da43f383751805008e05e8033004604b40248cbb06fa)) (q (ReplayFast.packedGroup 4 0x1400a8000800b05440b380018002004c00f8033000a2392000c0010b9a004c00f8033000a1492000c00700020032003c3cf0003001c03a8013000a00cc00082490012000c01980050485002600b896c8003004c01980050002172401486ba8003004c002800700ea00cc4b78001070a0e244ae83a1090e00cc002897112d22d4468384448003004c003800107de00240028022801301d40198005149221dc08f825511ca0f74057803b0b4100061f78013000a047c5768013000e01d4000839f0946398c019800512de25c45d18968800f004c00f8033000a04f40198005017a00a44b7800b025a001c4b5800f0b9e00244b98cad023d003e019800500a1001e002803300a200140058007023e00cc4b8802912de0e2c131828f02e6063c00789691012111443b83ad00d9003e1478005006600fc003811f058600a41c585d5033234fc2a581a501aa2dc4041896c8017000c0198005021e245c2e78088801300241478173000a00c4003cd131b35001600285c91c3600140a886d509320a74092806901ad00160038003000a2cb2003c01d016e000c004801d003605440088019001e001c00585dd00ea001440489bf01f627241d680e108d6274401089cc803b004400c801d11e10086682865b0cba052200ec00302a2001407d815a8037) (ReplayFast.packedGroup 0 0xa00045888002800b001401b8002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26319 : (runProg 6 (evenMask 217) (s26319,get4 s26319 0) p26319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h53 h66 h75 h86 h105 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u22 := (R u86 Z1095 86)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s26319 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z6835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1144 86),Z7786,(R u86 Z1144 86),(R u86 Z1144 86)⟩,Z1948,(R u127 Z3032 127)⟩,⟨⟨Z333,(R (R Z7121 u41 41) u105 105),Z333,Z333⟩,Z1325,(R u112 Z2073 112),Z3405⟩,⟨⟨Z621,(R (R (R Z7377 u41 41) u75 75) u105 105),Z621,Z621⟩,Z1500,(R u48 Z2350 48),Z4934⟩,⟨⟨Z970,(R (R Z7653 u41 41) u105 105),Z970,Z970⟩,(R (R Z1759 u97 97) u114 114),(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6234 u75 75)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z6883,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1178,(R (R Z7819 u41 41) u105 105),Z1178,Z1178⟩,Z1973,(R Z3103 u128 128)⟩,⟨⟨Z382,(R (R Z7155 u41 41) u105 105),Z382,Z382⟩,Z1355,(R Z2187 u105 105),Z3619⟩,⟨⟨(R Z670 u73 73),Z7440,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u32 Z1522 32),(R u112 Z2389 112),Z5146⟩,⟨⟨Z1005,Z7675,Z1005,Z1005⟩,Z1818,Z2823,Z6462⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6991,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1199,Z2007,Z3165⟩,⟨⟨(R u9 Z463 9),Z7242,(R u9 Z463 9),(R u9 Z463 9)⟩,(R Z1409 u75 75),(R u48 Z2261 48),Z3831⟩,⟨⟨Z739,(R (R Z7539 u41 41) u105 105),Z739,Z739⟩,(R u96 Z1599 96),(R u112 Z2436 112),Z5272⟩,⟨⟨Z1030,Z7706,Z1030,Z1030⟩,Z1852,(R Z2891 u128 128),(R (R Z6724 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z7057 u75 75),(R u86 Z281 86),(R u86 Z281 86)⟩,(R u96 Z1247 96),(R u48 Z2032 48),(R u127 Z3257 127)⟩,⟨⟨(R u9 Z524 9),(R Z7321 u75 75),(R u9 Z524 9),(R u9 Z524 9)⟩,(R u96 Z1457 96),Z2311,Z4744⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7598 u41 41) u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u96 Z1645 96),Z2647,Z5733⟩,⟨⟨(R u86 Z1125 86),(R (R Z7734 u41 41) u105 105),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z1899,(R (R (R Z2971 u50 50) u57 57) u186 186),Z6803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z6844,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z7796,Z1148,Z1148⟩,Z1955,(R u127 Z3044 127)⟩,⟨⟨Z346,Z7126,Z346,Z346⟩,Z1336,Z2156,Z3455⟩,⟨⟨Z628,(R (R (R Z7381 u41 41) u75 75) u105 105),Z628,Z628⟩,Z1506,(R u48 Z2361 48),Z5007⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z7658,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u86 Z2775 86),(R (R (R Z6267 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨Z176,(R (R (R Z6925 u41 41) u75 75) u105 105),Z176,Z176⟩,⟨Z1185,(R (R Z7823 u41 41) u105 105),Z1185,Z1185⟩,Z1977,(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨Z403,Z7172,Z403,Z403⟩,Z1369,Z2223,Z3684⟩,⟨⟨Z694,(R (R Z7468 u41 41) u105 105),Z694,Z694⟩,(R u32 Z1535 32),(R u48 Z2405 48),Z5183⟩,⟨⟨Z1016,Z7687,Z1016,Z1016⟩,Z1822,Z2841,(R (R Z6506 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7016 u41 41) u105 105),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1218 32),Z2015,Z3202⟩,⟨⟨Z475,(R (R Z7272 u41 41) u105 105),Z475,Z475⟩,(R u32 Z1424 32),(R u112 Z2275 112),Z3860⟩,⟨⟨Z765,(R (R Z7549 u41 41) u105 105),Z765,Z765⟩,(R u96 Z1603 96),(R u112 Z2472 112),Z5301⟩,⟨⟨Z1040,(R (R Z7712 u41 41) u105 105),Z1040,Z1040⟩,Z1858,(R u121 (R u113 Z2928 113) 121),Z6742⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z7067 u75 75),(R u86 Z293 86),(R u86 Z293 86)⟩,(R u9 Z1260 9),(R u48 Z2044 48),(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z567,(R Z7342 u75 75),Z567,Z567⟩,Z1475,Z2330,Z4763⟩,⟨⟨(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146),(R (R Z7612 u41 41) u105 105),(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146),(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146)⟩,(R u96 Z1650 96),(R (R (R Z2652 u50 50) u51 51) u180 180),Z5772⟩,⟨⟨(R u86 Z1129 86),(R (R Z7750 u41 41) u105 105),(R u86 Z1129 86),(R u86 Z1129 86)⟩,(R (R Z1920 u97 97) u117 117),Z2985,Z6818⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z6861,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1159,(R (R Z7800 u41 41) u105 105),Z1159,Z1159⟩,Z1959,Z3061⟩,⟨⟨Z350,Z7134,Z350,Z350⟩,Z1342,Z2178,Z3564⟩,⟨⟨(R u9 Z637 9),(R Z7394 u75 75),(R u9 Z637 9),(R u9 Z637 9)⟩,Z1510,(R u112 Z2375 112),Z5068⟩,⟨⟨Z990,Z7666,Z990,Z990⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z2787,(R (R Z6321 u41 41) u105 105)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z6964 u41 41) u105 105),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1189,(R (R Z7827 u41 41) u105 105),Z1189,Z1189⟩,Z1990,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R (R Z7181 u41 41) u75 75) u105 105),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1378,(R (R Z2241 u75 75) u105 105),Z3760⟩,⟨⟨Z706,(R (R Z7472 u41 41) u105 105),Z706,Z706⟩,(R u96 (R u86 Z1556 86) 96),(R u112 Z2428 112),Z5230⟩,⟨⟨Z1021,Z7697,Z1021,Z1021⟩,Z1840,Z2866,(R (R Z6601 u41 41) u105 105)⟩⟩,⟨⟨⟨Z262,(R (R Z7020 u41 41) u105 105),Z262,Z262⟩,(R u96 Z1232 96),Z2019,(R Z3210 u128 128)⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7276 u41 41) u105 105),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u96 Z1440 96),(R u112 Z2285 112),Z3864⟩,⟨⟨(R Z773 u75 75),(R (R Z7571 u41 41) u105 105),(R Z773 u75 75),(R Z773 u75 75)⟩,(R u127 (R u96 Z1607 96) 127),(R u112 Z2477 112),Z5368⟩,⟨⟨(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R Z7716 u41 41) u105 105),(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149)⟩,Z1866,(R u121 (R Z2942 u105 105) 121),Z6747⟩⟩,⟨⟨⟨Z310,(R (R Z7075 u41 41) u105 105),Z310,Z310⟩,(R u121 Z1284 121),(R u48 Z2050 48),Z3333⟩,⟨⟨Z605,(R (R (R Z7346 u41 41) u75 75) u105 105),Z605,Z605⟩,Z1482,Z2337,Z4854⟩,⟨⟨(R u86 Z920 86),(R (R Z7616 u41 41) u105 105),(R u86 Z920 86),(R u86 Z920 86)⟩,(R (R u96 Z1658 96) u128 128),Z2674,Z6054⟩,⟨⟨(R u86 Z1134 86),(R (R Z7769 u41 41) u105 105),(R u86 Z1134 86),(R u86 Z1134 86)⟩,Z1927,(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),Z6826⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z6866 u41 41) u105 105),Z160,Z160⟩,⟨Z1164,Z7807,Z1164,Z1164⟩,Z1967,Z3087⟩,⟨⟨Z377,Z7146,Z377,Z377⟩,Z1349,Z2182,Z3615⟩,⟨⟨(R Z665 u73 73),(R (R Z7427 u41 41) u105 105),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1515,(R u112 Z2385 112),Z5140⟩,⟨⟨Z997,(R (R Z7670 u41 41) u105 105),Z997,Z997⟩,(R (R Z1812 u97 97) u115 115),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z6375 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R (R Z7831 u41 41) u105 105),Z1193,Z1193⟩,Z1996,(R u121 Z3150 121)⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7220 u41 41) u105 105),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z1395,(R u48 Z2253 48),Z3764⟩,⟨⟨Z724,(R (R Z7505 u41 41) u105 105),Z724,Z724⟩,(R u32 Z1573 32),(R u112 Z2432 112),Z5263⟩,⟨⟨Z1025,Z7702,Z1025,Z1025⟩,Z1847,Z2873,(R (R Z6639 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134),(R (R Z7046 u41 41) u105 105),(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134)⟩,(R u96 (R u86 Z1241 86) 96),Z2023,(R u127 Z3253 127)⟩,⟨⟨(R u9 Z513 9),(R Z7311 u75 75),(R u9 Z513 9),(R u9 Z513 9)⟩,(R u96 Z1450 96),Z2303,Z3877⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7587,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u32 Z1631 32),(R u112 Z2483 112),Z5674⟩,⟨⟨(R u86 Z1071 86),Z7723,(R u86 Z1071 86),(R u86 Z1071 86)⟩,Z1873,Z2965,(R (R Z6786 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z7107,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,Z1307,(R u112 Z2065 112),Z3395⟩,⟨⟨(R Z614 u75 75),(R (R (R Z7355 u41 41) u75 75) u105 105),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1486,(R Z2344 u105 105),Z4916⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z7637,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z2678 u114 114) u115 115),(R Z6170 u75 75)⟩,⟨⟨(R u86 Z1140 86),(R (R Z7778 u41 41) u105 105),(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z1932,(R u127 (R u121 Z3026 121) 127),Z6831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z6836,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u86 Z1145 86),Z7790,(R u86 Z1145 86),(R u86 Z1145 86)⟩,Z1951,Z3035⟩,⟨⟨Z343,Z7122,Z343,Z343⟩,Z1327,(R u112 Z2074 112),Z3434⟩,⟨⟨Z622,(R (R (R Z7378 u41 41) u75 75) u105 105),Z622,Z622⟩,Z1502,(R u48 Z2352 48),Z4946⟩,⟨⟨Z979,Z7654,Z979,Z979⟩,(R (R Z1760 u66 66) u97 97),(R (R (R (R Z2756 u22 22) u50 50) u53 53) u182 182),(R Z6254 u75 75)⟩⟩,⟨⟨⟨Z172,Z6890,Z172,Z172⟩,⟨Z1180,(R (R Z7820 u41 41) u105 105),Z1180,Z1180⟩,Z1974,(R Z3104 u128 128)⟩,⟨⟨Z383,(R (R Z7156 u41 41) u105 105),Z383,Z383⟩,Z1356,Z2189,Z3620⟩,⟨⟨Z671,(R (R Z7446 u41 41) u105 105),Z671,Z671⟩,(R u32 Z1523 32),Z2401,Z5160⟩,⟨⟨Z1009,Z7677,Z1009,Z1009⟩,Z1819,(R u127 Z2833 127),(R (R Z6465 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6994 u41 41) u105 105),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1206 32),Z2009,Z3166⟩,⟨⟨(R u9 Z465 9),(R (R Z7250 u41 41) u105 105),(R u9 Z465 9),(R u9 Z465 9)⟩,(R Z1411 u75 75),(R u112 Z2269 112),Z3832⟩,⟨⟨Z740,(R (R Z7546 u41 41) u105 105),Z740,Z740⟩,(R u96 Z1600 96),(R u127 (R u112 Z2437 112) 127),Z5280⟩,⟨⟨Z1031,Z7708,Z1031,Z1031⟩,Z1854,(R Z2892 u128 128),Z6731⟩⟩,⟨⟨⟨Z282,(R (R (R Z7061 u41 41) u75 75) u105 105),Z282,Z282⟩,Z1254,(R u48 Z2035 48),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R u9 Z525 9),(R Z7323 u75 75),(R u9 Z525 9),(R u9 Z525 9)⟩,(R u96 Z1458 96),Z2315,Z4745⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7601,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u96 Z1646 96),(R (R (R Z2649 u50 50) u51 51) u180 180),Z5743⟩,⟨⟨(R u86 Z1126 86),(R (R Z7741 u41 41) u105 105),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z1901,(R u121 Z2976 121),Z6805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6849 u41 41) u105 105),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1149,(R (R Z7797 u41 41) u105 105),Z1149,Z1149⟩,Z1956,Z3052⟩,⟨⟨Z347,Z7127,Z347,Z347⟩,Z1338,(R Z2159 u41 41),Z3458⟩,⟨⟨(R u9 Z630 9),(R (R (R Z7382 u41 41) u75 75) u105 105),(R u9 Z630 9),(R u9 Z630 9)⟩,Z1507,(R u48 Z2362 48),Z5039⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z7659,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,Z1765,(R u86 Z2776 86),Z6302⟩⟩,⟨⟨⟨Z177,(R (R Z6939 u41 41) u105 105),Z177,Z177⟩,⟨Z1186,(R (R Z7824 u41 41) u105 105),Z1186,Z1186⟩,Z1978,(R (R (R (R Z3127 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨Z404,(R Z7174 u75 75),Z404,Z404⟩,Z1374,Z2232,Z3708⟩,⟨⟨Z702,(R (R Z7469 u41 41) u105 105),Z702,Z702⟩,(R u96 Z1546 96),(R u48 Z2406 48),Z5184⟩,⟨⟨Z1017,Z7688,Z1017,Z1017⟩,Z1825,Z2853,(R (R Z6541 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7017 u41 41) u105 105),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1219 32),Z2016,(R Z3206 u128 128)⟩,⟨⟨Z498,(R (R Z7273 u41 41) u105 105),Z498,Z498⟩,(R u32 Z1430 32),(R u112 Z2279 112),Z3861⟩,⟨⟨Z766,(R (R Z7550 u41 41) u105 105),Z766,Z766⟩,(R u96 Z1604 96),(R u112 Z2473 112),Z5303⟩,⟨⟨Z1041,(R (R Z7713 u41 41) u105 105),Z1041,Z1041⟩,Z1859,(R u121 (R u113 Z2930 113) 121),Z6744⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7071,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u9 Z1266 9),(R u48 Z2045 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z588,(R Z7343 u75 75),Z588,Z588⟩,Z1476,Z2331,Z4773⟩,⟨⟨(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R Z7613 u41 41) u105 105),(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146)⟩,(R u96 Z1652 96),Z2671,Z5951⟩,⟨⟨(R u86 Z1130 86),(R (R Z7751 u41 41) u105 105),(R u86 Z1130 86),(R u86 Z1130 86)⟩,(R (R Z1922 u97 97) u117 117),(R Z2998 u114 114),Z6821⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6863 u41 41) u105 105),Z141,Z141⟩,⟨Z1160,(R (R Z7801 u41 41) u105 105),Z1160,Z1160⟩,Z1960,Z3075⟩,⟨⟨Z351,Z7135,Z351,Z351⟩,Z1343,Z2179,Z3572⟩,⟨⟨Z653,(R (R Z7404 u41 41) u105 105),Z653,Z653⟩,Z1512,(R u112 Z2376 112),Z5071⟩,⟨⟨Z991,(R (R Z7667 u41 41) u105 105),Z991,Z991⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z2797,(R (R Z6322 u41 41) u105 105)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z6975 u41 41) u105 105),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1190,(R (R Z7828 u41 41) u105 105),Z1190,Z1190⟩,Z1991,(R u121 Z3137 121)⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7195 u41 41) u105 105),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1380,(R u48 Z2243 48),Z3761⟩,⟨⟨Z719,(R (R Z7473 u41 41) u105 105),Z719,Z719⟩,(R u96 Z1557 96),(R u112 Z2429 112),Z5249⟩,⟨⟨Z1022,(R (R Z7698 u41 41) u105 105),Z1022,Z1022⟩,Z1844,Z2867,(R (R Z6603 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R (R (R Z268 u2 2) u5 5) u22 22) u134 134),(R (R Z7021 u41 41) u105 105),(R (R (R (R Z268 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z268 u2 2) u5 5) u22 22) u134 134)⟩,(R u96 Z1235 96),Z2020,(R u127 Z3248 127)⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z7277 u41 41) u105 105),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u96 Z1444 96),(R u112 Z2286 112),Z3874⟩,⟨⟨(R Z775 u75 75),Z7579,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u127 (R u96 Z1608 96) 127),(R u112 Z2478 112),Z5537⟩,⟨⟨(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R Z7717 u41 41) u105 105),(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149)⟩,Z1869,Z2946,(R (R Z6757 u41 41) u105 105)⟩⟩,⟨⟨⟨Z320,Z7078,Z320,Z320⟩,(R u121 Z1287 121),(R u112 Z2058 112),Z3335⟩,⟨⟨Z606,(R Z7347 u75 75),Z606,Z606⟩,Z1483,Z2341,Z4887⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7617 u41 41) u105 105),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1712,(R (R Z2675 u114 114) u115 115),(R (R Z6074 u41 41) u105 105)⟩,⟨⟨(R u86 Z1137 86),Z7775,(R u86 Z1137 86),(R u86 Z1137 86)⟩,Z1928,(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),Z6828⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),(R (R Z6867 u41 41) u105 105),(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1167,Z7812,Z1167,Z1167⟩,Z1968,Z3092⟩,⟨⟨Z378,(R (R Z7152 u41 41) u105 105),Z378,Z378⟩,Z1350,(R Z2183 u105 105),Z3616⟩,⟨⟨(R Z666 u73 73),Z7435,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1516,(R u112 Z2386 112),Z5143⟩,⟨⟨Z999,(R (R Z7671 u41 41) u105 105),Z999,Z999⟩,(R (R Z1814 u97 97) u115 115),(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),(R (R Z6421 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6987,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1194,(R (R Z7832 u41 41) u105 105),Z1194,Z1194⟩,Z2002,Z3158⟩,⟨⟨(R (R u9 Z429 9) u41 41),(R (R Z7231 u41 41) u105 105),(R (R u9 Z429 9) u41 41),(R (R u9 Z429 9) u41 41)⟩,Z1397,(R u48 Z2254 48),Z3827⟩,⟨⟨Z736,(R (R Z7515 u41 41) u105 105),Z736,Z736⟩,(R u32 Z1574 32),(R u127 (R u112 Z2433 112) 127),Z5264⟩,⟨⟨Z1027,Z7703,Z1027,Z1027⟩,Z1848,Z2879,(R (R Z6642 u41 41) u105 105)⟩⟩,⟨⟨⟨Z275,Z7047,Z275,Z275⟩,(R u96 (R u86 Z1242 86) 96),Z2025,(R u127 Z3254 127)⟩,⟨⟨(R u9 Z515 9),(R (R (R Z7313 u41 41) u75 75) u105 105),(R u9 Z515 9),(R u9 Z515 9)⟩,(R u96 Z1451 96),Z2304,Z3878⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7590 u41 41) u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u32 Z1642 32),(R u112 Z2485 112),Z5712⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z7727,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z2967 u50 50) u57 57) u186 186),Z6795⟩⟩,⟨⟨⟨Z329,(R (R Z7111 u41 41) u105 105),Z329,Z329⟩,Z1312,(R u112 Z2067 112),Z3397⟩,⟨⟨(R Z616 u75 75),(R (R (R Z7363 u41 41) u75 75) u105 105),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1489,(R Z2346 u105 105),Z4926⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z7639,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z2680 u114 114),Z6174⟩,⟨⟨(R u86 Z1141 86),(R (R Z7779 u41 41) u105 105),(R u86 Z1141 86),(R u86 Z1141 86)⟩,Z1934,(R u121 Z3028 121),(R (R Z6832 u41 41) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z6838,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1146 86),Z7793,(R u86 Z1146 86),(R u86 Z1146 86)⟩,Z1953,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z344,Z7123,Z344,Z344⟩,Z1328,(R u112 Z2076 112),Z3437⟩,⟨⟨(R u9 Z624 9),(R (R (R Z7379 u41 41) u75 75) u105 105),(R u9 Z624 9),(R u9 Z624 9)⟩,Z1503,(R u48 Z2359 48),Z4984⟩,⟨⟨(R Z983 u81 81),Z7656,(R Z983 u81 81),(R Z983 u81 81)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R (R Z2757 u22 22) u50 50) u53 53) u182 182),(R (R (R Z6265 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨Z174,(R (R Z6894 u41 41) u105 105),Z174,Z174⟩,⟨Z1181,(R (R Z7821 u41 41) u105 105),Z1181,Z1181⟩,Z1975,Z3105⟩,⟨⟨Z385,(R (R Z7157 u41 41) u105 105),Z385,Z385⟩,Z1359,Z2197,Z3656⟩,⟨⟨Z676,(R (R Z7454 u41 41) u105 105),Z676,Z676⟩,(R u32 Z1531 32),(R u48 Z2402 48),Z5167⟩,⟨⟨Z1014,Z7682,Z1014,Z1014⟩,Z1820,(R (R Z2836 u115 115) u117 117),(R (R Z6466 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7002 u41 41) u105 105),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1209 32),Z2010,Z3181⟩,⟨⟨(R u9 Z469 9),(R (R Z7258 u41 41) u105 105),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u32 Z1414 32),(R u112 Z2273 112),Z3858⟩,⟨⟨Z747,(R (R Z7547 u41 41) u105 105),Z747,Z747⟩,(R u96 Z1601 96),(R u48 Z2456 48),Z5287⟩,⟨⟨Z1035,Z7710,Z1035,Z1035⟩,Z1856,(R u121 (R u113 Z2921 113) 121),Z6737⟩⟩,⟨⟨⟨(R u86 Z283 86),(R Z7062 u75 75),(R u86 Z283 86),(R u86 Z283 86)⟩,Z1255,(R u48 Z2038 48),(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u9 Z528 9),(R (R (R Z7325 u41 41) u75 75) u105 105),(R u9 Z528 9),(R u9 Z528 9)⟩,Z1466,(R Z2318 u41 41),Z4749⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7605 u41 41) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u96 Z1648 96),(R (R (R Z2650 u50 50) u51 51) u180 180),Z5744⟩,⟨⟨(R u86 Z1127 86),(R (R Z7748 u41 41) u105 105),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z1906,(R u121 Z2978 121),Z6807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z6856 u41 41) u105 105),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,(R (R Z7798 u41 41) u105 105),Z1151,Z1151⟩,Z1957,Z3054⟩,⟨⟨Z348,(R (R Z7130 u41 41) u105 105),Z348,Z348⟩,Z1339,Z2176,Z3467⟩,⟨⟨(R u9 Z631 9),(R Z7385 u75 75),(R u9 Z631 9),(R u9 Z631 9)⟩,Z1508,(R u48 Z2363 48),Z5040⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R Z7660 u41 41) u105 105),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,Z1770,(R u86 Z2780 86),Z6310⟩⟩,⟨⟨⟨Z187,Z6947,Z187,Z187⟩,⟨Z1187,(R (R Z7825 u41 41) u105 105),Z1187,Z1187⟩,Z1988,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z405,(R Z7175 u75 75),Z405,Z405⟩,Z1375,(R (R Z2238 u75 75) u105 105),Z3715⟩,⟨⟨Z703,(R (R Z7470 u41 41) u105 105),Z703,Z703⟩,(R u96 (R u86 Z1547 86) 96),(R u48 Z2408 48),Z5185⟩,⟨⟨Z1018,(R (R Z7690 u41 41) u105 105),Z1018,Z1018⟩,Z1828,Z2864,(R (R Z6542 u41 41) u105 105)⟩⟩,⟨⟨⟨Z244,(R (R Z7018 u41 41) u105 105),Z244,Z244⟩,(R u32 Z1221 32),Z2017,(R Z3207 u128 128)⟩,⟨⟨Z501,(R (R Z7274 u41 41) u105 105),Z501,Z501⟩,(R u32 Z1431 32),(R u112 Z2280 112),Z3862⟩,⟨⟨Z770,(R (R Z7551 u41 41) u105 105),Z770,Z770⟩,(R u127 (R u96 Z1605 96) 127),(R u112 Z2474 112),Z5304⟩,⟨⟨Z1042,(R (R Z7714 u41 41) u105 105),Z1042,Z1042⟩,Z1860,(R u121 (R u113 Z2934 113) 121),Z6745⟩⟩,⟨⟨⟨Z300,Z7073,Z300,Z300⟩,(R (R (R Z1276 u17 17) u57 57) u153 153),(R u48 Z2047 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z590,(R Z7344 u75 75),Z590,Z590⟩,Z1477,Z2335,Z4779⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z7614 u41 41) u105 105),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R u96 Z1653 96),Z2672,Z5957⟩,⟨⟨(R u86 Z1131 86),(R (R Z7752 u41 41) u105 105),(R u86 Z1131 86),(R u86 Z1131 86)⟩,(R (R Z1923 u97 97) u117 117),Z2999,(R (R Z6822 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6864 u41 41) u105 105),Z158,Z158⟩,⟨Z1161,(R (R Z7802 u41 41) u105 105),Z1161,Z1161⟩,Z1962,Z3077⟩,⟨⟨Z352,(R (R Z7138 u41 41) u105 105),Z352,Z352⟩,Z1347,Z2180,Z3596⟩,⟨⟨Z654,Z7412,Z654,Z654⟩,Z1513,(R u112 Z2377 112),Z5103⟩,⟨⟨Z992,(R (R Z7668 u41 41) u105 105),Z992,Z992⟩,Z1796,(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R (R Z6323 u41 41) u105 105)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6983,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1191,(R (R Z7829 u41 41) u105 105),Z1191,Z1191⟩,Z1992,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z7208 u41 41) u105 105),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z1383,(R u48 Z2247 48),Z3762⟩,⟨⟨Z721,(R (R Z7494 u41 41) u105 105),Z721,Z721⟩,(R u96 (R u86 Z1559 86) 96),(R u127 (R u112 Z2430 112) 127),Z5253⟩,⟨⟨Z1023,Z7699,Z1023,Z1023⟩,Z1845,Z2869,(R (R Z6637 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z7037 u75 75),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,(R u96 Z1236 96),Z2021,(R u127 Z3251 127)⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z7294 u75 75),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u96 Z1445 96),(R u112 Z2287 112),Z3875⟩,⟨⟨Z777,(R (R Z7581 u41 41) u105 105),Z777,Z777⟩,(R u32 Z1628 32),(R u112 Z2480 112),Z5603⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z7720,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,Z1870,Z2958,(R Z6768 u75 75)⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R (R Z7088 u41 41) u105 105),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,(R u121 Z1293 121),(R u112 Z2061 112),Z3337⟩,⟨⟨Z607,(R Z7348 u75 75),Z607,Z607⟩,Z1484,(R Z2342 u105 105),Z4901⟩,⟨⟨Z936,Z7635,Z936,Z936⟩,Z1723,(R (R Z2676 u114 114) u115 115),(R (R Z6141 u41 41) u105 105)⟩,⟨⟨(R u86 Z1138 86),(R (R Z7776 u41 41) u105 105),(R u86 Z1138 86),(R u86 Z1138 86)⟩,Z1930,(R (R (R Z3023 u51 51) u57 57) u187 187),Z6829⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R (R Z6868 u41 41) u105 105),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1175,Z7814,Z1175,Z1175⟩,Z1969,Z3093⟩,⟨⟨Z379,(R (R Z7153 u41 41) u105 105),Z379,Z379⟩,Z1353,(R Z2185 u105 105),Z3617⟩,⟨⟨(R Z667 u73 73),(R (R Z7437 u41 41) u105 105),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1519,(R u112 Z2387 112),Z5144⟩,⟨⟨Z1001,(R (R Z7672 u41 41) u105 105),Z1001,Z1001⟩,(R (R Z1815 u97 97) u115 115),(R u127 Z2821 127),(R (R Z6423 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6988,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1195,Z2004,Z3163⟩,⟨⟨Z459,Z7238,Z459,Z459⟩,Z1404,(R u48 Z2255 48),Z3829⟩,⟨⟨Z737,(R (R Z7524 u41 41) u105 105),Z737,Z737⟩,(R u32 Z1578 32),(R u112 Z2434 112),Z5265⟩,⟨⟨Z1028,Z7704,Z1028,Z1028⟩,Z1850,(R Z2888 u128 128),Z6678⟩⟩,⟨⟨⟨(R u86 Z276 86),Z7051,(R u86 Z276 86),(R u86 Z276 86)⟩,(R u96 Z1244 96),Z2027,(R u127 Z3255 127)⟩,⟨⟨(R u9 Z516 9),(R Z7319 u75 75),(R u9 Z516 9),(R u9 Z516 9)⟩,(R u96 Z1452 96),Z2305,Z3879⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7593,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u96 Z1643 96),(R (R u112 Z2487 112) u128 128),Z5720⟩,⟨⟨(R u86 Z1122 86),Z7729,(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z6799 u41 41) u105 105)⟩⟩,⟨⟨⟨Z330,Z7119,Z330,Z330⟩,Z1316,(R u112 Z2070 112),Z3399⟩,⟨⟨Z617,(R (R (R Z7370 u41 41) u75 75) u105 105),Z617,Z617⟩,Z1497,(R Z2347 u105 105),Z4928⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z7642,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z2734,Z6186⟩,⟨⟨(R u86 Z1142 86),(R (R Z7780 u41 41) u105 105),(R u86 Z1142 86),(R u86 Z1142 86)⟩,Z1940,(R u121 Z3029 121),Z6833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),(R (R Z6841 u41 41) u105 105),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1147 86),Z7794,(R u86 Z1147 86),(R u86 Z1147 86)⟩,Z1954,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z345,Z7124,Z345,Z345⟩,Z1335,Z2136,Z3439⟩,⟨⟨(R u9 Z625 9),(R (R (R Z7380 u41 41) u75 75) u105 105),(R u9 Z625 9),(R u9 Z625 9)⟩,Z1504,(R u48 Z2360 48),Z4993⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7657,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R (R Z2759 u22 22) u50 50) u53 53) u182 182),(R (R (R Z6266 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨Z175,(R (R Z6910 u41 41) u105 105),Z175,Z175⟩,⟨Z1184,(R (R Z7822 u41 41) u105 105),Z1184,Z1184⟩,Z1976,Z3115⟩,⟨⟨Z401,Z7159,Z401,Z401⟩,Z1360,Z2209,Z3677⟩,⟨⟨Z680,(R (R Z7461 u41 41) u105 105),Z680,Z680⟩,(R u32 Z1532 32),(R u48 Z2403 48),Z5178⟩,⟨⟨Z1015,Z7684,Z1015,Z1015⟩,Z1821,Z2840,(R (R Z6467 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7009 u41 41) u105 105),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1210 32),Z2014,Z3182⟩,⟨⟨Z472,(R (R Z7265 u41 41) u105 105),Z472,Z472⟩,(R u32 Z1419 32),(R u112 Z2274 112),Z3859⟩,⟨⟨Z764,(R (R Z7548 u41 41) u105 105),Z764,Z764⟩,(R u127 (R u96 Z1602 96) 127),(R u48 Z2471 48),Z5298⟩,⟨⟨Z1036,Z7711,Z1036,Z1036⟩,Z1857,(R u121 (R u113 Z2924 113) 121),(R (R Z6741 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z7066 u75 75),(R u86 Z289 86),(R u86 Z289 86)⟩,(R u9 Z1257 9),(R u48 Z2039 48),(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z565,(R (R (R Z7336 u41 41) u75 75) u105 105),Z565,Z565⟩,Z1471,Z2329,Z4757⟩,⟨⟨Z883,Z7608,Z883,Z883⟩,(R u96 Z1649 96),(R (R (R Z2651 u50 50) u51 51) u180 180),Z5745⟩,⟨⟨(R u86 Z1128 86),(R (R Z7749 u41 41) u105 105),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R (R Z1918 u97 97) u117 117),Z2984,(R (R Z6811 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z6860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1152,(R (R Z7799 u41 41) u105 105),Z1152,Z1152⟩,Z1958,Z3060⟩,⟨⟨Z349,Z7131,Z349,Z349⟩,Z1341,Z2177,Z3510⟩,⟨⟨Z634,(R Z7392 u75 75),Z634,Z634⟩,Z1509,(R u48 Z2364 48),Z5062⟩,⟨⟨Z989,Z7664,Z989,Z989⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z2781 u114 114) u117 117),Z6318⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z6952 u41 41) u105 105),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1188,(R (R Z7826 u41 41) u105 105),Z1188,Z1188⟩,Z1989,(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z7180 u75 75),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,Z1376,(R (R Z2239 u75 75) u105 105),Z3741⟩,⟨⟨Z704,(R (R Z7471 u41 41) u105 105),Z704,Z704⟩,(R u96 Z1548 96),(R u48 Z2410 48),Z5203⟩,⟨⟨Z1019,Z7691,Z1019,Z1019⟩,Z1834,Z2865,(R (R Z6543 u41 41) u105 105)⟩⟩,⟨⟨⟨Z247,(R (R Z7019 u41 41) u105 105),Z247,Z247⟩,(R u96 (R u86 Z1229 86) 96),Z2018,(R Z3208 u128 128)⟩,⟨⟨Z504,(R (R Z7275 u41 41) u105 105),Z504,Z504⟩,(R u32 Z1432 32),(R u112 Z2281 112),Z3863⟩,⟨⟨(R Z771 u75 75),Z7567,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u96 Z1606 96),(R u112 Z2476 112),Z5305⟩,⟨⟨(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149),(R (R Z7715 u41 41) u105 105),(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149),(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149)⟩,Z1863,(R u121 (R u113 Z2937 113) 121),Z6746⟩⟩,⟨⟨⟨Z309,Z7074,Z309,Z309⟩,Z1281,(R u48 Z2048 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z591,(R Z7345 u75 75),Z591,Z591⟩,Z1481,Z2336,Z4847⟩,⟨⟨(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R Z7615 u41 41) u105 105),(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146)⟩,(R u96 Z1655 96),Z2673,Z6042⟩,⟨⟨(R u86 Z1133 86),(R (R Z7753 u41 41) u105 105),(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z1924,Z3009,Z6823⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6865 u41 41) u105 105),Z159,Z159⟩,⟨Z1162,Z7805,Z1162,Z1162⟩,Z1963,Z3078⟩,⟨⟨Z354,(R (R Z7145 u41 41) u105 105),Z354,Z354⟩,Z1348,Z2181,Z3614⟩,⟨⟨Z660,(R (R Z7416 u41 41) u105 105),Z660,Z660⟩,Z1514,(R u112 Z2378 112),Z5104⟩,⟨⟨Z993,(R (R Z7669 u41 41) u105 105),Z993,Z993⟩,Z1798,(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R (R Z6373 u41 41) u105 105)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6985 u41 41) u105 105),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1192,(R (R Z7830 u41 41) u105 105),Z1192,Z1192⟩,Z1993,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z7216,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,Z1388,(R u48 Z2249 48),Z3763⟩,⟨⟨Z723,Z7504,Z723,Z723⟩,(R u96 (R u86 Z1560 86) 96),(R u112 Z2431 112),Z5260⟩,⟨⟨Z1024,Z7701,Z1024,Z1024⟩,Z1846,Z2872,(R (R Z6638 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134),Z7038,(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134)⟩,(R u96 (R u86 Z1238 86) 96),Z2022,(R u127 Z3252 127)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R Z7300 u41 41) u75 75) u105 105),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u96 Z1446 96),Z2295,Z3876⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7583,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u32 Z1629 32),(R u112 Z2481 112),Z5658⟩,⟨⟨(R u86 Z1070 86),Z7722,(R u86 Z1070 86),(R u86 Z1070 86)⟩,Z1871,Z2959,(R (R (R Z6772 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R (R Z7100 u41 41) u105 105),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,(R (R Z1301 u73 73) u81 81),(R u112 Z2064 112),Z3339⟩,⟨⟨(R Z612 u75 75),(R Z7349 u75 75),(R Z612 u75 75),(R Z612 u75 75)⟩,Z1485,(R Z2343 u105 105),Z4910⟩,⟨⟨Z941,(R (R Z7636 u41 41) u105 105),Z941,Z941⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z2677 u114 114) u115 115),(R (R Z6143 u41 41) u105 105)⟩,⟨⟨(R u86 Z1139 86),(R (R Z7777 u41 41) u105 105),(R u86 Z1139 86),(R u86 Z1139 86)⟩,Z1931,(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),Z6830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z6881,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1177,(R (R Z7818 u41 41) u105 105),Z1177,Z1177⟩,Z1971,(R Z3101 u128 128)⟩,⟨⟨Z380,(R (R Z7154 u41 41) u105 105),Z380,Z380⟩,Z1354,(R Z2186 u105 105),Z3618⟩,⟨⟨(R Z669 u73 73),Z7439,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u32 Z1520 32),(R u112 Z2388 112),Z5145⟩,⟨⟨Z1003,Z7674,Z1003,Z1003⟩,(R (R Z1817 u97 97) u115 115),(R u127 Z2822 127),Z6454⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6990,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1198,Z2006,Z3164⟩,⟨⟨(R u9 Z460 9),(R (R Z7241 u41 41) u105 105),(R u9 Z460 9),(R u9 Z460 9)⟩,(R Z1407 u75 75),(R u48 Z2260 48),Z3830⟩,⟨⟨Z738,(R (R Z7532 u41 41) u105 105),Z738,Z738⟩,(R u32 Z1580 32),(R u127 (R u112 Z2435 112) 127),Z5266⟩,⟨⟨Z1029,(R (R Z7705 u41 41) u105 105),Z1029,Z1029⟩,Z1851,(R Z2890 u128 128),Z6717⟩⟩,⟨⟨⟨Z277,(R Z7053 u75 75),Z277,Z277⟩,(R u96 Z1245 96),Z2028,(R u127 Z3256 127)⟩,⟨⟨Z522,(R Z7320 u75 75),Z522,Z522⟩,(R u96 Z1456 96),Z2309,Z3881⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7597,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u96 Z1644 96),Z2628,Z5727⟩,⟨⟨(R u86 Z1124 86),Z7730,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R Z2970 u50 50) u57 57) u186 186),Z6801⟩⟩,⟨⟨⟨Z331,Z7120,Z331,Z331⟩,Z1322,(R u112 Z2071 112),Z3401⟩,⟨⟨(R u9 Z619 9),(R Z7376 u75 75),(R u9 Z619 9),(R u9 Z619 9)⟩,Z1498,(R u48 Z2349 48),Z4932⟩,⟨⟨Z967,(R (R Z7645 u41 41) u105 105),Z967,Z967⟩,Z1749,Z2748,(R (R Z6206 u41 41) u105 105)⟩,⟨⟨(R u86 Z1143 86),(R (R Z7781 u41 41) u105 105),(R u86 Z1143 86),(R u86 Z1143 86)⟩,Z1943,(R u127 Z3031 127),Z6834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26319 ok26319)
