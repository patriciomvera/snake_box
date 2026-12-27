import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s34558 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3277173) (lf 2113540) (lf 2113540)) (node (lf 855780697969082510) (lf 9297996781644673400884) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8707854109071898132676) (lf 9224110704167666089996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 925775)) (node (node (lf 13892968591) (lf 8855193843688383250456) (lf 13892968591) (lf 13892968591)) (node (lf 9002857884217955877012) (lf 9372026965513663807564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 747687708029386772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056315)) (node (node (lf 120409073901723) (lf 6641584558137745408030) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 1157559254720086038) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 8707628904894762926116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847)) (node (node (lf 11342766217) (lf 7600959370658021179432) (lf 11342766217) (lf 11342766217)) (node (lf 1515697) (lf 1157554860163170378) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 111063828348996) (lf 1827033) (lf 1827033)) (lf 3227955))) (node (node (node (lf 1368215) (lf 3391869) (lf 1368215) (lf 1368215)) (node (lf 11879686313) (lf 9372026952319524274228) (lf 11879686313) (lf 11879686313)) (node (lf 114363102478478) (lf 16509927436) (lf 114363102478478) (lf 114363102478478)) (lf 16443662515)) (node (node (lf 936845489248239752) (lf 9297942723055982067736) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968418967) (lf 9372026971011221946454) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470204565) (lf 1107993270405333012) (lf 134704470204565) (lf 134704470204565)) (lf 138005018534075)) (node (node (lf 34636696838159) (lf 7379508364282998194206) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 1157559255659610148) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 801734203300790314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 128654538801323) (lf 9371729710346070769708) (lf 128654538801323) (lf 128654538801323)) (node (lf 125358554316997) (lf 5460875831733246869512) (lf 125358554316997) (lf 125358554316997)) (node (lf 1876165) (lf 16510713964) (lf 1876165) (lf 1876165)) (lf 3178821))) (node (node (node (lf 11342651529) (lf 9371864802941729341456) (lf 11342651529) (lf 11342651529)) (node (lf 133053390684339) (lf 9372080996614564446262) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 84671925010446) (lf 16174948559) (lf 16174948559)) (lf 136905641320661)) (node (node (lf 47832447049751) (lf 9297978751853001097240) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 1157506477490077708) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 111060741341206) (lf 135804653068439) (lf 135804653068439)) (lf 139105067180253)) (node (node (lf 270367) (lf 9371864810638310735902) (lf 270367) (lf 270367)) (node (lf 8523341883) (lf 17248370730) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 16375922804) (lf 16980353237) (lf 16980353237)) (lf 3326229)) (node (node (lf 130304007577771) (lf 9371927868729675431980) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 1107970179855499272) (lf 120410416455883) (lf 120410416455883)) (lf 131956697792680) (lf 3162451))) (node (node (node (lf 112161729937549) (lf 8043492068447412797464) (lf 112161729937549) (lf 112161729937549)) (node (lf 103915996995749) (lf 9372026955618059157562) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055269994707) (lf 9224173755661961019406) (lf 133055269994707) (lf 133055269994707)) (lf 1117028513516011702)) (node (node (lf 84628054252200188107194376) (lf 8043708241229526974488) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624193450035) (lf 1157554856136638478) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885015) (lf 93468823470106) (lf 16711885015) (lf 16711885015)) (lf 1153061709118619870)) (node (node (lf 125356406538405) (lf 7822230227550390878248) (lf 125356406538405) (lf 125356406538405)) (node (lf 9371806279240076607646) (lf 1157554859760517188) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 129753781469226) (lf 14967070879) (lf 14967070879)) (lf 3309861)) (node (node (lf 8707655931444491223180) (lf 9150485876150976970798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 134149546344456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1639378441600868428) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 3288719401) (lf 8043681235024925491252) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 1062940780920668172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7583948847)) (node (node (lf 9346855575561) (lf 6420241640352802766872) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680279) (lf 9150566958536455831630) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530389) (lf 1107975678219026452) (lf 119311307530389) (lf 119311307530389)) (lf 69827243499579)) (node (node (lf 14832328853) (lf 7527028273677414498334) (lf 14832328853) (lf 14832328853)) (node (lf 138001260109979) (lf 1157522971104264218) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 97867541135396) (lf 121510733439131) (lf 121510733439131)) (lf 3285391)) (node (node (lf 6789194545579406164104) (lf 9150485872852442087464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 1157562557281550418) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 16510386244) (lf 1810641) (lf 1810641)) (lf 3391797))) (node (node (node (lf 22541129293829) (lf 3359103) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174686377) (lf 9371783759039157452854) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 7231790287708884205582) (lf 5436465229) (lf 5436465229)) (lf 16846315731)) (node (node (lf 1243039678253408260) (lf 7600869289869380583448) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 135801968320663) (lf 9372026973210245202010) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 134150351650836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9372081034554964132026)) (node (node (lf 86441664369572614550798350) (lf 9371765731446508404766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685107373) (lf 141300398866500) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1062942981688754218) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 26941055131685) (lf 9297996777246626889772) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101460473106039078920) (lf 1107963582785634312) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676901) (lf 16779231354) (lf 15906676901) (lf 15906676901)) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 9372062961325334003728) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 9150485882748046737466) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 90169483231246) (lf 14027432081) (lf 14027432081)) (lf 134705544077493)) (node (node (lf 1252047979033116695) (lf 7896044216647034552344) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 17248124940) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101206) (lf 16510009366) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 9445872513900345131228)) (node (node (lf 29140078370853) (lf 9298239963929923944478) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 141303754342442) (lf 8523341871) (lf 8523341871)) (node (lf 2072797) (lf 1098989370893828170) (lf 2072797) (lf 2072797)) (lf 3408153)) (node (node (lf 103915460059277) (lf 9372080991117006307372) (lf 103915460059277) (lf 103915460059277)) (node (lf 1053962173398221003) (lf 90169080578056) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16846266603) (lf 3342675))) (node (node (node (lf 43433863553039) (lf 9371657641756916432920) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573477) (lf 9150539933640156676168) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 129751902421006) (lf 48933972369477) (lf 48933972369477)) (lf 1693423836756607032)) (node (node (lf 972878684850667668) (lf 7896161310237346398232) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 67623924949019) (lf 141298385453076) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368537) (lf 115459056353306) (lf 14564368537) (lf 14564368537)) (lf 2105473)) (node (node (lf 12282306727) (lf 7600878305864728363048) (lf 12282306727) (lf 12282306727)) (node (lf 499769) (lf 13557047370) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 107764085456946) (lf 17114587343) (lf 17114587343)) (lf 3195179)) (node (node (lf 1433647) (lf 9298086850338686091310) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 78074720927756) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873069) (lf 3244397)))) (node (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 7583703085) (lf 9298086853637220974644) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139599) (lf 97865930522636) (lf 44535523139599) (lf 44535523139599)) (lf 8523472943)) (node (node (lf 82209907429036952849072140) (lf 6862972505321892069400) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 9372026966613175435342) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 135251071500308) (lf 134704470319301) (lf 134704470319301)) (lf 1702428837122097210)) (node (node (lf 14832279693) (lf 8043537107742221467678) (lf 14832279693) (lf 14832279693)) (node (lf 9224227824150620029082) (lf 1157559254988521498) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356811) (lf 115459727441956) (lf 138003676356811) (lf 138003676356811)) (lf 3350935)) (node (node (lf 163830319906859) (lf 9150512894450206359592) (lf 163830319906859) (lf 163830319906859)) (node (lf 1459212463857246212) (lf 141303754948724) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105553) (lf 134153975529546) (lf 2105553) (lf 2105553)) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 6420151563962208682000) (lf 40134926016521) (lf 40134926016521)) (node (lf 168228903354419) (lf 9150485880549023481910) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 1107966881723219982) (lf 5436448841) (lf 5436448841)) (lf 68727597867093)) (node (node (lf 14295441557) (lf 6863008534118911098904) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 9372081028500401651824) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 1126035156705951764) (lf 48934106587159) (lf 48934106587159)) (lf 68727732084845)) (node (node (lf 122606218076303) (lf 9371783745845017919518) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548469) (lf 141301338390610) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 945853789423419442) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 59926403964941) (lf 9371864818334892130348) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 1107966881320566792) (lf 119310502109321) (lf 119310502109321)) (lf 16175112393) (lf 3195211))) (node (node (node (lf 1206988890464952324) (lf 6641539518842936737816) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 64324987297813) (lf 8855364999165921312826) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 11141234702) (lf 1728595) (lf 1728595)) (lf 9150688575524852891828)) (node (node (lf 118209782161559) (lf 8043681219631762702360) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622825) (lf 141303754096652) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 1107975678621679642) (lf 5973401673) (lf 5973401673)) (lf 9445872510601273245884)) (node (node (lf 1315079681447600132) (lf 7600833269868454576168) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12819325087) (lf 17248436274) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 1126015366704611410) (lf 8523604059) (lf 8523604059)) (lf 3244315)) (node (node (lf 130304007577765) (lf 8855274920576303972398) (lf 130304007577765) (lf 130304007577765)) (node (lf 128657491869899) (lf 93467615510536) (lf 128657491869899) (lf 128657491869899)) (lf 16846250155) (lf 3359067))) (node (node (node (lf 1216014783430656015) (lf 6715371531134182948888) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 134702591025301) (lf 8855365009061525962828) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 9002920913168100835342) (lf 64327135158341) (lf 64327135158341)) (lf 16712130805)) (node (node (lf 50031738740763) (lf 9150548914451132366872) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648939) (lf 1157554856539291668) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 137449289236506) (lf 1794139) (lf 1794139)) (lf 1056881)) (node (node (lf 31338833158153) (lf 9150404808059149271080) (lf 31338833158153) (lf 31338833158153)) (node (lf 96718788214909369626001440) (lf 16375513121) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 129754318340146) (lf 778333) (lf 778333)) (lf 3326251)) (node (node (lf 97318524510375) (lf 9298140893534214635566) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 1107966881589002252) (lf 112713566560397) (lf 112713566560397)) (lf 139104127393965) (lf 3375473)))) (node (node (node (node (lf 1237129) (lf 3244411) (lf 1237129) (lf 1237129)) (node (lf 11879702701) (lf 9371900851529957670964) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 111060070252556) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011597390000)) (node (node (lf 97316510998665) (lf 7822203197156533583896) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 9371927890719907987540) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 7748434233061047418900) (lf 119311307415701) (lf 119311307415701)) (lf 139105067032763)) (node (node (lf 120958896734348) (lf 9297933719155262193694) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548349) (lf 1157532867380150308) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 137449960325156) (lf 138003407855771) (lf 138003407855771)) (lf 3514795)) (node (node (lf 129204361732267) (lf 9372026945722454507560) (lf 129204361732267) (lf 129204361732267)) (node (lf 1026937276964864197) (lf 6051162634893771505672) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990891) (lf 134154512400466) (lf 1990891) (lf 1990891)) (lf 3440961))) (node (node (node (lf 9740205152083120300036) (lf 7822230214356251344912) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 133602945179827) (lf 9371900852629469298742) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436416017) (lf 8707538820807587446798) (lf 5436416017) (lf 5436416017)) (lf 1675407239156768852)) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 9127862280) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 945847191279910934) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792889672121417788)) (node (node (lf 999886538786652302) (lf 7896107270340352737310) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2072765) (lf 141304022745210) (lf 2072765) (lf 2072765)) (node (lf 14832853197) (lf 13154697284) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 90671650296583557193433100) (lf 8855392013067104190508) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 50033081294923) (lf 84671522357256) (lf 50033081294923) (lf 50033081294923)) (lf 16174882985) (lf 3342667))) (node (node (node (lf 11611021453) (lf 7526983234382605828120) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025198314593222676) (lf 8855419042361449857082) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505596499) (lf 97866064740366) (lf 185823505596499) (lf 185823505596499)) (lf 135805995245751)) (node (node (lf 963870386419859607) (lf 7600977376260437671960) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 33539064487963) (lf 9529729038) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 909818394529316890) (lf 8120901705) (lf 8120901705)) (lf 14093889002893577273406)) (node (node (lf 125906229502117) (lf 7895990182247599030312) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 141303754407986) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 97867943788586) (lf 6375989279) (lf 6375989279)) (lf 3490079)) (node (node (lf 130303739076749) (lf 7600959373956556062766) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 7748515291257270468616) (lf 59928551710789) (lf 59928551710789)) (lf 68727060930637) (lf 3375457))) (node (node (node (lf 13892722831) (lf 7600815246673852039192) (lf 13892722831) (lf 13892722831)) (node (lf 6936804533563976614036) (lf 9371909871923351961676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045637) (lf 1108019658282139662) (lf 64327672045637) (lf 64327672045637)) (lf 16712114393)) (node (node (lf 1270064576834289691) (lf 9372062965723380514840) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001394393259) (lf 141298385469462) (lf 138001394393259) (lf 138001394393259)) (node (lf 50033349713947) (lf 909818395200405540) (lf 50033349713947) (lf 50033349713947)) (lf 2105585)) (node (node (lf 92919941079177) (lf 7822257249148155150376) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105535) (lf 2105590) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 1107996570953531442) (lf 761937) (lf 761937)) (lf 3457325)) (node (node (lf 105015105904783) (lf 9372080992216517935150) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 7231862344203410636812) (lf 130306155323589) (lf 130306155323589)) (lf 9298240007368015970476) (lf 3482023))))) (node (node (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 855780697969049742) (lf 9371783757939645825076) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8117504253868195217548) (lf 882796795825520652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 925743)) (node (node (lf 113811198828687) (lf 9150341748868272947224) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424645268) (lf 9372062994310682837068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 7231862348601457147924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69827377979483)) (node (node (lf 119859250970779) (lf 6715371534432717832222) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001528610987) (lf 141303754178582) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357895706) (lf 9002776810074652622884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227907)) (node (node (lf 11879653541) (lf 7822320299542938452008) (lf 11879653541) (lf 11879653541)) (node (lf 2105529) (lf 1157554860700041298) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 115461874925636) (lf 1827025) (lf 1827025)) (lf 3277107))) (node (node (node (lf 91269532598408) (lf 3416479) (lf 91269532598408) (lf 91269532598408)) (node (lf 11879686289) (lf 9372062981116543303732) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 137448349712396) (lf 999913480378728590) (lf 999913480378728590)) (lf 16846348531)) (node (node (lf 1220629) (lf 9371729699350954491928) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9372062999808240975958) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 111060607123476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372081034555501134042)) (node (node (lf 52228882882575) (lf 7600869293167915466782) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107765) (lf 141303754293284) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029609626) (lf 11409866794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178765)) (node (node (lf 128655344107691) (lf 6862999537914772619308) (lf 128655344107691) (lf 128655344107691)) (node (lf 1646665) (lf 6051171642093026263048) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 137454792163436) (lf 1876133) (lf 1876133)) (lf 3227973))) (node (node (node (lf 13490135177) (lf 9371873810140984098832) (lf 13490135177) (lf 13490135177)) (node (lf 133053390700723) (lf 7822320309438543102010) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 1107970180258152462) (lf 14027448465) (lf 14027448465)) (lf 136905641320629)) (node (node (lf 1252030385236410391) (lf 9371765728147973521432) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639145) (lf 1157515273583230988) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101266) (lf 115458787917846) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 139105067180221)) (node (node (lf 270361) (lf 8043708244528061857822) (lf 270361) (lf 270361)) (node (lf 4228309023) (lf 1157540564364312618) (lf 4228309023) (lf 4228309023)) (node (lf 1810645) (lf 2015398) (lf 1810645) (lf 1810645)) (lf 3211543)) (node (node (lf 103915460059301) (lf 9298239971626505338924) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509478091) (lf 9224065665972369047560) (lf 129206509478091) (lf 129206509478091)) (lf 136354744303784) (lf 3227987))) (node (node (node (lf 1171471) (lf 8855148807692109463576) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 9298276008120105762874) (lf 103915996995733) (lf 103915996995733)) (node (lf 133055538430163) (lf 107761669537806) (lf 133055538430163) (lf 133055538430163)) (lf 1144050661371592886)) (node (node (lf 84122774184073) (lf 9150512885654113337368) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 1157559254183215118) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384921) (lf 97866870046746) (lf 14564384921) (lf 14564384921)) (lf 1153061709118619838)) (node (node (lf 125356406571173) (lf 7896017203845363302440) (lf 125356406571173) (lf 125356406571173)) (node (lf 516157) (lf 141303754555460) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 134151828045866) (lf 14967038159) (lf 14967038159)) (lf 3326245)) (node (node (lf 8707709976289488486540) (lf 9371864819434403758126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 16509894664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1639378441600868396) (lf 3514795)))) (node (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 3288719377) (lf 7822338320538517733428) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 1098969577939697676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1040463)) (node (node (lf 26939175854089) (lf 7379472332187444281368) (lf 26939175854089) (lf 26939175854089)) (node (lf 1396149973103861782) (lf 9298140911126400680014) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 121510330785989) (lf 882796796362391572) (lf 121510330785989) (lf 121510330785989)) (lf 1702429936701104218)) (node (node (lf 12684845197) (lf 7600815249972386922526) (lf 12684845197) (lf 12684845197)) (node (lf 138001260044443) (lf 17248239642) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733373595) (lf 1107983375874277412) (lf 121510733373595) (lf 121510733373595)) (lf 3293443)) (node (node (lf 1400875) (lf 9298059825442386935848) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 1157559260491448428) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 137452107808836) (lf 2105565) (lf 2105565)) (lf 3424565))) (node (node (node (lf 40133315338245) (lf 3383707) (lf 40133315338245) (lf 40133315338245)) (node (lf 16174686353) (lf 7822320307239519846454) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 81373390077966) (lf 5436465225) (lf 5436465225)) (lf 16846315699)) (node (node (lf 10182981059645284720644) (lf 7822230218754297856024) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7010591510958326464662) (lf 9372063002007264231514) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 16509992980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298289549712696230074)) (node (node (lf 86441664369572614550765582) (lf 7379535385880762466334) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548475) (lf 1359905) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 1098971778707783722) (lf 6241869909) (lf 6241869909)) (lf 3211535)) (node (node (lf 33538124898341) (lf 9371783753541599313964) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399365) (lf 6051198663690790535176) (lf 14027399365) (lf 14027399365)) (lf 16443547845) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 6198817661073102192664) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412517) (lf 8855355991966666555450) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 7453223274187839537166) (lf 16174948553) (lf 16174948553)) (lf 9298276040563618513108)) (node (node (lf 118208171548823) (lf 7600959361861928157208) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 1157540562351046668) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951382) (lf 137449020801046) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872513900345131196)) (node (node (lf 29140078338053) (lf 9372026940224896368670) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341855) (lf 1157562554597195818) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1126010968658100298) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 130304812884139) (lf 7379508373079091216430) (lf 130304812884139) (lf 130304812884139)) (node (lf 119860593524939) (lf 882796795557085192) (lf 119860593524939) (lf 119860593524939)) (lf 15906726091) (lf 3391829))) (node (node (node (lf 43433863667727) (lf 6346436649659320827928) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 9150548940839411433544) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369429) (lf 134149948997646) (lf 48933972369429) (lf 48933972369429)) (lf 13872528070710125068344)) (node (node (lf 972878684850667656) (lf 9298113859841822457880) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 67623924883483) (lf 1157522970701611028) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885001) (lf 129752707727386) (lf 16711885001) (lf 16711885001)) (lf 1056895)) (node (node (lf 12282355879) (lf 7822239234749645635624) (lf 12282355879) (lf 12282355879)) (node (lf 499761) (lf 17248632906) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 7748515314347014651954) (lf 14966972575) (lf 14966972575)) (lf 3244331)) (node (node (lf 34637770743823) (lf 9371873826633658515502) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082829) (lf 6051198665889813790732) (lf 114912724082829) (lf 114912724082829)) (lf 139104127639757) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 3288670225) (lf 9371873829932193398836) (lf 3288670225) (lf 3288670225)) (node (lf 6375989323) (lf 1107983374263664652) (lf 6375989323) (lf 6375989323)) (lf 1974385)) (node (node (lf 82209907429036952849055752) (lf 7379481339386699038744) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 9372062995410194464846) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 93468420816916) (lf 117112149942421) (lf 117112149942421)) (lf 1702429936633724986)) (node (node (lf 120956615032972) (lf 9150341752166807830558) (lf 120956615032972) (lf 120956615032972)) (node (lf 9224227824150619963546) (lf 141303754211354) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 129753378816036) (lf 122610245001371) (lf 122610245001371)) (lf 3416479)) (node (node (lf 163831125213227) (lf 7896161319033439420456) (lf 163831125213227) (lf 163831125213227)) (node (lf 117111747322053) (lf 1157562559563251828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153043565163249872) (lf 16510435402) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 7600743184681767469072) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171789875) (lf 9371846809433940754486) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 9224038647673139658766) (lf 7583965261) (lf 7583965261)) (lf 68727597867061)) (node (node (lf 117110136316053) (lf 7379517368183718068248) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 141303082745889) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 84672461881366) (lf 52232641470487) (lf 52232641470487)) (lf 68727329235005)) (node (node (lf 122608365592731) (lf 7527172388865490616350) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091061) (lf 141303083221100) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1062947379735265330) (lf 8389369941) (lf 8389369941)) (lf 3440913)) (node (node (lf 26941055082509) (lf 8855364991469339918380) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 5682272789415183171592) (lf 13490495625) (lf 13490495625)) (lf 16711983273) (lf 3244363))) (node (node (node (lf 1207006482650996740) (lf 6715326495137909162008) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 93089501971846011145191444) (lf 9298086856935755857978) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 50033618231379) (lf 6567806580245934718990) (lf 50033618231379) (lf 50033618231379)) (lf 9298262528114529304756)) (node (node (lf 12282224791) (lf 8855337958876459368472) (lf 12282224791) (lf 12282224791)) (node (lf 16711622809) (lf 1157506477624295438) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 765703206453198874) (lf 8120901719) (lf 8120901719)) (lf 2089087)) (node (node (lf 99517413531813) (lf 6715398561528040243240) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1157540564901183538) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 1099008062591500396) (lf 6376087583) (lf 6376087583)) (lf 3277083)) (node (node (lf 130304007577741) (lf 9297996778346138517550) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 97865662087176) (lf 1679437) (lf 1679437)) (lf 15772246187) (lf 3391835))) (node (node (node (lf 1216014783430770703) (lf 6862945483724127797272) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103915996881045) (lf 9298086866831360507980) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 1107996568537612302) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554745)) (node (node (lf 155035032076315) (lf 9371909843336049639448) (lf 155035032076315) (lf 155035032076315)) (node (lf 103916399648923) (lf 1157559254585868308) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278171) (lf 1108019659087446042) (lf 51133398278171) (lf 51133398278171)) (lf 2105599)) (node (node (lf 1333096279248805896) (lf 9371765736944066543656) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1564861) (lf 16375619700) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 134152364916786) (lf 778329) (lf 778329)) (lf 3375405)) (node (node (lf 97318524510351) (lf 9371927869829187059758) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629963) (lf 82472767504396) (lf 130306960629963) (lf 130306960629963)) (lf 9298240007368016167116) (lf 3408241)))) (node (node (node (node (lf 1368201) (lf 3277179) (lf 1368201) (lf 1368201)) (node (lf 11879702697) (lf 9371909858729212428340) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 115458116829196) (lf 122609439694991) (lf 122609439694991)) (lf 16577896691)) (node (node (lf 936828446616682632) (lf 7895990173451506008088) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802505322675) (lf 9298239993616737894484) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 9002812830075578630164) (lf 134704738771093) (lf 134704738771093)) (lf 140204578791643)) (node (node (lf 1302559) (lf 9371720695450234617886) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 17248321572) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 9224281854147646013476) (lf 138003407790235) (lf 138003407790235)) (lf 3547567)) (node (node (lf 129205167038635) (lf 9372062974519473537064) (lf 129205167038635) (lf 129205167038635)) (node (lf 116561924391109) (lf 7231754255613330292744) (lf 116561924391109) (lf 116561924391109)) (node (lf 16242262244) (lf 16510500946) (lf 16242262244) (lf 16242262244)) (lf 3473729))) (node (node (node (lf 9740205152083657170948) (lf 9371756716550672252944) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 102266796671155) (lf 9371927874227233570870) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 1107967981234864142) (lf 7583965201) (lf 7583965201)) (lf 1675407239156768820)) (node (node (lf 30238650343447) (lf 7896026202248525037592) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639541) (lf 17248092168) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 93468555034646) (lf 135804653068499) (lf 135804653068499)) (lf 114852675792886373586534460)) (node (node (lf 999903581552459926) (lf 8043681222930297585694) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 1157522972178006058) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 13557350474) (lf 16980353243) (lf 16980353243)) (lf 3227925)) (node (node (lf 90673421238059478307602444) (lf 9371900847131911159852) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181424653697099) (lf 7453178234893030866952) (lf 181424653697099) (lf 181424653697099)) (lf 16711753897) (lf 3391821))) (node (node (node (lf 13758505101) (lf 7600770210677578252312) (lf 13758505101) (lf 13758505101)) (node (lf 101716973740197) (lf 9298140900131284402234) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953392339) (lf 7453286324582622838798) (lf 120410953392339) (lf 120410953392339)) (lf 140204310192311)) (node (node (lf 1253401) (lf 9371864807339775852568) (lf 1253401) (lf 1253401)) (node (lf 67624059232307) (lf 9530515470) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 945847191548346394) (lf 8120901657) (lf 8120901657)) (lf 140204578889951)) (node (node (lf 98967590600869) (lf 6715425583125804515368) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819226783) (lf 1157562555134066738) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 107763548586026) (lf 14967070935) (lf 14967070935)) (lf 3178789)) (node (node (lf 130304812884109) (lf 7822320302841473335342) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 111059801817096) (lf 42336231399437) (lf 42336231399437)) (lf 68727060930605) (lf 3408225))) (node (node (node (lf 113811198713999) (lf 7822176175558769311768) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759972) (lf 8855419052257054507084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 1126035156303298574) (lf 64327135043605) (lf 64327135043605)) (lf 16712114361)) (node (node (lf 12550660251) (lf 9372080980121890029592) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 17248206870) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072694811) (lf 945847192219435044) (lf 67626072694811) (lf 67626072694811)) (lf 3162371)) (node (node (lf 11342766245) (lf 7896044225443127574568) (lf 11342766245) (lf 11342766245)) (node (lf 1548473) (lf 16778215457) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 9002956961756329164850) (lf 729169) (lf 729169)) (lf 3506477)) (node (node (lf 7010555477762724118670) (lf 7379517383576880857140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 90169349013516) (lf 114912724033677) (lf 114912724033677)) (lf 9298226494919463764140) (lf 3506545))))) (node (node (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 7822320306140008218676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 11141218316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523751503)) (node (node (lf 927837191354318991) (lf 9297915701458217795608) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1499191) (lf 9372081008709192351820) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 90169885884436) (lf 119311307530437) (lf 119311307530437)) (lf 69827377979451)) (node (node (lf 10403094669) (lf 6862945487022662680606) (lf 10403094669) (lf 10403094669)) (node (lf 102816351084699) (lf 1157515274522755098) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 1107978977827700772) (lf 121510733439179) (lf 121510733439179)) (lf 3252619)) (node (node (lf 12416524453) (lf 7896107275837910876200) (lf 12416524453) (lf 12416524453)) (node (lf 2105521) (lf 1157559258746617938) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 129755526299716) (lf 2105567) (lf 2105567)) (lf 3309875))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 7379535399074901999670) (lf 16174686381) (lf 16174686381)) (node (lf 122059751022734) (lf 6051198666989325418510) (lf 122059751022734) (lf 122059751022734)) (lf 16577880275)) (node (node (lf 46732801155093) (lf 6715425574329711493144) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 9372081014206750490710) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 115458653700116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9372081034555501134010)) (node (node (lf 86441664234464075638292494) (lf 7822230222052832739358) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8389107757) (lf 1157562554194542628) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 909820594357878826) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244301)) (node (node (lf 128655344124075) (lf 9371765739143089799212) (lf 128655344124075) (lf 128655344124075)) (node (lf 48933166948361) (lf 7231763262812585050120) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 16510779508) (lf 16443613413) (lf 16443613413)) (lf 3260741))) (node (node (node (lf 13490266249) (lf 9371900831738748370960) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 7896107285733515526202) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 9224065669270903930894) (lf 14027432137) (lf 14027432137)) (lf 136905641074869)) (node (node (lf 1252047977422454807) (lf 7379535382582227583000) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 9395511308) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176150) (lf 129752439291926) (lf 999917878962176150) (lf 999917878962176150)) (lf 139104664527069)) (node (node (lf 270353) (lf 9298086841542593069086) (lf 270353) (lf 270353)) (node (lf 8523341879) (lf 1157554858015686698) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 16778575994) (lf 16980353229) (lf 16980353229)) (lf 3227927)) (node (node (lf 95119232770189) (lf 9372026947921477763116) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 747687707224080392) (lf 129207314784459) (lf 129207314784459)) (lf 136355549610152) (lf 3277139))) (node (node (node (lf 25840603766799) (lf 9150296712871999160344) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460787) (lf 9372062984415078187066) (lf 134702859460787) (lf 134702859460787)) (node (lf 133055538446547) (lf 111060204470286) (lf 133055538446547) (lf 133055538446547)) (lf 1144050111280234678)) (node (node (lf 828746454143238280) (lf 9298086838244058185752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 32439015923739) (lf 1157562552718147598) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 107762474844186) (lf 14564368585) (lf 14564368585)) (lf 1153061709118423230)) (node (node (lf 100617059377319) (lf 8043591156435308150824) (lf 100617059377319) (lf 100617059377319)) (node (lf 516153) (lf 1157562556342026308) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 16510173226) (lf 17114587351) (lf 17114587351)) (lf 3424553)) (node (node (lf 8707709974640019669132) (lf 8043708253324154880046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 137448081276936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1639371844329504812) (lf 3539297)))) (node (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 3288703017) (lf 9298077846437966217268) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 135251071434764) (lf 1695823) (lf 1695823)) (lf 1040431)) (node (node (lf 44531361898505) (lf 6641611576436974796824) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 9371927887421373104206) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206611) (lf 11141283860) (lf 134705007206611) (lf 134705007206611)) (lf 1702429936701104186)) (node (node (lf 14832328845) (lf 7822176178857304195102) (lf 14832328845) (lf 14832328845)) (node (lf 7010609527555859234970) (lf 1157536165243994138) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245066955) (lf 107763145932836) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 32438747504683) (lf 9371864816135868874792) (lf 32438747504683) (lf 32438747504683)) (node (lf 1459208065542299652) (lf 141303754883180) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 115462277578826) (lf 1777873) (lf 1777873)) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 7896107283534492270646) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 7748299121773691174926) (lf 7583965263) (lf 7583965263)) (lf 16309182643)) (node (node (lf 1243039680132456452) (lf 7896017195049270280216) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 9076653869361651925142) (lf 9298276037806919712880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 137448886583316) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9372076526007534436538)) (node (node (lf 87421577519247) (lf 8855274911780210950174) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 1360001) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1125993376472055850) (lf 6241869901) (lf 6241869901)) (lf 3244303)) (node (node (lf 24741897609229) (lf 7600977387255553949740) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (lf 16443547813) (lf 3457353))) (node (node (node (lf 900812294652559497) (lf 6346391613663047041048) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 64324987412501) (lf 9371864826031473524794) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 8707601871202370748430) (lf 14027399313) (lf 14027399313)) (lf 9298276040563618513076)) (node (node (lf 12282175639) (lf 7822320290746845429784) (lf 12282175639) (lf 12282175639)) (node (lf 16711622837) (lf 1157554856002420748) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 7231862351899992031258) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124)) (node (node (lf 1315075283132653572) (lf 9372062969021915398174) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12819325111) (lf 11945787425) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 1062964971921309778) (lf 6376087639) (lf 6376087639)) (lf 3490073)) (node (node (lf 130303739125901) (lf 9371765740242601426990) (lf 130303739125901) (lf 130303739125901)) (node (lf 128656686547147) (lf 11141185544) (lf 128656686547147) (lf 128656686547147)) (lf 15906726059) (lf 3424597))) (node (node (node (lf 1215997190170869775) (lf 6420223625954293252120) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 101716973625493) (lf 9372026963314640552008) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995625029) (lf 16509943822) (lf 51132995625029) (lf 51132995625029)) (lf 1693423836756377656)) (node (node (lf 972878684850651272) (lf 9371900836136794882072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558541550665754) (lf 1157532866306408468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 134150754304026) (lf 14564270233) (lf 14564270233)) (lf 1056893)) (node (node (lf 100067236446375) (lf 7896026211044618059816) (lf 100067236446375) (lf 100067236446375)) (node (lf 1056829) (lf 17248698450) (lf 1056829) (lf 1056829)) (node (lf 17114587295) (lf 111062620389426) (lf 17114587295) (lf 17114587295)) (lf 3260715)) (node (node (lf 4228243499) (lf 9298113871936450363438) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849541) (lf 7231790286609372577804) (lf 121509793849541) (lf 121509793849541)) (lf 130307900154029) (lf 3342701)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 8855392017465150701620) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534031) (lf 107761535320076) (lf 52232104534031) (lf 52232104534031)) (lf 13577380161132188794928)) (node (node (lf 97316511015053) (lf 7527055291976643887128) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669463) (lf 9372081009808703979598) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 7231925398996240449556) (lf 134704470319253) (lf 134704470319253)) (lf 139105067229371)) (node (node (lf 120958896783508) (lf 6420241643651337650206) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224218816401005428890) (lf 1157562553523453978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407855819) (lf 134151425392676) (lf 138003407855819) (lf 138003407855819)) (lf 3449251)) (node (node (lf 163831125229611) (lf 8043744278822639026216) (lf 163831125229611) (lf 163831125229611)) (node (lf 125907840344261) (lf 141304023400570) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 137452510462026) (lf 1925349) (lf 1925349)) (lf 3375425))) (node (node (node (lf 9740061028098951421956) (lf 7822104113566684741648) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 168229171806259) (lf 9371864823832450269238) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 82472901722126) (lf 5436448785) (lf 5436448785)) (lf 66528305913909)) (node (node (lf 14295670933) (lf 7527091320773662916632) (lf 14295670933) (lf 14295670933)) (node (lf 3825655849) (lf 141298385354760) (lf 3825655849) (lf 3825655849)) (node (lf 1540282755513507862) (lf 90170020102166) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 114852675792889672658419772)) (node (node (lf 122608365592719) (lf 7600959365160463040542) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548461) (lf 141303620092020) (lf 1548461) (lf 1548461)) (node (lf 8389369933) (lf 1098976176754294834) (lf 8389369933) (lf 8389369933)) (lf 3457297)) (node (node (lf 33538124849165) (lf 9298086849239174463532) (lf 33538124849165) (lf 33538124849165)) (node (lf 972891882211803272) (lf 6567716504954852261896) (lf 972891882211803272) (lf 972891882211803272)) (lf 15369576617) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 6862900447727854010392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593337380) (lf 9371873833230728282170) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 185823237144659) (lf 93468018163726) (lf 185823237144659) (lf 185823237144659)) (lf 9298276040562678857908)) (node (node (lf 118209782210711) (lf 9150485864056349065240) (lf 118209782210711) (lf 118209782210711)) (node (lf 9150418326558640242840) (lf 1157507577135939598) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901717) (lf 801732003472228378) (lf 8120901717) (lf 8120901717)) (lf 8523833439)) (node (node (lf 125905692598437) (lf 7379481348182792060968) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 1157554858552557618) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 135256306139252) (lf 6376054863) (lf 6376054863)) (lf 3293467)) (node (node (lf 103915460010125) (lf 9371783754641110941742) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 7748434226463977652232) (lf 44535388921925) (lf 44535388921925)) (lf 1126029664986939562) (lf 3490139))) (node (node (node (lf 10671497359) (lf 7379454317788934766616) (lf 10671497359) (lf 10671497359)) (node (lf 134702859460773) (lf 9371873843126332932172) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 9002956941965119864846) (lf 64327135158293) (lf 64327135158293)) (lf 16712130777)) (node (node (lf 155037179559963) (lf 9298140881439586730008) (lf 155037179559963) (lf 155037179559963)) (node (lf 138001394393267) (lf 141303754162196) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195859) (lf 882796797436133412) (lf 67626341195859) (lf 67626341195859)) (lf 2105597)) (node (node (lf 97318121824421) (lf 7379535391378320605224) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564857) (lf 17248977012) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 16510238770) (lf 778321) (lf 778321)) (lf 3391789)) (node (node (lf 105015105904807) (lf 9298239972726016966702) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793849485) (lf 84671790792716) (lf 121509793849485) (lf 121509793849485)) (lf 9298240007368016167084) (lf 3441009)))) (node (node (node (node (lf 1237135) (lf 3309947) (lf 1237135) (lf 1237135)) (node (lf 11879702673) (lf 9371927873127721943092) (lf 11879702673) (lf 11879702673)) (node (lf 122059751022794) (lf 129751768203276) (lf 122059751022794) (lf 122059751022794)) (lf 16846332147)) (node (node (lf 936845489248256140) (lf 8043564126041450856472) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 100617327796375) (lf 9372026969911710318676) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 107762072190996) (lf 134705007206597) (lf 134705007206597)) (lf 140204578791611)) (node (node (lf 17044242358287) (lf 7379481342685233922078) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094124077) (lf 1157540563961659428) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 9224317882944665042980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 129205167055019) (lf 7600842279266732589100) (lf 129205167055019) (lf 129205167055019)) (node (lf 125358017413317) (lf 76974940848136) (lf 125358017413317) (lf 125358017413317)) (node (lf 1941733) (lf 137453047332946) (lf 1941733) (lf 1941733)) (lf 3506497))) (node (node (node (lf 11342585993) (lf 9371765723749927010320) (lf 11342585993) (lf 11342585993)) (node (lf 1089973376620331187) (lf 9372026953419035902006) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 6272586617472006963214) (lf 14027448525) (lf 14027448525)) (lf 1675405039931916340)) (node (node (lf 47830836387863) (lf 8043600154838469885976) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 1157554855733985288) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 97866601611286) (lf 122609976631447) (lf 122609976631447)) (lf 139105067245805)) (node (node (lf 999903581552459918) (lf 9150485867354883948574) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341815) (lf 11408850977) (lf 4228341815) (lf 4228341815)) (node (lf 1810651) (lf 14094221394) (lf 1810651) (lf 1810651)) (lf 3277077)) (node (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 181425459003467) (lf 7748326140072920563720) (lf 181425459003467) (lf 181425459003467)) (lf 136355549839560) (lf 3457357))) (node (node (node (lf 112711552868493) (lf 7822131139562495524888) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 9150666026733141884986) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605361377491) (lf 8707664921597154050062) (lf 133605361377491) (lf 133605361377491)) (lf 1144050661371822294)) (node (node (lf 13745439023113) (lf 7822347312344609701912) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115755) (lf 17248141326) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 1098969578879221786) (lf 14564384981) (lf 14564384981)) (lf 140204578889919)) (node (node (lf 1026919682631073957) (lf 7379508369780556333096) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325167) (lf 17248583748) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 111062083518506) (lf 14967070927) (lf 14967070927)) (lf 3227941)) (node (node (lf 6936768500368374268044) (lf 7896107279136445759534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 115457848393736) (lf 59928551710733) (lf 59928551710733)) (lf 62129722466349) (lf 3440993))) (node (node (node (lf 11745353871) (lf 7895963151853741735960) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 9298140910026889052236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 82473304375316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641107641)) (node (node (lf 14698143899) (lf 6346436652957855711262) (lf 14698143899) (lf 14698143899)) (node (lf 105015911276699) (lf 1157536164975558678) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072629275) (lf 1098969579550310436) (lf 67626072629275) (lf 67626072629275)) (lf 3187075)) (node (node (lf 11879653543) (lf 8043618178033072422952) (lf 11879653543) (lf 11879653543)) (node (lf 1548465) (lf 16778272890) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1108000969000108082) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162419)) (node (node (lf 855780697969082534) (lf 7822239241346715402292) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 121509793800333) (lf 9002749775282748817420) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007367613317292) (lf 3178869))))) (node (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 7896107282434980642868) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 909818393589792780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523751471)) (node (node (lf 1187857) (lf 9371702677753190219800) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 8855419053356566134862) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771155) (lf 9002749779680795328532) (lf 134704738771155) (lf 134704738771155)) (lf 68727731871803)) (node (node (lf 12684845205) (lf 7379454321087469649950) (lf 12684845205) (lf 12684845205)) (node (lf 138001260109995) (lf 1157518573057687578) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139091) (lf 9224137738959569895460) (lf 138003542139091) (lf 138003542139091)) (lf 3260675)) (node (node (lf 11342749833) (lf 8043681228427855724584) (lf 11342749833) (lf 11342749833)) (node (lf 1153025970829459632) (lf 141303754670162) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1810649) (lf 134153572876356) (lf 1810649) (lf 1810649)) (lf 3326259))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879653521) (lf 9297996782744185028662) (lf 11879653521) (lf 11879653521)) (node (lf 122059683872910) (lf 6567707501054132387854) (lf 122059683872910) (lf 122059683872910)) (lf 16577880243)) (node (node (lf 1243022086067363844) (lf 7379508360984463310872) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 135802505322647) (lf 9298239996915272777818) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834406036) (lf 129752305074196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372081034555501002938)) (node (node (lf 86441664369572614550798358) (lf 7822239229252087496734) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107381) (lf 141298654036010) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 945849391376908330) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293453)) (node (node (lf 1417261) (lf 8855274919476792344620) (lf 1417261) (lf 1417261)) (node (lf 1477229061658451976) (lf 78074452492296) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15906676933) (lf 137455329034356) (lf 15906676933) (lf 15906676933)) (lf 3293509))) (node (node (node (lf 110511187435657) (lf 9372026932528314974224) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638579237) (lf 8043681238323460374586) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 7231862345302922264590) (lf 16174948557) (lf 16174948557)) (lf 139104664330421)) (node (node (lf 1252047979033067543) (lf 7600896311467144855576) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 9396297740) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068054) (lf 134150485868566) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139104664527037)) (node (node (lf 1351717) (lf 8855419026968287068190) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 1157559256062263338) (lf 4228243487) (lf 4228243487)) (node (lf 1810637) (lf 945866983562952778) (lf 1810637) (lf 1810637)) (lf 3277079)) (node (node (lf 130303739125925) (lf 9372062976718496792620) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314800843) (lf 7231862342004387381256) (lf 129207314800843) (lf 129207314800843)) (lf 1117024664285675688) (lf 3293523))) (node (node (node (lf 43432789811215) (lf 9297870665461944008728) (lf 43432789811215) (lf 43432789811215)) (node (lf 99517816152213) (lf 9371864833728054919240) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 115458251046926) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 972861642219094152) (lf 9371873814539030609944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 67623924949035) (lf 1157515274120101908) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885013) (lf 111061009776666) (lf 16711885013) (lf 16711885013)) (lf 1153061708849987774)) (node (node (lf 11745435815) (lf 7379517376979811090472) (lf 11745435815) (lf 11745435815)) (node (lf 516145) (lf 13556596769) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 137450362978346) (lf 14967038111) (lf 14967038111)) (lf 3162411)) (node (node (lf 8707709976289488437388) (lf 8855364992568851546158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 6051171644292049518604) (lf 114912724082885) (lf 114912724082885)) (lf 1639378441399271468) (lf 3178861)))) (node (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 3288702993) (lf 9371864822732938641460) (lf 3288702993) (lf 3288702993)) (node (lf 5436465227) (lf 93467883945996) (lf 5436465227) (lf 5436465227)) (lf 647215)) (node (node (lf 82208726765350394861289480) (lf 6715398552731947221016) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802102669491) (lf 9298239990318203011150) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785941) (lf 1098969578476568596) (lf 121510330785941) (lf 121510330785941)) (lf 13946306041455445753914)) (node (node (lf 12684796045) (lf 7895963155152276619294) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029098) (lf 1157554856941944858) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 111061680865316) (lf 122610245066907) (lf 122610245066907)) (lf 3326211)) (node (node (lf 1342104577880981547) (lf 7822347321140702724136) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1459212463588810756) (lf 1157562559026380908) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 129755928952906) (lf 2105561) (lf 2105561)) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 5829855753602429288464) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 8043681236124437119030) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 9002677718788222386190) (lf 5436465169) (lf 5436465169)) (lf 2007157)) (node (node (lf 12147957909) (lf 9297969744653746339864) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 9372063014101892137072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 9002920916466635718676) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 105014032031887) (lf 9297996769550045495326) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058221) (lf 2105510) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 11946737714) (lf 8389369947) (lf 8389369947)) (lf 3293455)) (node (node (lf 59926403964965) (lf 8043699245025388494892) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 81372987424776) (lf 14564270277) (lf 14564270277)) (lf 15369543845) (lf 3162443))) (node (node (node (lf 1155085) (lf 6420178589958019465240) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 8043708259921224646714) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 9002749776382260445198) (lf 16174948497) (lf 16174948497)) (lf 9298276040563618382004)) (node (node (lf 14429659287) (lf 7896107267041817853976) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 1157559254048997388) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 90170288537626) (lf 5973401685) (lf 5973401685)) (lf 9445872513899808129212)) (node (node (lf 1315079681179164676) (lf 7379472340983537303592) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 12819325103) (lf 11946434610) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 135254024437842) (lf 6376087631) (lf 6376087631)) (lf 3195163)) (node (node (lf 97318390243469) (lf 7600896323561772761134) (lf 97318390243469) (lf 97318390243469)) (node (lf 128657491853515) (lf 1098969577671262216) (lf 128657491853515) (lf 128657491853515)) (lf 16846250187) (lf 3359063))) (node (node (node (lf 1216014782356914191) (lf 6641584554839210524696) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 134702591025317) (lf 9372062992111659581512) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995624981) (lf 137448483930126) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710125068344)) (node (node (lf 1269787) (lf 8043744270026546003992) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1157540562887917588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 16510042138) (lf 16711884953) (lf 16711884953)) (lf 1056889)) (node (node (lf 1384489) (lf 8043600163634562908200) (lf 1384489) (lf 1384489)) (node (lf 401441) (lf 17248911468) (lf 401441) (lf 401441)) (node (lf 9371950412022486253726) (lf 115460666966066) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309867)) (node (node (lf 3154468879) (lf 8855419035764380090414) (lf 3154468879) (lf 3154468879)) (node (lf 130305886871749) (lf 81373255860236) (lf 130305886871749) (lf 130305886871749)) (lf 132507057627309) (lf 3285391)))) (node (node (node (node (lf 1171593) (lf 3219847) (lf 1171593) (lf 1171593)) (node (lf 7583703057) (lf 9298113875234985246772) (lf 7583703057) (lf 7583703057)) (node (lf 5302214671) (lf 1107993269868462092) (lf 5302214671) (lf 5302214671)) (lf 16175177905)) (node (node (lf 114908697059469) (lf 7600842268271616311320) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 9371909876321398472788) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771141) (lf 97866467393556) (lf 134704738771141) (lf 134704738771141)) (lf 139105067163867)) (node (node (lf 120958896783500) (lf 7379472335485979164702) (lf 120958896783500) (lf 120958896783500)) (node (lf 9224227823600260169882) (lf 141298385584164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 16510124068) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 102816082665643) (lf 9150548923247225389096) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377247941) (lf 5460866824533992112136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 129756465823826) (lf 1990885) (lf 1990885)) (lf 3408193))) (node (node (node (lf 9740205143287027277828) (lf 7822176171160722800656) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816619602099) (lf 9371873831031705026614) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965257) (lf 7453160223793056235534) (lf 7583965257) (lf 7583965257)) (lf 68727329169461)) (node (node (lf 116560313385109) (lf 7600878297068635340824) (lf 116560313385109) (lf 116560313385109)) (node (lf 8120639543) (lf 9127075848) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 11141300246) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792889672658288700)) (node (node (lf 855771350710796430) (lf 7822320294045380313118) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 17248993446) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 135251876954162) (lf 14832853205) (lf 14832853205)) (lf 3490065)) (node (node (lf 59926403915789) (lf 9371873825534146887724) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 82472499068936) (lf 1663051) (lf 1663051)) (lf 16712081609) (lf 3293515))) (node (node (node (lf 1207006484530044932) (lf 7379409281792660979736) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93091568025198314593337364) (lf 9371900854828492554298) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 185823505580115) (lf 9224137726864941989902) (lf 185823505580115) (lf 185823505580115)) (lf 136905775538391)) (node (node (lf 14429905047) (lf 9371846792941266337816) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 141298385403918) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 11141333018) (lf 5973385241) (lf 5973385241)) (lf 8523833407)) (node (node (lf 125906229469349) (lf 7600842277067709333544) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 1157559256599134258) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1126034058402283636) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 130304812884133) (lf 7527172397661583638574) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688581) (lf 107761266884616) (lf 51132458688581) (lf 51132458688581)) (lf 1941613) (lf 3318163))) (node (node (node (lf 11745239183) (lf 7527028270378879615000) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 9371900864724097204300) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 1108000966584188942) (lf 64327403610181) (lf 64327403610181)) (lf 16712130745)) (node (node (lf 155037179789339) (lf 9372026936926361485336) (lf 155037179789339) (lf 155037179789339)) (node (lf 103916399583387) (lf 1157509776696098838) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 11141414948) (lf 67626072694859) (lf 67626072694859)) (lf 2105593)) (node (node (lf 101716168335525) (lf 7600896320263237877800) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564849) (lf 2015265) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 137450899849266) (lf 761945) (lf 761945)) (lf 3440941)) (node (node (lf 96218744414351) (lf 9372026949020989390894) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 747687707492515852) (lf 130305886871693) (lf 130305886871693)) (lf 8855504637150434525356) (lf 3457393)))) (node (node (node (node (lf 1368207) (lf 3342715) (lf 1368207) (lf 1368207)) (node (lf 16174686383) (lf 9298239976024551850036) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 134149814779916) (lf 999913480378728590) (lf 999913480378728590)) (lf 16443662547)) (node (node (lf 936845489248256136) (lf 9150368770466037219352) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135801968418983) (lf 9372062998708729348180) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 9002893894868871446548) (lf 121510330671253) (lf 121510330671253)) (lf 140204578660539)) (node (node (lf 34636696870927) (lf 9297942726354516951070) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107771) (lf 1157554857613033508) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 1126035157779693604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178761)) (node (node (lf 102266259734699) (lf 8855220876281263800364) (lf 102266259734699) (lf 102266259734699)) (node (lf 125358554284229) (lf 7748263089678137262088) (lf 125358554284229) (lf 125358554284229)) (node (lf 2007269) (lf 134156257230956) (lf 2007269) (lf 2007269)) (lf 3522881))) (node (node (node (lf 13490069641) (lf 7822320286348798918672) (lf 13490069641) (lf 13490069641)) (node (lf 133053122248883) (lf 9372062982216054931510) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 6567734522651896659982) (lf 14027448521) (lf 14027448521)) (lf 1675407238955171892)) (node (node (lf 47832447000599) (lf 9150404799263056248856) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 1157559253780561928) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 107762206408726) (lf 135804116164759) (lf 135804116164759)) (lf 139105067245757)) (node (node (lf 999903581552427150) (lf 9298059819944828796958) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 11409563690) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 15839051884) (lf 14832804045) (lf 14832804045)) (lf 3293461)) (node (node (lf 97318390292621) (lf 9298140892434703007788) (lf 97318390292621) (lf 97318390292621)) (node (lf 181425459019851) (lf 8707556831907562078216) (lf 181425459019851) (lf 181425459019851)) (lf 136355549839528) (lf 3490125))) (node (node (node (lf 13758734477) (lf 7895918115857467949080) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025331) (lf 9298239979323086733370) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130461395) (lf 9002812826777043746830) (lf 119861130461395) (lf 119861130461395)) (lf 1144050661371822262)) (node (node (lf 84628054252200188107210772) (lf 7896134288639582126104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576115739) (lf 1157536164438687758) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384969) (lf 1125991176643493914) (lf 14564384969) (lf 14564384969)) (lf 140204310257855)) (node (node (lf 125355869667493) (lf 7600869298665473605672) (lf 125355869667493) (lf 125355869667493)) (node (lf 17114325151) (lf 1157540566109143108) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 115460130095146) (lf 17114587355) (lf 17114587355)) (lf 3260709)) (node (node (lf 8707709976289488486564) (lf 8043681231726390607918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 129751499767816) (lf 59928551661581) (lf 59928551661581)) (lf 68726792233005) (lf 3473761))) (node (node (node (lf 13892837519) (lf 8043537104443686584344) (lf 13892837519) (lf 13892837519)) (node (lf 9002839869819446395028) (lf 9371927886321861476428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 84672327663636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812229816)) (node (node (lf 14698373275) (lf 6420223629252828135454) (lf 14698373275) (lf 14698373275)) (node (lf 138001528610995) (lf 1157554856673509398) (lf 138001528610995) (lf 138001528610995)) (node (lf 104576584825608357357961290) (lf 93469494558756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195139)) (node (node (lf 12416524455) (lf 7527172394363048755240) (lf 12416524455) (lf 12416524455)) (node (lf 2105533) (lf 17249026170) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 1108019660698058802) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 792729753094504590) (lf 9371765743541136310324) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130305886822541) (lf 1107975677682155532) (lf 130305886822541) (lf 130305886822541)) (lf 1040497) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p34558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0048005028a022c014802b01de245c6828857109602e4031854309ca1ddc16b8b191c6601a442d843f0046164c0b4856906c12c6619d835506ba214c4348ac38dd6094a3bbc025000e000c0048005028a022c0148027005603bc08e89171a0a215c1a2884b0172018c42a80f3069a0d4c3a787010e86031401184af0b7605ec3318d16868b04740138025000e000c0048005028a02340458029005603bc48b8d0510ae212c1a283310eee04542a185470a922b0c42c8867109a0c943df4777823a009c0128007000600240028145011600a401580ef122e34141a2833110ae212c05c8063016a2174561884d0eee2c641c3477b8a6217743bd4b1982fa008a3bbc6f50dee1be4433886510c614cc192863109aa176c24181bb0f9a203c3bb4ac386620884561815300be2c645fec5b507410d160128007000600240028145011a022c0148027005603bc08e89171a0a215c4258851068a2ff47418319066a0ce442688670f7e3a1442c85471d0e217431b8c9f1906321c1ca8e88993f058c2d785ad193d3a1e1c98c83095a16b40b14e83822a0e1c2a3854904422164433884d06461efa5fec11d004e00940038003001200140a2808d011600a401580ef122e3414428885710963a0c18c83350672043c42688670f7e21647438393072a21740b1863717fa3a262dd86549d0f2fe42da81629d0b133427584e510ca217415d86350a6639ca3dfc5350bbe1dee0dd83e50ef61f8c3df4e83828a022c013811d004a001c0018009000a00a401580ef122e3414428834510ae212c05c8387044208a410d884d10c638cc19086f100d2216c7408e75022e14a42a185470a92217442c88670c6e177c0dd86bb0ef21fe44134e75822239d2740c5690c0e21a273fc7951cfb20ac4144e75887e164c720c4e5016d0d1600280070dd21bcc37a86f710d2219c43283230c660aec12c87890e261e5c1b88341068a03cc061874f102e1d0a71fc6e90de61bd437b886910ce21941a48d1d86460aec685c6331ced34160128007000600240028145011600a4013802b01de047448b80b900c604dc09c835106ae0d6c1af8e3f1c820cec1b9857f0b02160c2b085670ad6045408b8e791cf61bac129893311963414436806910f1232e44980691195341605a868906ee001c0128e75031216d42dd866308be0ed46f783a100be067c68e8e5b1a160b946824d1d9a3a13e468d4e758172009449f425386360acc11783711cea094a73dc8a300d2239a73cc88f00d222da49fc17b004524ce44680691151245e05c806301ca03ac26685810b0e163c27484ed09de04e44838937127a1bbc05789210c6a0aec0f58e730a6214cc499893f06720e1c08b833b00be245c1908e7784b20dc473ac78910461e5a739c6ef1ce3120c3e58e6f8e2639b6405866a83d7088410d89171c660c8412c87890f161c4c38a87970eee0dc40f581b89cd7115c734c0f91ccf1f0c3a8c8070ea12c6658c83869ccb16841cf4e6382c216a42d781e31806065c0b6423d85fe18ac14b823c9cc316e44314e5f8b9217ea72ec4a104f5396e17f82971cb318ac1214e578b9217da72ac5af02c52b0e110832f02a62b0c1c34e5384420cbc0a981dc9ca32c941c34e4f81d6163c1c34e4d8c46166a725c3930769392630e8e189c8f054c197827a9c5b17247164e458b92390e2ce859a9c83018c09c835b0b0215842b580eb113a01a44704e3f80c604e41a8835b0b0215ac0758e3d918e01a44484905920a0b3c42a498b95d20e1a442c8851c52262a71dc76f1c7307bc0c84b27964e0e1a71bc34d061938d6136817702c138ce48e8e29109d38c63a98e2f8fde1db26ddcdbb032538b62d3859a9c5718ac2cd4e2989da03aa713c351026d1cae39588170f61389622b8e23877a38863d987c29c3f03e434887551c3b1f5c40e4e1b83d2069270cc5d10b35385e2e9859a9c2b201c3964e1383d2383a708c5d307a1383e2e88e0e8f1f20ac3c74e0f860e0692706c49308c5382e31284648e1303e43a987090f6a0efa704c8230fe5381e3e18819900e20623e8c57d0fa220ac3ec4e058b5a166a701c6270b35347e313823e8f9f20ac3e747c788ae1c363e3863f0e1a200a658c23b0486189c3158d1f04ce32c23f3c8150fcd38063b386fd0fce179a6ffc27702c51d1e3f787469bfb1be437a86f3152a181c5474dd78c4a375a6e2cdc5077d1c0e38180008e231c443b84dfb8ede1c2e000870d0e1537e61df8dbb032937de08e80f900e61d3c6fac8170e5537ce314859a8f67201c3d94df1802a05423b1c7110ec5377e37c86f51bbd37be1f883a09bdb373c3b34deb8f421f026f4c00b00ad378637c86f51bc136c60008db102a11ce640a87389bcf18cc3188ddb8466376c22b4de58fae1f1a6f1c7ef0f8937860e385f49bbf0fbc2f94ddd88b208d46edc7c70fae1e126eccb9108e22d8a6ebc6f70de60e0c1bc865d0cbe12fc1554dd5801602b26e9c0a515e537463be8dcf902a1d6a6e6c24b04651c8e40a87229b971bdc37a84950c9537263f787829b8f0ef46e2c0010f66370e40387029b8300540a64dbf8dee1bd4134864c9b7b36d41c64dbb8ede36e63eb87b69b6f0f641de4db58f5e1e8640a87a09b67053c0008db18eb6205437d4daf802205423b5c8070ed536b632e82a1098936ae2ee85df154d) (ReplayFast.packedGroup 6 0x4241588375026e04fc2a585610ace15ac2b680fb026621d4443887f10e61bac1a0868905a20b04437831b10531b6473f837085a3221c375887d193e21ec344834110e20cf436c886f10520b3405a871d1106198c65087d909a60e4c2be852d10ed04ce1c0837500c60b2416182d10fca04cc11cc167040504ce0a289331cf20cf471e41098172018c012823906ae0d6c084816d0045042611c835f06b60d5c1a8837906e60cec42680b90056009c045808d028a018c00280090006001c099856b027203f446588d7118a224c45988a711a21bac34485510212234c2c984cd119e235415b88f50db220a438e879510120dc4335831d0c5e391c44548cf89ce13844668c9f119d234e220860711a504262a18547021a04241cd8bec919710fc212413384720d7c1ad8357109a0d1405c802b004e018c0038025119625e42b381330b76198c517c93f19a125e6013884d04720d6c0038005028a022c1a88e3d06ae39e41af8e7b0dd60cf4499802b119600941bc80b900c60024001813912f2137c2758663145b30840828caa92f3021c03185bb12f228ac22281569457198c4cdc65f0c4a13120abc15719122fc44bdc15300c1055e05a8105182e055c5ff49798b260434084897a914f229c46b4239909a02e401580270052022c03180050006001c0128137027e15fc2c285610ace15ac2b680fb12f20cc41c38239110e21e4034886d043e1814440423986620e1c05c821b119628ac2dd8a2d047219744cd4a2b843638f473d83310b7623d451581050cc62ffc0ba8c0c945709e40ba8663192123d61218cb10c4218ac34486850d9a23d24bcc14512f221bc443887910e61bac034833d10da21c40b582ab055e25f6313824092f325e44be4965945625924bec14500c625f410d89331c7a0cf473c8a2b145b05a41554a2b8482189c4cdc169055d25f61c3810b020e25ee49f8bea92f31bac3f285bb11ad055e0ab83a092db188c32e47e58dd61bbc47c471b8e361f92453c6eb114d25960b282aa914f22cc453833d1189213605c802b0052022c046814500c600140048007004a21341ba82cb059e0b141698137027e16042b085670ada039c4cd80fb016225944bc833d12de25b464f896a92f325ec4be8c9f12f125964b28961193e258a4cdc6eb0dde266a504c7151019213605c80e501d6160427484ed09de138c09c813f06760d441ab835f01fa02bc5218a05109a1bac3778a6e909b2824295884d140e094c5164a099412094c5174a0594d2281451586ef04a5290e52486ef148629145238c9f8a562132484c5290a7a150c430885d109b153474547778726018219ec33d04a50d160148027005604741a28063017203bc1ba81370eee212c012877b80c605fc011477786f60ac407780b9000a0024003802505960b3c16989071202244c27680e70162243431a84d50e860c8447e8481121214c473947438dde0db612c83619cde1e221a2c11d01de00ac0138029011602340a280050012000c0038025122e34144258857068a0dcc1b68361022a150c2a3854910ba2164433877702a6213419287428eef320c14185578b3e0e821b0c36d068a0ddc1b9811d004e00940038003001200140a2808d011600a401580ef122e341442b884b016a21743bb884d06c221643a183250aae219c3a7c549022d1d0e3bd8e608aaf021c1b08025000e000c0048027005600140a2808b005203bc08e89171a0a212c1a2837306ee0db43bb806086c304740138025000e000c0048005028a02340458029005603bc48b8d0510960d141b680b510ba215c05c8063088a3a0442d802302d2059c2ab82d706c21c062b484248aaf0014004885501e60d4c3a788690e021bac3a180c50aae327c22284249d03215c0348e3306ba21a42dc8e758c0a218a64fc55d10c214ac7454777816a047442b80ef0172018c0a981890b6a12041d081671c6601a442d843f076a160421244818a8e017c08b436d868a0dcc08e8027004a001c0018009000a0514046808b005200ac07789171a0a214424081150a5214f42a185470a9221841b6885c890300940038003001200140a2808d011600a4013802b01de047448b8d0510ae02e41a28851163238cc034885b06f20dcc4258481109a0c842dc88631d0239d408b85430a8e21743bd885889030d141b9811d004e00940038003001200140a2808d011600a401580ef122e34143bb885d1d06045c294853d0a8e1524430836d90b2219c1b686ed0c6e327c34386b7104a209c38a87170f9a1ef424084f907c53a0e08e80271a0a00940038003001200140a2808d011600a401580ef122e1ddc42e885701720d1458c8e3300d2216c21f83790222017c42c853106da327c16b8e8310d20d84375828501861d0c380874f01ea1544745885f09be158c2c94e8b899e114c2be847d1d131f6c742c8230f953a0e21f837906760d642b488530b26094c27586ef10c9327e19d885501e60d341a9874f10a621a438082b30dd61d0c1b880c50f3a133c2ab87e18e321f842be4b19869e2c6442a436d8a620d1419d8d05004a001c0018009000a0514046808b0052009c01580ef023a245c05c836d063621540798353069e1d3c4348e330e0201a43a180c5099e155c2be87d90fb61c7438988290f761b641f18c8789fa1c223bbc34506f204740138025000e)) (q (ReplayFast.packedGroup 6 0x8a382c331087e150c27280b50b2604642b1887d018221c41aa8387043201841c98c830a53168c0af4253817221bc12986e90dea1bdc4428d1d1105094e4378875087e16dc129887b069213342c084df09d621f44418c9f057618d443f8e730a620b4443b434990f610fc431834110fe327c43e425390ea13941294341887e158c2c983b50a8e0c662d083a084a721d421f80b90a86164c2b1887d018221c41aa8253070e08640ad8543199e0acc743806102310ace0828bfa84a7150c43a8319066a0ce40ad886b110a1efc43b83931d0e041c66641378172051403180e501d638a405780b1099a16042c684ef09c6241c4ae89831312261403386350dde0aec64f89811ce6261c29882d112fd04ce08480b90056009c014808b011a018c00280090006001c0128133026e215c032889302ce008a0abc627048504de012800700060024002808d011600a4013802b021204cc1a280b900c604dc159815709be234403280b900c60d020abc067024604840a2808700c60d240ab86e90dea1bdc29482530e0a238c47288dd0eef1354414425384a61bdc433452986f202d45608aed114e1dda0abc21b066202e41c3835d069e0d542dd87e510a21c1447388c7116e238c15b815711ba135429488e10a7a156c2c9844511b214c42be87450fb92146198821b070e0d741a783550b761f94429843f10c6214442a88f111e6232447488ef09aa14a242ac0c11172327c45e48518662150c05a810302290d2603280b900c623143828341913603041a48340905318c429986eb8afa3a2424142b380c6234415945298dd614ac344857d0a521b620abc3310a8602d40ab81151456156c08145299cfa1f620abc3310a8602d408a8ca10726055a159c14500c62314159858111950ace159834982d2008a159c7050b76219c382885f0b762194377843f10c6218464f885d0a8602d41a44137804a001c0018009000a02340458029004e00ac0848133068a051403181370242048c03388290a5213342c784df09d61394428885304a6086c42a88bb11e223a415986ef0c6a0cf43a188c90632247242ac0c1117e22e437782bb0c6a327c73988bd0a62223c45a485391be094c443452984362154429843f0b761c141298529117623c4377833d11920cac1a78867070d14a606088bf10b214a4433c6f30cc62bd4589810515a114a61c3835d069e230c4588529117a218e29e88d690b30aec377831906720dc446087970c661c4c3c4825890a7086c12988b7056621642dd88e30dde0cf4463832b070e1bd442988e490b30d741a788e71586231a42ac8a90e0a214645680c1114a094e1aa82529053019405c814500c623144468829099a137c27584e51136227c44c86ef057618d464f8e73113a14c44478894905310fc03281230242051403185bb113e1bbc15d8705113603041a0885110521bd445088538646342a414c8290b25214629e8543113a327c44c482989a60aec377855d0ad22274451852911220cec110888906420dc43cc87458e2a2034336452985761bbc2944705887e07ae2b18424826f0094003800300120014046808b0052009c015810902660d140a2806310a204dc0f4821b1632094c42981eb0b7621920f5c109004e022c0a28005000e1bbc15d833d03d62154039832b0e5a0e1c38286f50e8a219c06283230c66134c3a142538436059410141eb8dde0cf442a832b070e1bcc37c8e7510d104de42880b9028a018c4628e33026e07ac26684df09d6139442f886510ba1bbc15d8635193e39cc4308531111e21620f5c8511c7e10fc0f5885f105216ec43286ef04a520a60f5885f0b7621943778909069310fc2c985690cc624fc64441379c82214471f85bb10ca1bbc21f81eb10be04dc129c2531212164a129c2bb0dde152c2ae856910c221a41a4825306762154294c31b0d1220a219dc32b069a0e1a129c2290c0e218a0f5c43f0ac6164c1da85430a8e2ff209bc8511c7e16ec43286ef057610fc05c885f09a604dc42e86351ce6327c29488d710c104de21f85430b2615a43318a2f020a24fc5ff41338172051407280eb1c5202bc05884cd0b02161c2c684ef09c607ac03281210266086c48b833b026e094c15982bb14610cee1aa896484a704dc19d82530dde29ac0608a30922f0cac1a78e4e84a7094c502831b146218d473b433b944a0304522413793f603045034133828a04cc4ed89dd1396278431a82bb0dde39cc64f853113be275c1e08137020a101c20185a7073d04de09b851e83d702e407584e309de039405880af1c5224e449b8917124224f431a810705761bbc0f58c9f1c9e24ec19d80ff12560c6c73b45b78dde1bc444185b7110127662d7816092f3168c0b0493586f60dd41868313126718ac11f484f80d2019c427491d869e0e1a47ac21903c5235e2ae859291ab139425348c5918a216a453c221114d213621f855d116621342c983c111a713941d048a782a60cbc45348d1843624fc0b38188919f0e4c29f8402918b01a40338e32916714dc29c83a0914f2b9c1c3488f888a1574168485b90b6019444b488b8f2e0dc2443c0c1116d21ce0ea8162909b10fc20f434190a6019444742d18782107a09bc45f08c218a42914133826601a4033891c826724d403289d8821302e401580270052022c046814500c600140048007109a) (ReplayFast.packedGroup 6 0x1bcc37c8a3d0dea29042ed89a50dee28fc2c78383057a0afc15d886912e6230c4ff8109004203aa10ac6f30dee28fc51c84d50dea290431886f9147a21b42ec8a350bb6269420186e9070a0dfc337880d0e2a1ccc10a8861157e20f42cf82170caa1c7c42f81e6842b1bcc37b8a3f1472135437a8a410c621ba4337880d0e2a1ccc37c8a3d10da176451a85db134a100c2c8858b042a1c7c1d9840a8e3f013c02e883d028a1c7a436c40316dd21a615e82bf12e6012c4614215842a085c4b980491079215620186f30df228f437a8a41072628d42ec83b315791c7e21d80928807167420186f30dee28fc37c86f50b1e162c2f9871f10aa135426c84db147228cc461839301621292433c2170c29215637a86f30dee28fc520886710aa219c05186f90dea100c2f985f50bae1bcc37b8a3f147a1ba4434866f1016203440987130e2a1c6441087f50e9a21b4461814301c20094430883d10df085c21d861490db1bd43798a410dd202c40578a3913fe14cc435c3230d7521a615f82bb118602bc4ff48678df21bd420185f30bea162c1bf886580be0462431c823104121862c8838500ba028242cc63109aa14cc337847f88fe3a14405471f8e3e212a42bc01510a31f941c8484b8dee1be42df47e58f521e9e3b181508f171d843a1c7d70f4d1c7e42c86f90dea100c2fa86f30dee28fc520838306fe0de42f6859b0c5a18a472389ff0c661c7c42987428e3f100c37c86f50bea0e141c18de1039a2b3c022871f003e06222f6c61f0b35100e3c585ed0806165437b85990dea1734425864b0de6172c37c858f0b1616fc2de8851094a0ffc2fe87e51469214624880450f7f16442c783b48bdb1bcc37b8a3f0dea29042f687bf0c5e18c44288a390b96165437c86f70dea16442df85bd02a6233c2fe47bf8f16051c2eb86f30df228f437a8a410dd2013c0ec89a504220c940dd87750ef21c4c38b87f3104e1aec2bc86148f17100c3df45ed880616642ca86f70dea193442887be880716542eb86f30dee28fc37a8a410dd2028c201814710ae27fc0b1863306460aec2f68259146a1e2c29a8715104a1aea42bc40310ae21442e485cb0b9a165437986f7147e1be437a8a410b220dfc1bc8267061e28a442986311472216446785fd10bf054c2df48598dee1be42de48578b32165437b86f504ee19323a1c30f1451100e37986f7147e1bd4520840310b227fc31985950b32193432f8b908807172c2e685990b2a1be437b86f50b22162c1c2837f03ba17f420187430942192a3a1c5cd10ae1d0a42cc5c90b9a16642ca86f70dea0e0c1bf8379016a192c13d8243020a0c4a42bc6f30dee28fc37a8a4110ab18c43198a39016a27fa428c8510b9217342ca86f30dee28fc37a8a4106fe0de40ec816304ce0c3c51488530c6202d451c485397262d1c1738b5690a316642ca804f0bae1bcc37b8a3f0df228f437a8a410dd2163c2c5884b028e07644d285fd04220c940dd83ff0ef212b438b8a39104e18c429986ba90971bcc37b8a3f0dea29041c1837f050627fc3198b2115e6092411f8b568fcb1bcc37c8a3d08661bd45208535009e1bdc51f86e90b160e0c1bf864d105209e402c8115107a051410b824301fe03ec3bb8a3b1252230c2a984db0afa1f7c38b87350122018c3f248298dee1bd432680b50c951f9637986f9147a16442c2838506f2080421187c5939a182451b47bf86fe162c08c477b8c5a090a3bbc58f070603a400c80ec8e872d1c56786f3070a0dfc59081dd035a269238fcae30de616441c28abf013e022441e47058c560c2412145b78b2e090a298c5ad0c4236fa295c459099b00043e287ef0e0d0d263b587c2868b0374000803b0df60d0640a871e867b0e141bc8021003a07ea129c2511b5d04de27b845682671be437a85cd0be5042611081530311023637784d30a9a15f2045c4451c9500ae2c2842480530de42c2813c804f00ac0138029011602340a28063000a00240018007004a042409982b1070604dc129884b10ea0194033886d10f216dc19e887b0692133426f84eb10fa220c0608c9f10e221fc160886f0c6a39cc298888f10ed0cf621f83830172150c27285930ac61efa129c0b90ef504de1c1838106f60ac405c814505960b3c16282d3026e0d140918067068225744b3898901821bbc4c2833d09c625d407380b11306135431a87430642094c4a7434185a60b1416782cb07060ac405c84ed01ce02c4382843f10c61ddc1a08963132e264c4ca86ef09aa18d429586ea8eef03044b7895b12d625c429584d50c6a39ca382c38106f60ac44c8895f12d2263c37784d50c6a0cf43a189770642094c4a8434585a60b1416782cb07020dec15880b9120e2404481891309da1bbc073833d0162241448684d50c6a1d0c19088fd04a7065c49a81051cc6077209bc137120e01944aa4137826e02e40a284ed01ce02c4129806512a603041a0895884a710fc4318913121a24441a086ef193e243a09bc13700ca019c4ab413791fe01a4485413382120d1405c802b004e00a4045808d028a021c03180050012000c0038025026604dc425887500ca0484091806710da21e412987050dd21bd437b888511061f943bb887a8fcb1be444080b515822b9c57685af0726057c43b81d90bb22bc2382c0b90b6e1c141a484df0f7f21f4060887102d6))) (q (q (ReplayFast.packedGroup 6 0x1bf457f8ae1027e2e2c4a0859f0c420474326864b161e09ac3bb88db017602f410a8a79046e131422d810282a704943d686f30dea2a1437c8a81070a0dfc0f389b10bb6095409287ad0df21bcc54086f5150a0dfc1c281e71362176c0a98841159a2af40448ae1003e2cca12ac01b1665054e1c285910142005c04e4125824a054c2944211870a0de40ddc1fd02ab007c10041538dee054c0ac86f9024a16fa0a9c979024b1fe402781470de61bdc37a8a850df22a04374812514ce10dc0a989b102aa16f20a9c2110bb60c940dd86151c121dd2092c7f9009e051c37986f5150a1be45408125004a01244208145042e10ec04987310e261dd412a8a0f02a626c42ed83250375095637981250096236c02488410dee2a0c37a8a850c660952092c7f90f5a1bcc37b8a830dea2a1437c8a810b22163c1c28383024a18cc3188a0f14ee054c4d885db157a02d40768af111b603740308aff003a027a092c6f304b221042c88385013e018c3fc804f028e1eb437986f5150a1be454086e90b1e162c1c1837f00b226c410885db064a2acc5c58abd037616b43b9877902c61c7438b82770eae209c0768af1022a1aec46d80dd01de15c457f8125025a250212cc7f9010e25ec37c86f3150210ec10b81450ff2013c0a386f715061bd454286e90b1e0e0c50783230576095446d80ed014609643c487130e621e5c048837100c61bdc37a86f3020a02c4014864f1282047c58842558dee1bcc54182bb0dea2a1419186f91502085c0a280870ff2051c374858b06fe136c42f80a3022a01840e288690e261e244108255067a0dc43cc8715101a19ba19ec22d0de61bd454286e9067a250407d80fd149a29fc170852f0d6d0cf6379838306f20d1c1a189e3042a059c19e82aa90d31bdc3798a8305761ba4736485f8dee1bcc54184db05761bd454283230df22a0421d8217028a1fe402781470dd216141bc82590f121c4c39887490f2e024406f837100c602e4090813f12811fe63d686f70de62a0c37a8a850df22a042c5837f0ff2283c42f886902a626c42ed8119171602d43188a7690d3168c425485f8de61fe4507858b06fe09dc08c483d8b461be437b817b0b7d1fe637b86f5048a168c37c87f90c9a186c2df817b166d1fe637986f5150a1bdc54186330f8b168c37c86f70b7e05ec59a47bf8c66283a3d6c7bf0f5a1bd437c85f90dee1f140a981590b7d1efe3d686f50de61bdc5418a850b220e1450787bf0c662b3c3e285a902c22cd40bc80a1157e2104044801f15c51f1637a86f90bf20e141bf81dd0b3a04ca3dfc6f90dee1bd42d2864d0b3217ca37ec6f70de62a0c37a8a8507060dfc31786330c621bf450747ad8dea1be42fc81cd009e175c3798a810dd216442c2838506f216742f985cb00b221040a28217087618543fd87190e6e0244031820108461eae4f1806914e91bf614180b514ed17f600f809e8bf317f42ca85f88cab1fe43d6464f8caa165c32745c78c4e197a201c59d0b790ea6374866c842b1be437b86f50de61ba42c7858b148228f451f8215146610dc26c86fd0f8a217c4618143057e171c4d282110bb618543fa87150e961eac20180e110d20ea2201c403009e1bcc42f88c3042a28cc2c88385004a00bc050883c88071bcc37c8a3d042a28cc21b86f7147e1bd452085c7134a176c37482110c2a1fcc38987750f8a100c5c5863313fe0c9437e838306fe06ec0a3886c8b8f1bcc3e286fd0dee28fc10a86f514820e0c1bf87bf0c6627fc2e3886d816a0a0a2e3c6f90dee05640a985c690d30e2405184ac8f7f1bcc37b8a3f10be230c15f87c50df228f410a8a3309b210dc20186f514821ba42c8858b171619bc2ec8811146a1c5c3d6886907521efc1c4840a90d31bcc42f88c3042a28cc012802f10c220f242fc6fd01621dda42ac18702bd1f1637c86f7042a1c7a3dfc04f0de61be451e86f7147e085451984d9086e1ba415f866f101a1c540a1873300b220f410b80928dfb085473286f50de6290437b8a3f147218c437c8a3d042a28cc20185910b161bf451a840b0eb62e2c2ed805f13491d6e37c86f70e3f167c2de46fd8bb20e2c5b0421588061bcc37b8a3f0df228f437a8a41042a1c7c51a85d90f7e28e43188b8b0aae2d842cf85bf00121954325816f048a187c3108b8316aa11cc1188af10efa09dc37e8b1f0eb6053a3dfc6f30df228f438f8a3508661bd452085d90a6a100c37b8a3f0dd2162c1bf87bf07121f1441e82170c2a1fcc38987bb07ca013c08c80b5094227fc3198b8a8f8b1bcc37c8a3d042a00942c88385013e01dc03c87c48f7f085401287be8e3f0854012858f01161bcc37c8a3d0dee28fc38f8973057a085401286f514821ba42c8858f070628e431884d50a6619bc40587130f9621542ed89a510c220f401688c301da028c24183890769215637a86f314821bdc51f8a390c62100c5c5859f10d11c7e38f840310aa2e2c2da885f10d3100c37b86f50c96219630d8b8c90bf0854012858f0115215610a80250de61bdc51f86f51482163c318808b14711c7e10a80250b22163c1da86f30df228f437a8a410bb6269438f86f7147e1ba42c5837f07120e4c51c863109aa14cc337880b0e261f2c24180a310c9085620186f30df228f437a8a410b22162c43685db0bb2269451a871f042a215402f840a8e3f) (ReplayFast.packedGroup 6 0x1ba43dd8821068610b41f283e1009e0ee47298a1288531be4379843308522a42216c6f90de62aa450e84331ca6013c1f24365895e1be437a86f30dd216442c58585070a2a7439883ef07fe028442281450876085c30a87f70e2e1f7c0468a9908c2147428f85c901fe1a9215ec5a70df21bdc37a86f30dd2163c1c185990b7e17cc2fa8ddf0116218454e8845028a10ec10b86150fe61fd43fb87130e2a1c5c410880d0fbe0d9454b808d057a2a64340862b0d42391c52b8a19063618cc35a43658de61ba42c7858507060d9426186270cb2391c10a8a19056e18cc33443658de61ba41c1845d0c5a2a64723852f14320d0e319886a857b1bcc374858b0b0a0e0c269808d153214743168e47143218cc15d866e811b14bc0464129808e1be437b86f50de61ba42c8858f0b1616141c287730b4a1bf425083ef07fe2a7454f864b0142186c30e861f108a130c28e81450876085c30a8a9715321fdc29787170fbe0232023c6f90dee011c2ce82bd0b79011e023858f0b220ed437c86f70805049e2c8802a81fb1c5c39a40cb8dee1be402180410b89011e21b84670dee1bcc2c883850b4e0ffc1cf84d50196050c0a288f91092011c05040cb8dee1bcc26a84670b4e0e7c21b83ff0b1e0e0c07e85730af6133c26b8aa311f20d9407780cb008603aa071c7570251032e37986f70df22abc3748591070a02e407180d10196028410a894d10920d0c0934365886e0ffc2c5837f022d0d8e3128462824f085c30a81270fe220ac3ab40fd8dee1bcc26a86f9155e10dc1f783890a66028c37485910b0a0d8c1b280fd085a15f207ec43707de13541ff858b06fe045c37b86f30b2216142418aab01fa25342ac847c89071bdc37985910b0a153c2a98a93129a01fc20f447d883a2a4a1b2c53301461bdc37986e90b1e162c2c287d90fb61f7438e87130e2a1d5c3e588210e96120c23e86b90c6e11443408a230a3a2aac34384fb09ee114c27a8a65161a2a8c07d84c5015e253405c88f9024e0d9406f43638dee1bcc29986e90b1e16141bf8363063e0c9453289c7090203bc07f80fb155625342a986bb0afa327c3ec87db15461c7438987570f96049c23e80b908a2131235dc6f30dee1be455785910b0a10b6216843b1526212403c841e89ab0e2429980a30dd218c426a84830f961f3438987151016209435d83690cdd10de23387310b3a10da398c5a70741049637c86f50de604943988ab08f7f1bdc37a862104d619323d5c78b071d1e5e2cc864a8f1316b40b047798dee1bd405880af0c9d1dce0a986fd0dee1bcc1c18379003600643b985970ef21bdc37a86f30b1e16141c1837904d608fc32782af092a131432e47798556197c59b4773803620a430d8b368e6317744e4471f80820582092c6f90de6049237ec6f90dee16442c783b50e3d1ace1c2838306fe0de400d80211c9d10de21b82368bfb0ed42e245718df21bdc1c28383031216fa21bc6f90dee10dc2de45298df21bdc2e244378df21bdc15ec0450b7d04962ec85df1389048e37c86f70246167c09281530b7e16442c7875b008a0ed211bc6f90dee16442c783b50b79054e2508556824b0af4091862f02a6013c09286f70de62a0c37c8a810dd216442c2838507061ddc46d814309b619bc40687150e6608dc1b08841042e10ec0498091004a018c0c48167084a1eaa11bc23702450af637986f7057a2a0a091c6f30dee2a0c09182bd857a14a44c641238df21bcc54086f5150a048c2ed89b102a60164420843b042e05142b88105014610dc116804f0dee2a0c374858506f217f453b84d50c62095c3378b11141e203440980af0e2a1c6446d87330e9a037c04880b9023a04ec4a045718ae2049437986f5150a1bdc541858f0b160e0c1bf82830eee129c50788db14ee18cc6e94571886e04943d686f30df22a0437a8a850246176c4d8837f070a077c2c583830c5a15c42d083a109260a0c1208305022915c63798437045a1bdc541858f0b161acc4c682bd0ae229dc25685fd81461bdc3798a830dea2a1437485fc8d671bcc37a8a85086e08b437b8a830dd2163c2c585290ae229dc25680a30bfb02c405a88db141e136c12b43618b220e141c1803d0bfa062212bc63306460d8412b4571824a1bcc37a8a8508a21bdc54186e907060dfc42c80a30eee0a0c46d80a5141d14a637b86f31506163c1c182bf056e236c10a8041019a03aa21bc6f70de62a0c37a8a85024a0e0c1bf827b141e18cc5ba42559bae1322091c1250f5a1bdc3798a830dea2a141c1837f0246095413d87bf1715095612a816f046d09563d68125163e1bcc37b8a830dea2a1421b8a770c622e2c32785570eb609145b083a3002a09541c644378f5a049458f86f30dee2a0c37a8a8508ce10dc5b0801504b209143198b8b0b3e219432644378f5a048c5aa8125163e1bdc3798a830dea2a1421b8a0f0c6609245c584a115e110de1c1837f1cba09e219ec3b3073909661c882558f16053a11bc59f1095060637c86f7030216fa091c23704aa008400f812284ab1eb459941238df21bcc5408591070a027c42082170dd210ec30a87f70e2e1f7c3cd87f50e2a20343d68ae115661bdc54186f5150a16141c1837f06f22bfc727813f11b6250426d82bf02460484337857d0d660dc211bc1250f5a1bcc37b86f50b1e16141bc8019002e)) (q (ReplayFast.packedGroup 6 0x2abc15f84db02861bd455886e907061ccc39a87150e2e20343cd866f06e218cc1928a2102122712049c5910056019c37986f9108e2a4404989f700d22b72049c38506f208e2033c6f30df2211c06588f70286013c4cc802d0426019c06f87150e66024c04780630251037e109802d0de61bdc37c8aaf057e1d940b940678de61be442389990426032c47b802d008e00a437b8aaf057e136c0a1804f0dd2005c0338093014b1d1439940678de61be406588f70dee16442c7858b0b0a0e0c1bf8435085e048c548841f07e216fc2cf85a300cb0a0c2568a21014a2a72023c6f30df2211c37b8aaf019623dc15f84db02861ba40238065086a10bc21c8123152229b406f8999005a019a06fc5910b1e161402283b507e21072023c0290de61bdc37c8aaf019623dc15f84db02861ba410789c5008e019e070874d0e32204c33640658de61be442380290dee2abc06588f7057e136c02786f51562163c2c583850706047c012802f005a29b44cc80650312011c4e2806100ce18bc3188a9d072612b2033c37f0b16045437a86f30df22ac419281470dee2abc06588f7057e136c0a1804f0dd22bcc33785311016203406f8aeb0e261c544a587750f3203ec0dc837105ba2982023c02507060e1437986f9005a26640328189028e1bdc55782bf09b61bd455886e9008e0424510863306d9019637c86f30b0a0de400f802102ce2b4c09f89f700ca252a023c6f50de61be4558858b07060dfc191831f1442298408a810901f6007c0b3894b15a601944fb40298de61bdc37c8aaf019623dc15f84db009e1bd4558837f014600a41b58323064a28844e28105016a120402c8123108e10d408f8025005e00b45368999063216d411b402981461bcc37b86f9155e032c47b82bf09b6013c37a8ab10dd2011c2bc85330a6a2a740918105016a017c02d8a21138a211c319820f00ce00a44a580df0cdd047e0a180e101261d2c407873281bf050c40688130e2a1c6439987990e9a02441b8812101bd019e37a86f30df22ac437b8aaf016a288431988f70b1e005c0458a6d0eb600bc55f40478de61bdc37c8aaf019623dc15f84db0dd20af4023801f0cda028c37986f70df22abc06588f7057e136c0a186f515621ba42c7858507060de440987190e9a037c082813b129602f405d8aa1042a13141558451045a216412b8364808f0af437986f9019623dc2c8858f0b1616141bc813f1296047c1a180bd1542107c26284c9152218941d4804706c2116c2498aa90802048c1dc8b8115be04940338059108d0d8637a86f30df22ac437b8aaf153a18c40828b11023a2b8a023c0a30de61bdc37c8aaf019623dc26d81430dea2ac437485d7011a011c012836115390ea62c8858b0ee6372c2d285ab08010d0e05186f30dee1be455780cb11ee0afc26d81430dea2ac4374858b0b0a2bf406f83a90e9218bc38988210d6e1a04082852315ee13f4554411f8de61be42c282bd06f204fc4a580a30dee2abc06588f7057e136c0a186e907c20d0c55080bd15aa037c3a587150f32041402f805b15ee2714423811f041e0dc21a1c6f30df2161405186f7155e032c47b82bf09b61ba42c784c508a20d0c31784950cd611fc54e43438b0a1bcc37c8379027e252c1f083f70b220d0c01583e286c302bc319836087c71bd437986f915620e141bc8a9107a238442e7820113ee01ac5718ae10d622b921f0c6f30df216141bc813f1296032c47b8773075202f4550812706860f2a1d4c6f30dee1be455786f515622c041b7c6310c660d9654e8361816a28821a1c6f30df216141bc813f12961bd455886f7155e163c262845b0a2e2a743188b1115c6047458042bd81461bcc37b86f9155e032c47b82bf09b6050c02786e90b22163c2c28385070602e40108019003a037c3a4874b0e261c543dd87dd020a00a44a581290afa154c2ac8aa91522107c1e083b702460f8c1c483b50a5204ce0c485a30b7904a637986f90b220e1404f88470b1e16142178439086a2a445368123083e0fc41da40cb81961bd437986f915621bdc557877701621de454e86310251032e1c2838306fe0de40658e4e82531bcc37b80cd019e198c5c840af857e19ac07088130fc61d32046c6f90dee16442c7808d076a100a046c5a70df21bdc2de85a7008e1be437b86f50de616442c7858b0b0a023454f808b0926048c2f985c90b96107428e8a9315560ee45b5408d8252011c37c86f30dd216442c7838507060af404681330f5a0ffc04580a1153a2a5c422843b042e18543f987f50e261c54410880d0686286405783a9057e0adc476821501a203aa057c6f309b602bc47643438c660aec1a185770cdd04ce2d3838902521be437b86f50b22162c2c2838506fe0f4c2fc83190be604cc24985c90b9610742df851d08520f8438987f306c202840ee8e53107a0d943198b3486cb1be437986e91076219c51043618dea1be41e985f90a6a1bdc37986e90b1e16141c28383009e07641f281890f7a1c5c413834306c2131426182a90cbd0d8605a8a1a811b011c09482bd0b4e0e2437c86f70dea16442c7858b0b0a0e141b2808b0926048c2fc85f3026614d42e485cb083a16fc28e842907c21c4c3ed87f3011a02840ec8360811b134c37c86f30dd202342aa857d028a0dbc30a8846811b2a34421814501190f8621485350de6) (q (ReplayFast.packedGroup 6 0x8160f78d2283ff109c2c18420833b07fc1bb8204823f1bd437985910b0a0e0c1bf8379033a2de4312811f097e135c2e883e101c21a8c052859b1bae0c2c28a85a30276107413d801f15f62d445ba8b0b16362b7408e824b07c6248a26bc19d16f2189437c86f50b2216141c1837f16fe13d42e980a50b362dd42d1845d1636022c597804516a209ec00f824b084a135a27ac19d16f21bdc37986250cbe1be459784f516f22cbc0228b51107a2c6c5b58b7f033a189437a85910b160e0c1bf80a50b362dd413d859d0b4211741258b6f08022d741ec8a0c89eb16540b485be89b71ac45084237823a250a0c0c181046d11762ce859f07722dba0cec6f70de6163c2c2819d0ba20f845bc86230cba197c26282a908b905960b285be833b1be437a85910b0a0e0c1bf8b7f16f210dc5a88b2f107a2c6c27a819d084a174c1e680a509b62dd413d8b6f04961ac404584d7943e1814508419d89ea2b745b68b79086e2d445bf86f90dee1bd42c8858b0b0a10745b5851d09ee0f8c26b833d150e2a2454582d70c0e379c4f28b75033a029227ac01f165d136e37c86f70b22163c2ce83ef0b7a06041da44d796fe2db4379858b0b0a2dac28e83e309ee2a3221bc6f70de6163c2c2843689ab17441f044d38d2638743db44cf8b9a07340d143438e0e0002070c6f50de6038219ec33d068e1bd4379834289870224038448389e20f3a23fc6f50de6146c31186a288fb1bdc379858f0b0a0e0c1bc82ab098a198a22ec6f70de60e0c1bc865f0cba113e06b82aa88771f5c39744398df21bdc2c8858f070a0e0c0c485fc886f189c6d6865e87c31bd4379862b07c110d628b83d088671bd437985150d4510b63f7881a8853207c34944038a361a8a1f2c6f90dea279c2ed89e887c7105c5b543e1860e1a921dcc6b116e90ea627f86d90faa1f8c416436f82de17121b6c6931c0e11621b5c31f0df21bcc528860714a90d9e3b886930f26207a1b2c9d10d0a27d21b0c6f50de627ac4f486850d0637e21a3c6890d0e022a1a1c33d151a1a14545433d8dea1bcc5278a550d06294a192c99f0c0a267218fc6110c1200a216eca7d14f6176c4d742d182461be437a8a710c0a26b42ed8a72857f047403980011b861cb204ec22301390af62af86e684af0104075422b889e08ac04f425586721b3a11cc43d05a1085e22285390b25085632385410d99083e1c3825b03b9082e313846483ef168419e41b98b4e0e72099c57f0b06101a094c4df0ac610fc2c941278be21cc2092c24b04a2325a057c61f092a118a045c0af01161be437b85910b1e0e141c18017003e0ed409985c481c3188c35240af815e1bcc37a8383011600742c7801701d623ec00f8ae915f6037455d40af8706022c00e858f002e03ac00f85a10df21bdc2c2838506f2049405782af0c4e16fc0708189098a099c24980b6815f1bcc37a8383011600742c7801701d623ec37b8a41015e1bdc379858f0b0a1314264862d0cbd049637986f50706022c00e858f002e03ac47d801f0b0a0de41558a4115f202fc5528255098904860fb81a4823f189407040fb8556189c32e408b824e1bcc37a808b1529038e3fd87e30e6d022e37a86f300521bdc2c78585070a0de430489f904061acc0b5802111f62904515808a8123085c21d809081c31bdc379865c8117132404540df8a2e0f3a065c4a1073d02be331808a814b186c050c59f0b35024e2d68dfe807b16ac01e408b8dea1bcc0458aa4811b186c2cd408b817e2c0a040c6210b3501f62d5859a80eb01d403e82e905d62cea03ecb4b05ca2d6a03acb07162a0b9c584406785d2377201fc2eb032500a637986f70df22abc1bf80290b160464051807d00ce1de447b8143007e009437484db015d019e01f807d00362cd201fc07d005200fc0408ace807f01d401486f30df20dfc2c581190dea2ac437b8591007e193c2508067081500fe37c86f306fe00a42c58119016a2a7401f86f7155e1de447b82bf09b601d403e80a30dea2ac4374859100ce102c1c48e7081031bcc37c8591070a00a4050884700fa2afc0448ae300fa007c59a407580ea01f61bf80290b161bcc37c81190dea2ac437b836f155d01d62c5802906fe04643b98b7480cf175c04640658b5e0e82023c5af073d011637b86f3053e171a01fc6f50de61be45588533016a2a7201ec6f70dea124430f864a80531bcc37c8045019623dc01e8075129601e4548855900ee27dc1a3806300521bdc55782bf09b6050c374858b06fe037c336403d8dee1be42c88385013e00fc01e85c4808b00a437986f9019623dc37b858f0b160e0c1bf804700ce01f402281870b7a167c2d0806480fb1bcc37c8847019623dc03e8a6d005e2aea03ec0670de61be442380290dee2abc06588f7057e136c0a186f515621ba42c5838306fe024c031801f01022a4421780a513ee01f44a5855901160d9c10789c502122884319866f01bf202408a871d01de038a045c6f30dee1be455780cb11ee0afc26d8143009e1ba404540a58de61bdc37c8aaf019623dc15f84db0286013c374820b0117029404840818126007c03180670de61be406588f7108e011c37b8aaf057e136c0a1804f0dea2ac4374858f00fe02044a589f7068e082c06f8091011e15d421a80dd024604ac0458757153a1c7431888090cdd037e37986f70df2) (ReplayFast.packedGroup 6 0x16dc2ca8433086a0dac0dd86f90dee168c21c81690b8906ee0c581dd070a0dfc1bc81ba86d7062c0ee85910b1e0e141bf8379076a06ee2d1801703be080419288c305d62c3c0d78b0481af06ec1b0402b8b2a10cc1c2837f06f200ac21a811f0626035c03a801d04020d861b5836081af00ac08f80d6919f168c0ef48c787e20f32015c8c7097e00aa465c1dd16dd231e2cb86f70de61974015c591118e00aa464c40b079d035e2ca843306f20dfc21a83130b6e165c120858f0b16035c1e68461072e192632480b50959231e00f8b36918b07140af48c383ba0e141c1837f06f22e3c72881af1695230600a8390917f05e40af48bd800637ea45dc4f7001a371a45bc38d0f421d9a45acdeb08a922c630d889e915b00546de48a98616133a354c6a9077511fe1c2837903f903861bf837901c211fc18648a79bf60652219c6290865229608e8072914712b423048a1802a09621b3c36703291db6216876c83bb07740ddc38506f2047c0dd489f8b4a166a44ecb53008a2cc244dc5cd039a06822dac83d16710d962d4859a81c71be437a8364812316d40718090913317fc4fa48958c0a27d2301c60d0c0600a2449c8070f85224618581a4911f11c423d8aee86c3273c37c86f306c227522bbc30503490d8630289d083bb15dc2c88585083a047c1c2837f06c22cbc41e81dd064a135c58d81ad159122360f78ad686c32cbc44686f90b3a16442c28577083a1bd40c083ff0be6172400f84d715ba2dfc1f181ef06c122362bb8b6a864b1be43798889064a2682444c31f0df21bcc4d98607136d17d62e583f7079915de2bb85cb023e1be437b86f50b22163c1c2837f0b3a16f42fa85f30b7e0ed41fb818703b915de2d38576910f172c1e641138226045c19880b6910b14dc291487f834a0f34041887e910718ac4344881866a078a43fc35b027921f6314851908c521e66f2845890ef0d54156487582be05840d3824510011b2636487b88fbb0a143ee480987b20e441de8467101121c66fd819290df015c32c87028e671ccc02b486b8b761942434c26704811d163a2816290cf119c31f48658b46166a430c5190fd1217e04f806081eb0d0c33780f490b70cbc10c838690b32b2c1c3484f9bf60642425c4710c7d1dc631582610ee121260b0815f048a069c11883e10321211e11285788fa3061c0b045018fa21402422c7b30779210e134823e9083004c3c886fe907706141378788905b13c422b409d88920272415c78310531dbc3c2871a80ab06c402a482783de3124412c01f19ed1aa635487b890470e44233846290430024381481b87b20e4240bc235102b37241a14813902600240028c8290272f1c0098baa901f0a143ba480d8d5a1a8c196857490170ccc2ba480989e2118a403c76b032520060c983e104651ff627884630ff7119c3fcc79107211fde009852e8feb16ac24883a08fe7137c26447f18022322a3f7c49108c11fa631484648fc71e441c647df800a0d0a3eec24504611f6e22385788fb311042bc47d7877e1f5671084568fa70054003801b17ad1f3630e80a08f97008465f443b88761dba3dec3b31cc91aa638881908d4f1aa42cc86a68f7700340a847b7800e1c2a3d6c62b0f291e7e1e9846707411e762d08e65073a137429f85928f3713842ac4799801a30123cac5a10b351e4e12582308f231e84000478f89e20ef23c3c1af02a11e0e6f28db90ef313e41de84570eef0f4c23380648eeb037400280c7818e1d1c1a147738e161e14118477185ea09023b2c26f02ee1e223adc4ef016d1d6613981628eaf0b5c0c947558c7a1d4e30a877c87fb0ff41d0474d8d9a08c23a5c357027d1d2604480548e8b091411946ff87b211cc37f474189f2388c36c473f8e0600043b58dcf0e7b064c0a8873785ae1b4239acde50ec11cce35a876e8e5f0cdc2ba472d84920044392472983d2064237dc4730df51c9e04480030e06196402a472584621c866e88150853b18ac14e824280fb187403e471d849236c238dc2e50e3308cc0c98717848a069c0b1471588e21152389c6af0c261782387c2d703291c1e13486fc8dff004c1c846fd8c560c2412046fb80261bc622a8deb07211ba630e8e048dcf0f741dd46e58236040a371c1a701251b8636687b88db313e422c46d1848a0902107c32f041d19b6427885a88fb375c23e4257859e095a0a2c6ef0cd9023e0a2808e8d731bb435c46cf8fc61d62297c7930a5d1b363c987868d971e4c3a046c98f261ca235dc7d70ea91ade3eb873e8d6b1f5c39346b390461f4a350c8230f2119fe3f788008cdf1fbc3a9466b8fde1cf2334c8070fd1196640387248c33205c3904615902a1ff22bec7df0af917f63ee857c8b8f1f6c2be45518fb215f21b8c79d06e1000637d80008a5f1c3c00043a98dfe00020a0c6ed0aa21a0c29783a882570504095447f8b9e11fa11cc55d04710af637982bc842b1bd410a42558dea0952048c145012116d6378886e82130b24084457b863e37f22bcc6f90c3115de2e58dde8aeb1bd436845738de61b9a2acc6f70cfd154e37986e48a6b1bcc37145298de61b8228fc6f50d9d147637a86cc89ff1bd436544f58dea1b22240c3350901135e08f8b4082e705cc1b88799101e1d92213c3710afa1c6c3cf42ed86e20bb43c78794884308d40ca83e19c5e1e0a096c12d0205))))) (q (q (q (ReplayFast.packedGroup 6 0x7ee24983a081f72cbc0c5837f070a077407d883d03bd03ee07d883d005603ec010838d0df21bdc379858f0b0a16fc0b481fb133613220fdc6f70de6198c06bc1dd01ad03ee0c580fb070a0de40fd838d03ba16442c2841f111a2dbc56e83e307c903ee01586f70de6163c2c2801f003a005c21d8163086e03ec26484c508fa189432f8267050a10e221dc02b0ae110de00f801d095e03ee07d8b36871b062c1c28379071a007c0fe843688730e141c1837f06f22be455a8775131510de2c88585083a0c921c6c18b0719108e2e8889081f71bdc379838306f203ec33144038df21bd401489f50d0627ba1cbc1af0e7d0e5627e82eb1bf10b7637c86f505b90e362c88585070a0de4211820106490b4627c8456842300541c6402b9196168c01585970b2a1bd437983970d461a9427882d704220c7c58d84d7035e063c3b78db916d60ef430581588423168c1bf838503ba047c0ef802b0b22161420e88cb0df21bd42c58211136a2a3c2ee839514e508462d1837f070a077408f81df005616442c2841d1196162c16885a306fe0e140ee811f03be00ac2c88585083a0844192439780560e5c5b543c18df21bd41e043978b460dfc1c281dd023e077c46586f90dea0e5c5bf84d7163606bc22e83c1811618144e143978b460dfc1c281dd023e077c01585910b0a1074465858b078222242bd82d18bbe0b441cac401072a0e5c73243c18b460dfc1c281dd023e077c01585910b0a107446586f90dea0f044618b4b136a26cc2ec86a8878300ac2c88585083a232c2d1837f070a077408f81df16361bd426b845d035e26d21b5c471071d0d2e6dd83bc8283373c0a840d7971a06bc591402b8056232c06b84030782022c2ff80d7080600ac2cf8b850d022e1c1b58141034e232c2ca86f90dea163c2c58585070a0e0c1bf83790bc20f4c1a58433168606c40d78859163a16bc1e784a316be1484082888f15350d2e1a5881e8867068c1e782d709e21a42201c0d70282232c2cf85a308061ac459081af023e2d1a201c58b0b3e163c01585a10946168c37c86f5011617fc54d8dd916ea1bd437b86f9155a0e0c1bf863508e2287c594804504f50c3604586f90dea22544f4414181ae050422e808a80cf13ec03341418282035c465802b061a0dac2ff85e30783167c3588b8486d700ac3f6834b8d9a1bdc37985970cbe0a1444e859f0b4608c45c2824b16390c360a080d711960c341a583470d06179c3f687110c06063c26b434b86961bdc37985970cba12bc1b585e70d620f021a5c04506950f062cf8b3486d721e43f5434b8b2e1bcc37b865d095e11643e186690696179a186c11f06190d2e37b86f30b2e197c142865d095e1ac43428ddd0b3e2d5a186c1dd070a0dfc46780d70d0200ac0a088cb0df20dfc1bc830d0bb21a144d38437061d0c3637c86f50bfe270a0a0c0d7119600ac0a08159170e1be437a858f0b16167c5c886b10b422d8c25184710bfe2a6a0acc0290bb2022a0a0cb870282167c5c841418d62179c3f587430b42168c5b18b23002a11c41c840d781ae047c0ee838506fe05042d081df0de61bd42cb859501ae1a8c08f802b0282230c2cf8b6517121be4379858f0b162e4c2518471137617fc4dc41418de61bd42cb85950d4616d206bc14101ae05640a084f1119600ac2cb85950dea1bcc2c585850a421a9426a8b8705ae2d242cf8b910b42168c5b18b2308e206bc449845682b300ac2cb85950dea1bcc2c5858506fe0de40ac85210d4a047c18641598282035e06b8b94828313c401585970dee1bcc32e865f095e0a140a08b8902b22d6c22c87c90d9a08c42da8b250b3e092c5c94159808a2ce20a0c6f70de6165c32e802b0b1e161426285970b2a050408f80e082831bdc37982a10cbd035e2cb85950dea1bcc2014075966601145c6402b83ba2dbc2ca859703ba16442c7858b02b200ac2ff85950866047c015834b06f20dfc18981dd0de60e1404585d90bb6048c4d5805f03c500ae015811f01ae1654219837f06f20dac1898075078205041a5c4d706960bac585434b8b2a10cc5bf414183ba1be437a838506fe297c52585df119e269a03ac36b00520d2c2cb84630b2a10cc1bc811f06fe0c4c22883b70b1e162c1e78397028201d43248240828300a437c86f514be050452c436b8b2a165c0ee85910b1e162c0acc51701be118c1cb840b020a167c256402b81ae00ac2c2837902b20dac21d8439023e165421986f90dea252423f8517128e1a0c5bf447f8df21bd44a4837f06f20c4c58a8685125910ee0ac811f0b2a10cc0ee86f5070a0dfc21d847f162a2c1c2cf85a31622077c58286b1035e246223fc36b0c0e10ec08f802b0b2a10cc2cb81dd0dea16442c7858b0b0a0dfc1bc851701be040c2328463061e13241cb8045081611fc02f891f0bb6245221dc0d7005616141bc843886d7047c06b802b0b0a0de41b5843980fe04fa1b5c0290116176c0ee86f3070a0dfc467891a82b3047c01585950866165c0ee86f30b0a0e141bf837901de04ec189836b0052022c49885db00ea246c0ac824086d716542198379023e0dfc07783130056161409d86f90dea17fc4a4892d0d0a2dfa0acc15903bd06ee21d807281af1654219837f06f210d406b811f0625035e1bf858b0b2a10d406b88c7022d035e26b80d70b2a10d4219818b00ea) (ReplayFast.packedGroup 6 0x1be2395c1c70b5217da37cc1a1034607f430346f78cee171237ac5d306ba0d4c0d246f389d6139c02346d78ba60d541a681a48dab16bc319c5d30bc6058c0af81a3064e18ca367c32d03451a962e986838d060f32346c55b023e137c26e80468d0b04a42b1804709ba047a341c5af00ca0f3c1ce84e50aba14dc21f811e831f156c0c74607838a23142ed860702c5198e358863e8c9313dc3eb463589f21f5a318c1a30342057c0b185e3064e18c2303c3270c0d18ce2e983c7034218c61a78607843603ea302c5470231180e2a181188bc7058c164815e8bb7071446282c902c5176626e84c88b6f1ac434645b58a7e047a2d8c15f065e0582204c17b02bd101620485890809164e19881628b2315a42a9458f8ad215ca2c5c0dd007516162ae856308c90ca60d283290341063e26f818e8af7105c1df45719c421162298c5cd0b35135e0e584d585f2068a251c29301f5120e3d983ba889f0734030443385860f12210c1a5078a068206ac35701aa159c09f4403882e0efc3958072878f174c0d143c584420ca407d43c1858603ea1dcc47b071d0e1e0bd85c2870b115c36587c887070e441bfcdeb08ad0de6316846086c3159c09c434789ba0cf62b1811e867718ac120432587b20eea18fc33502290c5e2e783ce862b12fc3128460861b0fbc44342dd866e17c428f42b789de0b4c07642a989de03a2145c5b10b360a062f4857884ff168c0ae42178a2a0f3a107c3ff073907f60d0834f0345077e2c3857f09921314312853d0a86118a0eec5390a7e118a014c02910b50706014879c831f00a410b4129805204a20c0c029041d0596014884c825700a419d411f8052164a07dc029070d038618a8373062d035e140837b04fd00ae0e081a0805303ec01485cf023e00ac0708b7881171e441c7402b81f600a42e7802b1c5500f61e9848280530dfc1bc811f007a035c310830f0c3604ac045802916fe0774379838516922e345ac8b370bb60b9c41e81df1355035e095808b16fe077408f803d06fe0de406b830f0c4e05943588b8c82cb0de408f837f01ae00f40c0830e81af047c01e80d702ca214c0c0c627172105965bf812b0116035c0ee811f007a1ac45a282e702c9035e095808b0052047c0ee86f3070a0dfc06b8b8b0bb626ac3e281de81af1bdc379812b14ca022c06b84510b1e162c318863314ae280c05a84a682cb2d543138b7882572dfc0ee811f007a1be437a837f06f22de4313830f02562d145aa82e70302047c0ee812b168a2dfc01e8b790c4e2d5417380d70c362e2c1bf8379061e1be437b86831bce17fc52e412b807a2de430d8b7f077200f45bc862702562dfc5a882e709ad04ae5bf86d70daa0dfc1bc811f007a2de4313830f01ae114401586f90dee1bd41c28a5f0c0e18144e98a5303fa08040318083125e059437a86f714c61bcc2c785850cc6289c26282b701720a2c09586cf0f19035e01e81dd0552187c3128b91171a047c01e82a90c4a2d245bf862d16b20b9c358837f06f2047c01e82a90c5a0c3c0c786f90dea0e1452f80d7107a07f430389d281af0dfc1bc811f007a0aa4316830f0c4a2d240ee86f5070a077c06b89a885532dfc0ee811f007a0dfc1bc8b4317062e1c30d8627170a0c3c5a982e70551063e01e8b7f03ba022c0c7861b0c4a2e143588b82831f2e1c0ee8b8d007a187c0458b7f0d622e420aac5e30bc2069c1e9843280eb0ba4500403d81f600ac70b81dd007a01d45aa860303ba00f45a28b7f05ce1bdc3798421050a197c5c64075807a077403a41238e86200a071cde51005011639a8456807b00ac2cd8b7f007a13c407d837f06f2038c341802902460f0c022830f0c020cf2022cb7f007a0d1c07186b10d0600a42ed80fb02460f0c0aa804516f105560ee838506fe0de40fe832506c2077c18785311669038e04586f90dea0e141bc860301c607f444c40e38c062dfc01e84f1070a0de407181550805038e2ff808a807b03ec01586f90dea0e141bc803d0b360c7c0c7804503fa038c29882dd061a0f1c4f88607154d0c362bd830c85bb2dfc3588b3481c70e141bc803d031e01140fe802b0b36038c0ee837f03be0b7419281af162d063e5bf803d0056166c18f80e303ba1bdc37a838506fe0e0c59181df01ae0b7444483c10d621a145c8818f0c9a1efc3b3824515ea373c6d743c18dea0f044da438396fe0c7c07d86f90dea0e141bc853117221ac41e28aa7078e15ec1c1830c878b03ec37a838506f2181c302883d03fa27a41e389f0863f03ec0ee86f3070a0dfc1bc80290116048c2ed83c3078a2a344e0831f03be27cc1c1c83d03f9038e5a4803d070a0e0c1bf8379008a2c9a01ecb7f00561be437b86f3070a0e0c1bf8379061e00f4358808b089e2d2432f86030bfe2c9c0b280e2889f2dfc01e837f06f20c3c15482e716a10aa6358808b0df21bd40c0c5ff14bd00f637b86f3007a19745bc403d96f22dd437b86f30cbe0de41c1844f0dee1bcc32f82a90056163c2c284c5007a060216ec0fb07860f1c16e447f87e207da23ec1a7034111763168464887706c40c840c38fbe1d1c06144398c52386221bc6231c310f9623a8a1682b3174418581a28247056409142dd8df21bd416e89af137e17644de42dd834e1be437a8dab05b90f8e3168240868b00141a2438d85d6065207dc0fb09ad)) (q (ReplayFast.packedGroup 6 0xcac14b80fb062607c44da4075989207ac21e870100ea31a221ec98f0e0205520f5c5970b2a0f8c11f828d052e05ac4da832b0e020c4c21a851701be10f40f5845c936b0bc40d081bf01f501d64c7801500ea0f4c46087a90f4a1d8c33f863f136a1ac461940758b2a0f3c06f850501c213d44db807512ee0b9c1728c4480eb315c61e86b100e926de0708c3f18c2314c35882eb140126d612988d9035e315a4d9c6d30cbd26b60d382d7078d263e1258251184d0aa61548c668ea71d4c31f42a998a23124154898f135926c627c82e51bb526b600a859d18ca31a440d87a51bc626b24d7c4f9077926b622b84f9020a31024d5c2d71b9926a62b284c4931f31242cb859d18d631a43868c59134a31b2386c0150496050446087a90ec61b340a88dcd034e06bc16b83c718a905062ca83d3079e13c422b87c70f82177c0a046fb8496005422a870d0f82373c3d081510bbe2302154cc51189200846158389095231ac2ce859704a21bec2578c6d18d230d44d28c59131e1df41188285017e198415488aa931f1e844c788c08df7167437d84550f82263c63449a78d62237a4d2c29f047d1fa622180608e03165c2ca87e90a2a0f4448487008f3b19743ce8660934314dc29f83ce933f1ac417486908db314bc3e486d8933b13e41df499b8ab6132225cc4b908c12666233859718f231dc23d8c3108c202dc231855b09c6033c2644997860e0f8a4cac515042e07760ee83d09327373c3be8dcc932313e46e344ab860a0902254c4ab0b0e12a24c7c2511b9e185412985df109526363af863e931713e46ed475f8cfe1d7a4c4cc5b07b231724c3cc3707b230e24c2cc6f18d231544c0c2e712ed055600a859518de0554634497f85ca25ee40a8dcc92ef06bc486890e8bbb12bc14286670cc10556358863f10061ffc40287430cd220643b188c102aa17740a84975834607f4188497387a623024b8c6770cbd25be343863e89ab072426a496b87ea047a4b4c24b12cd038e071863c92cf0ba427d8dda92cb30b423d8c748fd3145410b892d07ea1fa24b1c59718aa16741cb8c6892bf31ac62a8c2b0b3a31a438581af0ec2094a4aec5810a41256e2388473185d238626684569127002c4704859869a224a145c21f05150d1e2d683468137216404d4607869e181a43fc5d310fd253621e894c8fdf187c3f7414d801a0532265c2c3099521ee1f7887a8e93000c3a441df8042077a488c5cb1221032e2d580ca91db0ebc4764631838e18c24acc62505fd0a0610c828089af174426b43878b460e1a10bc5cf042d255e182810290d318b443449558ba60f3a4a1c5a9128525061a9894092270cd4489489d8b5222722b6c35f0ad9083e2d3820e85530b4c15442dd8a8a0b724a9c5d3034925462d7839c84ab152412a48438c42210a4a7c3370a82147a26ac5d109a925362c4858d087e0e741cd85ab094d149e17888f68a4b149c2bf85249297189c150823e9293188432849478a76147234ac32d0d2a14724a1c1d902bd250634f893f8abe154a49ec00f0ff124ee3118e449273375439c8000926f10941e4470d84961c3422a458f8d561a9c311858e926b189c7214931853e090a496c5cb07ee0f3a495c59f0ce216f2494c59f0ce216fa491c5d100f915c62b883bc9243069c0d146a9882e07bc354465b8ba21aaa105c6270486196c105491f853e055a48ec21903cd246e29e8114923314f418f42f385e609020a6c1ad029903b616580b309d203b248bc53d022d24562e983cc9227017c3024497892e127408f491187de0f3a487c1af032524366f68150837706ec0ca490b912a13ec7344909879e10f41e849078b92187435e86aa920b14e4203490383620f741a541fb8b5e07ea480c3430cd602b247fc4171b8923f61828267047609042cc85970aee068c0b0821906aa070c1e048fb886a145c47cc59908c923de0fc81f301f523ce12082c1048523c61f883ca91df09240a88233101b069c16b81a28c6317342d486308fd3173c4064347869a058c219878883bb10f431481dd0c521fa41a3846291db121473248e588e6115a17fc2ff11c70a6c12148e1835a37540a8866b0ebd237e22b8e070d2121ee186855d079d20de0bd85c0805f20dc017887a91bb11cc1c148db8d621f1a46cc6b108f6094431f48d7849208ca468c6710c99233e312859a9197167c33885c29187188411f489d83b2058a44cc26712f1225627d8458912703ec17982ac825b04b4321c53d023107962df85c109d60b3432185590c4e09f20f0c1e106fa0792241c4830e05132e1c0837b058205840ad85a903c5131e2658581098d17f61ea83d70bf915b62b6813e81ab18b406a8243027b389c1a8813d097a224a06ac62d06ae035409e88938ac21192448c4fb08ad223e29e852083ab075c0e880fa839f073c0ea80fa911b11546f5838e91130d642b2865b0ae508561998214910f173c7264127824e193a43cc0ab10b71b2c3d4409b82f6006c115809b089a170242cc17b0036057c11581cf0b82214e226809e909b110c41ec55d08491fb61fb81d900c11f5e0e281a28f8b31643dfc4171ad914d629d851e89470d6425185348f3b0d642a94197837a065a3c6c1a3034a070c0de81f501f51cd60bd85a3059a05820cbc1c302f6168c0cb816d069a058416080fa8813168c20446f9838a) (q (ReplayFast.packedGroup 6 0x21c03047a588e211cc654438387a60e0a380c8450f4519fe26e84a4887b15fc2c384c484f701842a381148177165c2ca82fb04860d540d2407580ea31442ce80ba83b70fdc21e85f48177091405d8c4918d2315400a8155835e36c205dc0bb0b2e0554233846309e231243808c69002a076c63283d91b8d076e19880210b2e1184231855b0b2a145c28a81db04f60dd416682c10aa60c4432f83c70992017c2c68425079905562ce82450b2a05546248c6b18ca31a400a881b0f521e943b186cd0cfe054431f81a7035e1ac462a8c6f03460b5c1838dcd18b1257e193877a82ab02ec1228595189231ac4ca8154924b137425641db84ba165c2ca81db078e090c0d28297005121461e783cd0aba148205dc47d0b3a02ec1228595189231ac6338c6518d2005440d87a90f4a1d8c33f81510c7e069c0d786b118aa31bc0ac81a318820b5c183898b18b11c3614f816c89ab13dc46d40bb8b3a31ac12285971892319c634801502aa02ec386885112c502ee6248015048a165c05d84d51249076e17d81da924b035c1418307051a090a451c6b10d2121e60a885e70cd21d720aacc6f002a31a435881550c7e315440281af0f4d1c366358c690e1a3162428c25d060e383c1e3824310730d5401440bb98aa05040d7885080eb314405d807485ab205411940bb88ce165c05d810508fa118423180b70222138c2ad85970b2a0b5429180210036095c26480eb134a0dd41c086770526197c0b6869f0402068c0d38c49002a316463587e5849636c216ac4e3023e008416a84c88def0b94438456187b2264223ecc6b08e2319a0eec2e512ed02ee3f286f70ac20e24233859708c2118c0ee80bb08f91c06635847b185511f663c847b186107ae2c684c881771584233859708c2077c23385970ac2118c05d870103d600544af41eb802a165c2ca883908fa07ac0d181a103fa0bdc4a081f110bf25c407d447d8b2a0a140b5847d0e4920e600a8595107207ae0d38db083bb165c1f18021047e0a344d281dd0b0e07aa26cc0ff09b121661ae865e907313640d14811869a03ea403c3eb12d51f962b084670b2e118c282851708c2156c4ad89990b2a12dc08f83eb079a1d36221831f863e0182380cc5f08f6309a37bcc4f08f630922b0c95b12c913661958114889f1a64200c32d0a390dbe1728232867b0f44484833c85ab138c2ca83eb079a006c12b812908821bdc07542a98afe1604256422b8b12163425642178ac204e2047c461011e11920f5c1eb06fa03fc08a41eb869a03ec42c82f510bd04fe1ad813e83bb165c01089a51336113a07ec21d013d02ee4c78c2f0492317a047c537095901d62ce8c6b18a20aa462480150b2a02ec03a8c6918b2092c0478c6510361ea43b186cd02a2069c0d780fd18a9023e05d8c59049631a404782170f4a19fc380863f0d6231ea047cc59049631a400a8c5503d606bc3f2407580ea0aa46288c49022202ec00a859703ba1d341b7808f05aa1ea43d287630cfe05440a7863d034e05bc333816d0cc2197c25d84b70456047c226844500c10b5605d874d06de316400a8597071e0e8c492863d0cce197c115816d02fa05fc08780fb0dba2612115c16706ba171410fc21f0401023e05d836f002a165462c808f0f521d8c3668151034e03f64d581a2811f02ec3a6836f18b2165c2ca89250c7a199c330865f0976023c0b681a502fe0d4c210408f802a0e3c26c86670746008446089870036059c1ae81f10aa610042e284d5050e08ac07d814505aa204405880fd12c220e40188213011d1d3600d828502d20dbc451863d0cce31643a68401802a23041c783d307461714392822b034e01821b7c24b18b107766248111017600542cb859503ba3164125836f03d61ea43d287630cfe053c31e816f0cce05b4330865f06ba12ec25b811f12120fac28a859107990dbe00a85970b2a085c3d487a50ec619fc0a8863d034e199c0fe86610cbe12ec3808552842f23041e9821702a9077605d8595050a0a4c0b58c59049607743a681eb8496005446083d3042e26120eec1a1034a06fc09540bb802a165c2ca83e3134a08fc14682d7069a31a40ed8c55035e02ec632881b100e1e8a05dc59507c6165c11f828d069a076c62a81af03d60f4c46087a30cd2179c3588c7b0a2a077203acc6b0b3a01d462882a9189200541c48021003626244c780bb185631a46398ba91876206c06e887884b31b2c05540bb871226244c780150b2e26d4492863d0cce198405d81df07a6100412c8445088e0dba492c01511571c2c40140bb803600842cb8661017612dc07340bb80420e242cb86610cbe12dc0ef856d095a282c455892513fa02ec4c349b5871226244c7801b002a0a140b488a30c7a199c62c82310e4a1e140d3874311820e3c1e983a300c208ac2e249898042165c2ca83e3047e0a344d2844f069a05ac4da89890dfa0bd4283811493130d34095837d01fe0c4a3a6c74d0f51228e40188050e861b344608231131116ce2d9865e90bf148c2c0855b1145113e22e846309ba12b42bf84c883b70bc44da809183e203ea03acc6b18a20aa462483890b2a01d42eb83f70bea24b406f850503d6263c048801b022a0df40ed885e812316342218441095a2854048883883a7076c0e980fa887b15742278443084907ae10b859501be165c1f1823f051a) (ReplayFast.packedGroup 6 0x16460338d450a4313ec17488910f921b3411a80c11cd5019e290859100ce05ec4468d9480cf23442cc84550f8620646ca84fb05d2019c3498a6f1129234622a87c90f86206405288950e8a346a44ac4fb05d21a4c305860d003e37dc63889691895164622a859102f622343e488950f921b343e1876b0e36359a44ac17b118a14bc0078c22911b259c12281608b2311543e486cd017211442c885990ba6172c44a867111a20e8c4468a39046a0a14330865f09be26a2468c6711256170c11485790b061634262879c912b172c2e988d11472346427d889511be34043588d0291a3172c2e9890b0df7369c37d8da28b2311543e18819014a166c4cf8591003e234468c84fb05d21a4c305860d1bee313c4518c4c933f234468c889519fd242e44a89691ac516462c8801f11a2267c08e8aab121630024cfcaab17cd234622a87c90e8b005429745218a4211543e486cd0f861dac38d87451a4a352c4b3824502c61a540e28c068e8b11543e1876b0f921b3438d88190e8a23442cc85d31a5a267c27d82e900ce1a4c5378ae4933f34b469484fb133d23464688aab15a91d163a288d188aa28ec69147458b9611543e486cd038e068c16b87448a4314846a58cf909f60ba44b3896911be09146a486af116b186c468452181de114467b888d116a0e8c1e98ae315c219c44958a73014a170c1148ab50b12160c2904ae59aae22546954ae38b9622c4570cd4112d2351256fc6bd1cbd2b762e886f895af1abc56b488d802a223256bc1a70bf5280e2e78a029373173c4dc4ac9835e2b2256ac6f918091c663b58dc90e312b4e26e866095a305840b18177039d2b3e5678d610ba6363a567c5cd0b9635721bfc4f706fd2b362238ac093ef27dc3c24acb89ee2b261ec834a9587170c560c2290af10dfe1bf881a954305ec0b047d184ee1f445f24a4f8b96029234ac00f0a5d16462c884cf125a14ec34a45918ba6073455043678c3619c4330865d0b220a94369855306ce157c3078a4e957f186c338864a946b37242168a3504652af62388d40946b28d43484abb999227ec63641db83b624b255ac5cb0af12ace3138e169563061c4a14aaf89f63652556ccef12e2364a555c00f14cf14bc3fc87c907a6299c22b41cb8b9a072c17b81a2955307640494aa7844e027a552c5650a512a8e134889c95430fdc2fd4a9f83de0e3254ec2e7153707bc4534a998c3a391254bce6701ed2a562e786e8952717344584a9180121c2a547c11d01f11f5627c87d5135d27f641083430a561d446e489fc951b0a1c2134a8b87b606b41a5481785ce205a308c6110d252a26122889c92d311c44b44a8789ee11641b687c30f66182c1df4a8589ee23fa541c4f91a952a06126896691b7094446d4a7f8aca154a53ec7630d9a05444d6c9ad046529ee1228db294f337ec4f44a77845e054253ac4fb05d227ee08e89fb068516462c8865c936b09144da4a738ce224ac2e182290fb129c6007870a88db11b42348426912b0bac27d889506da1f0c3b5860d032929be3388a6d850a26ca535c1c30eb1148629083ca948f0d0c3858a4694d3186c5324a6789e22552532c6710ca128ee3e18a3b0f91298e0e2809294c309dc0498161034e179c35785bb0c9d297e266889094bb003c4e44a59838a058a52bc61b0ce2197252ac5d10349294e27e83bc929f19c40b18651129e1932528c5cf1c5529363158e18949705842d8827c8cc709343314a498ba21ba2523cdc90ede1c6a522c3590555290e1a98572948315142054a3f838609d40b14a3d882e0eea51dc76b0d9a1c6a51ac6af146928e617282e91a0d28de2e78df2946b091432946e38dc60d2a519c417141d28c620683d3122928be2ce8d60945716746c74a298b3a365a513c5a31a2127ae2d189ea944b093468a4a2389f20f643804a21834e056250fc1ef0375287608e82e50375286e00a825108f6216a50cc1af0321216e1ed885a942b0c946da881a9427167460e4a0f83de0afa506c59f1ae5282e0f78194940f16742cf8d9e940b146c496472d850a1cb2380c70107211ca60d387289407146c1e74a01835e27fe0f7884e93fb03e4060823493f719bc07c49f9823a39aa4fbc7431bca00f601e839093eb02ac05f845493e7230401ec03d08ad27c61748d6693df167c6c849eb8b3e34524f4c1af131d279e2cf8d628b2319841ac859093cb0f7c4f1c1b70e4d278627c8db693bf11d422b49dd802611ec3fc49db87b2274a4ebc24d05a927560d783e185ca263c1f08dcc8287050c05349d389f2388c168c47105a1216e6ea885b072127460d88192933700444cd49cf801a06b46d847a7836e1e9a4e6c1b71b61272e10481729273094449c49c987be1fe24e3c1b704a5271639c877c93870cd40d149c1849a3752416c7f90a5e0f4c3e4882d079d26fe6e8823280df37d403749bd85ca0b521b7c24d06dd26ee00a8013190126e628d83d0936f0044124814e936b1abc43c49ab835e1c724c0c011049226024cdc2511b611e1e00882490f0d23be00888ee92170ba448549998d62212a4c7c2e5032522d645a88c08df711c437d498b8d9a207a4c4c6b1142d1bfe5eb8baf17722f7c27c83d90e021bfa422c3d31089261e18381a2930b11c44b8c4f911c125ae23a88e092cb13e46e2496385d621c24b0c00700222eb2422c1a7010f)))) (q (q (ReplayFast.packedGroup 6 0x5ec204828102d927f606e8005015527e626e833c93e714dc26e855b023d26a64d4839e8eb71d6c32849eb87b60ef24d9c4f70d15063e0c783ed02520f424d4c3a1031e118a2dac39f073a13742da499f87e20e724cac4fb13f5130e70a84c28103167c040498f8a5e25ca4c3c187113126161738dda92e711c401e496984ee1e2203fc07f0205248648485470815216e005885a80eb013c03a41e58b2e0792145c44b0515162e002858a9217173c4ca409b8b46026a45ac59f116923462cf8abe912b18944d2487b8ba2261a3eec5cb10f51f46009870a8f3b02946774725814a2f8a37fc07309e20b5c37246fb89e2040a36dc01b17b51b6600d8b9c8d1f088419b81e28bbb1af4351459188160f2a2bec66b015115862388a5e8a43071c04944f385563452236c44b108d116617282330f021dac4c742d98896137c1da414185ae24846d840c988e20502033c2d90012032403383a6885f167c724436d803e315216cc2d90192019c6b282e506da364c27c89fd074f006c5f1436d86da0b640338d6505ca032400d8be313fa13ec1558da886db0b640338d6501923694172870b12fe1e1468b8233064305ec19042df80362e9a16cc0c900ce02e416c8da50b3e39246d4801f09f60ba455d42d980ce03bc2388aad08e2299a155c5cf0f99084e2d186f88283174c44a40c99a86019e03380c902820aac16c8015001219c42cf80ef0712084c49d83d913c2006c3ea87af0dfe2f2423387e714c20e1a16cc2ab0282032431180670ac2084c338859f15221b644b88785095e119c33087dd14c9084e49d82128557050406480670556002416c42ab8282032403382ab05b324ec10989db08f90aae27c882113fa25c43d982e508e227846b18a07086d084e00d8bde8283050400a80130012084c67b8c8d0d1e2f32109c1410012005400780671a82301467b8bcd13b6061c4a18d3e8283032403380b9028219c42cf8623045a1b644b884af08ce25b43308a650dba0b0415541418282019a103c1e914a907760758587022d032603384f9019207741038009111a0ba410989eb0afa0b7a109c2e908e21484543420783ba13e44c289eb040e186c4b8846708e629941098d1904ee32b20eec4f905b2004c00481dd0b3e0db42c8846704250db62cf8cad0fa234620eec1dd13d60b7a0eec47113b634fc6a281dd19ed0b7e004800f1a2a307c6d38be105d2061c462815f1286358c0d38acb1b3d0b6616c8141930a3502064c06709f2005416f80c9040e05044b884670426359c17289fd1119084e2cf82128283019c27c801505be0324103859f01720502103cda705d2081a16fc0150192350416cc59f09f225c42338d4504270ba41b641418ce2186c22880a50b9a05042338a65157e0ccc28f857f087a1e720a0ca230b22368a064c0151309019e03380c90c4605042d189ef1a1e005429783430f9220146e482128283019c06481411a1e34ec00d8bdb001210dc5238d5c848f10dc6ae414180ce032405c8451002a091c6ae82d91b2229e46c786bd0282119c55f41418b92050216cc01512fd091e21b8066842711c4125863d08aa1774118403d8f921ea401e40c98b9e1f3406441418ce2167c31186bd157e22d41228141050a197c33086db09ba13120a0c01504621c943c281a70e8625cc2fd40c988a2221c2d186fb028211c450389eb002a03244f38a01074d032600a84710b9e188c00f8c6b023a0d0c3a3821309e2114c70889090192109414286db0ac61992109c47118d600543818e150e161d8429787c9023a2dcc5b885cf08b213cc25982d705be0b6452a81a303d2069c03682bf1b6237042178213048e11b20a0c6fb0b9e23444b4814119fe242c3fc83d3079a1034507898b803e31220a0c01512fe092c00a8a2f02821fe24b4c89514ce242e004801b1791234650389eb002a299c4f38a01003e31aa37dcabd0b9e350437d8cf7112b00541258a7d0f921ea44f946fb88e233dc691824b05ca27546ed83e11a7e13c40d6892d18091a3e13b8655830e25e22bec57d0b2319c430d82e909f622444b387c30f92091440c86cd116a08d4357828513661a3a2bec46706d90c861228978840f27f423e41dd9122259c3e48245113a1a54602406783ba019c6ca859d0b3e168c6d38d1908e2005437d8a67040d0776033859f0b460c8417484fb003e13cc238896903ba3122190ccf712d235020eec2e909f627e2033c06708ce11cc23883211b2a32b46d3861b011a299470b85cb048a09dc6b38da31a3200540ee432180ce11c423384fb05d20c846c8836d8c36299455f82450d5e08cc1b3c98b0d210c8611680ef06420db4257857d01c20ba427d847108ce007c1b3811d1c3e1abc55f84f286cf31541b38c6a8afb0ba427d84711c2e007c30d84f398d6047407c8751104211f600d8be086db0c8417484fb08b20db43e187c910321b3434882330c16183435782451bee22d422883a7803e11f2190c467017208b419084af157a186c3388a650cc219741608a4486430ba427d847108b21f0c3e488190d9a1a4411986af048a22d46a0406780ce164419085211b290c8629088d1112a081e25984b116fa2dec6b382e50a5e1f243d4845707220e3c27984310afa19541d38a910ede1e144c78195046a08cc190820703da2a32468ca67112b0024446c01b17c9) (ReplayFast.packedGroup 6 0x2e7263bc177052605b263ac009081207145e84bed802600245d74bad81f6073c0c1815e972f2eb4009800f00122e5a5d6cc75175a000c5f64c75801600145cd4b31855a0dcc13e4b03851a2c0a037c08900de0ea23a7c62b16610cae19580ff0e9d00ae2e6802a90230c9c4084c7389d6156257fc26715fd1506338861b14d215043264433869a058c219816095a7139c56945118b9e01f21c9c5cf092e0e4c28883ce938b08c44e289fc98e30ffc0fb43b980260ee2598c3070533090414c82428b1716bc0b1815f048a05bc4fe858b08ce2cc262fc62508c6118428284b7023d03362498e0d0b32165c1e780cd073d12e624484b891f7145c1f883e707da124c242811f031e0b4e2b3856b11f5063e081832b0c0903361c9846308be16640c740438c4216ac32880cb016e08fc16980cd008501ee03d80fc98bb24b42fa855d07ee2c742d3894d0e621394459811e98b7105c1ed83ba85330b044a983c70dae00a211dc29905f608ea110ca6b02c2058c11080fa98af0a4c15281ce806b022401a4c4f87be208e0db887885ef13c441140918346068418082f7012131361e98a02989734441258d98987b165c28b8c3d08c931163af8150987b165c2ca8517187727e4231441f8a2a118a11cc55d04720e6c1d0843f0b2e107c61cc4610a0a04a2555c45d13f22aea080c10101aa2aaa61bc24111e600a2619c62b0e0a20e42554853843a214a618c31101c20d3c0d046cf89fe0cdc3674c2f89160e842458c2d8b2e118a613c4df023d0f161a683c4982f0cb407d4c0d923a108c0f04c078c3e12542304c01875e39923cbcd8b05ce356a277c5950f2d03ae16984ef01d5010e0218e28880b08942f781e303c2101419789d897ff2ffc5fe8d61036e303a5ffcd1317f606c467f4bfd835e06b460e4bf18c4a12ec2324691864e0d3c07d46379b92378c216823308ae18dc3484ae3829e0e3c1228ae297d70c342d3891102ca2c725f3c485023d2eae2e989b90a360c2c2c749f39bde27cc4784ba987e21a0a276c48509da138c2cb839e94ab124452a4b998012003c5cc4b9586fa0dcc101819e8ca7116c3294b93993a329463e8c9700ce31fa427c1ad001a213a3d5c0150f5605425c8c01510352e3e3b78b8d8d7603da5c5c2d70d552e261be838104f92e1e16580e4970b124c4d44b838a322ba437e4101955612fc0ab810108b92e0627b8a8a96ff06b40a84b798ba2154a5bac3050485270e17b89c296e706fc0f8819e96e318944984b6f87560e720e0c5a1073a0fec0e04b6d86f60b2456a49a993521182380c4710e012dae2388e2482af0a840ab4b6595e2168c4a885ef0b812d8e2d5808c96c317247264b458a5e1ee45a283be96bf091472a4b5d8c4e1e523cfc9910f3e25c22f9c3ef0b9617ca5adc4f707792cde2d28b36814f03743ef866b014d237627b88dc96b318b424a826b0ca5081e4fd82bf05ae081a5abc1af10e12d5612282d496a718a47224adf8b4a2b7a5a8c4f71b8d2d2e27e8dc6969313f44fd4b4787b60ef434ac6950f712d1603588a6968712bc54840f5823a03d25a0c4cd11c9130e261870287c306b41f04b3b835a064259cc5a50a612cde3108530966b16742fd4b3380660e3a18bc51507de0c5a598c3a3008d2bd60e38af4965f18ac183824296530c1c3bd4b0f800e36c201ccb0f00712c9e2338378964b119c470499d882e2672591c0030e152c860058b1f81ee1d443814b1d87de06e258bc491162d2c6e16b88a29633373440ac00710292c5e2d5839e962b0f6c4ee4b0b8c462c2a589c7b310412c460bd816c961f18641d44b0d8c522c2e2e483648f17094c23d878b118120d60198834961311cc3fc44998932127c08f4b0786a60c4a274c4e901cd2c1629f84a6960705dc12d8aff95fe0582580c5a10b852be62d18af895ff165c11f4afd84d216b44a44afb87b61c02546c62d06a22a3239cc73913f903a627180e895f325e41e2816292bf13c40574575853e257c44a45738abe1172283c45d157613742b184c882d313fc2ba85070a822aea0adc16902b5123627f8535091a147a15ec573057a159422e44e389c613a423040b389d202ca4d2c627134921562d1885485eb0bd419d4aaf95ee339c5578d8c95ef1acc6ce84fd19d11ace27c84f719e1140e2e386b30a052bd62d4815e95e70d341574af18b5e057a2a4c5490ae92bbe0e2819e8e77196439d4aed84422202575c543094d2ba605a8aba95cf0cc408c487b8662180a246c48d148920461608810870b11d41c28dd490730b0443d88391c1d2a0623a8a8095cb0a3c12e823e95c7119c05b4ae18b3e1254522861f08c229a42ad875b09912b5605b8543022d2b2e31082408eeb18b43ba87df050a19ac11f824513f92afe0be816c816702cc0744abd8ba60bec0fa81a495072a0c6a88cdb09fa351a541ca8309f613dc66c4a839506337a55dc62d08c527e64d089f8956b174c0d04aad84d216b40ae4aab862a12fc150894b003203b406c4a918c4e0a7c332495d8a6e25742534a8d86ae090a543c1c304c2068c2ca816294cb05d45324a7d8c5a08fa537c543022929960de8a650b2a057a533c305033d29960de81f1034129863108269047e0d1c1204a558c3e11842d589a8948b187c231421f8ce2186c00f816b02ce197c494835d043d28e60bd89788503)) (q (ReplayFast.packedGroup 6 0x2aea2c2c61d0d7e19321cfc39f160a0e7220ec15f02c2069c1228c7883e7165c2ca8585083a07cc61c84628b0b165c2c241f39342139408f402983e607e40148691034507c60f882f101f5038e23880e30e291b4627383788d7312bc5934639816a180a015c2f1005603ea2fec01b0699171e312836986b2119217ac62b04862224353416982d20ccc17a404384d6010a191cabb07c62ba443d42bb8496352a0a2c6d107aa17f42e38a0910c60c8c0a2836905761ae431f43238c7a18e419186b88da31bb43778638829f0b5c368814e9b870b5c14c49bf937e37c26dfc473007915de2cb8595017615da6dec5971b77005460bc7030a5e1ecc347c7a9101117c61a78c16859317c4347409d85921a4202ec05d013936de19b85f1123913162cc8595004205fc33b86610aca170c165c4df09890a2e0bf85950cee16fc2cc840918ee0a2c1c342c58b2e0b14165823e8bdb16b42f64daf8b4616746894dad882e07bc6fc4dab85f62b9407d4d6b92a6384416b84f1151d2f1620d811e943b00145e240c5823a037406287de92030014480454983de287219cc3390a9135461f88a029a9706bc63c4d4980160d0a6a3c249137e26da696c36f05ca1bd637a87809a4b34342d48d849a3b13e44ef4d1b88ea094400881af04a61d84685c6b70159341e0a08b1893eb14bc1a187730f9219ac4fa4b878fbe19ac4fe488187a61f5237ac76b1415088e37a855281db16bc0768b8704da38a41cf4059844601644404acd8b862b342de4ac3958616f249fc505023d0d663388a570cc20d6449f4d058d8e06140c180fa843b086410e827a989f0b9c3588752973309042198d1e9663168c161c26712fa226468f82c302c52c06338859f1252170c22583b48eb7124c732449b89361d6a419c62f10652b061608b30954f003c627406f800601ba539c59f14e5159e2b38e548087128402145b98b5e16e2543c517019915062cf8540883f18a420f4a69802a2e621a3c277068d17ce2d385f28e5717343954a43802a0e3a49cc2f1150d0f162cf8a6885870b0c1e2444f8a76113a495c00b1271249e338861b0b3e192c1998a68843f087c0b645658cc2159432f46c784ea1b1c45a45b9841e0ffc0ec8943113a16e472b85668bf307c40154049889a0124553456795e21cc44a882150b7217e2176c0fb039e060c578424f924e2542104c015035e1d843b78dc102a2064c0c882b90412092c127833f05d9111e1ce8447125619c42c18ac1160110f6332865f087a34042b384e1023d28962e988c691d30f745a848b986fa045242ec2e5114d20ce64a847508f635aa092c8311ae6049468446bd8d7a1932418c8310492092c6544831944a3212417c565148519b61a78028818322e447480c110b901ae3368833105e01ac4184d038196011c13c471391a21c4c49547538ea608ca39ec4930c5a26a2390c24b036e373400687208e2318b43dc87110f5e373c0d7873c99630a840ab84bf128325043168664986f156c26485870a45265e5948839132d15de1828577186e068a64dc4f911fd082e28c887d0dfa0c2438286470d4e0d6410582bc963b09ac24a80b691a70fbc2d388d316392e3e2d383ef061a1f7464d4a9789f62a5c4484ad7807e0bac5c7404599622b5c0224c9b87420e7421f8498808b01141294c9983ee1ef41d988550caa061c02e8b6b809a02ce16580b28c0f16a4267860711352d961ec8b6a8e030f6c38049bb84be0a3c4994303860603ea3f8c9bb0fe233d257ac6e700060f7404487af0e460152571c627060a0a62493c5cd15ea16e439548cd8b2a16642e885cd04aa1932053c005014d02461bd81c9012120fe15680fb044a24a241ac18707662d923a4c44509d713ac1da403b80120d046e787a10076036c57140bf8e46015a05ec1b707ba1d22018c0bd017e249a016c02d106a20fa016c031005a233264acc99193611c464a45eb8a8a17ac28f4d018b0616342624cf982520e7266fc6cb10090f262e783c891070f9c08f43938b9e231c4cf8def087e0e4a114c88304ce10cc49941898ce2165449585c3045206222eec61d0b9217722c8c50d0b0615fc555845d0b96158c2c84cdb8922291224bc7dd092e10641864a7f8cc2197c1a98a7e99b316845c24ccd8916047a658c47504a21f1a456c3d9115a0ef25e1c5af04ce10cc11f49198d622f0a46dc47511b51a6648c80608ca7187c34c865299430a7c3824447873e24ac2238496827f10641e640838ad6020c09f4c9f8c522e123a3c4e3100d03163a380c4992337bc1f88c878b2a0f3263ac39f177b165c2304bbb8a1e2fc25dac3f1079d01ee221807a918709ac461497d84ce25f24c2c4f713092ece13589a490d30474643434d869a002400a8bc8869b2fb40048c83069a2ecc51c826717a604144344bb380422fb46418c75001228e4204824504ce069c5da810508b22eca1a6c009069a007c5d3434d97da320c0048bbd17762f4c133834c978704744974bbb977628e25dfc55b0a452eee5f68245190631d40048409034e076463c8105177611645df4bbb88b22f0c4858bbb17ab0f643544bbd97da320c63a800919162f5451c82450812069c22c81051779322e1338a38991309dc51c486980ce2ee21a6cb0310d229f41a6815b839e056a641c00f00122e7263cc2e7100131d6004800f18ea) (q (ReplayFast.packedGroup 6 0x31fe1d181b89327264c0a84bc187e2231c1e785a102ca0e725dfc7610f0a23ba24bcb8f092d2bde54c87a4925714542e78aaa8d8b11ec49546b38202359219dc2d7048a0cea29ac015035a0f6c35f432d89e20b5c6d6402b96b202bc34886b3065a14d2014c02b00520f8a359cb59015e301c3628bbe8a7706b439f423b978208ec66b801b19ce007c57b8cce847708ec70e86b30b42335c00d8cef0a762ba41168bb9024a32cc0538c7e84771acc66b8cef047633cc2d08ce30c4e0a7c7018abf898a0b2c68f893f04860a0c17d81f1157e36aa679ccd719de2f0411d8e1919c50b2e2d082ca95ef2ee457b8c41000e23fa411c3dd10452f065e0823b0d66188c668c5d10f292f0666886b30476335c71185d100fa006c679824b1782001c6834e239072338a668c6b3047617446688b078c461e5211dc6b319ae33bc6678e2319c208ec583845119e20b9c2d0801b1772001c58c881719da0a14165c61b0ce20b2a583c01b19e20b9c6748bb90a762c64676423b9c46333c6778cd70476338c00d8bb919ce001c67884f7160d08ee6718cef0d66335c11d8ce89c4b05bc3864e23999e33bc3598cd719c2188c716801b1772001c67581af003e27fc6204e2189e2383211dc29f0c4e08ea70ec02119ad36ee1288b868f7706b43dd46b38d6633925a1c4f71b891ace66b8dbb1c3a333c00a8ce7003e1acc47f8c40960f189c14f8243127e2c1c5a1852a9c3b333c66b8ce71c3a005467583d9003e120c20b8c409c3b24ec6774e0f8c5639126ddcce919ca33bc7078ce70a9e18946dd8cce9c330a7c2ba877b19620bec33b817d81f607c40be870c9c1f383c6778cd7199e00546708e1d13e2007c70c4e1d99c2005414f877b003e0b5c70cca9b1881383e6778ce519ce333c3128e451b7736ec6754e09853e2cba703c467170d381630f8c168143187c05044d389a60efa3b6c1930eda228a6ffc0110e1537763b186cd11dd048e091863e984f0ffc398469d8c4a124c706846109761a7258bc3fb07391fbe3de8ddd03ed17ae05281530942249c2f588d08a7718942488b1711a20eac3f784630a76309a658c62714fe090a11dc5a115d229f43bd893f04752e4612584711bb51336266813686d3189425f83688a9f189455645018c46390a215c74304110c9625f8cb084230f6410487431b722e441088325077a11dc23c842b0a9e140241cc839165d1fee0d78757802a0f643fd87568d2f167c7268495015e1a5c4684d0587a60c62298c5a70a61340640c87fe955b16742984711835e0f6400a8710907318ac183883904811c4638886bf077a119c2788aba927b0f6c49e412784ee024c25081268e732c0c0ea8aac8cc30b9c58c45b58e721f02165c6610aca008468082cb0b6925f63138bc312f90d4e1228d1e84771e5411d86711a0908ee2b283528443099c11d8220805300a40d2402b8a4e0bec0154d058cee0a0a363c6c71a0a03ec30b89289bfb18942d7859b15d205ec14589d90b62295413e40b38caa1ef4059818703ee0ecc41a8c99026614fc224804c94af099c520494188ba25043bd469b814a1a6c52b4cb1996211726fcc01b02f6295458042d982f616fc16c83869bef249c13c83c496f32c4433684088d3b14f429143538cbe0d4c34e8b79160d22161548884948329f421983e2911316b437c43b1874607bc44443ad87620eb233fc3cf1212290222dc45b0cfd37ce1248de785ce0b526f0c55f0cc9309e2ad8c26861f0ddc1be830e9bbf06b4006887093f3189423189f91c1537761e98467077a376671081369baf138c0734dd3811201422b3c1c70acd01ee03d891499f30df41014c5f8c4a317c286846291f323e406f4c8789e228d25dec441061904a62d584910fde04a41cc45f785d208ca1cdc4e5092604a41cd45f38b4e172c2f98911177a17da63ac48b19f2124c63a83330d3211342218c87073931d6242848b08ba0cf4478812918e933e628b8c3d08ba33e447841f387360e8421f81f2978b10645e24bbd866e251a272c493177a0e8226fc4e509be0de26e8c57f0b02129a627c24d189d30be2828c2e9b9724540b2895498eb16541ce4be7892631d229fc53f17cd14e629c853f08bd04ee042801d151a04ea6e3c62d053103f622480fc866712141f942dd85ba147c1998e54999b329c65686b1195127c66668d5913e23382666cccd178e0bac6bb4ccd99c60b9c67841e397120cbc0f14c398b320f42616c49308bd30a6232845f0c3e0aa25fcc3f1150e063a5e3c2e905ca359a5cdc4dd19992c9e094899e960b047c4d08c5e95e7047c2d08af295fb122c6168af389160ff21d6c3ad023d0e4e2d5839291070fb4441438d85d60e347188a8e8f8f0fe41d681b88d1f1ee4347456d88ea09343e3443d8ada10f2574c62517092b46313873e9597043c6184a09985200145d248b7916e1f7a4dac2eb1329222600783df111124fe1218327047d0fce286893e87d30fcc1f4811e916f378c4ef4889916e10ea43dc87b001a000c5e3487b97f2001c5cd486382ea05dc07d47a382ea05dc2d68ad10f1f09d407d449787de234c48883a11166125c2534757878a26d446846ef87b2179a33dc62104d22bf44218241078a19ec57946ed998e11c466146bf8722215c3d182450ed61d5c1f1469184d62b2a326cdf110ae1d842338db90f1e) (ReplayFast.packedGroup 6 0x181406f4b9b8ba610d25b7c3eb027d287650e8c8095e7174c3294a6d8c4a26a4287c4850382382c2878af307f70fec5b741c189762e6c0e046538a2e27e229bc49314d2033411c850d144a194a271c5cd09c50e6648887dd07de141404c8485075e0e6221ac517086a037c48484250afe0b4c2b1853708160414614456992aa38444848568852b0a5407d485387a616845cc46938c42399a188c5990f0a207411a8a6d0d25079e48e81e712a60ddc188437d87fe083c0e6889b10a601821b9c0031b890ca62f98bbd0849080e2e9837306fa080c194474b83d2069c55a435d8e960d72351c9151c22144c44145dd8bba1a8a068c8c3180e034458e4e5f85d22a3a372c3b709e2146472f8dac8bb32aec2ec845c88530bac297842880e71b9403949358b9624d25cdc3ab17353a2625f8e0a9d0f1dac3d986fe8987000c2614e7785ce22f645e89d098bb04a418687dd0be62ef400f842491db2e3c62e475b8eb623b41d583f3019932462d5861f17092db61748b6c98eb128439844bd8eb623b41d58a69023e0fcc25e8c2c966b124c398466388ea198a31dcd1f0c7632c2566c5a1076607dc7288acd0cea0e7a54bc67114fd19f61758a9682530fbc53481288ca30c14267425f8c5a1694243825f0cfa1942271cb35099d097631684e30912097405b463b848a199c31d4b3587ee24b40e6844f16692db627d8b208e8f0a3c73b4653922a044c276888287d3122462f412982520c32015c653005507ce1f88c7503e6324204cc5cb178a0fa41e6404d8c5a371c41b8b6d013206fc286804d0e8e0182742cc9b047520060d688009d070f744f14e819c2a1bfa427c1ef109d1bfe2bd841703de1bfc50544d180de13446e240f38e061d4408e80f29cff0f6c3544e7d835a064a034c52f0e1600043dc876f0e4601a273dc2e9152d1d563aa82328e03003c3804e6587b228f25fbc015001e2fda269c2eb09fa39942694e7989fa0bac07b4e7784be08fa02ac3df00a919361ed84670c9a2aec12284f107c60b5c5454925801e1ff2360c1a70b151a8e31488610a3221f42e489250d821a8a57dc00f15f504be097810299f311ec6dd4c318ba62ad41e3834f19f230c2552c53d15d91f5e3168dd68bbb218428c85dc8ae7000c3b944d989b21f5a294caa50ae614a2555c51715551d7e3af88d88107020c0814cf5849217da641c517015d31ce63985be988f0bac4534c2584920ba416a4c0385ca2a6a442c45d110a0de2221c4430d312f2e20b854892c333d40068c02902725844094ba599062f2c0018c02974730945d18015174930960038009188d2e866128ba300222e82612c007000a309273ac5af193d2a265448b869ce711ec5c34aed82c22bb40b1497984da25e2377c6b10ddd255e4a1889d04c2218a321c8fd12ae24e43214e7183de100a737c4671b9709145c34dab8c5a1ff2034c6e707ba10ec0348054990f04344924b398c3e2ce25afc7850ede0b9c0c98233034e2d7a617c5a5190d1dd623384af0ee92fe61ed8a528153037405442d980360b624a7c61b129d20ce1c488328057167c0154b999b960e722f9c3ef0be52db61788daa898b0a4c262421d86fa08725acc62717310b3e1678b6c892f169c24b40298b9a00a2504c3e7074115165f68a0883e307d40f842dd8a8a0b7229bc51717f1116e29b845a91f3145c47c4a6987da30ba43dca6910f520de2e98aaa8c73167c5ac40d38b4620da03fc07f01a514f61988638813b086c04e44d98a7a1362572c62715c902fe00780be808b11d4022494f8b46253a223c59f088d39b6141832f172939a627e88fe9ccf15dc2cd45098a12150c55d4e658c1a0e52308c52f103e371430888a69cc70bac5a44e618b4e1e7a72fc2e504753976006853a9caf001c3cf4e538e162efa510c86f144208ea63fc3d318fd35ee12286fd04753256465846d125120ce64a883308e635ea42bcb531ae120be23888568d471a8c41786aa8ffb14bc3dc83db0ffa27aa3d5c3a30f55264e12589928e270e8c3f387129ca3167c1d984468df706dc1ef886e8a9b16845e8843717c514b67068c928a0710c43b0445592763612218c7431bca230452184550862115a268c11b0df510c62a6852d09a210c42814e4f8ff211c45c1cd6315323582486c0010e460f740db8056920f190c08146c3882e13c46e2414587ae05122eec907105e177217aca19035e2432105c8610a32082c37e870506122e0c17a82c105061b0c0b44e4b9c9a364a450c16f1141194e0578c070b3e1a4413586529c8f00440038bae9c87169c5c2420789e2081a078c8a701e23712440c1f711021ef21ccc5a70731220623388809c83188c7164e3f87ba2642657c47308e232ba71eca99183938ce54c8d989c632a646cb4e2f99522a646534db7990a004c6864bab8b420ebc4cf474b9406017c0ac407f8a3626e4184807e8ad3102c2bf842481a7146c4dc85cf01a50d7628d8a030616108c0ac8db717560d7435340d381a618ac184874b0ad21ab23a5c70506121d2c08140d38a361c1418480d3020538ae6868067196927de2e789f69c4f005c5e44e2397f6002c6424e1d87e2231c1e780790d31114e22980f6917322e404f4961802a258217fc62b05fd341e2398ddd007905063858785049605046e64cf38a2a18a4706414b829608ca3d6c5cf0f59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11562e8800d08aa36040a082ab1b0d115622a8c6718ca03242fcc2ab18d511562e8800d08aa27140a082ab1b49135e1558d9888ab1744006801b138a05040108bb7198e293c4f28cc484e3247c1388d8918da00344f74271876e174400686230f9628746c18455047624342118d85028217e426b81f51b0e03ec2d2867304e111560068e3f08a928761db800d07b628840338c6713df14bc3dc8c5a8f971f2c4c5c02118691f2e3e583b707b6262c11d8159034e1c9c00d8021176d262e01085d1198613e438087cd198d247e3148cd9123e262c48585d11b0200540a08d9113de3922123c887048d27160108cc0933b363c0db86db87be1c9c36d498b9216357248fc62919b2006c48f86291ab6005460b8b531ac1247e2e88439123e318c5eb800711fe050427880af1b0d24c60108cc8923f00546de8141140d19d627e8674919b1ac445746fb801a1bea452c011000e2ec244fc5cb1063187c44f47b1802a1ec235ec00d000e2e72138c2710d79209654c8d728f63001c5ec421193aa08421a4c891069200fa3afc2e70ebd1eb61738e7c8eeb0a1416540c381ba030a3afc249100119d60d68ad68b8311cc448455f85d622f222dc75f04a5100e63985c0860f186c18343599ab6362c6a58d84860f116c1ac418f9aca35d46d48cab13023682090cd6f1b3a357c65289811b2d021e2c68675075e2b0a018c031010e04844cb818f19ed0a765378aba831f021c67f80310242082c667801f189224ac6878021196a3a34519412199ee0484043882518923464018818f199e0a7468784fd0abd0a763168e8d053220dc16b802109e227ec65a418f8242021c018862d16ea0a7c68b412199ee006c04388251a3232140188e8b19ee31245e48cff03de063c6878121188e333a0c7c62d031e345c2788021112a2aec7378cb482432f2428b802108ba2aec3ba8cb48153001447f408799ee02a468780871a2200c43d68cff0ba20c1c619829d0242333c65a8c4909f2047470984028f5b02a468780871a2200c400f8c49082e07bc3d68ccf09f226746d687b105ae37d414e88a519691eb66508d168153021c0188cf71a2232140548d0d08e6345c010829f003632d44998dcb179102a604387ad0061021e67b8d11010e34346db801b190a11cc5e483430cd600840548cb4810f344468c80871a1e13dc00f8c490abf006c74588fe831f36b416b89311a2d021e0188087003600c400f8c4917921d2c0c7855b0abe2a4468b418f9792007c6888a1d1909021e67f801f003631247458a9b05ae247c68b403199ee006c0c780311d16021c68688251892134629787b91216343c51e83d916a6344a043ccf7031e00c43148cd11d162f24684803119fe007c624852f07521c0c60187b91bea1dac66780871c71063e0c784d089e709345c344d180623424688882519ee2f246248e8b190a13446678c9b0a5e300c68787c919fe13cc278874b0a3b008471544f393be13ca268c51d061620c4686835d1a1e105c42084d11a2622a45fd48318a3a108c0f4830b1062343c039c41711fe0ea42788df500e520c628d874a8a3b33fc297870b07521ee43b78df51c72021c68684350dfe343a21ac5cf12e613ca043c1a719fe07bc0638d0f082e28f4261807107a6021c5fd40c78a36280c48883f117fd00c60c78cf700623a2c68c8d09018e007c624851d1a1a10d468785d30396333c1a18dc90bee3a3c41844359d16105c385852f0f0a1ee462d83bb17f60f6468985cd099e0b5c11988311162345a0e5c5d31852072c21a451d80622f2400f8c49018e3a2c68c8d090a3a333c17483431b9217dc41884910c3e16ac51a84f109fa1d2c687451d80622f2400f8c49018e3a2c68c8d09119a343c0ff88ff082e1c2c278878519b6035c092823305ae1a1c2688a1117f60434085851c919b145c3a540c79a1234647458cff003e031a0b2c4fb163d00c60188d091a3234446678165119a006471548cd919a39ea0b2cd09190a34646888031199e2a0468a8bc91d16262c7088d0d0b5627146248c9b16da343c5fd899f144a05943a54e119502345427d82e908e6259c46f82450d5e22d468b49c593163a2c6848c851a3234440188ccf150234542d58b6d17f61e7c68785d31c39262e7458031199e342467f882518063122018c18f0061233623387bc831f006c67b4031806234447458d19031e33da378c61b0f2a19c435c8467138a091446646b98b560ff446884a5924e147a0c7c4f711fe262a018ce8b0d72342468c8d0f1c46209467b8c851a2234342e9803109e223943e08de30c2a35245fd81db1a26198c060cd17014a3452018cc851a22343423985d312aa384448483d3084a15fc2c085630ad612940c7805f156a05ac01086f1196a039c01880c09d1f029468b4e238d722f246888c85104a31243a58513143b253450e8bfa929b28944a68424943b31243a584f10ba635246f189df1a2a16ac0468d168e97255470883d307e210345fd87270e96130a35cc6b91a1233fc67b8d111a320b9c27b8dad13151ae635c8d0f1d1e388c50e4e8f8d723a3600d8e8a9c47388c23f8db69d1732140028bc88d7320946848d1904bf33fc063ca9d1891026606e80c70d722e1a014c4e3106e1434282809904be00a2736c305095623cc7364c8189e227e2614c4350a2e24b20e5c5cd0396) (ReplayFast.packedGroup 6 0x10d22fcc3d30d51152630e884f003639145ce8bfd0f6e38ea21ac0c700de10d42e48bfd0a92307c1258db100361af22a4cbfd001a36c400d824b00fa36441ee8d9e886b01bc42785a11c9a3082063c06f018e31242fc85cf086a2fa4485801b18ce2e9c003854918c61d144b9454997d60fc46348a0314f2310221ac24b001a06b40a887610d6a264c1728c4114060f4c02b40c780de1f2c15585cf1a2a242c00d8d11018e34341a6898e818f031c2e783f1118e0084501840d196a152466740c7818e242c68840c797f6031c686800f0a5e10d2063cbfb0316006c5e487e5018e333a3f2cbfb0006300a063ca03018e22a23e5c2ab0f9601bc491801b06ba1f944858d99189625fc6748a0502aa365a3f2c35d0fca2d4c49049238f9601bc2e785a1178228dc490cc4b139e306a3e5c2ab0f95247e0108cc48073022401c4901802a003460a47cb8f9601ba454c3d30e4d222e0108cc68fcb2ff444587e519da313403e488b85ca216c4c98d9e90b727544f48be110af1edc3b7481397be2c646cf47cb80361f2c1ae881309a21edc3b7852f0b9e07bc4278a1910ae25cc6728c15140a361242bcda5140e221a409c3b70d022f5c55c8ab717c211c45f186231c8a2f7c4ea843104111f2e2e785a11782221c5f184d10f6e1dbc0c5884f1c72031c5fa47b18496273a268c007180510de2e7851b1242280a037c06f1a1235642688d69086e35bc4858d6d0c520054297868f10ad10de6848d69002a31643d88d6d0f96342400a84370a5e1ee44f08a991ae11f2e6b984711ada25c421b47b19ad2174415586c59a1200544c78d728a3b006c5e94437886e338a268c06f1ab217445838d7486bb00540038bd680fb307c5f089e31b3d01be0378cff00fa34341ae8d11003631241a684d086bb01f4686835d003631241a686c51a1d0d76485835d1a22147466746c5993608ec21bc423061609660f4807280fb17445838d1680df01bc03e825918aa324c6ae8011049210dc6ad8021003614bc65d8bd10f721ea45c38cf91aca11cc3118b831012357a21bc2490022008400d852f19762f443dc8b8708ce16841d083d31479096603e806f0b9e324c0088249086e356c010801b121632ec5e88d5f01ba11cc12c803c886f01f40378c93049200442e78beb17822ffc6d842718282307a03ec27100de006c2d084370ba201f4362801102823692362cbaf000e1b123d3c47512011b162e8807d0d430504654443982822f82138c5d100de006c1388439193a135e5eb87b7177d10e6485801b1026174421c8d070282135a21cc90b06ba10e2138c06f0036204c2e882711ca63272138c06f04e2174418ec7d1177d09c6138801b1026328c6158bef063a1c0c3d986a1047622a47328ca68d4303bc21cc02117250c762e886290282305c71742718036204c21c824904e20c746c68bdb08e615365c389c4863b0f6c1248a1b10b60c742398a9918ce2f744f18d9684e3174413880a10d8a3642138c6290492216c233846309e2286c103854d04e22a640548bde8a9b2f840548c6a8873328c6158baf07b610e465289e30ff22bdc653443996a610e46de8ca6885f105c633431d824a32a46c38d911b3211cc42d42718c5230ac6328249040e091e54c8c68840f00343d3868e80df081c0378271123e31546af8c0f00362f4400382471ac616ac2508393074235741e982ef8e061ecc51e424797a2008465d82471aba0a1e2e78bc0848f092c0038b3f167a1a043b98b191b6236cc1448287063a083444585a10d421e7c177420780de09c448f801b0042091c1038c6717d22e9c6358105000e16ac1c98c410f3e3192103c01b085e0d742a68393040e001c5f0454d9246307a103c393144a0fc46768cc7081a081c4aa442f80361744217800700fa2f82217c5d1085e28842a68105047613e407a87ca8a9b307c5b18c20885f174421742478ba20504003854c80df01bc006804f04e2315400d870317a219646b286231c5a35845ff80bd1b62091c12589e680df1744006827100361ec40a0806f124631aa037c00d0ba205040108a21171e0d744918ced17c2331c6cf811d13c628c40374a219b222d8c6c947b184e2247c3d8801b0ba200340a08a2118d62a644868c6894430edc2e88c9b0476108c0f4807d17c2287620b84c28f9701f466347b1801a319c00d8bdd0f6236345c78d97036e1c9c6d883d3189616ac5cc47b18ba2003438181410cb2366405e8e30885f01f46cc4271923e09c42178d5b1abe303c0108cbb00ce11560828ce0885f174400d842f08aa318c5eb8c15000e041467281411b0e326c1558d8088ab115403387b106ba03243e547b1802a174411d810502b2069c38587610282370460f8c2102de24ec64a445588aa032401082ab198d19ce0108bf288ab008400a85d119822fcc0828cb30e0605043d98cc713c22a64662442f8ba21ec40a0842f1b3109c6138800d123e356c62a8d5f00362f4429784551aba173c15589731ac5115600687030cb20f6c05e8e4e84e3247c138845480a7119c05b80db00a60e2c01b4455801a11543398c631b020d74381801b19ca38543a88bd7023a0224037806d081a07a46b54673803619cc6338c6500ce0d7462046738ba2003438186590ce60d740a084d700ce1f2e1558cec8ce736345ed8067011208ec0ac81a700a1)) (q (ReplayFast.packedGroup 6 0xe7c6f7810d11a90aee67082bb19d50aae6cf8be11ac609c6003821185ce2d5a104c14900de00e45e3820900360d740b5892d09e227ec4bd888a84132fac00d816b9026216c5e88b191ac50526037803900fa020c0a4801b0412076c1088ced19d61ac42e98cef0c4a27e4278850d044608e416b8953078e2dcc0b581f50392217a11cc3671b9908460ed8b9a84130d742e9814105d2174c0108cc713f632046d2414980de00e4041807d0292006c0aac06f0106174c0ed86cf02aa36646748c4b1b2e1ac40828d831b32329406b84a908f6285a0aac06f0106174c0ed86cf02aa092c0648ce51b0a1ac408280d709520f9464e415586ba174c6768d871a0e0414654414980360ba42e9835d08fa050429783431b3200f433784fb08a614aa041c5d307e2289404183cf01be08e429b84430665020e2e983f1144a020c1e781050aba2532041c5d307e228941e7855d111d01f66d3824b00fa359c0418cf10292367400d851717ca24b400381551b450526041807d1ace092c5be8b7b076e11440a48d8b002a11c42188209131e172c6d1414991da006c6d18be5035e2c3a041c07d1ace2f1c37a8dcc80fb174c5e08d8b002a092c155405399e232b46418d9c8073006c21580390d7a2a7201cc039181e174c35e8053014a3082029c5d304e100e601c86bd076e01bc0298bd11abe01f46b180a1159e172c4f282111ab501f63db878504962c643c98db11b66008416b89f1050a2ffc0b785170b9605b404183d080a7174c029807d014a02846cd407d8ba61af40a08d991b0e01f42a78da480a7174c35e85a10292014c0508d9717ba06dc4f18db107a609240a98ca48293174c35e8141055609242fe4039885601bc01c40538b361f74186842514120eac5de86410b7900e622886bd076e00e45e880531ab62794567898f1ac602946b2405380a605246b142118f6e1d846b08bff13c605441e9824902a6324a0a4cd65149e17ac1658bff0e5a324a029c24b1b622fac5ff40398d7a00e40a485d300a602946558439011214bc1d480010556186439182450422362221cc5d30e4a014e0a485d30d4210e404481410a5e0ea400082ab1b0e00f430c8723048a014a03ecd9f07be01f221cc5d3087105262e98d0709ad00e62d085d30d7a134405286db1956054c06583d307462f8c393803902920aaa36dc5d3177e1edc5f144d18ba61af426881410bfb32a45c7807d0a930f4c5cc44d18ba62efc6ee8de50f6e20140638be10cc62f7a215c01b00de308c5f287b70ede10ac6b381ad1c7110ae2e98be5184600340a08da7014236740008723075218643db87850ec214bc04482ab11de0914656842b0422362a215c153171e0f4c4f18da285bf0b9c6ef42ab8e1636c43c289ac8423014c01e40c787de169c48a89550fba13c4212845708ce2822037c0c71a12031c0378c59042235a41558d6d05be35bc5a98d71035e2f5216fc06f018e08446b482ab1ada10ac6b8859d05bd10ae5a68b4f0d0206bc1ec8d750eae35cc23889d308562302155c4d1055635cc2e78015131d13464858d6e8423031c62c806f0b4208446b882df96c235d2123c79f19c5084600d87cb17a5031e10882471a222d4c10882471a2201bc62480c71a1e344c3148031082e1b942318e0d08ce34342fe8a14848f091c2eb82111b5e2d8468b42478422344c624806f018e343c20b8031048e333c00d8bc915ea0aca123cd0f12023122108c0c700de084416f8c65048e06bc63687fb18c6006c5d380071b62091412483c5094230aa16fc06f042231ac12582df1b6206bc636893b18d10b7e00382de87c3092c17289d507c213e44d88c6917d22e442338435984e318a108c0c700de084421a86db09a2006c54c85490a061d123e5c7b7035e38ea3a2cd8d1b1e041452a81af1946360471c87d10edd134600d86db086a031c037823b09a208ec010874514aa0d7460147459796330a268c4d117b51b6e00d8211018e01bc21a86db0f961d1411d47cb80360b9442d881316a6366458c8bdc8db7006c36d4435803610d4063806f0f96240411d87e50c3a38b42818011000e2ebc5ef8153035e17e2480c2e509f236b23e5cbdb0f6e1dbc0f78a190f9522a65008d8e8f972a646c744358036084403780c70f9610d23f2c35d0a051f2e3a286da8f63083c1ff83af0e62041457547458a06152600880070d51140e3858502886b01bc06386db042208ec17284f9086a0d744fd854908fb2f5c58c8d86886b216c21a83ff0e62119c23e443597be001c21a46db9b222f6c12580071b6206bc6c78a2b0b92392a354c105175d15265c8888a88fb0b9427c89b11cd6092c08e888a886b0b9427c89fb14f2247a108c0c700de1a0423e84350a92306c60c8c15158e2b145a98c1d04221aa460f4549886a11f403780c70db615245a987b11c6515260d689010f9618a400d81ad0e8a152236dc1ad1b0236345a986db1b1d1f2e73f8d828a931ff45eb447d80de031c21a847d0a92306460a8e3d0d531fec610454988fa2a640d689010d5215243a2c727121a0f6c6c246a9933a36022a4c01b121a2f7a23ec9010d0211f460c8c1f182a092c23889b104761b643db85038a5e1c0c3b787b91d0111f648081ad0a0636c41258d8707b61c9c23e450396ce2da46c08d91049611c44c98df105ca140a21ac06f0a92) (ReplayFast.packedGroup 6 0xe4019806f17ca001c29787b90f52052c07a8c230576368c03e88091b160414104407d800e166430f807c84131a746d440f5800e000439180bd01ea368a0a5c0070a5e1ee401c803300de32b41248db101ea368c0ff8417147a0f4c1ec85df1b161fd406b8339142103d600385cd167201f60a08da680a700e4019806f1b2a2f6c029807d00423304108800705d227ec58c84f1015e364203ec03300de365401c805317b6001c651824900423304612823b021a01f46c080f505ae133c0a580a11b2605fe0bf8671060e1294277414b9b1e328c5ed8cc101ba365406b8d9109ea1ac423d88af09d2285a07acbdb0492360446b8d470f0a05bc35b89fd1b26119c23d862508c23644073c4b7160101f66518bdb198203746ca838914aa0df407a80d71b2213d435888af09da039a029cbdb000e3064385878500a601f465140538316092446b8db105ae069c0db8acf034500e600d80388093012403040398412014c01c8bdd0242357a01cc20900de00cc029803902862a1435e800717a22ebc1738021176e0b843b787850296064a170c4f70d76397c108420980de00cc0298039028636746b38cad17ca001c64d884f0476041461141439b2a2f6c6ae8121800e2a7201cc1210072050c104427185ce2002104c0111be6357a0a1c249002213dc385852f06861dcc6d88db31b8a1e143e4866b056a0834208841511ae04dc0a182e705b60b84235846f167e109a01cc249002236745f280390e16369c3b98761050a26dc0b7821f1b5104860088d951be63572029c01b00de00cc029820904e204841ac800706ba2f745d7837d09ee105c2bd8bdf17c619243d787b50bd6168423387e7085a2f841d086b107a626cc2ff85e086b301bc0198053041209c40908a85194a23fc0828aae82431af41ac81210bae17340a08a291b3602346cc43598d7a2a12138c06f0066014c651807d04e20aee2e681cd099e041456542718066014c651806f041201f41388d9304f209141258d9104aa22d213cc7850bee0842138c0330f6e2f6a03ecbdb1b2601f42e68bdb000e05045498d9080fb30640038d8f00fa27946d88d81049617ac6c842099b3a32b45f280071b2a08246118c9b0423041411d42099b2a001c0008723017a368c2e681411b4e14bc3dc8a3d18b60f4c0a98d8a80a7006c02940f59b1e0df46c0405381ea0924008803300a61c2c3b98db30f0a0a140b78cf511ae05b411d818f85ae09620b2c5cd177d014e07a8053006601bc6c6816506fa17346c0818f177d05966c78bdb1b1a092405181491b2205946c0818f0ec21e145df89b7046216646c9816f050a13145808ad31bed063e23982490022342a0b2c24902ca1e1411887751b25059612486b7004233044fe84670d72364a0a4c249002211d41f2866281eb014c019806f1b2a22346ce824900221edc01c87730f0a369c142823305ae133c6d188411b160b2c6d440538036014c01980f50b9a004472940f581ea04866c68c1b17ba3a0c6cb40f584920044385876102a22a1403ecc19036e363a029c03300de308c4468d950492004438580010f0a1c8c11980bd05ae368c2e684171c36130a01cc47504922e1c03e4033803600e4019812100de05240c7889f02ca0d740298271015e13c428b8021153a338407a8cba80a711446568053015e2f1c278802113f6332a0c7c0330242227c0378039006604840a482090a2e0594051818f02ff29142438b0102fe095408582791169082612489f104661e143be87b71b9e2f443c38bde82cb16ac2488dee8293174c050412180360524019803900de082409081650b9617d449685a5011a15746558105111d05960b2835d04e20aec6cb82111abd0aee0108a9d197629d422a427199260844653416586ba359c6d48a4f1402368a090c35d049204842e5892d09e2059413880ab1bce357a055c24908e6239401e8ddb0f821b2c3b182e70f4202ac4db8b3317a109c6124879717ae205411941659b3a2d046c541218492028c1ae812102ca0d6423982710d961b3405588d700420b9c65d80dd17a109c623980a30f921ea422b838f118213c41d183d3079629cc0c7420991da0fc42d583a1094205941048c93194e09c45d7420991da16ac1f883a10942059409084670022092401089f5198a260465d41659b46359c5f28cad035e001c38e4149803601bc01c8033010605240b28209055704142e9879c8413174c0528caa82cb0d742e982090ba6341c0528d888293052400d835d05d2174c0b28209814a366a0a4cd9d1b16019c03ec021199500ce037803900fa052410483670066172c1fb80df19da006c1e8403380fa006c15d835d0556092c1e88359020a092c01982e71ac2324c23d88d907cb337c05640339b9a00cc3c0847b0ed6329c4878c9285772fac1cf82bb19d90e7e1f88517187a23e457e8b2711e10d9e00d806f00720524104836700fa0d741cf85d70b960fdc49684f107720f4408283e508560b9c6498a2f008910ae1258b911bb611d464e43e59abe19845ee43d199c219845dc43b999da36646c381050f4a20b21cfc06f00720524104836700fa0aac15d806f020a092c1ac835d0242035c254847100660b9c6b086b104aa285a019c24b1b9a1d4c3c28ccd0d621adc3a18d47077202ac0198bde86cf006c476807d05560aec0828bab0b42))) (q (q (ReplayFast.packedGroup 6 0x2f4028c00700021c8c04481ad00a102361a1866f1aee338c4f884fb01ed014e019806f00a6006c6b68d6f18b235dc5e980071509014e01c80331ade006c037803318b22f4c0298ce3011a35a404880bd820a3042048c0070ba627942978d7112e635cc4588d74811b31645c780831ae2304442989e280a700cc5e9800700de174c6bb8a5f08ce014c6b484710d8a28340468d7480a731645c780831ae2304468289e2807301bc0198d6f1aee325c01c80531ada13dc008852f0f921ee409b88e513be0ef42338d691ae60f4c2ab40539ab2147462c80111ade14bc0298d6908e600f42e58a011ae1014e62c87b70ede014c4278c1080a731644768d71035e38e201cc033192e00440378d6f18b235dc01c8a851ad900e600d803317a6174c01c8c9700de35bc6bb805309e2142c07a8c110122076c04180bc81eb174c6a48de311ca277c6b48d7316c635d2029c03300de35dc6b780390ba6325c62c895507a6014c608809103b6020c1fa80bd8a3e35c405e80a51ae902f664b8d6f1ae6035c092847509522622029c01113c62c246b889111ad100e60198c9700de00e46ac89f118b2004454d4039802235bc6bb80391ada2a1462c40399ade338c008851d0ba635dc27d8c5914be000423987231ad2020c6088089164220340284033803602f4019806f18de014c62a803905be2fa40828ba7000e3104173897f0dee0d0c63581af0c3e02bc24a8c2f18d102f6037803318de014c62a82e7185601d646b8dff0f09014e00d8033007201d4037805318ca2e9c00380bd01ea187c6488c63020a1ff45f440f5806601bc01c805300ea02f45d3800718d6052412589cd01ea050205ec23b18de0ba45d3800700421c2c58c878518d608cc055c24515c101d600d803300de31bc01c805318562e9c03a802101562fa40868c3501ba092463686250a9e375c05e8a5502fe028205ecc6918de31ac06b84f5119902ae615824900222734634854f18d901d611d881519e9014e00d80390066014c5798c6c80a700cc037803900a614dc63180ab0ba631b43128e17014201d2055cba700a614dc63180070ba62fa40a086fb18d62ce4634405398de30ac0298cf503963102029c5d318de1df430a80a118d631b4312854f0f2a31a446c8c628073006c0198c6700de31bc5d3800700723154173805318ca13dc0558c2b017a05240d6890315160d2c4c98c6918c60f4c63a8c6a817b319c62a8c65047602f41f08c6b000e03e62d5879e81570b9c12489811002376c6348be908ce11cc21a4053806601bc01c8c5518de319c0298c2b01560b7c0a440ab98822e9c0038c6718de13ec1738c6d14f231a45f58a4f18c62e44635405398aa0b9c5d38007049226044008c6917d2172c4968beb09e202ac631403980de00cc01c805318ce03e4037803318de31945d38143029304145f4414389ee050c6318b1313d5050e05184f7000e2b6456d838900420dcc474870b0a5614bc61a8413081e182c634881d0f9212c44d985cd026e14cc0a086ea81f300cc01c8c650476319c5d380bd000e031e2d0879e80a730ac6378c65174e001c633805317d2008461a8c6d018e318c239831d06fe03d62e68c68818f31bc6338ba706fa31a40a48c6b05960a143784053974e001c474870b02ca31a201cc06f0066319c5d38039185631bc063805305560552029cba7000e2fa42e98c6d00a6029416b8c6b078e092c06481a718c62e3c2d08c6917321ac41e98878818f319c63782e9018e2fa40298c6c818f319c04180bd98c6019c4c540538ba6029463580c90e42318c5c78c68807331bc00385d31a0e318c6ee87c9100a031c63486630f2a31ac30d8c6c8067006c029803300de02f407c8039020a1af201cc03900a601bc0198143017a03d40b5870b10062a7447f84f11aca02bc3128d6308c6092c58c846712dd05ae037803300a603d454e8bd081f301bc019803900a603d405e814313e208ec07c86bd06ba32442498c2702d503e627e8b49068619bc07c8b4502e7008465d40f58286359c5f2800701ea052e003850282431dbc37f40f59ace27c454d40bd828602f407a814b192604845d7414b849200443858db30ee61e140b7828511ae063c0b640f5828627c411d84fd01ea36b464940f58022309205ecd671b2a2f946568007049236c454d82d713e20634039407d8dce1b2405e4053807200cc029807d01ea052c0b980071cd208420b9c0390066014c03e80f500de052c0b9835d020a1a745f1417381ea1c2c29782790f72092c2bd895f17c1052e07a86bd029614bc3dc870b100623fc51e84f107a606cc0b9824b02822c642cc868710ce118a0d9c4931c1a165c1d041738a5e1ee447f84f1015e307c62d8d8682971af45ce852f0f72316c20b8a3d17ae1b9c1e984930e622f7a07ac0f502e6001c385852f06861e143dc866f0042052c11d81b31956189447f8a3d0a9e13c46538e0b08c60f640e08c9c8367001c0d94173956e2ae45d78011049200843858db11b661dcc5db8785041a0ad414488d705b605ca07ac6bd01ea1c2c1a180010f0a19bc3918021029608ec0d98bef195602f42a78ca683671c2c3c28761049226dc46b877302de0b5c142825902d9052e27e8cf51cbe31f207ac6bd156e2ae45d78b9d049200846d88db30ee62edc0d981b5056a0a240b9407d80a6) (ReplayFast.packedGroup 6 0x5ac6af41b5859a05520d9c07300a20054019874f1abe366c14f8e59031b0b5c54d4143802a0e5a071c29f028501ce028803300e60a7c0c680e31961063e4bb89351989038e14f862704860b5c68f8245002a048414f86270486347c16681550cce359c07186711ac5038e14f862704860b5c68f824508e2038c31e84af0ffe2a4449a88190da616dc6b04155957a174c0aa418d853e189c12182d71a3e09142e788871c1200540c68977131e281a0c6c0150a5e25cc4f3407398da0144019818d126200541c4818f031636a403989ff140206b46d08c210b96263c04083b8831f00546d48d650ba6063c6778e670c42263c6d2418f8a5e297c4ca897308e60b5c6d286911955063602880330c5600540c683971c1e36820c6c74f1ac905fe14f8627028505ae14f8627157a174c6588d1f04860b340aac1f108421c320a4c627053e2afc5ae41439a3e090c05ec24501070b5c090405180a21f4c003801100361af45ee8baf0106006c5e88033174e16841d38627053e2ecc4d2824317c2091416b8a0b0ede1d9c35d861502862f94658863b0cce1ac431e80bd17bd050e0108bb71942221c11d8bdb09f22a3a041c0070022006c5d78ba717ba1af42d08033010629341be8bdb17ca2f7c27b857b17c61ed4313829f176610b41218b1b17c1020e003800d00661d3c04186d880a301446318c67006631b40a1814902aa319462a8033028631bc14f862700362e9c3db8b4304861dbc307870e82ab31b4019814302923154637829f059624d46358c691a3e1ac40d78245188a18ea0a4cc6f00660a7c3138c6716ea16846208ab30291050e14f86271c5a2cbc634839718a904864538db303d23892039c9b51ac90146028803300e6050c0908d9d1b0636346af85a1085e07bc1ca823b1b360a7c70189a50596175412287b10122306c3ae8b7e824301440a18073006605543138021053e04840b2c24305ae2a1454d8d5c82ab014403980f4828701cc0ff80510066050c6c6842f1b36189c010829f198610f45ba823b0a4a2abc11b414380e6014401980f50c4e0a7c5ba823b028605245428d8082930a7c3138b75155e168429882cb0a5e1e7c121881f1b222c6c6c741439936365207acda9150a364a039c0510066052449a815500e603d46af407380660524028815500e6055449a8143126a0a7c01086270f2a0b2c2628d1f048624fc122828305ae059465d8cc7198a282c35887670c2a18ea0b2c3b7132a2a6c6708acf020a273460741558042189c2e98ae30f2a33946c58d83197e370c4ca4149829236245f58d65140236820a4c0511b12006c2d08beb01062f8c6108da10a92278a090cd671b2a332c29783a914661c2c3dc8df5024233c2039cd671b1628045f58da280a3052401980731b02360c20b896502ca0ea4385852f047601446ad40738066008431587951c5a17440b580731b1a330c6cb81ef146635ec17a4073804201cc6608c9b02aa3322039c8a903de2a6c51982d700e608ea0b5cd5f1aba326c11d8ca11ac905966c08c3312ca08ea0aacca1047505262e780330c56383c3ca874f028736145008d5a81eb28046cb40c1849a1e9a05ec467184d024670a8e86811b19c430f864b124e123203ec5a114d901be1f78b3480a71e441b5403991720c7a01bc5950b322e12019c01b00662f2401c8053006634240378d19006e097a01cc03300de3464684803719fe0b9c5e48c49199e03840108cb5023a00e400480031d1634345fd807d1a22295424981111a2a309c27a8d130d62387c49784f106c230b203ec4fb104e0e3201ccd09153a346201bc033179200e4029803300de312401b8d0f00fa344401887030f6623fc51e84f107a606cc68683db07b22fec15d8d1280fb00cc0378c49179200dc68780391a322a14029c00305663a2a01cc03300de346401b8d0f1a12312466782e909fa008465a811d082e1c2201bc033006e344401c8af31a2d00e601980371a22174c5e48c4900de34646848ccf004232d401c80091d1a14dc686403985d227ec6408d16806f174c0198bc91a1201bc01b8ccf007234341a6852f12e6030201cc5d3189234643a5808317d613c45fd80030686345c5b18d150c6e0b5c0d189531386247201bcbc9189234640108cb51c5629d4041800317f500ce01980371ab2316401c8d6d00a6006c0a58bd280a700cc01c807c80a31dbc3dc8df50dfd00e60198c59006e00e4037805100362f4c003805280a300cc01b8d5918b2304400d805117a5014e6ac870b0ede07bc54d89f11432145c4968d70806f00e40198c5900a635b401b808d017a006c5e980070a5e1ee447f8a3d18b613c41e981b31ad10236019805300fb35b462c806f00362f4c003808c806f00cc62c80531ada325c008806f007202446bb8037003614bc3dc87bf03fe23fc51e84f100fa29541be8afd1ae6035c09284f509b635c203ecd6907b235c46ba86251c162a4c6438462806f304464b80111ada1efc010801b0a5e0ea465e8bd30f72186406e808900fa316c1dd80371ae231fc6b44091992e00446b6808d9aee39a46714053807200cc62c806f011a014c5cd408d80362f4c00385d31aee338c3db881d014235cc0298d710d62008465e8d7513f213c4345860b0c1a0afa029c54f1ae900e60298039006601bc00d8c591ab235bc5e98007011a)) (q (ReplayFast.packedGroup 6 0x8465a81ef14162a6c3b48027000637d40368bfb023a041466740b981060144019862d19b200c2041c07300a231240288d0d00660a7c04180511a22006c1a680b919fe2ca470c40b980660a7c02880831a2206343bd408380a200cc0398c491a1a0a7c313801b04860d3416b803115362b945d98cff1a2a2cbc0aa830508e2346452f823a80e7345c028c03300a202f414f877b112a15d43168073041602e453f4073817a00cc14f80510c5a1dec0748a7f112a15d416680830e1a05bc00d807302ca2e8c53d40e9806602f40398e0918aa00cc02880bd053e1dec16b8895048a006c03980e917460482074c03300a202f414f877b05ae2254122801b0aea01cc31681650cbe1a7c0908e0d1741038e3168530817b01cc63640b982ca03fa041c34f03e20c4a039c03300a2020c071817d017a052c05c838900e60edc20b81ef072a08ec074893081c7020c05e80b900e60edc019805102d208ec00a838901c61b0c07a40e39aca006c5f180911041020e05e80e30066020c02840e3817a02e400a8073076e014401980f101c608ea078c0150c5a2dd4733829f0b9a305c6d040e3882e18b42978e69057e1a3c6d581e91b46226c61140c58a6a06b432640bd817200540288073076e00cc105823b107203140be80bd076e082c11d8e5b057a038a062ce5b023a031444a829f048a36cc0b7816d03d2105c15f40c5828a359205cc07300a200cc06280b902fe03c40be862d126222542ba829f196229543bd82cd05ae0a0c7108dac829736a40808cca81e3020c01940b980e60edc0288033018a052c0b4823b031e03c40b580b90022001c00d86a90d7905ae6c480e9853e1dec19680f4817301cc01980510c5a05ac0f7841701720edc0ff862d0a52006c5f18cd919561f5c07480dd06ea0e04100889681d3105c05c8cab01d203740548a9b0d12239a0c7c62d1aca05ac6ad4169823a105c0b48007111a13f44348e7105ae2dc46b24169882e283c7348d66829718b40a58b751cce12ac142829f048a362400d803717c6229404c8caa82970edc11d84170296001c446886905ae1dec14f83a6829739a470c8da881e3052c44640c580a201cc019862d018a20e40be89310202225400d8cbf048a38b45db81ef198a001c17a40e383de105c07880e2818b0edc105823b1cb604740628145053e1dec16b8417143d051615e80e2818b18b40a2829f003638244a08bd11ab612bc00388ff018a13c4296414590723592071c62d082e07bc73881bb09e20b5c55d83e30d4e1ab432385c902d101ce019805101c6051403989c50712063c28b802101ea33220c7c08302fa00544988101112a332c659824505d6063a0bec6b31975020e0108e19199101ce0a280e3071200cc02880831b26365414f877b1c323574039823b01ff03fc07a40838172051407180150712014401981b30106145c5558abb0b96119c07a8d650a0e36841e581af02f903d622e8abb09ba142444a829f1962191425681050a79020e0d9862d036a03d444a829f048a020c3bd40f581ea33ba0dacd65112a15d414f82450ef636cc189816f069e1c320d9c8371b8e13c428b82d713f633bc44a829f036a32c20a2c0e300660514028417d87a61afa0a2c90b1b26382405e8d5c81c7014401980e3028a27140be817f9b12040465f417d80a200cc0be817303e600845f98ccb199206cc00688951966091462e82eb12ee33120bec62d0ba600843ca8cbe828b038c019805112562712071c03300a218b407181451b02364c0b5c8950aea0a7c658816594aa0b3466c8282828b02e4019805102ca05f40d9816b028a05fa0d9c0330a2e2aec0d988950aea0a7c65882cd0c8a21b20d9c5171576362428388fb079505fe6728cef112a0a7c122877b18ba0b5c4bb8cea82fb356c6b288950aea0a7c6588a55059a1d6c1414165906e371c27882d702ca27ec0b5c00d000e006c5ce81f306b9059641b85170ba618b43ca8ce4828b18b407ac39701ea06b44ff40f58e161dbc5078a9f081a308c2fa8da281c7038c14f801b1c121dec48582d71aba2f6c42b8a0a81c724ac6c9405180a2038c6334073853e0054175835302410146071807300a2005401980f51b3636346ce829f0c4e39a467489a516ea090c12280831abd03d6071807300a2005401980211b3636346618ca102d608ec5198d5e81c7038c0198051002a05fc07a40e381c600cc07a8627053e347c121893f18aa2cbc17d8cb1059a05f207acc6d01c7014403980150066038c07a818b028a06cc0e0862700420a7c0b28cca838300cc028807301c603d40a28931036700540bf80150a5e1ee43e48da909ee26d44f588e5145a08ea0a2c0e300a201cc00a8033028a328474241458066014407180f5126218ac34080150a5e0e5c3e48805017a368454c8b77002a369423887150ff212cc2588144817b005405e40e380a201cc01980f51b26189c00a80e31b2505ae41c803281eb01cc0288015006603d46b28d5d0c4e0a7c5428c9b0486359c184823a81eb01cc0288015006603d44e289310c4e0a7c64d8b75047503d60288073002a00cc0b580f50c4e0a7c1218b7505ae08ec55789fa82d738246198e851b2501ce039816b18cd02f614f8e59017a24ca0b5c07300a2005401981b302d6366c313829f134a090c12282d712ee24d46cb416b9b36) (q (ReplayFast.packedGroup 6 0x391c12488e9180a1ae423385b5026d01f66a28d3f076e051c3128cd9191a0044124820d1a821ac4188823b00fa208c602431189fa0ba411c420d892216ac04640a184aa0edc22e81471a72005469f8d45196e0f6405084f716ca019c46e8d410476323469f8757036e048e0828c04814334f469c80151a7e0f641778c511a8a0edc0a380a11a82092c3588123041a2a9c23d823b180a041464640a19a7e0f646a283b7028e167c33880a10eae06dc6028311047604142e3808d002e323425b846716020924450431189fa0ba45298db9062111ae006814084ab117412a85cd08d6351424088b101063014006847c890311ac6a28d39002a11f2237c2d7099e3012235c2550a9e34f212acd3f08de351412a846b0f6a378c09b84670f7a2f34003847d950a0dfa235c4f708d50dfe00e8c5084ab351427b8d39002a0dfc5b284671a820954468446f9a7e351469e8369062a3a246a0846709e2092c358863f100636e4235c01d0af63142194cd411532351218bc30d0fba0c5c0948399065111760a3845781fe350a022cc8d008a350222acc5f090e2c12195c47311ca37ac521414f8f861f043b58dcf029e0652162c0330012389a073c0e70b8d09ae3b78761035a39f439b8df0815f1a4431c832b015d00ae082802a83a70b1407d40eb83a62b7a068c49504d6167c58e80d1002e03ac4a444438b962aaa137c2a70cc906162e9888882bb16b4137818502b9073e2d68a5915ba10ac0e783770ce210ec577843d86aa216221dc61b10222a5a1dcc5ad192a057a0e7c83b0b5a073c141816303061e3a1d7c0050771084e30f8924839b174c109417f8daa070c35285d3039a05fc44181850de60ebc2e241f98ba60c2c4dc851b084619fc2b481f90b1d10e61e986a4886b002c43744318a2e23ec22f442f89ee1c02091c6b1024510b6126847b07221ea436580ac885716642cb86f88843000c15e441b8d62093423d8752841f37bc242839f14d20fc45e288f10666025c34c4049928607641ff8049041d105600982bc8823004c60b440d803232621e0c1b107ba000438184830fce1dac2f2860908750e16002800b1739089e3158864825b0c243b8812d044d0d9e36b83c0855f16b4528427b8c560d72113c7710e0a1bf4184890704b60d5c157421d89f20e120cdc305127216645ba88f3055e066c47b8a668437071449c821b0b2a15dc05d81a1059608741b3421b9272071437c85db118a166410d827b044e03ec17d8aef06aa090a0cdc627037a066c47180fa8803207c45143f9915626621fbc5cb06c90fd65d7800317dd0fb62398a5c87cb0e7446a83a0836b172c2d483ef036a125c1d08dd112ba24da1f0c26116b10f462d1825b030a05821e4c7c30f6a1de21dcc7df075221c41d3c66b0c321b0202ec019002e01721cac00b11d10e3627b88b6870316bc576833106fb180c30283a086f718b4492437384c20bca1b5c01900b90aae1558d4886cf096c07d435d8b9e21921acc3ad162e047a10dc577060a24e42ed8b7515de086c1aa80fa84bf0a6c12f43538b46290412d8bac853b246c14e434b800a2f5a154c2a9186e2212154cabb0552176212fc2fd0485048e091881a830f097c6ad405d830e215432a83b303ee1ef402e8b6a865b328c0058c18863f20d4566431d87a637a216dc2db05a90c4e24b83ef11a60e842538dd10b1222cc21283c8860f29a45738aec86032f1428983ca8213042464a42f7854e197a170c5cb07de1a0a16fc3db08e637645ad42db8e2e21c2155c66b1ba9095e4e881b107be0aaa05bc5ad016d033e3ec87db122902de067849504ee25a430f849b04ae02da16cc62510c90b3e31284bf0cc90b363128924819f125413b8c07019e02da110c267059623f453581a50442077210dc1bd02be086c0cf42cb8b4629620eec1dd15a9069613682cf02c105fe47b81a502fe068215fc44b0b7d0af61a1870305ce1c6215dc27310e50ad627b8afa855702fc3b3414b8e8636e41554079829617d403c87ec8567002460b42ab801e0f6c17b89ea8513003c0048b9e8507073c0af4279801e02fc000427188e224f212fc00f181d052e2fa87ed109a24b204ec1210b460d3c0a5809d0cda057a12cc5cf175108de30e85af0942032c4b4827710d5084631581b2841307ec2d7848102c504ce3428084822f124c02381fb0b5e2ba400e80170c62045c10481330fe5083652986e10bed045e2498a69150e044c08b84bd1c51082e5348037041508265f384e5088a0822105c3f10736231a08bc37b022d08262728905185907c62d0873c83b7132429c41cd8b02106c35141cb85ae114a0e0c24b04e106ee12285f6836b0fe41d581b8824f032c4b485bb024d06ce1338bc30481063e17389d0831b36e46f283bd0eee04da0bfc1bd060203ea0bec5bb05ba193a0b5c5af105505a60098b0882cb168c16c415597ee25820a5c12115f1052630d8746828b03fc67d4121830a25e204dc09b004d01460a3805081ff007c01340f5802a1afa078c8371b8e13c458d40e985d600c205ec4f70fdd020e2e680828173003c4c740838b4e0ffc26781cd074217ec2a1840080e70f9c1f6806d8932300408f4033804e33da018c11d1c3d009e01380511891009e0418051006602e40398027029233fa013c03300e6189c14f80510062090c16b801b1792) (ReplayFast.packedGroup 6 0x41464680131406135e15e8d4489a30f1c16b86311a7e18cc2d68d4108e21ac43a9824d191a041452e8c04898b0f6c0b444c380163954122823305ce348c31886d51a7e23a469d41e3993e2954314840910ca05ec5a985d113b216c40f18b8904fa0fec2bc84bd8e6a16fa1d7cbd3075e32f2197c32f064e2e5225bcc8d049234ba224c0dd0afa1f7a218c3db1bd21b245fc44298c4e350a17ac07505ce0ca2117c22d1a7e33dc00882490f0e0bd43b08db90622183c3738c0482370ca469f40c385ae040c08d80a7045e030a20cc627001a06b468f8243048a0b5c0a88ded1cf90f9e2d7826715d90e7e21888f887330bac66b432383621db2181c4290c1a311a09dc3890b22098c2e98d4315ca095447b813f0832112409d425d84c620dc2e98b6f07e6097407d81bf06050c360f78a1c859713e45a342378436099c16541299a56242c11b8a690252355c6a9832318160e7c66e82eb061a21c40d381af19fa04541988e54864704a46a98d57046e323c027800b03620e6466e851710e20b5c17383231a690e6611b8c8f0016258a11bccf300de082c2498a871aae354c6058cdd046e34ac2af87bd179d08de5438a690416124c089823707ce033427683f2861b0c341f883e71816002c64782551aa90c36186820b03f6302c0068cfc861b323c002800b179e11fc605423794d21a942e98955122a33f406f84f107363374647807d1b8e0b5c0f98b21181504a62e5812907320c32107c06f0b4e083c5f5417d8b4608dc0be431d801a094418e44b384961eea057c6b114b5022e239808a805700ac057435d808608dc14f425f8c4e097a157c4171a750a7e03e8cf684d300545a4423d8b1a15641c34179853e009a0adcc67096631bc0ad823d18ca05e46f1801b0fbe2e9a0adc0271856099c01086fd02b505e60bc8c6b1a3a31046508c6c847b18ac1ae802682f30c8463480270b5a09a4383822902f208f46208c2b174e0bc40028be91c7e0abc63244b398ce12dc01385a3096512de00d84bd18c62e9c1908c69004e0914134826718d6256c61584b7133112f600d8ba7064231a401385af14c231ac35884b3048a099c61584750c7e12de40186b713fa262a259caa1004d12c6421817b052e1ce2256ca9302f61b1c152821e894307642044321804e31b400d8ba70b5205ec49d8495128631bc62a8be900060a7c62c83211bcd0a7e581829f0c4e347c5bc824283ab16c426580fa805f16a471a81d5005e057a190c321004d05f64b4827709420e840be80ca85e7186c45a854105e61bf428f44a78292210c14d86c6894b184c069449b834e1022140c28118a21206240802687df18b460b42818502006c628428198a218b40138b0307de05ec43285a3080611041c384df08960ed41408af1052e075442344418f361b442ac43ef98a2298401340e7892231441f780e718f6124462880e714aa110462140e7803605ec52a80e688830ba4628801b016e15140bd8b550f110fbe628801b092202dc52a854502f6318461f8409034e258c6298b39192a35d21e7c4811bf90c361f7830d0be611041e7449582f6071c0af43078a2e2a1c488839f060d12462488c6318a2009c5868c6912163194314801b069a305a248cc51004e12446fe8c6c8923314401385af193e30ac3148e5b16061dc452089a910c60914233828305562fa2240cb03053e22545bc877a82b71dc472d801b02b505e60bc8160805f16a4240402d805a00bc4c143e38b1a160c441868282b7218c5818aff04ce056c0ee42f18b5a1d943d1828284c70bc413183e2891f2c0c0bb876518ee38d40b6848d958205820dcc7c7135214fc0dc4303956a149c1e341b79a7e06dc60242f98f1a0be4181448190c607543ac447d8e5e202c72a418d96be13dc0c644358daa1a940d383d308690c760d6815111261d8423386b5063a0e82162c015058911be13b83c486230c44106846f1a4634fc6468e47135511be188820d1a4634fc5e681af000e1bdc0828cd686230c4400b8c5086230c441068d231a7e06bc23f81f70bf234ea188c311041a005c62881470fe2348c235ca011a7d0fa624a859f0d2e0232188c1050621095662f83e9091e095408f43cf879e20f41e64311841a005c1888c5088bb0fac1f48255100d0c466918d3919ae0054601425587e62fc211cc1af1a7d08360a380ff00f902860a380fe80fb34bc022c07d1a76117402286230ba202943ca8d411a7203244858d3c808b01f422e80a10b9a34ec2ce854f149e34f46a080c91a7224445c783ef09e20112050c07d08ba34ec69f8d450ba6028469e80a51a821ac41068cd704aa32340828799047109563318ddd100908e61258105139a3012106c2e909f608e2050cd3f1a8a028469c85d30c4a1e52050c5d3014a350406486b11a7a2bcc66b82e913f213c411c407d88ba01f405085d10a0102862e886230f2a34fc69c80a11a7234fc2e88dbd1c99028669e83d9076e051c050823b02b2069c3ab8d41049620ba050c3d9002a27844ed84f914461ebc6a088ad08ce1c4a03ec45d00fa17340508a93010635042358c048143351469c854f1a7a13dc5498d4117221c04237407d84aa0edc22e8147014234fc6a28cb700fa34f41068d4104961354358847508ce0c4464687bd04762f34082800711d23012106cd451a7e17ac7288c8d179a))))) (q (q (q (ReplayFast.packedGroup 6 0x352078c0831a720edc06a8c8d08e6075c6a28013099903ae0418d3901aa323400980eb12d63502075c0831a720354646847300260e0c07540d59a76041466b84f901aa03c4348811081e334ec0828cd709f203542678d23010634e46a082d10f861f243b586cd01e233dc2d4889d0e36099c69740d5820a335c095860701a904ae69d82d71a4604ac0418d391b5a314400b8821179904ae3b587b3032a183c1df40eb810603ac69c403b82222a8c67b8651007503ae0758d42822334bc095811119ed04ae0418d3900f2181c554889d1a76348c646824508e6075c0a740eb81d634bc0958cf700f2181c554889d03b234ec6918c8d048a2b7c239814f930a3512095c0eb022334bc03e8d230c5e03c417a8c8c81e3041401d40eb954603ac67b8d4500762a8c67b81050ca2323469180f1149e34ea078c473002a186c27b8137065619241d188cb0c1e05bc0a7403b8076335a041c1d71a8a020c07885b919ee001c69e88ed1a76309c23384cc81073514613846707fe169c18b8a55166a34ec0418c8d1a4607dc5e682a1196e007462882af09a6350c0dc8cd681ab33dc01dc0d11a76035469c803b000e03c66388bcc81ab13e400a852f132225943e483d507ae0b4406a40eb85fe26ec07540d59a8200541a1866f0a5e1f245958b2d11c214ac47284690aaa32342a887cf096a019c69781cb0d21034603c8cf701aa34f44768d39002a034206ac92d09e201e467b85cb0a2a0c5c6a28d39002a20c46a084e31a4625fc1758d2f005231444fd8cb70202350a068c5cb131e350404aca4f1a8500ee22888ed0b4e1e7c69d40298c5a005c5e681111a7200ec4858d45005234fc3db8143103a348c2e9883701e22dbc2868d4108aa350a014c017179a007465b803b121635140038095005224b40828d2309e20c0c66b403b86b234ec01d8d4101a2044469c809501aa34fa088ca5503e6350401d8d3a81ab005c5e68c8d000e03541f78d3a81ab005c5e680070c5a0e5c67c8d231a82174c0528d42812b025404ccd3b012f24d46a14095802e2f34646803b1a82350c49d85c70ce212bc4078cb08077005c01d8105191a02545e6862d1b7633e423383ad1a7100ee00b8bcd000e18b401d8c8d053a094449f82850132025600e8cb68077335c31780311a46005c5e680070c5a2cac596852f0e7e0e5c1a180010f7206ac0d48d3f0cde390c69c809508ce11e423b8abb09e237141de80f7081e104c1c582e3007605c421340958c5a18bc0188d23002e069c7218d390a5e1ea40888bcd076e2cac59687f9071e0f4c1ea83d7074a018404b809501aa2aec1bc855b03ae148a06ac62d091202d408f823f0482152c16b812b0fc2229c15881ed06e100c66a0823719ee07c41ac899718a200c419782151a8a18b40a383a119ae35041db80d50d6234fc04184cf1a720b5c1344215842a251c55d43a1820a39b206acc5119ae035408e81ff055e2512018cd41132e3514316824109560b5c66b84fd066232dc5a48031002a1ac469c80831a7d07c600b8bcd0c5a07c464683a11a72007465b8dbb08ce0eb62d089a8874307c46468017179a33e41acccb706630c946a141f1802e2f34003862d03e234e41f78aad1a7d09e614f842b038a09e469c85af1caa176c5c2833104f909e63038d3f038a10ac60b800910aa2f320dcc62513522ba464684670a1e06e45e68279196e0a8652a8d411b762e1c67b8245049a29046974279991a301400582788373005c0dc8c5084f33a2428b8d3b09e2007462882af1b8906e65dd848509162ba46468625075a0e740dc88fb1a7e0d64602800b1a7614bc3dc82af0dcd09c623d847508ce34e469e8d430b4218944d44205854210620f2c2051c1e07942e4859d1c9a34da0f2c205074216740f28e0f0b9203fc2508e4d0dd209e46b48c131af209c46bf43a18b3a383c2e4820516a639346be43758b62080213cc59d02f6006c0f28a0307da17bc0af417582ea057a102c1e503ae0dd41d080ff0b5209e454c8205140636046c68ca31b2232bc126801b0a9a2f6a102c2050bde03fc00d81e50b520fb60bd80d30e9216fa1f0c0d309d616fa1d0c0ff08122a642d48e3506ea05ec49d84030bde280c6c94375840a03fc0e381d9034e079400d893b1472007c122832106ea1c2c3b9876f050a2c440f481911ac90dd61a68187182a0c345eb4201803e0584100837504f90b260bd8b110042123213cc1e516c21772102c40901fd07e607f8cf683cb079407f8e411a8507960c281d79276350a0c5c38507e906162d38b610b7238b430e840902f6075c4ec853d074217bc0f28e35080501fe0c58105180a003c0c28d4500fe280c28d85cf1a5e263c6a085ad012625a430e82db05922e2a0c2c105180a07e469f81b1030907e60828c05001e16a415e8d2f0586350a0c2c105040903961c480e50bae07e46a28185191a23f469784d1034e0816602819d87be09e20c2c0e507da3012072c105191a05a41e980e51a46174c26c895481cb0414646818502d20f4c5018d451a8211cc6278d2f07a20414646818502d20f4c5018d4508e635046278d2f0b46062c3588451071212a400985d701ca31440ce8205131e27b42cc837309fd0396646801d002e32dc0728bcd01ba23ac6a183e109fd06160828c8d030a0f4c0b44185830a348c5308d2f0b5a) (ReplayFast.packedGroup 6 0x106198862d1a7200ac6468013006a34ec0208c51196e305c69f85cd1cce335c1bd8c05099e0b5c0794045968e13f4095402b808a13c469c802b180a013423383631a85013600780351a760f6c1c88db5020d011669c802b180a00d4066402b806a34ec015827900fa298c67b402b806a34ec0158030808334e401a80451a7e01340308077008200a41064041802a351469d8d3f036e01046a083e91a8501de0308d3f009a351401a8d3b191a08340148c05036e01dc2188cd680ef323401a8d3b1a7e0f6460281b70f16350430f8207048a12ac25b40619a7e01346a280351a760f6467b8017179a0184697862d00ee086c03d8cd71cce190c00e8a8d033501ee0048b4a80ef00d469d809911fa335a030ccf7045a00d469d8d430c4a249460281cf04f1013601a8d3b0c52005c1598bcc808b153c6a1404187b21bbc35887eb10f21d0c6dc824b101218b46974035806a0104072890b1a8a01142e98d4300c227e470185a105b202946e38d3909e233dc6a082d71a7e32344518d0111b100d6072804d006e01142e980351736145c06f8145003a2424205858700ed00d602080e5009a00dc01a8ba500c220dc6e384f105ae350c69c832519ae04ec03d8c5080c3039402085d31a860b6414f403581ca242c0228041002e018407e8035186103f6026804501ca00dc2e980170ad213c4030804118a200646e382d702ba168c0aa8cd700f727ec65b403581ca242c0228041002e080c0268061006a079a03bc25503b6047a030c0171735013607e80e50082242c0e68061002e00cc2e989f908ba09540a7850d0406088c48a843f037e01dc026807c80ef174c1b386250b66233a030c10501ca010403081bf039201dc03d802301fa189425f8315016204f406c86d7052904f64aa850d027a21fa07ec0411a8501ee07280770082174c09f819480ef0394020845d1a850186082890b0ba606840fe8077021e01844ba83eb106e18b41f9825d0972008a03bc07701fa01ea0a7c45d04aa1fa448a41458afe160c28988c881cb03940208d3c808b16740728041029e011469885d302fd01160728041029e18c40228144829f1674020814f1c2d05fe7018d4e81cb0104072417782ee12f2020c04101fd039607288391a8a068c18282d702fe174c0408d41037a1ac40ae859d1a7d06f623888df09f6335a0d1c0e508520a620bfc0e51a72174c2d0815d9c06350a072cd2f0346174c14e85a30df2057460280e51a721b541f181a7037a01745e6872718a215e40bf8435191a350c726803481cb174c14e85a30df2057460281a31a7e03940078169131e32346a086e90069068e318829c82bb0f4c4aa829d0ba6168c15881c70bf61cac0d081a30c2e17c40ae844e8563174c14e85a30df20f4c3528d39055f30141ef8d3e853b011467b40cd968e34ea01bca69019a00dc2498a870a1a044c276888307360f320cdc01f0335022e009808a84d330f41834241855e31420bec12702f9021e2d08086847f1e3407f40db8b5a036a11bc01f090108862d48494841f083c476415b8502056a0bcc01f02f108563108d4083f7264469d41f19bde0fc44d0885083db00544c841dd907208320ecc1e519ad075e23a8c4e83a7381c5e841ab8ea219bc1e441a588ea269a0cec1a7038a30141ee8de90d9226ba0c7ca650ba20be206dc2750b09033e35881b11c02063a038c1ef082e27fc177884500e102ee00287df07520e9c4ff404194ca168c2e98495019e10240bd85bf032e1cd43c640358c6234fc66b8d45039a06a460281a7037a070c05d8d2f008200d42d7819d1a71010617486311a7e091413b85f705aa35043be800f0d621f9c69c84390bcd00d60b0816f039a35140d481c3180a2b540d2804101b62f340ee8003003a00046288341006902ee1338ad501761c7c11040bb8176074a0d4ccd702e234fc04c8d3b078e027455a41718c6205c20cac2551a8505c666b817109fa13ec69d8d3d0327172c0a7836482e3348c66b82eb0b5205c46978b8d105105c652b82671a7a058c27d81a715ad026604c8d4102e20b5c17481a882e302646a080b71a7a02e43b78093034e09dc2d184fd0326348c52c8c0507ba294c3ea85710f6a03263378452817336e46f289e10ef234e204cc4fd0132228c40e8db91bca0ef41e983d91a7207ec3bc8d3c8133168c17582e91a4634bc4c38220812b34f404a8d23032a34f404a8d2302e235040e58d3b0b9602e204acd3d0356026469781cb1a7602546a080c90c6233da04ac1ab0b9a1f3404a41cb856a04aa04cc1ab1a7a16745268d45056a02620d5cd3d08e2350459b8d3d08e235042398c8d0a420a7a04acd3d1a8a0ad404a8d3a832b003c54c8d4502e20ad469d85cb105905c6007847108e635041948c8d02e233dc0d681950eba1dac0c987ad05ae06a63488d2e832b003c23384711a820ca40b88cf716fe09141e28d4282e3167453082bd1a5d04ae6a281d707b60edc0078d3f0d2a041c69181b102561fac35a805682570edc0838d2303620f6c1dd86010bc9041e69d83db009e0ef4278812b1a7a26bc5ad8cd71a8a131421181d702b20c2c646821902060d6c08380fb02422472095c12b029f18946a1412b9a762ab41ed800f009e34fc0958c171a7904ae1de84f1135e2d6c66b8d4502b20c2c32d8337067229246064111812a)) (q (ReplayFast.packedGroup 6 0x35141738dcd11ae08cc6a080ab19190446116893b0621042629787a90f721edc3c288170f2635146a0862914aa34e4404811a820f00ac69140f981d603fa076ca690926082410580ed0225009e65b80ff004e33040158cbb1216332c075c17b0b461072072c5af03c5009e65b80ff0b46009a031c10518f9009e65b8027003e30d2013ccc9005632ec0f78027034e06443b78cb700362edc385834d000a32fc5748c7c804f018c0728cbf196e0f3c01340e5805632ec65b81ef00c6009c45f834d10ba1c0c0488cb2818b101420140bf80561e5c16d409397da0d2c64e407d818a1c44604404d805633dc69180291a720314602403585023162018c28f0cee32c2015c02b009a18c404980f90062013404980f9038600ac532803500f902a614b8242812700ac04981970099024e01a80a9012600ac0268a6502c6178c19380fb05f609f201ac02b009a29943b280a9006a02fc07280fb03ea2c42072c0a9147e013205fc811086500d605f802b009a29943b280f9038603ec11f8199038a16640c78a610c62006c01080e50152024c01a817b02c205b414284a306ae241c08380eb0c8a03f2083c161048a041c2c385890af204241da80d28213127403283d303161c0c3b987b30f8a0eec6bc4107898e07fc292856f02c209143b280fd0c8a19e408f8d750ee62e5c1d58d0281fb0e1c23685be81f302a4026802b02be059c0cf40f38c960b7403240eb88c230dc52240e5803e00aa071c291054603ea066cbf109763782064cda11082364a05fc02b009a2994110817b119624a405ec44b0af102a62d1804c812700ac0268093147102960018be481270134136827304ee00ac0268a6500fb03ec0fa822108122c44152804280f70d8410b846480ef16bc5c2404d81fe00aa021c0310b4605ec201846d047a211a01dc58d0ab100c62d181770e6a11b41c3402b80ee335c0268d4500f600ec69c802b1a7a010c6468031006a34ec03e8cf7002208341828621095623cc132809314ce23dc5428c50812709140d381510ec2379409b8d4308ce1ef4084407d809a351403d8d3f005634f40218c8d006a34ec03e81c5072a301203ec03b1a7200d469d802b1a7a01346a284f70086323403e877f0f0a186435b8db90af6314400b801d179a162c65b407d806200ec69c8e5504ea09142d585e314c234bc01a8d3b005634f40268d4509ee010c64684c30466301416b8aef11ee3144054840d179901de0158d3d009a351403d8d3f007634e40218c8d006200d469d807714c202e40ce8d2f0f0a06ec72a4077806a34ec0158d3d007634e40218c8d19ee0044063404d809a077467b404d8ba201ec69f802b1a7a010c6468031006a34ec4448c0500160f74026807719ad01ee01a8d3b005634f403d8cd70086323401d8d390106301400580f9006101ee0218c8d007634e40418c050016173401886310d2633dc7298d2e809b002c01a81fa8077010c6468031005634f401a8d3b108234fc01d84c51809010e018802b1a7a00d469d80431a7201341ed83d9180a044469f404d806a34ec0268cd7005634f40218d39006201ec6028a6303da33da03dcd3d0d2a26ba026c0431a72041460280351a760f6c015807b19ee013405f8095036d013601a804c80f7010c69c80351a76041460283db0062024c0d380bf009b1ebc0834043806200d40658153088a013402181050a8e101a021c02b1a7a00c40218d2f02a60f4c01a8d3b19ae0d743ea8741135e35143da82e9019101360158d3d0062054c1e9862f006a34ec06a81270652301445d8cf6806300ac69e80351a7635040188c0500c234e402683d307ba34fc03d807d03ca351427b8b250e6101f60158d3d19ae00d469d807b1a8200c460280611a7201341ee8e611a7d01ee01a8d3b005634f46a08031180a018469c804d07ba34fc1e9800d049e33da026c0351a7600ac69e8d41006230140308d39009a00d469d802b1a7a01ec4c88cd680f700c46028077006a34ec0158d3d16a2351203bc159034e21ba030c471039500c66a0802b1a7a00d469d80311a72010466b8105191a05a41ec80f11a7d010669d84f913b603ac69f4031805634f46a080351a76020c69f803119ee010469788391a8a13dc46d8c8d020a335c0638007017a2f32020cd41053a00c60418d3f005634f401a8d3b0b5e071452c8add048a351426a8475191a04140d4402b806a34ec0158a55008230140188278808300ac020804d800600345e6805d19ed010601580410c5a01342d781b3148226a4646824508ce0aaa026c0410c5a013c015804d191a2e1470682630aee245a026c0351a76013469f83dd009e33dc0db802b14aa35044e387610d6a37a2026c02b01c60106697804f005629546a080410b32165c314852f0f72018467b804d18a2005c08b801d179a323465b8271054101860158a5502823502026c063005600d469d8241147a1b9c1e985671a7d0106015804d18a2005c5e68a551a8234bc01a8d3b0a5e01043dc8d3f07ba0ef46a184f11c1a118c7448c8d08ce13cc65b404d806a34ec031852f0f72010469f82410dcd0106298802b806a34ec69c802b180a01341098d408057018469f802b191a010469c8013006a34ec702827880c3010401a8d3b0b9a0184602883104f101862e68061009b00ac6468d3908f60132030c8311a81) (q (ReplayFast.packedGroup 6 0x8b400d8049121601e4013802b07d6012c6ad8bd11ac231546b38c9301ba01a416b830f013e01ac20d8d6280d7006c30f82f10bda375c1a78351078601aa034c3eb0a2e30f4081805f02160b4c2f18163023e09f42438a44809700dc01c8517187a011400d8077003e0124049802712160af4034804b17c901a603b8037007230f4022801b003e012404982da807300dc022801b045a01dc00f80490126009c4858079005627c4034803909e2029405f852f13f6207c63480e718d6228c63740bf81d633c2034c3eb00d100e601b8045003601dc00f8049012601c401c83d30186119c067803700ee011400d801f0092242c3fc80bf1b1216544fc40cf80561fe46ad40c3806e011400d8077003e0124038846308be166419e84e102c901c628281df0a86117a034c58900d20f342ca8070814b00ac62a89fb19c101c608a83350b2501a62c4874c809300ac13483f1041629a44a88039089a10fc34c88f0806f0124015804500ee00dc6ad83cf1ac90126022800100ee00dc1168049182a03940758c228097030c6564049808a01dc025801f009229541e780f8809701a40228077006e2f5c00f8c630096009c03880a519ca04140498c9d019e0b6a052cbcb004d012e01b804b01d101c6022801b008a01dc01b8d81004e007c5ed85af014a00146518ae91b2500de022802b006e357400d802b008a01dc0008c0f003e31541a682ef07b212846b0403780ee00040228037183201a41a68c210c4a305c5098c1d057a2d846114037808a006c022801f004e0d340528071021201141a68491006d0426022834d022101c6022801f069a0ea46fa8105021e04240388c2a821f01c45d34109808a01dc00f8027019e126c43840cf85ce030c27885191b8a105c63740a598ca2f6c54d8c03153a339c6ca81050a32030c65140698036011201bc077004e08b401589f105b6165c2d48c171b4633ac7318c688003012c0008629006e029401b800f0002011406780690212057c0d3801f13fe1242084c17b008900de0008045019e03fc01b806902122c2c00d8a371b0a2f5c6c080030781042602280ff006e362207cc0430811033e02580cf01d3168c2d08d0c819f0004314804b0b46029648589251a1d01de07f804480d30004015804f00d2061c6ad8045121635741ed82ef06d901a6025802b19fe00de0008045045a0392000c04b008a009c015800119fe00dc0348c5500ee29542d78d63014a324c1268d650c4a26a400d81d2814b012c015800119fe00dc0348c5500ee16bc5748d6480ef013c0158d5d1ab6061c4f74069803e011201bc02b0002013c01b81871ab601a46b28517076e194c1b18acf00eb119c4e44069805600040278037030e1c0c3a88d5b009633fc1168ce113e2359431283f71ac22974233846309e203da01bc02b0002012c67f8045045a29541348d6313e2006c5e880ed0006275c649400180960114116802b00d200dc68c80750002362c13489f105b6006c052400180d200dc0258d190002368c04c8da88003003c000872303620f7c02b4075809600dc68c8069045a00ac2d785a9187a362c6d189f104ad00de034804b008a03fc00d80370b5a16bc2d480751cee36ba03acbd717c201d45ef4037808a03fc02782bd08420d340c5803717ad01d61ef80ce80d3011403480f90096011468c8da90c4a0f3c4928d8a80d336540258d0f01d60112025c0a1008b00ac69180450096242c6a282e700d233dc03a8c8d0416041469c8cd7002a034411c887080d300ac69180450096242c6a2806900ee168c15e4077808a012c485802b045a038466b80791a7e348c6a282e7004e01dc646820b016e34e46a080090d622f3400b810f18a213fc08e80e9125e13c403d8139015715ac61c40778056348c0028013179a34e400b8a55025234b462840698056348c4858d4505ce30f4134810505b634e40098c8c809700ac6918045180a01dc67b8069009630f41348d39001e0af2025cc0500d201dc67b802b1a4602ac0078003001634e45e68c8d14d216bc2498113083a012c02340ab8056348c03482e700ee33dc43881b1032634fa04cc5cb0b52233a03bc02b1a46377c173806992163512022c1071a7602ac67b8099008a335c6028077179a005c6288069001e02ce02e8d3880d301a469f85a903ca135a03bc04519ae3014001870b00ee35145af8d39059a350a03bc02b03ca21f42d18aa4808b01142cb86291052351435d8e78808b301403b80451a7101de52a85af00ee26a46a08829191a119c35b89c0813302ac67b81071a76026438580b31a7e042466b8d430c4a305c69c85af105104260558cf70132041c0828c8d0212351417382bd13ae16b46a04109820a32340838d3b015633dc04c80b31a7e18a42088d390b5e06e46a140b38b520af46a281d9113a09144de4099815633dc05980990b7234e40098c8d02e22c346a240b3815633dc0828c8d000a004c5e680b31a7102660838d3b004e335c04c8c8d000a042204cc10719ae34fc0558cf71a76009c04c8d451cea34e40048109979a005c5e58c508157041c0a380ab058a00440068d39191a301452a8083020a350469f89d519ad02ae0838d3b015630140d689ff18a2005c5e687b70212377c3b08a768157041c69d80ab179a005c6288111875237d403840ab820e1edc3c28d430222) (ReplayFast.packedGroup 6 0x600e800f008a0004038800e8003003c00d802902f2008400080ff079e10246b4801f034e0d344ff8034803b00a4007801d02f2008414982a5000200e46b4802f1ae200ac07f85a302f60a0c608840903aa007c11280350762034a00ec00f005e00ec52a800f005e03fc00e8049108e1022024c17b0036168c1f0401d801e007407f804d058e01241bb80210559012600780ff009a00bc01d8049009501360bd85a3057e0e1a025c00f01fe05ec01787890075012630f82750c8a038c0348460807703fc0bd85a3008605d413f82c10806012401d8578803b003c146801d01fd012620180bd0b85007601785a3003605ec53084030882010c1c38af108960072014c00f005201ea022c77b14fa03fc12d8b78805300ac0bc8044803b137c1da400f8056348c6a1802f005618940078d2f000212fc744831500520134028801d00d601d428b804b0032175416c8bff10f600cc4ff804880eb0074026800f1a5e00040148e8909e200bc01589f11a7e350460283231a8901ae312802f00561e5466c85d5073e14341f9888301c227c41d5895117fe078409280d713450076026800f1a5e000418a8e890c4a00bc015801d0b420fec3ca83330ba900760078d2f0002013400e8625097e0c5402880290056023c08289f100ea0a1416780cd00d501d611a87810ed6282c628406b801e34bc000804d062a12fc2a9835f054e02c406c40518b02139c569865d054e154a026c00f1a5e000474484f1097e218428a8d3b003a12446d682e519ad00a674484bf0d360da2007c02f045a34fc0288d4114aa0fa469c8c8d0026003c5308cf70052280401a400f805e01446a083e9191a295469c80130b3e34fc1168c05055e06c44ff8035001e33dc02680f51a76119c485808c801f0c940178a551a7234fc007867a80a30c9465b802f1a7e08b40288c05036201ac67b85a31662323400589ff006a005c5e6827114ba0a8469c406b805e34fc60281b100d634e403e82af1a7603d42338abb083e13c428b8d4507321db2035c6250b42336418e8c8c80a300bc69f862500a233dc0d78143133634e466c8c8c80a300bc69f86250056168c598886514823234130835312b20a6c6a285d50d6207cc31d8d390fee2012024c05118a1003e0078074805f00bc0248179012201ac03b8d9280d7012407f806b005e01240bc85a914ae12c403c85b901310246024806b005e05e431683b7013e16a452b84b112ae16e404880998042026203dc02b1ac901ae024807b00d60edc01781790c5a1674010859b013e2c0c52b84b102f6026420185e915e1027e07f8048813300bc5a982a880f701ec07f409185fa02a203dc02f0c5a0dcc2d48a570a120462035c02f00d601dc11b8d9280ef110c017406b80ee01ac6734077805600bc5a9806b1aba3654175801f02b6014401985a914ae0cb454d406b8b96028400f802f006618b44324049805e18b40158d23009233dc0358c8d1c8634e403d8077180901ee024802f0c5a01ac6468e431a720b146a18325196e33dc0158d2316a63514014807b020a0a0469d8e6319ad01ae0248cf71a8600ac6918b531a8a00bc008806b180a00a41408101196e1c0c03d8d3b1cc6024466b407b9a86172c32980d119ad01ae0248cf70056348c017862d00d634e403bca7104d501ae0248cf71a8600ac6918b531a8a169c18b81b91a7619d466b40499a8600bc2d48a57191a0c9465b806b1a76129c6a08049180a2c5469c883514822f34037c245014d01266a185a9005e129c6a08325196e295c64685b9113a2ac469c8245009101ae04b802e809339cc5e6402f80d600bc69780011d1213c40158d2316a6351417380491b5a0dfa035c02f1a8501262ce802f119e172c69d402f81fe00ac017804580923562017c0491aea01bc024806b1ad2189404c8021003635b45e980771ae601ec0178105054a30440a5804480f701ac6b48cbd192e249423d8a89182101de3128365051612b2037c06f013201c60248d7480df01246718b53005627c46bb806b1ad235b427e801b069a1842035c06f00d629545a9802b00e235046a28d230106070460240719a5e01be050806b80d603fc1e7806f00d603fc2dc85a714aa00ac0bd8409162205840e8837505c209b40628b3480df01c403580ff0b72169c52a802b099621dc0bd84090592100c0378405166901c6010806b80d620d467b406b80d634bc2498c2700562d4c6a28cf71a462f346028b2316bd01ae2d38b53005634bc67b8d451a46323404182e7070a0b6a034c58303d5012e00e80008093008400040458ede009a01cc3cf01fd00de2f283a30949009e588872908110006022801f0002009c0228be9003600040158027181e00dc03b8045007209a461e890b182a308c1a682bc80730004013803700ee011401c834d031603b460a4039800200ac0138c0f18062fd2013c03700ee0114013822d0056006c03c801f121601240388039020a02dc4f880e109ea012c035807b069a01a416d8595013e13c461d8464813f027c6348c6f18d614bc200409f93f602fa03dcc631b0a362c67289191b0d01ae0158d6118aa359c67089191ac501a62cb82da809701ec09c8217015500e603b8037008a006c00f80490072145c02580df11f20f2c2cc856308c6109411584871bf21322025c0370072011403b801f00e2)))) (q (q (ReplayFast.packedGroup 6 0xfc172802909f2002400a80ff028e008c481804117ae349400182da80830b2c01f4029800200fc0118d811b1a00ec6b680670052330201fc0090032011c0208015069a00fa024cdfb004d00fe07f8a3904ee09cc122840900561dcc385803f000200ac07f87730e160b54142876f10062c4401388f51abe358c0f2884b08e2359c34388e08083011c00c8015001203fc01580231ab62f5c60a8a39048a03fc0018b230ee61dbc1428026807700ec0044019801203fc0828a3904ce0064671801900120054024834d0081012608280190046339200cc00901fe10240d38a39048a00ac011804708b2356c00480ff147209140238021002a00ac1a680190002002407f8409034e28e4122804708b200ac6af4047802a0024021834d01fe007c51c8267005610240d3870b0ede356471c8c588087002407f8a3904ce008c6b44041820a002407f8a39048a00ac3858773007f1dbc142802719c100a601080088033019c4de8cba802b006c004c001005600a40118d391a7a348c697803f180a041466b806705ca32dc0048cf7002a010406882390ded0026000802b1a46041466b82e51a7a34e401c8019179a002416d85950b5a263c6a040398002041466b802b1a4634f469d803901aa350469f85ad017220a201fc0010056348c0148d2f1a7a008c69c803f19ee010c69d803907b604ac6a082e709ee1b8a021c001007e33dc0158d23005234bc69e80231a7201fc66b8047008634fa023c2e504ad010e0008094807f013c0158d23005234bc0118d39007e34ec02182e705ca351466b81e5086d010e00080231a7202540158d2304ae34fa01fc0010056348c69e812b05ce2e02014c0010046028c014802b1a76011401f88c30d220d1c16b8d391a7a33dc0208c05170204aa020c0011a7a34ec08280d519ae34fc27c8ac8807f008c0148d410073000469d8d391a7a018460281050082335a017c2670b46298411481631a8235140d3806108e20d2401740299a8600a40118627005634e45e68d2300122cc467b8935072e34fa014c02b1a46005c0118029130e00cc69c8d430c4e30140828cd70286034469f4029802e00a44c38032805300fc6a140238046006c1d980cb1a8207dc1e98029180a00ac69185a10072350c0218d2f038212cc6a28761002e221c6dc8241077634ea021c0390052008c00d8c05001a00ac69186270a7500e6011801b19ee0174011c0290056008c07f8a39048a099c023801f17d60c8401c8d5918222f4c1868d6c807303fc00f8beb064210240d3817b0b5e00e41428b1103d2010c6ae8c0f143a2f42021c0ff004e03ac3b7870b0086000c0c28c22808703fc0c28be48073010c01c4047804603fc20481a7003e28e41338273048a05ec2d78029005623d458882850072010c5f48c590ae62e9a021c04318222f4c00189fe808707bc4244039981e2f442b98d58804700e40118029005616846a188871a8a33dc4be8d23180a2f342108d2e807300e4697802319ee25f46a140398072008c69d80431a8a041c0c68cf68087010c0158d43179a24ec69180031a760f0469f40238052008c602404380523012011c02b1a46350c0d6800d15a2008c0a380391a76010c11d8d2f001a377c1e082e71a7e07946a24043801a031a011c5a11a86221c6a280430bd635040e08023040a34ba021c0010b42221c6a281ad001a125c4b18cd7010e010c18c839d093e0eac180811e808706b400683d300e6144c098810305ae1ccc73e403f8c4e397201cc0011a7900a601480ff020a335c0008029007e00cc07f80390b42010c69d820f050e11fc6f78d45179a008c2338007016a297c4a583111a61010e0008029007e00cc07f8d3d0b42220472b8bcc807f00a407f810519ae000400b85a1009616042bf802901fe00fc69d83f11bde2f141e58cf7179a119c278800711c234f201fc001002e168401480ff19ee2f34003879f1a7900e622b8029820a00ac2d782bb07f604842dc82ed009615fc014801f1472102413b872f0072010c0bd857f0b5e0a9436f8b1116f20d6c07e81ff007e188c353868d0cc900fe00085d50a4a219432b856e807302d46f74029800216bc02585810afe048415d82ed0b720fec082802b02fa350402e847d008e35146a1897d0dbe00a44cf81f11bde335c2cc84670092008c5e289f30cba199c2dd8af113b2069c122863d10061ffc6f2876b112200fc01c404b87f601b424c83fc808f350c12c805d024216bc15d82ed0b720fec08286230dba012c032804707fa01b4024805f00b62bc401185bb026a25b421e81328097335c36e86231a76084423384990092012c62882410c6a000401580391a622f2c65c404b8002188c36e849902fa127c23e8467042235040158135009a1a142ad86a705ae38dc04e8565010a199c02582450c7a1d5440187831a61013600081350c461b74108817d1a8200ac332896d050a38dc1aa86670d4e1574042804b048a18f440188051b7237943668779046234c2025c02b00b23952024c4c104dd00a6000802b01c234ec2928a83005201246698d2905d202ba024c00105ce063452d86b11a9900a60008a830a4a00ac690802b01c200a452d86b11a6501166918c930077322c07f40398002349a01aca611a8100be0918cd680530b9c1758cd4803b168c0bd88650516292a007c5e304f9) (ReplayFast.packedGroup 6 0x560058009000a298464b40138002004a002c001000a004e69e800b0075001600a8013076e003400580171ae62f4c23a80050042112465e4017801200ca00ac01700270edc006827b0026168c0128d43002a2cc449a862704be34fc1b9803101f6060c1418c0514ba0df469c402582f205ec0108da517c622646648cab08ea0014224401588ce00ac6a0847108ea34e464682e11bde0f9a009c01319ae05e467740138002004c00a8a61001635ba00ac01301de0edc006802b002a005c0148025001600242888c9713e200841d74029802a00a4020c00b1ad100f60058bd28053002400a801300521f240058a95192e17046bb40338016325a014c3b7001a005400b834d0a5d00565308013805200540008029002600cc69e4013876e0034009800917da00a401e856104f6351201ec3b7001a004c014800900822fb42b0803c808300245f685cf131d00f60bc8da8805b05e46b24029800200f40098389076e0034004800b17da12a44198d6f1a5e2f4c0148053074605ec04d8387056e00b2014c00b003e34ba009c013005200f60058d728053004c00acd4102f23692009c001005600a400480151ab632746c18d850026362c2e7800b044e35a200ac3b7001a00f400a8017003e01040058bd31ae2325c62c8005002635dc38182590cb230440d88dd2808300ac5e88d590182324a00ac5af007a00ac01f8d23191a34fc00980151a8900fe0bc80f8807b00041db800d005634f46af8ca517ba00141a18dc906de00ee6b7803382f2366a014c009000216a407780331b060c4c0144033806600ec00085a9062500ee01985a90b9639346c4403381de00ac0148d5b193a11d433e8d8a805300040da4025805600760058d58803300246464017801634ba009c4fb05d60692006c001001a006c69d8d3d1a72002c6978009191a004c00b8cf714c2168c32a8d4114a2091400e8d4507f234fa00bc001003634f40068d39002e34ec0048c8d002600ac6918c51001634bc00c8d41003a346c69f401d8036025a00cc02b1a4602042e5846a801b005c00d8d3b06d600ac23f8033003600946918b2b165a30140068018802b173c0ae400f826e1ddc5ad400b801603fc0bd85a3005608b4004800f16220084142801f081216c40b0848f034e091413e8231003a1e046b28c6d0ed638e2007c00b005608b4004800f003a03fc0bd85a3005610242d882190401003e005802b1aca03fc00d817b0b46003c0b0824500462f8a007c00b001e002400d8bae801f003c00580ff045a0024014817b081227640d38cab048a005463c8cac8053009400580090126007c0058009001e03fc615849b13fd003e01580091925002e000800b005600246468d3d1a4634e40098473001e335c01481e51a7e210469d85cf140600f41e98763085a1e1c6a08a9519ed00a601f8d45007633dc0048c8d049a00a46a0403f800235140158d2305ce00246468d3d001634e423980130466342c3c2403b800200ac69182e70012323469e800b1a7211cc12489bf035e20046ed89851a7e3014278892d1a7500a62d6802b1a4635140048c8d0016105469c400f800200246468d3d001634e4239802b1a4608b40078d451502259c4488d41096e33dc2d68a3a801f00040058d391a7a0024646822d001e12dc1268cf71a822a5469d8841153234fa007c0010056348c1728009191a34f40058d3908e6004c4d8823313ee34ea005c001005600240148d41191a34f4691824d08ea003c69d803b09e2002c66b896706de35143c285cf0d6e37545da8c048017000401d84f1001e34ec69e80291a8200246468475049a00ac69189111a7e075c6a28d51140630141e9800b0362015c39d80ac807700040078d3b1a7a00a46a08009191a11d4126802b1a4615b46ed86af05ae0b9c1728d4519ae173c28d86ab0c46350a007c001005208b40158d2300123504646824d1a7a11d44c28d451362335c0f2822f070200042d7810d02160f94489800f1ca900a60048c8d0002041c0148d450a2234ec54c861d0012350c1178671159a036c41d8bcd0772111c0b78183074603ec1a286dd05ee32da014c107005233dc4c0875f1a7e020c60240298002350c30d86711a7a041c17386810b5600240c6883b063e34ec5e68a4f000a253c07983b91536091413a8467030631444b38ddb01f610ec66b84f1025d008e07f80050ee61c0c142876b004d007607f817b0042087c14982a5147209d441f840880331c2c3b78761029a1eec73e8b3b05720c6c19f89ca802b03fc204817b00122c2c3118c9500390026000803f0032005400480ff028e008c02080291b060a2401d8d6f144e291a014c041001200a400f803f003200540228043069a00ec6088bd31aea316404487030cb2011c02a8d70808f03fc2d48b61149e35dc2b08d72808b00fc020800901fe006400a814700460b940228bd7182a000c16d88bd1a490116000803f00ce0054004834d00820b9401480ff0a5e0b6c2ca85ad00421bb401e40418002002401f802b0046357c6ad803b00823562014c001007e00240158023014600a40228d591abe356c020c06702e500a6000803f001203fc0a38029007635bc51382e502f621d2014c029007e006400480ff09f20104021803b182235d43808afb1ae6119c2374041807e006400480230082305403386728083)) (q (ReplayFast.packedGroup 5 0x175c69e8009191a11cc22d83491a82335c0408d4302920bcc0c482450f550016000800301fe00ac691800b1a5e34f40fc800d179a001c0418d3f035e258c66b8105191a00146a0825108ea1ac44c68252800b18841cb4003802a000c002800b1821001600a8003180a05e46104003800200140058003001e004c6c68d6f07b605ec44c8ca513ba29846cc4013801e005c0bc8013001232aa00bc0170027000c0098473127a000a009c00f001600146b681791b25003e00080030016001469d8d3d1a5e018401a400380060064000801b0006003c5e6800b002634bc69c8a611a8234f40028d3b002a007400f8cd709f206ac73c821d01ee0cec6a2401f814604b41c68d44803b000c0078bcd0026001469d830d18a1006e0008003001e2f340058d2f1a7229846a085af1a7a001469d82c316b232341228475170e32dc0ab821d19ae0c240128d44801f02cc001c00b001e006c001400f801e05e46c4400f82f22c0c00a8013005616bc530801b02f61024201889913b208940c58181052e0122001c001000600146b78d6d1ad20f6c0078d7705be10bc64b8c891ae5003e00080051ada35bc00e81e519c6274c4124003800200f4001801d0b5200140058d6f1ada091c00080051ada35bc001801d03ca35dc29787c9001d007600e801f0042002c6b480011ade210400b4021800a002c6b6401f801600146b6801518220f74697805d17a6007c00187c5090500760058d70801f1ee400740158002004c0028015003a34ec69e8d3901e234fc4208c8d005e00e4697401d802a004c002801b02f610244a1801d0042028c049870b0ede009c62b80c91b11008600280210012328a010c01b004200245d740218812069c0bd8943004600840048ca68047168c0b08015193a099c020402180360d3441083d90cd200dc3f1401d8002168c0bd8161048a10240d3802100362f74661801d194a099c014401d8b4605ec0378160802b0004009801d1a7a006c0bd8409002a2f744ec81a71ade09140148023194900a60008d6f0026041422c8ce8803b004c002801d001a34ec5ed817b081200544ec81a71ada091422c802319ce0414651401d803a002c6978a6107a201746a08bcd004a35143b882ed05fe350a012c38d00310076009801b003e0054012800b003a005a012c021002a05ec4ec82450036004c65e8bb702d6008c0318cb2803b2f4c05d8c58802b16e4530803e802700ac691800b005a3562002c02b000a004c530801c8027002c002802514c2005400980291ad2022c1d18d7502f6232a014c00b000a0094530801f18b2008465e83b7001a2f4c05d8014804b002c0028a611a5d) (q (ReplayFast.packedGroup 2 0x94410a40058002000c07f802b03f234f46918d3b000a35140038d3901060e4c69f8d411a360062003c00301fe34ec0068bcd000a351400085cf000607e400380ff1a7a0024646852f1b7d001600180ff1a76002c6978005012e34fa002c00301fe001469c800b1a5e0034000800301fe00ac69181f9035e) (ReplayFast.packedGroup 1 0x607e407f8001180a00ac69181ad000d0006000800301fe00ac69181f9000a34f40788d3f035e001e004800b191a34bc0088db10e7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34558 : (runProg 6 (evenMask 217) (s34558,get4 s34558 0) p34558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h55 h57 h67 h78 h99 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u14 := (R u78 Z671 78)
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
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u80 := (R u112 (R u96 (R u78 Z819 78) 96) 112)
  have good : Claims4 f s34558 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3847,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1198 u119 119),Z5606,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1971,Z6958,Z1971,Z1971⟩,(R u55 (R u51 Z2793 51) 55)⟩,⟨⟨(R u67 Z345 67),Z4948,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1358,Z5813,Z1358,Z1358⟩,⟨Z2161,(R Z7202 u19 19),Z2161,Z2161⟩,Z3105⟩,⟨⟨Z660,Z5195,Z660,Z660⟩,⟨Z1506,Z6284,Z1506,Z1506⟩,⟨Z2318,Z7507,Z2318,Z2318⟩,Z3320⟩,⟨⟨(R u116 Z1025 116),Z5374,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1652 96),Z6612,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R (R Z7733 u35 35) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3557⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3874,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1238 96),Z5649,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2026 u99 99) u119 119),(R (R (R Z7007 u35 35) u59 59) u99 99),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z405 u80 80),Z4977,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1402,Z5859,Z1402,Z1402⟩,⟨Z2182,(R Z7255 u59 59),Z2182,Z2182⟩,Z3150⟩,⟨⟨Z741,Z5237,Z741,Z741⟩,⟨(R u32 Z1530 32),Z6392,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2344,(R Z7567 u19 19),Z2344,Z2344⟩,Z3352⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5430,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6731,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R (R Z7789 u35 35) u59 59) u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4875,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5707,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z7073 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2975⟩,⟨⟨Z531,Z5000,Z531,Z531⟩,⟨(R u96 Z1440 96),Z6036,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2234,(R (R Z7362 u35 35) u99 99),Z2234,Z2234⟩,Z3192⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5284,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),(R (R Z6460 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7602 u19 19) u35 35) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3420⟩,⟨⟨Z1125,Z5502,Z1125,Z1125⟩,⟨Z1899,(R Z6791 u59 59),Z1899,Z1899⟩,(R u116 (R Z2677 u115 115) 116),Z3697⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4932,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1338,Z5749,Z1338,Z1338⟩,⟨(R (R Z2133 u73 73) u97 97),Z7127,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3049 u115 115)⟩,⟨⟨Z591,Z5031,Z591,Z591⟩,⟨Z1479,Z6152,Z1479,Z1479⟩,⟨(R u112 Z2274 112),(R (R Z7425 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3258 u119 119)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5345,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1624,Z6552,Z1624,Z1624⟩,⟨(R u112 Z2431 112),(R (R Z7655 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3495⟩,⟨⟨Z1144,Z5548,Z1144,Z1144⟩,⟨Z1945,(R (R Z6853 u35 35) u99 99),Z1945,Z1945⟩,(R (R Z2755 u50 50) u53 53),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),Z5612,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1975,(R Z6966 u19 19),Z1975,Z1975⟩,(R u55 Z2797 55)⟩,⟨⟨Z354,Z4952,Z354,Z354⟩,⟨Z1372,Z5829,Z1372,Z1372⟩,⟨Z2166,(R Z7213 u59 59),Z2166,Z2166⟩,Z3121⟩,⟨⟨(R u78 Z704 78),Z5199,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1511,Z6308,Z1511,Z1511⟩,⟨Z2328,(R (R Z7513 u35 35) u99 99),Z2328,Z2328⟩,Z3324⟩,⟨⟨Z1036,Z5379,Z1036,Z1036⟩,⟨Z1712,Z6652,Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R (R (R Z7739 u35 35) u59 59) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3564⟩⟩,⟨⟨⟨Z153,Z3880,Z153,Z153⟩,⟨(R u96 Z1245 96),Z5662,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z7043,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2936 113)⟩,⟨⟨(R (R Z481 u9 9) u14 14),Z4983,(R (R Z481 u9 9) u14 14),(R (R Z481 u9 9) u14 14)⟩,⟨Z1406,Z5865,Z1406,Z1406⟩,⟨Z2186,(R (R Z7262 u35 35) u99 99),Z2186,Z2186⟩,Z3155⟩,⟨⟨Z748,Z5257,Z748,Z748⟩,⟨(R u96 Z1547 96),(R Z6412 u19 19),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,(R Z7573 u19 19),Z2348,Z2348⟩,Z3380⟩,⟨⟨Z1096,Z5462,Z1096,Z1096⟩,⟨(R Z1844 u52 52),(R Z6746 u59 59),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2555 113),(R (R (R Z7796 u35 35) u59 59) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩⟩,⟨⟨⟨Z186,Z4902,Z186,Z186⟩,⟨Z1315,Z5714,Z1315,Z1315⟩,⟨(R u112 Z2071 112),(R (R Z7086 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2992⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5006,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),(R (R Z6068 u35 35) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u99 99),(R (R (R Z7368 u35 35) u59 59) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3205⟩,⟨⟨Z894,Z5308,Z894,Z894⟩,⟨(R u32 Z1581 32),(R Z6488 u59 59),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7609 u19 19),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3433⟩,⟨⟨Z1129,Z5508,Z1129,Z1129⟩,⟨(R Z1918 u97 97),(R (R Z6797 u35 35) u99 99),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2712 113),Z3706⟩⟩,⟨⟨⟨Z310,Z4936,Z310,Z310⟩,⟨Z1342,Z5771,Z1342,Z1342⟩,⟨Z2138,(R (R Z7140 u35 35) u99 99),Z2138,Z2138⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R Z614 u80 80),Z5036,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1485,(R Z6184 u19 19),Z1485,Z1485⟩,⟨(R u112 Z2281 112),(R (R Z7454 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3264⟩,⟨⟨(R u67 Z970 67),Z5355,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u32 Z1632 32),(R (R Z6571 u35 35) u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3519⟩,⟨⟨Z1148,Z5564,Z1148,Z1148⟩,⟨Z1953,(R (R Z6892 u35 35) u99 99),Z1953,Z1953⟩,Z2764,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1216 32),Z5630,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1981,(R (R Z6983 u35 35) u99 99),Z1981,Z1981⟩,(R u55 Z2807 55)⟩,⟨⟨Z377,Z4968,Z377,Z377⟩,⟨Z1394,Z5834,Z1394,Z1394⟩,⟨Z2170,(R (R Z7225 u19 19) u59 59),Z2170,Z2170⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u78 Z715 78),Z5203,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1515,Z6340,Z1515,Z1515⟩,⟨Z2335,(R (R Z7532 u35 35) u99 99),Z2335,Z2335⟩,Z3328⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5394,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6704 u59 59),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R (R Z7773 u35 35) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3591⟩⟩,⟨⟨⟨Z160,Z4737,Z160,Z160⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5669,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R Z7051 u59 59),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2958⟩,⟨⟨(R u78 Z498 78),Z4991,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,Z5871,Z1413,Z1413⟩,⟨Z2193,(R Z7292 u59 59),Z2193,Z2193⟩,Z3163⟩,⟨⟨Z765,Z5267,Z765,Z765⟩,⟨(R u96 (R u78 Z1557 78) 96),(R Z6424 u19 19),(R u96 (R u78 Z1557 78) 96),(R u96 (R u78 Z1557 78) 96)⟩,⟨(R u48 Z2359 48),(R Z7581 u19 19),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3393⟩,⟨⟨Z1105,Z5480,Z1105,Z1105⟩,⟨Z1859,(R Z6762 u59 59),Z1859,Z1859⟩,(R u116 Z2666 116),Z3663⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z4924,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1327,Z5728,Z1327,Z1327⟩,⟨Z2083,(R (R (R Z7098 u19 19) u35 35) u99 99),Z2083,Z2083⟩,Z2996⟩,⟨⟨Z548,Z5016,Z548,Z548⟩,⟨(R u96 Z1457 96),(R Z6096 u59 59),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R Z7409 u59 59),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3210⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5319,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1601 96),(R (R Z6500 u35 35) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R Z7617 u19 19),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3445⟩,⟨⟨Z1134,Z5538,Z1134,Z1134⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6820 u35 35) u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2725 113),Z3733⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4940,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1349,Z5792,Z1349,Z1349⟩,⟨Z2144,Z7149,Z2144,Z2144⟩,(R u116 Z3080 116)⟩,⟨⟨Z634,Z5044,Z634,Z634⟩,⟨Z1497,Z6216,Z1497,Z1497⟩,⟨Z2295,(R (R Z7460 u35 35) u99 99),Z2295,Z2295⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1003,Z5360,Z1003,Z1003⟩,⟨(R u32 Z1642 32),(R (R Z6589 u35 35) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R (R Z7700 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3525⟩,⟨⟨Z1175,Z5579,Z1175,Z1175⟩,⟨Z1957,(R Z6915 u59 59),Z1957,Z1957⟩,Z2780,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3869,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u96 Z1229 96),Z5637,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,(R (R Z7001 u35 35) u99 99),Z2007,Z2007⟩,(R Z2890 u119 119)⟩,⟨⟨Z391,Z4972,Z391,Z391⟩,⟨Z1398,Z5846,Z1398,Z1398⟩,⟨Z2177,Z7241,Z2177,Z2177⟩,Z3141⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z5220,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1519,Z6364,Z1519,Z1519⟩,⟨Z2340,(R (R Z7538 u35 35) u99 99),Z2340,Z2340⟩,Z3337⟩,⟨⟨Z1072,Z5414,Z1072,Z1072⟩,⟨(R Z1759 u97 97),Z6717,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2515 113),(R (R Z7779 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4831,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1284,Z5692,Z1284,Z1284⟩,⟨(R u48 Z2048 48),Z7063,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z512,Z4995,Z512,Z512⟩,⟨(R u32 Z1424 32),(R (R Z5995 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2219,(R Z7325 u19 19),Z2219,Z2219⟩,Z3182⟩,⟨⟨(R Z772 u80 80),Z5271,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R u78 Z1561 78) 96),(R Z6448 u19 19),(R u96 (R u78 Z1561 78) 96),(R u96 (R u78 Z1561 78) 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7588 u19 19) u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3412⟩,⟨⟨Z1116,Z5490,Z1116,Z1116⟩,⟨Z1873,(R (R Z6784 u35 35) u99 99),Z1873,Z1873⟩,(R u116 Z2673 116),Z3670⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4928,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1333,Z5743,Z1333,Z1333⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7119 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3041⟩,⟨⟨(R Z561 u73 73),Z5021,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1472,(R (R Z6133 u35 35) u99 99),Z1472,Z1472⟩,⟨(R u48 Z2259 48),(R Z7415 u19 19),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3234 u59 59)⟩,⟨⟨Z927,Z5334,Z927,Z927⟩,⟨(R u96 Z1605 96),(R Z6528 u59 59),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z7634 u35 35) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3465⟩,⟨⟨Z1140,Z5543,Z1140,Z1140⟩,⟨Z1930,Z6841,Z1930,Z1930⟩,Z2748,Z3758⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4944,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1354,Z5806,Z1354,Z1354⟩,⟨Z2153,(R Z7170 u59 59),Z2153,Z2153⟩,(R u116 Z3092 116)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5055,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1501,(R Z6244 u19 19),Z1501,Z1501⟩,⟨Z2313,(R Z7493 u19 19),Z2313,Z2313⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1018,Z5366,Z1018,Z1018⟩,⟨(R u96 Z1647 96),(R (R (R Z6596 u35 35) u59 59) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R Z7710 u59 59),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3531⟩,⟨⟨Z1188,Z5586,Z1188,Z1188⟩,⟨Z1962,Z6949,Z1962,Z1962⟩,Z2784,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u119 119),Z5607,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1972,(R Z6961 u19 19),Z1972,Z1972⟩,(R u55 (R u51 Z2794 51) 55)⟩,⟨⟨Z346,Z4949,Z346,Z346⟩,⟨Z1359,Z5815,Z1359,Z1359⟩,⟨Z2162,Z7205,Z2162,Z2162⟩,Z3108⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5196,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1507,(R Z6288 u59 59),Z1507,Z1507⟩,⟨Z2319,Z7509,Z2319,Z2319⟩,Z3321⟩,⟨⟨(R u116 Z1028 116),Z5375,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1654 96),Z6636,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),(R (R Z7734 u35 35) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3559⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3875,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u96 Z1241 96),Z5651,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u119 119),(R (R Z7008 u35 35) u99 99),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u113 Z2930 113)⟩,⟨⟨Z459,Z4978,Z459,Z459⟩,⟨Z1403,Z5861,Z1403,Z1403⟩,⟨Z2183,(R (R Z7257 u35 35) u99 99),Z2183,Z2183⟩,Z3152⟩,⟨⟨Z742,Z5239,Z742,Z742⟩,⟨(R u32 Z1532 32),(R Z6396 u59 59),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2345,(R (R (R Z7569 u19 19) u35 35) u99 99),Z2345,Z2345⟩,Z3372⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5432,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7790 u35 35) u99 99),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4882,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5710,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),(R Z7080 u59 59),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2976⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5001,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z6048,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2236 u99 99),(R (R Z7363 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3193⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5287,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z6468,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R (R (R (R Z7603 u19 19) u35 35) u59 59) u99 99),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3424⟩,⟨⟨Z1126,Z5504,Z1126,Z1126⟩,⟨Z1900,Z6792,Z1900,Z1900⟩,(R u116 (R Z2678 u115 115) 116),Z3701⟩⟩,⟨⟨⟨Z300,Z4933,Z300,Z300⟩,⟨Z1339,Z5750,Z1339,Z1339⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7128 u35 35) u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3050 u115 115)⟩,⟨⟨Z593,Z5033,Z593,Z593⟩,⟨Z1480,Z6160,Z1480,Z1480⟩,⟨(R u112 Z2275 112),(R (R Z7435 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3259 u119 119)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5346,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1627 32),(R Z6564 u59 59),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R (R Z7657 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3496⟩,⟨⟨Z1145,Z5558,Z1145,Z1145⟩,⟨Z1946,(R (R (R Z6854 u35 35) u59 59) u99 99),Z1946,Z1946⟩,(R (R Z2756 u50 50) u53 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1209 32),Z5618,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1976,(R Z6968 u19 19),Z1976,Z1976⟩,(R u55 (R u51 Z2804 51) 55)⟩,⟨⟨Z359,Z4956,Z359,Z359⟩,⟨(R (R Z1385 u19 19) u59 59),Z5830,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2167,(R Z7217 u19 19),Z2167,Z2167⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R u78 Z705 78),Z5200,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1512,(R (R Z6316 u35 35) u99 99),Z1512,Z1512⟩,⟨Z2330,(R Z7520 u59 59),Z2330,Z2330⟩,Z3325⟩,⟨⟨Z1042,Z5380,Z1042,Z1042⟩,⟨Z1723,Z6680,Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R (R Z7740 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3566⟩⟩,⟨⟨⟨Z154,Z3881,Z154,Z154⟩,⟨(R u96 Z1247 96),Z5665,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),(R (R Z7044 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z483 u9 9),Z4984,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1407,Z5867,Z1407,Z1407⟩,⟨Z2187,(R (R (R Z7263 u35 35) u59 59) u99 99),Z2187,Z2187⟩,Z3156⟩,⟨⟨Z749,Z5258,Z749,Z749⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R (R Z6413 u19 19) u35 35) u99 99),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u48 Z2349 48),(R Z7575 u19 19),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3384⟩,⟨⟨Z1100,Z5463,Z1100,Z1100⟩,⟨(R u116 Z1856 116),Z6750,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u113 Z2556 113),Z3654⟩⟩,⟨⟨⟨Z187,Z4921,Z187,Z187⟩,⟨Z1316,Z5721,Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z7087,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2993⟩,⟨⟨Z545,Z5013,Z545,Z545⟩,⟨(R u96 Z1451 96),Z6076,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u99 99),(R (R Z7369 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3206⟩,⟨⟨Z900,Z5309,Z900,Z900⟩,⟨(R u32 Z1582 32),Z6492,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,(R Z7611 u19 19),Z2401,Z2401⟩,Z3434⟩,⟨⟨Z1130,Z5511,Z1130,Z1130⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6808 u19 19),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2713 113),Z3708⟩⟩,⟨⟨⟨Z320,Z4937,Z320,Z320⟩,⟨Z1343,Z5776,Z1343,Z1343⟩,⟨Z2140,(R (R Z7142 u35 35) u99 99),Z2140,Z2140⟩,(R Z3075 u59 59)⟩,⟨⟨(R Z616 u80 80),Z5040,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1486,Z6192,Z1486,Z1486⟩,⟨(R u112 Z2285 112),(R (R Z7456 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u67 Z979 67),Z5356,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u32 Z1633 32),(R (R Z6572 u35 35) u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z7690,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3521⟩,⟨⟨Z1162,Z5565,Z1162,Z1162⟩,⟨Z1954,Z6903,Z1954,Z1954⟩,Z2768,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1218 32),Z5631,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1991 55),(R Z6990 u59 59),(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2840⟩,⟨⟨Z379,Z4969,Z379,Z379⟩,⟨Z1395,Z5836,Z1395,Z1395⟩,⟨Z2171,(R (R Z7229 u35 35) u99 99),Z2171,Z2171⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z5205,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1516,(R Z6344 u59 59),Z1516,Z1516⟩,⟨Z2336,(R (R Z7534 u35 35) u99 99),Z2336,Z2336⟩,Z3331⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5397,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1749,Z6708,Z1749,Z1749⟩,⟨(R u112 (R Z2487 u80 80) 112),(R (R (R Z7774 u35 35) u59 59) u99 99),(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z4743,Z161,Z161⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5671,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z7052,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2959⟩,⟨⟨Z501,Z4992,Z501,Z501⟩,⟨(R u32 Z1414 32),Z5934,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2202,(R (R Z7298 u35 35) u99 99),Z2202,Z2202⟩,Z3177⟩,⟨⟨Z766,Z5268,Z766,Z766⟩,⟨(R u96 Z1558 96),(R Z6432 u19 19),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z7583 u19 19),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3394⟩,⟨⟨Z1107,Z5484,Z1107,Z1107⟩,⟨(R u116 Z1860 116),Z6764,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2669 116),Z3665⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4925,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1328,Z5730,Z1328,Z1328⟩,⟨Z2084,Z7107,Z2084,Z2084⟩,Z2997⟩,⟨⟨(R u67 Z555 67),Z5017,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1458 96),Z6104,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R Z7411 u19 19),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3211⟩,⟨⟨Z920,Z5328,Z920,Z920⟩,⟨(R u96 Z1602 96),Z6508,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R Z7624 u19 19),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3446⟩,⟨⟨Z1137,Z5540,Z1137,Z1137⟩,⟨Z1924,(R (R Z6830 u35 35) u99 99),Z1924,Z1924⟩,(R u113 Z2726 113),Z3735⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4941,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1350,Z5794,Z1350,Z1350⟩,⟨Z2145,(R Z7150 u59 59),Z2145,Z2145⟩,Z3082⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u14 14),Z5046,(R (R (R Z639 u5 5) u9 9) u14 14),(R (R (R Z639 u5 5) u9 9) u14 14)⟩,⟨Z1498,Z6224,Z1498,Z1498⟩,⟨Z2302,(R Z7486 u59 59),Z2302,Z2302⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5362,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u96 Z1643 96),(R (R Z6591 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R (R Z7702 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3527⟩,⟨⟨Z1177,Z5580,Z1177,Z1177⟩,⟨Z1958,(R (R Z6923 u35 35) u99 99),Z1958,Z1958⟩,Z2781,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3870,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u96 Z1232 96),Z5642,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R (R Z7002 u35 35) u99 99),Z2018,Z2018⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z401 u80 80),Z4973,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1399,Z5848,Z1399,Z1399⟩,⟨Z2178,Z7245,Z2178,Z2178⟩,Z3145⟩,⟨⟨Z724,Z5221,Z724,Z724⟩,⟨(R u32 Z1520 32),(R (R Z6368 u35 35) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,Z7545,Z2341,Z2341⟩,Z3339⟩,⟨⟨Z1077,Z5416,Z1077,Z1077⟩,⟨(R (R Z1760 u66 66) u97 97),Z6721,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R Z7780 u35 35) u59 59) u99 99),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3617⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4837,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5701,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),(R Z7066 u59 59),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z518,Z4996,Z518,Z518⟩,⟨(R u32 Z1426 32),(R (R Z5996 u35 35) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,(R (R Z7334 u35 35) u99 99),Z2227,Z2227⟩,Z3184⟩,⟨⟨(R Z773 u80 80),Z5272,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1572,Z6452,Z1572,Z1572⟩,⟨(R u112 Z2377 112),(R (R (R Z7597 u19 19) u35 35) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3415⟩,⟨⟨Z1121,Z5493,Z1121,Z1121⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6785,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u116 Z2674 116),Z3672⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4929,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1335,Z5745,Z1335,Z1335⟩,⟨Z2110,Z7120,Z2110,Z2110⟩,Z3044⟩,⟨⟨Z565,Z5028,Z565,Z565⟩,⟨Z1473,(R (R Z6135 u35 35) u99 99),Z1473,Z1473⟩,⟨(R u48 Z2261 48),(R Z7416 u19 19),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3249⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5340,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1606 96),Z6532,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R (R Z7643 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3488⟩,⟨⟨Z1141,Z5544,Z1141,Z1141⟩,⟨Z1931,(R (R Z6848 u35 35) u99 99),Z1931,Z1931⟩,Z2749,Z3759⟩⟩,⟨⟨⟨Z336,Z4945,Z336,Z336⟩,⟨Z1355,Z5807,Z1355,Z1355⟩,⟨Z2156,(R Z7172 u59 59),Z2156,Z2156⟩,(R u116 Z3093 116)⟩,⟨⟨(R u78 Z647 78),Z5056,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1503,(R (R Z6260 u35 35) u99 99),Z1503,Z1503⟩,⟨Z2314,(R Z7494 u19 19),Z2314,Z2314⟩,Z3317⟩,⟨⟨(R u116 Z1019 116),Z5367,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1648 96),(R (R Z6597 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),Z7715,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3533⟩,⟨⟨Z1195,Z5588,Z1195,Z1195⟩,⟨Z1963,(R (R Z6950 u35 35) u99 99),Z1963,Z1963⟩,Z2785,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1200 u119 119),Z5610,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1973,(R (R (R Z6962 u19 19) u35 35) u99 99),Z1973,Z1973⟩,(R u55 Z2795 55)⟩,⟨⟨(R Z350 u69 69),Z4950,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1360,Z5816,Z1360,Z1360⟩,⟨Z2164,(R (R Z7206 u35 35) u99 99),Z2164,Z2164⟩,Z3109⟩,⟨⟨(R u78 Z702 78),Z5197,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1509,Z6296,Z1509,Z1509⟩,⟨Z2326,(R Z7510 u59 59),Z2326,Z2326⟩,Z3322⟩,⟨⟨(R u116 Z1030 116),Z5376,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1656 96),Z6644,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R (R Z7736 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3560⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u96 Z1242 96),Z5653,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2028 u99 99) u119 119),Z7039,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,(R u113 Z2933 113)⟩,⟨⟨Z475,Z4979,Z475,Z475⟩,⟨Z1404,Z5862,Z1404,Z1404⟩,⟨Z2184,(R (R Z7258 u35 35) u99 99),Z2184,Z2184⟩,Z3153⟩,⟨⟨Z746,Z5240,Z746,Z746⟩,⟨(R u32 Z1534 32),Z6400,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,(R Z7570 u19 19),Z2346,Z2346⟩,Z3375⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5453,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1833,Z6738,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R (R Z7794 u35 35) u59 59) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4888,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1307,Z5711,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z7081,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2988⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5002,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),(R (R Z6065 u35 35) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u99 99),(R (R Z7365 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3201⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5290,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1579 32),Z6476,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7604 u19 19) u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3425⟩,⟨⟨Z1127,Z5505,Z1127,Z1127⟩,⟨Z1905,(R Z6793 u19 19),Z1905,Z1905⟩,(R u116 (R Z2679 u115 115) 116),Z3703⟩⟩,⟨⟨⟨Z308,Z4934,Z308,Z308⟩,⟨Z1340,Z5751,Z1340,Z1340⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7137 u35 35) u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z612 u80 80),Z5034,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1483,Z6168,Z1483,Z1483⟩,⟨(R u112 Z2279 112),(R (R Z7444 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3261 u119 119)⟩,⟨⟨Z967,Z5347,Z967,Z967⟩,⟨(R u32 Z1628 32),Z6568,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7658 u35 35) u59 59) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3510⟩,⟨⟨Z1146,Z5561,Z1146,Z1146⟩,⟨Z1950,(R (R Z6855 u35 35) u99 99),Z1950,Z1950⟩,(R (R Z2757 u50 50) u53 53),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1212 32),Z5623,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,(R (R Z6969 u19 19) u59 59),Z1977,Z1977⟩,(R u55 (R u51 Z2805 51) 55)⟩,⟨⟨Z360,Z4966,Z360,Z360⟩,⟨Z1388,Z5831,Z1388,Z1388⟩,⟨Z2168,(R (R (R Z7218 u19 19) u35 35) u99 99),Z2168,Z2168⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R u78 Z706 78),Z5201,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1513,Z6320,Z1513,Z1513⟩,⟨Z2332,(R (R Z7522 u35 35) u99 99),Z2332,Z2332⟩,Z3326⟩,⟨⟨Z1044,Z5389,Z1044,Z1044⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6684 u59 59),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7769 u35 35) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3578⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1254,Z5666,Z1254,Z1254⟩,⟨(R u48 Z2038 48),Z7046,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z4985,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨Z1409,Z5869,Z1409,Z1409⟩,⟨Z2188,(R (R Z7264 u35 35) u99 99),Z2188,Z2188⟩,Z3157⟩,⟨⟨Z761,Z5264,Z761,Z761⟩,⟨(R u96 Z1549 96),(R (R (R Z6415 u19 19) u35 35) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z7577 u19 19),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3385⟩,⟨⟨Z1101,Z5473,Z1101,Z1101⟩,⟨Z1857,Z6754,Z1857,Z1857⟩,(R u113 Z2557 113),Z3656⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4922,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1317,Z5724,Z1317,Z1317⟩,⟨(R u112 Z2074 112),Z7090,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2994⟩,⟨⟨(R u67 Z546 67),Z5014,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1452 96),Z6084,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z7401,Z2242,Z2242⟩,Z3207⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5311,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1599 96),(R (R Z6497 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R Z7613 u19 19),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3437⟩,⟨⟨Z1131,Z5531,Z1131,Z1131⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z6809 u19 19) u35 35) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2714 113),Z3710⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4938,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1347,Z5785,Z1347,Z1347⟩,⟨Z2141,(R (R (R Z7143 u35 35) u59 59) u99 99),Z2141,Z2141⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨(R Z617 u80 80),Z5041,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1489,Z6196,Z1489,Z1489⟩,⟨(R u112 Z2286 112),(R (R Z7458 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5357,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1635 32),(R (R Z6576 u35 35) u99 99),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2437 112),(R (R Z7697 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3522⟩,⟨⟨(R u55 Z1163 55),Z5570,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z1955,Z6907,Z1955,Z1955⟩,Z2770,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1219 32),Z5634,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1992,(R (R Z6992 u35 35) u99 99),Z1992,Z1992⟩,(R Z2866 u52 52)⟩,⟨⟨Z382,Z4970,Z382,Z382⟩,⟨Z1396,Z5837,Z1396,Z1396⟩,⟨Z2172,Z7238,Z2172,Z2172⟩,Z3138⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5208,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1517,Z6348,Z1517,Z1517⟩,⟨Z2338,(R (R Z7536 u35 35) u99 99),Z2338,Z2338⟩,Z3333⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5403,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1750,(R Z6712 u59 59),Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R (R Z7775 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4744,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R (R Z7059 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2962⟩,⟨⟨(R u78 Z504 78),Z4993,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u32 Z1418 32),(R Z5980 u19 19),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R Z7311 u35 35) u99 99),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,Z3180⟩,⟨⟨Z770,Z5269,Z770,Z770⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z6440 u19 19),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u48 Z2362 48),(R Z7585 u19 19),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3395⟩,⟨⟨Z1112,Z5486,Z1112,Z1112⟩,⟨(R Z1866 u99 99),Z6768,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u116 Z2670 116),Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4926,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1329,Z5731,Z1329,Z1329⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7109 u35 35) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2998⟩,⟨⟨Z557,Z5018,Z557,Z557⟩,⟨Z1463,Z6108,Z1463,Z1463⟩,⟨(R u48 Z2254 48),(R Z7412 u19 19),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u55 Z3225 55)⟩,⟨⟨Z922,Z5330,Z922,Z922⟩,⟨(R u96 Z1603 96),Z6516,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R (R Z7630 u19 19) u59 59),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3447⟩,⟨⟨Z1138,Z5541,Z1138,Z1138⟩,⟨Z1925,Z6832,Z1925,Z1925⟩,(R Z2731 u119 119),Z3739⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4942,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1351,Z5795,Z1351,Z1351⟩,⟨Z2146,Z7155,Z2146,Z2146⟩,(R u116 Z3086 116)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u14 14),Z5049,(R (R (R Z640 u5 5) u9 9) u14 14),(R (R (R Z640 u5 5) u9 9) u14 14)⟩,⟨Z1499,(R Z6228 u59 59),Z1499,Z1499⟩,⟨Z2307,(R Z7491 u19 19),Z2307,Z2307⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1016,Z5363,Z1016,Z1016⟩,⟨(R u96 Z1644 96),(R (R Z6592 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7703 u35 35) u59 59) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩,⟨⟨Z1185,Z5582,Z1185,Z1185⟩,⟨Z1959,(R (R Z6937 u35 35) u99 99),Z1959,Z1959⟩,Z2782,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3871,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1235 96),Z5646,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z7004 u35 35) u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z403 u80 80),Z4974,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1400,Z5849,Z1400,Z1400⟩,⟨Z2179,(R (R Z7248 u35 35) u99 99),Z2179,Z2179⟩,Z3146⟩,⟨⟨Z735,Z5225,Z735,Z735⟩,⟨(R u32 Z1521 32),Z6376,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2342,Z7551,Z2342,Z2342⟩,Z3341⟩,⟨⟨Z1083,Z5423,Z1083,Z1083⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6722 u35 35) u99 99),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7781 u35 35) u99 99),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4848,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R Z1302 u81 81),Z5704,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),Z7070,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z519,Z4997,Z519,Z519⟩,⟨(R u32 Z1431 32),Z6012,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,(R (R Z7344 u35 35) u99 99),Z2228,Z2228⟩,Z3189⟩,⟨⟨(R Z774 u80 80),Z5274,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1573 32),(R (R Z6457 u35 35) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R (R (R Z7598 u19 19) u35 35) u99 99),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3417⟩,⟨⟨Z1122,Z5499,Z1122,Z1122⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6786,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u116 (R Z2675 u115 115) 116),Z3675⟩⟩,⟨⟨⟨Z289,Z4930,Z289,Z289⟩,⟨Z1336,Z5747,Z1336,Z1336⟩,⟨Z2121,Z7123,Z2121,Z2121⟩,(R Z3046 u115 115)⟩,⟨⟨Z567,Z5029,Z567,Z567⟩,⟨Z1477,(R (R Z6136 u35 35) u99 99),Z1477,Z1477⟩,⟨(R u112 Z2269 112),(R Z7420 u19 19),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3250⟩,⟨⟨(R Z931 u81 81),Z5342,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1607 96),(R (R Z6536 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R (R Z7652 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3491⟩,⟨⟨Z1142,Z5545,Z1142,Z1142⟩,⟨Z1934,(R (R Z6849 u35 35) u99 99),Z1934,Z1934⟩,Z2750,Z3760⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4946,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1356,Z5809,Z1356,Z1356⟩,⟨Z2158,(R (R Z7179 u35 35) u99 99),Z2158,Z2158⟩,Z3094⟩,⟨⟨(R u78 Z648 78),Z5193,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨Z1504,Z6264,Z1504,Z1504⟩,⟨Z2315,(R Z7498 u19 19),Z2315,Z2315⟩,Z3318⟩,⟨⟨(R u116 Z1022 116),Z5368,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1649 96),(R (R Z6599 u35 35) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R Z7716 u59 59),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3553⟩,⟨⟨(R Z1196 u119 119),Z5591,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1968,Z6956,Z1968,Z1968⟩,Z2786,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z5611,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1974,(R Z6963 u19 19),Z1974,Z1974⟩,(R u55 Z2796 55)⟩,⟨⟨Z353,Z4951,Z353,Z353⟩,⟨Z1363,Z5828,Z1363,Z1363⟩,⟨Z2165,Z7212,Z2165,Z2165⟩,Z3115⟩,⟨⟨(R u78 Z703 78),Z5198,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1510,Z6304,Z1510,Z1510⟩,⟨Z2327,Z7511,Z2327,Z2327⟩,Z3323⟩,⟨⟨(R u116 Z1031 116),Z5377,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6648 u59 59),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u112 Z2477 112),(R (R Z7738 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3561⟩⟩,⟨⟨⟨Z152,Z3877,Z152,Z152⟩,⟨(R u96 Z1244 96),Z5661,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2029 u99 99) u119 119),Z7042,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z480 u9 9) u14 14),Z4981,(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,⟨Z1405,Z5864,Z1405,Z1405⟩,⟨Z2185,(R (R Z7260 u35 35) u99 99),Z2185,Z2185⟩,Z3154⟩,⟨⟨Z747,Z5251,Z747,Z747⟩,⟨(R u96 Z1546 96),(R Z6404 u19 19),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2347,(R Z7571 u19 19),Z2347,Z2347⟩,Z3378⟩,⟨⟨Z1095,Z5460,Z1095,Z1095⟩,⟨(R (R Z1843 u35 35) u52 52),(R (R Z6739 u35 35) u99 99),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u113 Z2554 113),(R (R Z7795 u35 35) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩⟩,⟨⟨⟨Z185,Z4900,Z185,Z185⟩,⟨Z1309,Z5712,Z1309,Z1309⟩,⟨(R u112 Z2070 112),Z7085,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2991⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5004,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),(R (R Z6067 u35 35) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2239 u99 99),(R (R Z7367 u35 35) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3202⟩,⟨⟨Z883,Z5303,Z883,Z883⟩,⟨(R u32 Z1580 32),Z6484,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7605 u19 19),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3427⟩,⟨⟨Z1128,Z5507,Z1128,Z1128⟩,⟨Z1911,Z6796,Z1911,Z1911⟩,(R u116 Z2680 116),Z3704⟩⟩,⟨⟨⟨Z309,Z4935,Z309,Z309⟩,⟨Z1341,Z5760,Z1341,Z1341⟩,⟨Z2136,(R (R Z7138 u35 35) u99 99),Z2136,Z2136⟩,Z3052⟩,⟨⟨(R Z613 u80 80),Z5035,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1484,Z6180,Z1484,Z1484⟩,⟨(R u112 Z2280 112),(R (R Z7453 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u67 Z968 67),Z5353,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u32 Z1629 32),(R (R Z6569 u35 35) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),(R (R Z7659 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3517⟩,⟨⟨Z1147,Z5562,Z1147,Z1147⟩,⟨Z1951,Z6887,Z1951,Z1951⟩,(R (R Z2759 u50 50) u53 53),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1215 32),Z5624,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1980 55),(R (R Z6973 u35 35) u99 99),(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R u55 (R u51 Z2806 51) 55)⟩,⟨⟨Z374,Z4967,Z374,Z374⟩,⟨Z1390,Z5833,Z1390,Z1390⟩,⟨Z2169,(R Z7224 u19 19),Z2169,Z2169⟩,(R Z3128 u57 57)⟩,⟨⟨(R u78 Z714 78),Z5202,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1514,Z6332,Z1514,Z1514⟩,⟨Z2334,(R (R Z7531 u35 35) u99 99),Z2334,Z2334⟩,Z3327⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5390,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6688,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z7771 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3589⟩⟩,⟨⟨⟨Z159,Z4734,Z159,Z159⟩,⟨Z1255,Z5667,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z7050,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2946⟩,⟨⟨(R u78 Z497 78),Z4989,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1411,Z5870,Z1411,Z1411⟩,⟨Z2189,Z7269,Z2189,Z2189⟩,Z3158⟩,⟨⟨Z764,Z5266,Z764,Z764⟩,⟨(R u96 Z1556 96),(R (R (R Z6416 u19 19) u35 35) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7579 u19 19) u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3388⟩,⟨⟨Z1102,Z5476,Z1102,Z1102⟩,⟨(R u116 Z1858 116),(R (R Z6755 u35 35) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u113 Z2558 113),Z3661⟩⟩,⟨⟨⟨Z247,Z4923,Z247,Z247⟩,⟨Z1325,Z5727,Z1325,Z1325⟩,⟨(R u112 Z2076 112),Z7092,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2995⟩,⟨⟨(R u67 Z547 67),Z5015,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1456 96),Z6092,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R (R Z7402 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3208⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5317,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1600 96),(R (R Z6499 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R (R Z7616 u19 19) u59 59),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3443⟩,⟨⟨Z1133,Z5534,Z1133,Z1133⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6815 u19 19),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2724 113),Z3716⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4939,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1348,Z5787,Z1348,Z1348⟩,⟨Z2143,(R (R Z7144 u35 35) u99 99),Z2143,Z2143⟩,(R Z3078 u52 52)⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨Z1490,Z6208,Z1490,Z1490⟩,⟨(R u112 Z2287 112),(R (R (R Z7459 u35 35) u59 59) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z989,Z5358,Z989,Z989⟩,⟨(R u32 Z1639 32),(R (R Z6584 u35 35) u99 99),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2453,(R (R Z7698 u35 35) u99 99),Z2453,Z2453⟩,Z3524⟩,⟨⟨(R u55 Z1164 55),Z5577,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1956,(R (R Z6908 u35 35) u99 99),Z1956,Z1956⟩,Z2776,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3868,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1221 32),Z5636,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1993 55),(R Z6999 u59 59),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u116 Z2879 116)⟩,⟨⟨Z383,Z4971,Z383,Z383⟩,⟨Z1397,Z5842,Z1397,Z1397⟩,⟨Z2176,(R (R Z7239 u35 35) u99 99),Z2176,Z2176⟩,Z3139⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z5212,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1518,(R Z6352 u19 19),Z1518,Z1518⟩,⟨Z2339,(R (R (R Z7537 u35 35) u59 59) u99 99),Z2339,Z2339⟩,Z3335⟩,⟨⟨Z1070,Z5405,Z1070,Z1070⟩,⟨Z1755,Z6714,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R Z7777 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4792,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1281,Z5686,Z1281,Z1281⟩,⟨(R u48 Z2047 48),Z7060,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2965⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4994,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1420 32),(R (R Z5993 u35 35) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,(R (R (R Z7323 u19 19) u35 35) u99 99),Z2218,Z2218⟩,Z3181⟩,⟨⟨(R Z771 u80 80),Z5270,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1560 96),(R (R Z6444 u19 19) u59 59),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R (R Z7586 u19 19) u59 59),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3397⟩,⟨⟨Z1114,Z5487,Z1114,Z1114⟩,⟨Z1871,(R (R Z6770 u35 35) u99 99),Z1871,Z1871⟩,(R u116 Z2671 116),Z3668⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4927,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨Z1330,Z5737,Z1330,Z1330⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7117,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3028⟩,⟨⟨(R u67 Z558 67),Z5020,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1466,(R Z6120 u19 19),Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R (R (R Z7414 u19 19) u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u55 Z3226 55)⟩,⟨⟨Z924,Z5332,Z924,Z924⟩,⟨(R u96 Z1604 96),Z6524,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R Z7631 u19 19),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3460⟩,⟨⟨Z1139,Z5542,Z1139,Z1139⟩,⟨Z1929,(R (R Z6839 u35 35) u99 99),Z1929,Z1929⟩,Z2734,Z3756⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4943,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1353,Z5801,Z1353,Z1353⟩,⟨Z2150,(R Z7156 u59 59),Z2150,Z2150⟩,(R u116 Z3087 116)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u14 14),Z5053,(R (R (R Z643 u5 5) u9 9) u14 14),(R (R (R Z643 u5 5) u9 9) u14 14)⟩,⟨Z1500,Z6236,Z1500,Z1500⟩,⟨Z2312,(R (R (R Z7492 u19 19) u35 35) u99 99),Z2312,Z2312⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1017,Z5365,Z1017,Z1017⟩,⟨(R u96 Z1645 96),(R (R (R Z6593 u35 35) u59 59) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R (R Z7704 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3530⟩,⟨⟨Z1186,Z5583,Z1186,Z1186⟩,⟨Z1960,(R Z6946 u19 19),Z1960,Z1960⟩,Z2783,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3872,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1236 96),Z5648,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2025 u99 99),(R (R Z7006 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z404 u80 80),Z4976,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1401,Z5851,Z1401,Z1401⟩,⟨Z2180,Z7254,Z2180,Z2180⟩,Z3147⟩,⟨⟨Z738,Z5233,Z738,Z738⟩,⟨(R u32 Z1523 32),Z6384,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2343,(R Z7566 u59 59),Z2343,Z2343⟩,Z3351⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5427,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6724,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7788 u35 35) u99 99),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4861,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5706,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z7071,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z522,Z4999,Z522,Z522⟩,⟨(R u32 Z1432 32),Z6020,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R (R Z7353 u35 35) u99 99),Z2231,Z2231⟩,Z3191⟩,⟨⟨(R Z775 u80 80),Z5275,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1574 32),(R (R Z6459 u35 35) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7600 u19 19) u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3418⟩,⟨⟨Z1124,Z5501,Z1124,Z1124⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6788,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u116 (R Z2676 u115 115) 116),Z3677⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4931,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1337,Z5748,Z1337,Z1337⟩,⟨(R (R Z2131 u73 73) u97 97),Z7125,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3047 u115 115)⟩,⟨⟨Z588,Z5030,Z588,Z588⟩,⟨Z1478,Z6140,Z1478,Z1478⟩,⟨(R u112 Z2273 112),(R Z7422 u19 19),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3256⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5344,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1608 96),Z6544,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R (R Z7653 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3493⟩,⟨⟨Z1143,Z5546,Z1143,Z1143⟩,⟨Z1943,(R (R Z6851 u35 35) u99 99),Z1943,Z1943⟩,Z2754,Z3761⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4947,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1357,Z5810,Z1357,Z1357⟩,⟨Z2159,(R (R Z7193 u35 35) u99 99),Z2159,Z2159⟩,Z3101⟩,⟨⟨(R u78 Z654 78),Z5194,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨Z1505,Z6276,Z1505,Z1505⟩,⟨Z2316,(R (R Z7503 u35 35) u99 99),Z2316,Z2316⟩,Z3319⟩,⟨⟨(R u116 Z1024 116),Z5373,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1651 96),(R (R Z6600 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R Z7730 u59 59),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3555⟩,⟨⟨(R Z1197 u119 119),Z5597,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1969,(R Z6957 u59 59),Z1969,Z1969⟩,(R u55 (R u51 Z2792 51) 55),Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34558 ok34558)
