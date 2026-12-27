import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s38237 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3277107) (lf 9224281840953506480140) (lf 2113540)) (node (lf 128104984289445) (lf 7379454319987958022172) (lf 91267384360998) (lf 128104984289445)) (node (lf 128657491869899) (lf 8855419035764380090414) (lf 128657491869899) (lf 128657491869899)) (node (lf 136905372803241) (lf 1157552657918656538) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 3178861) (lf 8560199055398266290190) (lf 43433863667727)) (node (lf 11879702697) (lf 9298140883638609985564) (lf 8781713137456840015942) (lf 11879702697)) (node (lf 16174948557) (lf 7822347338732888768584) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762365821102) (lf 1044943976006484038) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429708439) (lf 6862900443329807499280) (lf 9224443974938138624020) (lf 14429708439)) (node (lf 4228341811) (lf 9298113863140357341214) (lf 4228341811) (lf 4228341811)) (node (lf 51133398278171) (lf 91270270689318) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243499579) (lf 7748272096877392019464) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798358) (lf 7822131139562495524888) (lf 1071941381091901466) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 7600842279266732589100) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 725164211931660302) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 8707773004689676255240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368207) (lf 3522881) (lf 8781316789903305113614) (lf 1368207)) (node (lf 1417261) (lf 7895990175650529263644) (lf 8781695105466144456742) (lf 1417261)) (node (lf 1062970472298815690) (lf 9371783759039157452854) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 1157536165915082788) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 3473779) (lf 9224434964440348983310) (lf 44531361898505)) (node (lf 11363464596172608782372) (lf 9297915704756752678942) (lf 1071967769908330570) (lf 11363464596172608782372)) (node (lf 5704933397) (lf 9298276015816687157320) (lf 5704933397) (lf 5704933397)) (node (lf 132507057856689) (lf 111061479899210) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 6862963493724590800912) (lf 8781397859094644441110) (lf 1269787)) (node (lf 4094124077) (lf 7822203205952626606120) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139035) (lf 1157516372826439688) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 9224038644374604775432) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270361) (lf 9297942723055982067736) (lf 8781713113267584204826) (lf 270361)) (node (lf 178126521466952) (lf 9371864818334892130348) (lf 178126521466952) (lf 178126521466952)) (node (lf 106390194915959185433296928) (lf 1062938032275816462) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277077) (lf 1071931486024613896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490069641) (lf 3162443) (lf 8559982882616152113166) (lf 13490069641)) (node (lf 1062952877965025444) (lf 7527109337371195686940) (lf 1062960569982206002) (lf 1062952877965025444)) (node (lf 100949364644900102929432590) (lf 8855401025763917086774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 945847192018108454) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004497941) (lf 3539325) (lf 8560027921910960783380) (lf 29139004497941)) (node (lf 65424633258023) (lf 7379517371482252951582) (lf 1126027458379694184) (lf 65424633258023)) (node (lf 119311441748167) (lf 8855392031758801862734) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980287669) (lf 141302814392424) (lf 16980287669) (lf 16980287669))) (node (node (lf 119859250954395) (lf 7896107262643771342864) (lf 8707773012386257649686) (lf 119859250954395)) (node (lf 1564735) (lf 9150422822457658785832) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 88519813808136) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 8781343808202534502408) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229502117) (lf 7896134288639582126104) (lf 945846087204618276) (lf 125906229502117)) (node (lf 127008023109831) (lf 9150404811357684154414) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 909815645347594260) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 666609718583787532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9887652997286160605188) (lf 3539285) (lf 747675611388231694) (lf 9887652997286160605188)) (node (lf 1071961176731410598) (lf 8043699236229295472668) (lf 130849803452466) (lf 1071961176731410598)) (node (lf 8781650092016033906830) (lf 8043708259921224646714) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740299874350) (lf 115457378631730) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 954862087519273109) (lf 7895891089861657165840) (lf 1125981278890770452) (lf 954862087519273109)) (node (lf 3825639449) (lf 9297996769550045495326) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9372081013107238862932) (lf 5973385241) (lf 5973385241)) (node (lf 69826975031351) (lf 6051162634893771505672) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 9372026932528314974224) (lf 738675004639838234) (lf 103914386137229)) (node (lf 12819226783) (lf 9371873823335123632168) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 891801246301208588) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 891787497708077064) (lf 3252619) (lf 3252619))) (node (node (lf 15503532199) (lf 6420178592157042720796) (lf 9224281854147646013476) (lf 15503532199)) (node (lf 1044953874766045382) (lf 9298077843139431333934) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1071984270166769830) (lf 1157552657650221078) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3326247) (lf 8560036924712169029644) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 73733) (lf 3359031) (lf 1062926485793112076) (lf 73733)) (node (lf 6789194545579406164104) (lf 8043537106642709839900) (lf 8707755006783841157158) (lf 6789194545579406164104)) (node (lf 7315497035) (lf 9298276001523035996206) (lf 7315497035) (lf 7315497035)) (node (lf 9150666052579048063144) (lf 1157555956453589018) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671497359) (lf 3211631) (lf 9224281842053018107918) (lf 10671497359)) (node (lf 11879686289) (lf 9372062967922403770396) (lf 9224444002425929318470) (lf 11879686289)) (node (lf 1728595) (lf 9371873840927309676616) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1071965573770756166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84626873552489231146975240) (lf 7822131135164449013776) (lf 7748326147769501958166) (lf 84626873552489231146975240)) (node (lf 8254873651) (lf 8855419026968287068190) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694859) (lf 725156514947497992) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067032763) (lf 639585921796259848) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014032031895) (lf 6420223625954293252120) (lf 8560181047596826542106) (lf 105014032031895)) (node (lf 1548465) (lf 9371765739143089799212) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 747686058359308302) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 8560235080896750436360) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630375) (lf 3227973) (lf 6124994650483552600078) (lf 1630375)) (node (lf 7315234853) (lf 6862999529118679597084) (lf 1062940779444273190) (lf 7315234853)) (node (lf 1695823) (lf 9371846809433940754486) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 1071946882073083940) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82208726765350394861289480) (lf 3449251) (lf 6051207677487115059220) (lf 82208726765350394861289480)) (node (lf 12416622757) (lf 9371720695450234617886) (lf 1044950570190569554) (lf 12416622757)) (node (lf 14295916693) (lf 9298086866831360507980) (lf 14295916693) (lf 14295916693)) (node (lf 1007735) (lf 1157552661676752978) (lf 1007735) (lf 1007735))) (node (node (lf 50031738740763) (lf 7600842263873569800208) (lf 909809593067388950) (lf 50031738740763)) (node (lf 8389107765) (lf 9297942731852075089960) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 909815644542287880) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 7305586267904576503816) (lf 2089087) (lf 2089087))) (node (node (lf 1319065) (lf 8855256894083166552088) (lf 9224443978236673507354) (lf 1319065)) (node (lf 178126521466884) (lf 7896161321232462676012) (lf 178126521466884) (lf 178126521466884)) (node (lf 2105567) (lf 88520216461326) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 6051171644292049518604) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 738668407570071566) (lf 92919001391241)) (node (lf 3288719375) (lf 8855274910680699322396) (lf 1044950569250865202) (lf 3288719375)) (node (lf 122609439695047) (lf 9371927874227233570870) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368016167116) (lf 1071947981584711718) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801187861) (lf 3441023) (lf 7305658332095684329492) (lf 46732801187861)) (node (lf 101717107859607) (lf 7896026205547059920926) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 9371909873022863589454) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555109834932) (lf 1157555961956515948) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 33537051025429) (lf 9298059812248247402512) (lf 8560235088593331830806) (lf 33537051025429)) (node (lf 8523341883) (lf 7896107275837910876200) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 1157503178955145228) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 738665109035188232) (lf 1056893) (lf 1056893))) (node (node (lf 125356406571173) (lf 7896161310237346398232) (lf 90167872733220) (lf 125356406571173)) (node (lf 1646665) (lf 8043618181331607306286) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1157554856539291668) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 693631311784656908) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112710479126669) (lf 3318163) (lf 945833992576712718) (lf 112710479126669)) (node (lf 1071961176664227982) (lf 8043708243428550230044) (lf 8560199086184591867974) (lf 1071961176664227982)) (node (lf 5436465169) (lf 8855419042361449857082) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058031) (lf 129753177489458) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447000599) (lf 6420169578360718196752) (lf 891794097999233044) (lf 47832447000599)) (node (lf 8120639513) (lf 8043681222930297585694) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9372026971011221946454) (lf 14564384981) (lf 14564384981)) (node (lf 16712016089) (lf 7748263089678137262088) (lf 16712016089) (lf 16712016089))) (node (node (lf 8117414157133615890572) (lf 6715317487938654404632) (lf 747682203894595610) (lf 8117414157133615890572)) (node (lf 516153) (lf 9371900844932887904296) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 1044923633632083980) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 1062924286098292744) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 7379409283991684235292) (lf 1044925281423130660) (lf 22542605918217)) (node (lf 1663051) (lf 8855364992568851546158) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 141297311465494) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 891789696731332620) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 2483200005) (lf 3391803) (lf 5682263785514463297550) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 7527046286976412385308) (lf 8707773021182350671910) (lf 8560118009301034123400)) (node (lf 100344827939109294114947084) (lf 8043618184630142189620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 1125988427864424474) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13892837519) (lf 3342703) (lf 945833994992893966) (lf 13892837519)) (node (lf 16174686353) (lf 6715371534432717832222) (lf 945866980341727306) (lf 16174686353)) (node (lf 1522266157846528083) (lf 9371900862525073948744) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279995991999184944) (lf 1126008769299300422) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 84122774184073) (lf 6420223621556246741008) (lf 738672805616582678) (lf 84122774184073)) (node (lf 138001528610971) (lf 9298239963929923944478) (lf 138001528610971) (lf 138001528610971)) (node (lf 104575551798932480008470554) (lf 725160912994074632) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1144052860663447738) (lf 6124985639985762959368) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 7010483411371519295630) (lf 7895963151853741735960) (lf 9224263834251578359834) (lf 7010483411371519295630)) (node (lf 1515681) (lf 8855274919476792344620) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 891801246435426318) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 9224317867551502254088) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 7748308128972945932302) (lf 22541666230281)) (node (lf 97318390243469) (lf 7600878299267658596380) (lf 945864778902454322) (lf 97318390243469)) (node (lf 61028197556295) (lf 8855364996966898057270) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873101) (lf 1125990077601628196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79724190736521) (lf 3187075) (lf 7748308132271480815636) (lf 79724190736521)) (node (lf 12685058197) (lf 7822203200455068467230) (lf 9224435001823744327762) (lf 12685058197)) (node (lf 1761367) (lf 9371927886321861476428) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 141301337997394) (lf 1007667) (lf 1007667))) (node (node (lf 1270064576834289691) (lf 7379517363785671557136) (lf 1071939182068645910) (lf 1270064576834289691)) (node (lf 12685107381) (lf 7896026211044618059816) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 1157540562082611208) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186634616894) (lf 675614718815289352) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078338053) (lf 7600959361861928157208) (lf 7453232293481722200100) (lf 29140078338053)) (node (lf 179226167279687) (lf 9298276000423524368428) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 725162013311025172) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 7748272099076415275020) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3359055) (lf 8781388847497343172622) (lf 900812294652559497)) (node (lf 7449468943) (lf 7600959364060951412764) (lf 1126015363751493682) (lf 7449468943)) (node (lf 122609439694991) (lf 9372062982216054931510) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298226494919463764140) (lf 1125991177113255974) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339658901) (lf 5756068777307456864272) (lf 747678909923115028) (lf 99516339658901)) (node (lf 104465954168982) (lf 7379535385880762466334) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917878962077846) (lf 9372062995410194464846) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8121147479) (lf 130852689199214) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 9371864802941729341456) (lf 8781695096670051434518) (lf 51129237020685)) (node (lf 4228243487) (lf 8855355982071061905448) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 1157507577001721868) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 738665113598590984) (lf 2105597) (lf 2105597))) (node (node (lf 161631296618535) (lf 9298122867041077215256) (lf 8560181053094384680996) (lf 161631296618535)) (node (lf 4899528713) (lf 9371783754641110941742) (lf 4899528713) (lf 4899528713)) (node (lf 15906676901) (lf 747686058896179222) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 7305649320498383061004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112160656195725) (lf 3473761) (lf 78073244827662) (lf 112160656195725)) (node (lf 3288719377) (lf 8855392004271011168284) (lf 9224281872839343685702) (lf 3288719377)) (node (lf 7583965257) (lf 9150666026733141884986) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 10805493810) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1252047979033067543) (lf 7822122127965194256400) (lf 909808496508747796) (lf 1252047979033067543)) (node (lf 12416622745) (lf 8043699237328807100446) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 9372081016405773746266) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 630578722541502472) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915351) (lf 7895909108658213191704) (lf 8707610884998695272474) (lf 52228882915351)) (node (lf 499761) (lf 9371909852132142661672) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 1071945231396356108) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 7453376393276635529224) (lf 3449251) (lf 3449251))) (node (node (lf 89464347826477860678582280) (lf 7895918118056491204636) (lf 1071946879187402788) (lf 89464347826477860678582280)) (node (lf 181425459003467) (lf 7896161322331974303790) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803303) (lf 88521021210650) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 1062926485121548300) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1237129) (lf 3408193) (lf 7453151216593801478158) (lf 1237129)) (node (lf 163831125229612) (lf 6862972507520915324956) (lf 8707809049979369701414) (lf 163831125229612)) (node (lf 121509793849485) (lf 7896044233139708969014) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846282987) (lf 90170758414372) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 3457393) (lf 1044913186795225102) (lf 9346855575561)) (node (lf 3959873587) (lf 7822176178857304195102) (lf 1044946172144058442) (lf 3959873587)) (node (lf 14363033811) (lf 9371909869724328706120) (lf 14363033811) (lf 14363033811)) (node (lf 132507192107241) (lf 1157552661139882058) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969714099905612644488) (lf 7895963147455695224848) (lf 747680004871340054) (lf 7969714099905612644488)) (node (lf 1126004373065261210) (lf 7379472340983537303592) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139091) (lf 725164211529007112) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 7748299118475156291592) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 7527046284777389129752) (lf 945840592062660634) (lf 8191210140627843072142)) (node (lf 2105505) (lf 9298059827641410191404) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 945844441963970574) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 9224416946743304585224) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205152083120300036) (lf 3342663) (lf 693632411296284686) (lf 9740205152083120300036)) (node (lf 130304812884133) (lf 8855256896282189807644) (lf 108859570569266) (lf 130304812884133)) (node (lf 61028197523471) (lf 7896161326730020814902) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 891803996489564198) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 6125012668180596998164) (lf 7674638256168252850316)) (node (lf 31339772796967) (lf 6862999530218191224862) (lf 8781713156148537688168) (lf 31339772796967)) (node (lf 47834326425623) (lf 9298276018015710412876) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582581) (lf 1157562557281550418) (lf 16980582581) (lf 16980582581))) (node (node (lf 120409073901723) (lf 9371765723749927010320) (lf 7748524306153106620438) (lf 120409073901723)) (node (lf 12685058205) (lf 9371765736944066543656) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 1157554855733985288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578824383) (lf 693629112761401352) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1315079681179164676) (lf 9298059816646293913624) (lf 8781397866791225835556) (lf 1315079681179164676)) (node (lf 13893181639) (lf 7379517380278345973806) (lf 13893181639) (lf 13893181639)) (node (lf 1777825) (lf 81367216168980) (lf 1777825) (lf 1777825)) (node (lf 3375389) (lf 5534689831825006821388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3391829) (lf 7453232281387094294542) (lf 42333143965709)) (node (lf 131403519221903) (lf 8855337961075482624028) (lf 1126027458379579442) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 9150485882748046737466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 111061479538738) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 98966516727957) (lf 7379382255796850196496) (lf 1044916484390141972) (lf 98966516727957)) (node (lf 3825655849) (lf 7896044219945569435678) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 9371909876321398472788) (lf 8120901719) (lf 8120901719)) (node (lf 66528440148023) (lf 137449758998646) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 9298113855443775946768) (lf 9224434968838395494422) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 7896134297435675148328) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 1157515273583230988) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 8560036922513145774088) (lf 3187075) (lf 3187075))) (node (node (lf 11745435815) (lf 9372062965723380514840) (lf 9224263839749136498724) (lf 11745435815)) (node (lf 99135754527527676485877768) (lf 9150485876150976970798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 1157533965952270358) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 9224110704167666089996) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171471) (lf 3178857) (lf 8560181040999756775438) (lf 1171471)) (node (lf 3288670225) (lf 9298122869240100470812) (lf 945864781318471750) (lf 3288670225)) (node (lf 14027448521) (lf 8855355999663247949896) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 909835987185123398) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118208171548823) (lf 9297861653864642740240) (lf 945837293527777300) (lf 118208171548823)) (node (lf 16711622809) (lf 9371873817837565493278) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 9372081032898448162936) (lf 14564270233) (lf 14564270233)) (node (lf 8389615675) (lf 6051171642093026263048) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636696838159) (lf 6420178589958019465240) (lf 909811792090644506) (lf 34636696838159)) (node (lf 1056817) (lf 9372062974519473537064) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 725160913396727822) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 8781541966586139164680) (lf 3383707) (lf 3383707))) (node (node (lf 92919941079177) (lf 9297870667660967264284) (lf 945847186716246054) (lf 92919941079177)) (node (lf 1053962173398221003) (lf 8855401021365870575662) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136904835915945) (lf 909815645750247450) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457325) (lf 7748524300655548481548) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 872488965) (lf 3309875) (lf 8707809035685718540300) (lf 872488965)) (node (lf 101716168319113) (lf 7600815248872875294748) (lf 1125991174495420454) (lf 101716168319113)) (node (lf 1679437) (lf 9150666020136072118318) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 1062938033081122842) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1216014782356914191) (lf 3244397) (lf 8707773007988211138574) (lf 1216014782356914191)) (node (lf 11879702673) (lf 9371927859933582409756) (lf 1062958371630317638) (lf 11879702673)) (node (lf 14027432081) (lf 8855365006862502707272) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762097385646) (lf 1157552660871446598) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963870386419859607) (lf 7379409277394614468624) (lf 1125981278891327508) (lf 963870386419859607)) (node (lf 67624193450035) (lf 8043744273325080887326) (lf 67624193450035) (lf 67624193450035)) (node (lf 51133398212635) (lf 141302814277665) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204713140459) (lf 8559928836122088685576) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550798350) (lf 8043492068447412797464) (lf 84670314594330) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 8855220876281263800364) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 1157509776159227918) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 8781559980984648679432) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630351) (lf 3547567) (lf 666610818095415310) (lf 1630351)) (node (lf 3288703013) (lf 8043564128240474112028) (lf 1044926380934758438) (lf 3288703013)) (node (lf 990906280989769868) (lf 7896107283534492270646) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930637) (lf 945846092506480676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175837705) (lf 3252619) (lf 1071934784559497230) (lf 26939175837705)) (node (lf 11363464596172608782356) (lf 6862963501421172195358) (lf 1126010965705277514) (lf 11363464596172608782356)) (node (lf 12544200349672429731860) (lf 9372062992111659581512) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9445818464107209818288) (lf 141300801126474) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 32437673631771) (lf 7600833256674315042832) (lf 747680009434742806) (lf 32437673631771)) (node (lf 4094124061) (lf 7895990182247599030312) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 88519813251080) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020102025498287898684) (lf 5682272789415183171592) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 270353) (lf 7379517368183718068248) (lf 1062934182374506522) (lf 270353)) (node (lf 1459212463857270788) (lf 8855364991469339918380) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1827037) (lf 1157554856136638478) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 9224443968341068857352) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11342651529) (lf 3195211) (lf 8781343811501069385742) (lf 11342651529)) (node (lf 1062952877965025420) (lf 7600896313666168111132) (lf 1071967769371164722) (lf 1062952877965025420)) (node (lf 114912858300615) (lf 9150548930943806783542) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590573) (lf 1157540564095877158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190542357) (lf 3359103) (lf 738671710668357652) (lf 46731190542357)) (node (lf 65424633258007) (lf 7527091324072197799966) (lf 1071986461606002796) (lf 65424633258007)) (node (lf 119311441748119) (lf 8855401038958056620110) (lf 119311441748119) (lf 119311441748119)) (node (lf 15369674933) (lf 1126027460996972648) (lf 15369674933) (lf 15369674933))) (node (node (lf 119859250970779) (lf 8043681215233716191248) (lf 8781559988681230073878) (lf 119859250970779)) (node (lf 4228341815) (lf 9371783751342576058408) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 141296371941384) (lf 8389369947) (lf 8389369947)) (node (lf 1153061708313116862) (lf 693629117324804104) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 98967590600869) (lf 8855364980474223640600) (lf 1044925280483164196) (lf 98967590600869)) (node (lf 14430101703) (lf 9371765740242601426990) (lf 14430101703) (lf 14430101703)) (node (lf 1925349) (lf 945844442366623764) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 675616913275142156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9887797121270329483268) (lf 3359063) (lf 9224119712466432475150) (lf 9887797121270329483268)) (node (lf 1071953480082833550) (lf 9371864809538799108124) (lf 1126030756914511922) (lf 1071953480082833550)) (node (lf 1712209) (lf 8855364999165921312826) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 141301337702450) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 9297843639466133225488) (lf 7453376399873705295892) (lf 1237015)) (node (lf 8120639541) (lf 9371783745845017919518) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 9371927891819419615318) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710259286072) (lf 6124949611188743929864) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8117288054694580748428) (lf 9372062961325334003728) (lf 7748371185964799000602) (lf 8117288054694580748428)) (node (lf 17114325167) (lf 7896161319033439420456) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 909815644810723340) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 909801896485994504) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981531660455) (lf 6641539521041959993372) (lf 945846089620799524) (lf 1035927981531660455)) (node (lf 972891882211819656) (lf 9371864819434403758126) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1908841) (lf 1157554856673509398) (lf 1908841) (lf 1908841)) (node (lf 3408169) (lf 8707610877302113878028) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1409392645) (lf 3424567) (lf 1071933685047869452) (lf 1409392645)) (node (lf 8560118009301034123428) (lf 9297915703657241051164) (lf 8781541983078813581350) (lf 8560118009301034123428)) (node (lf 5167996941) (lf 9372062977818008420398) (lf 5167996941) (lf 5167996941)) (node (lf 8855486620552901755048) (lf 84670314455066) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745239183) (lf 3244399) (lf 8560235084195285319694) (lf 11745239183)) (node (lf 16174686381) (lf 9372080982320913285148) (lf 1126008766682021958) (lf 16174686381)) (node (lf 5839167571) (lf 7896161336625625464904) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 1157555959406379078) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84628054252200188107210772) (lf 7895918111459421437968) (lf 8781343815899115896854) (lf 84628054252200188107210772)) (node (lf 8254873627) (lf 9150566932148176764958) (lf 8254873627) (lf 8254873627)) (node (lf 50033349713947) (lf 1157502079175065608) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578660539) (lf 9224011622776840503304) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076311) (lf 6715371531134182948888) (lf 8707755000186771390490) (lf 122606218076311)) (node (lf 1548449) (lf 7527109346167288709164) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1157516373229092878) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 8707809033486695284744) (lf 3244303) (lf 3244303)))) (node (node (node (lf 891803995751956616) (lf 3293509) (lf 675618012786769934) (lf 891803995751956616)) (node (lf 7315234829) (lf 8043591149838238384156) (lf 1071947978699030566) (lf 7315234829)) (node (lf 44535523139655) (lf 9371864823832450269238) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441600868396) (lf 1157555957124677668) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 6124994653782087483412) (lf 82209907429036952849072140)) (node (lf 12416622741) (lf 6862972508620426952734) (lf 9224416987425234813010) (lf 12416622741)) (node (lf 14564368533) (lf 8855392030659290234956) (lf 14564368533) (lf 14564368533)) (node (lf 974931) (lf 1157554860700041298) (lf 974931) (lf 974931))) (node (node (lf 1270046982769180699) (lf 7822203192758487072784) (lf 945838390623223830) (lf 1270046982769180699)) (node (lf 4094009373) (lf 9371729708147047514152) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 945830694041690120) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243729007) (lf 7453160220494521352200) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319057) (lf 9297978751853001097240) (lf 1125984577426210842) (lf 1319057)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 141296774594574) (lf 1826977) (lf 1826977)) (node (lf 3424537) (lf 639588116256112652) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 7453223274187839537166) (lf 110511187435657)) (node (lf 4228243495) (lf 9150422815860589019164) (lf 1062964968028782642) (lf 4228243495)) (node (lf 131405532717255) (lf 9150666024534118629430) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167084) (lf 1157555957258895398) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182836931263069331460) (lf 3473791) (lf 7748380189865518874644) (lf 10182836931263069331460)) (node (lf 105015642742935) (lf 8043600158137004769310) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176198) (lf 9150666037728258162766) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136354744402100) (lf 141303082827884) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 51129237069845) (lf 9371846788543219826704) (lf 8707809041183276679190) (lf 51129237069845)) (node (lf 4228309039) (lf 8855337967672552390696) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 725160913262510092) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 7305649318299359805448) (lf 1056889) (lf 1056889))) (node (node (lf 1368103) (lf 8855392002071987912728) (lf 1125990074983792676) (lf 1368103)) (node (lf 5436416071) (lf 8855274920576303972398) (lf 5436416071) (lf 5436416071)) (node (lf 1908965) (lf 1157555956050935828) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 7748326142271943819276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552868493) (lf 3375457) (lf 1044913185855258638) (lf 112711552868493)) (node (lf 1450033) (lf 8855364982673246896156) (lf 8707773038774536716358) (lf 1450033)) (node (lf 5436448841) (lf 9150566947541339553850) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 141303082745906) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47832447049751) (lf 6862891436130552741904) (lf 9224263830953043476500) (lf 47832447049751)) (node (lf 12416639157) (lf 8855337962174994251806) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9372081014206750490710) (lf 14564384969) (lf 14564384969)) (node (lf 16711884985) (lf 8559919828922833928200) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302559) (lf 6862891440528599253016) (lf 7305658335394219212826) (lf 1302559)) (node (lf 516145) (lf 8855401018067335692328) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1157552656979132428) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 1071931485487251464) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 7526983236581629083676) (lf 9224416962136467374116) (lf 57727112241189)) (node (lf 50033081294923) (lf 9150512897748741242926) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 1125988427595989014) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 909804095509250060) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 172037) (lf 3473723) (lf 6051198666989325418510) (lf 172037)) (node (lf 8560118009301034107016) (lf 7895981168451274506268) (lf 8781559997477323096102) (lf 8560118009301034107016)) (node (lf 130306155323595) (lf 8855355988668131672116) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 1157562553523453978) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892968591) (lf 3375473) (lf 9224317870850037137422) (lf 13892968591)) (node (lf 32439284441139) (lf 6862945487022662680606) (lf 9224317903835385970762) (lf 32439284441139)) (node (lf 120410953392339) (lf 8855401035659521736776) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 1157562556476244038) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 101715094462613) (lf 6862945479326081286160) (lf 7453223278585886048278) (lf 101715094462613)) (node (lf 104466222637210) (lf 9372026940224896368670) (lf 104466222637210) (lf 104466222637210)) (node (lf 104576584825608357357961242) (lf 1157506477221642248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144052860663316666) (lf 666607514997129224) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191075032088930599054) (lf 8855193843688383250456) (lf 909811795043631130) (lf 8191075032088930599054)) (node (lf 2105529) (lf 9371783753541599313964) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 1157533965415399438) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 8707908112678497615880) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 8707538820807587446798) (lf 40133852274697)) (node (lf 130304007577765) (lf 7822239228152575868956) (lf 1044943972181000242) (lf 130304007577765)) (node (lf 43435743043599) (lf 9150512902146787754038) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873069) (lf 1157562554194542628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316511015053) (lf 3219847) (lf 8559964871516177481748) (lf 97316511015053)) (node (lf 12148056213) (lf 7895990176750040891422) (lf 1071972167954841682) (lf 12148056213)) (node (lf 48934106587207) (lf 9150666036628746534988) (lf 48934106587207) (lf 48934106587207)) (node (lf 679987) (lf 1126015363751493665) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 7822239221555506102288) (lf 82471291338774) (lf 102815008792731)) (node (lf 12685107373) (lf 8855256902879259574312) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 1044923633363648520) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186097745982) (lf 9224047651573859532808) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10773132750418941878276) (lf 7822320290746845429784) (lf 7748380198661611896868) (lf 10773132750418941878276)) (node (lf 179226167328839) (lf 9372062976718496792620) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810593) (lf 725164212334313492) (lf 1810593) (lf 1810593)) (node (lf 3195163) (lf 8707502790911056789516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155085) (lf 3457359) (lf 738668412133474318) (lf 1155085)) (node (lf 61026049777679) (lf 7822320292945868685340) (lf 1062977062656868402) (lf 61026049777679)) (node (lf 131405532717199) (lf 9372080996614564446262) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007367613317292) (lf 1157562554328760358) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525703317) (lf 5829855753602429288464) (lf 891794094777843732) (lf 117108525703317)) (node (lf 101167352037526) (lf 7527109338470707314718) (lf 101167352037526) (lf 101167352037526)) (node (lf 1777753) (lf 9372081009808703979598) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 141303217045614) (lf 8121147447) (lf 8121147447))) (node (node (lf 85835946946058649289785356) (lf 7822347307946563190800) (lf 1044917584841736214) (lf 85835946946058649289785356)) (node (lf 8523341871) (lf 9298077839840896450600) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 725164211797442572) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 9224110701968642834440) (lf 2105593) (lf 2105593))) (node (node (lf 161631833489447) (lf 9371909843336049639448) (lf 8707755005684329529380) (lf 161631833489447)) (node (lf 48933166964745) (lf 7600959373956556062766) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876133) (lf 1157516373765963798) (lf 1876133) (lf 1876133)) (node (lf 3309861) (lf 7453223273088327909388) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112161729937549) (lf 3490145) (lf 1125977980355887118) (lf 112161729937549)) (node (lf 7583703087) (lf 9371900838335818137628) (lf 8560235114981610897478) (lf 7583703087)) (node (lf 5436416017) (lf 9298239979323086733370) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485231) (lf 17247944754) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1252047979033116695) (lf 7895909104260166680592) (lf 9224281845351552991252) (lf 1252047979033116695)) (node (lf 16711622837) (lf 9371864810638310735902) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 9298276037806919712880) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 9224002615577585745928) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 8043483061248158040088) (lf 8781397861293667696666) (lf 34636696870927)) (node (lf 466993) (lf 9298239969427482083368) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 1157555955514064908) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 7748524298456525225992) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678565896) (lf 8043492070646436053020) (lf 1125990074984349732) (lf 89464347826477860678565896)) (node (lf 181425459019851) (lf 8855392014166615818286) (lf 181425459019851) (lf 181425459019851)) (node (lf 132506789404873) (lf 141297579343898) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326251) (lf 1071933684510507020) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1368201) (lf 3440961) (lf 7748299121773691174926) (lf 1368201)) (node (lf 19998818348) (lf 7527055294175667142684) (lf 8781596026274342125606) (lf 19998818348)) (node (lf 130305886871693) (lf 8043618185729653817398) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 891802896977936420) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 3482023) (lf 9224416950041839468558) (lf 26939175854093)) (node (lf 1378133375436881971) (lf 7895963155152276619294) (lf 9224416983027188301898) (lf 1378133375436881971)) (node (lf 14631469267) (lf 9150666034429723279432) (lf 14631469267) (lf 14631469267)) (node (lf 132507192107217) (lf 1062960573539254346) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822190145161576596) (lf 8855193839290336739344) (lf 7305658333195195957270) (lf 7969822190145161576596)) (node (lf 137451571470490) (lf 6715398561528040243240) (lf 137451571470490) (lf 137451571470490)) (node (lf 121510733439131) (lf 738678858701897736) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227553884) (lf 8559955857719852957704) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1318945) (lf 7895981166252251250712) (lf 8707908122574102265882) (lf 1318945)) (node (lf 9445588753034933305504) (lf 9371846803936382615596) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 1157540562485264398) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 8781713103371979554824) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205152083657170948) (lf 3424585) (lf 7305604285601620901902) (lf 9740205152083657170948)) (node (lf 130303739076749) (lf 9297978754052024352796) (lf 1126008766681628722) (lf 130303739076749)) (node (lf 61029271330831) (lf 8855392018564662329398) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091597) (lf 1157533967026012198) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 6125057704176870785044) (lf 7674638256168252850312)) (node (lf 31339772698647) (lf 7600869293167915466782) (lf 1062977063327989864) (lf 31339772698647)) (node (lf 65426781003799) (lf 9372062994310682837068) (lf 65426781003799) (lf 65426781003799)) (node (lf 16711852213) (lf 1157554862176436328) (lf 16711852213) (lf 16711852213))) (node (node (lf 102265185861787) (lf 8043618164838932889616) (lf 8560181045397803286550) (lf 102265185861787)) (node (lf 16980091061) (lf 7379535391378320605224) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 1071945231127920648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578693311) (lf 7305604282303086018568) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1315079681447600132) (lf 9371846792941266337816) (lf 747687706016137252) (lf 1315079681447600132)) (node (lf 127008023060679) (lf 7600878309163263246382) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 88520618557460) (lf 2105553) (lf 2105553)) (node (lf 3391773) (lf 6124985642184786214924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3424597) (lf 7748380186566983991310) (lf 42334217707533)) (node (lf 131403384938639) (lf 9150485866255372320796) (lf 1071986461069115442) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 8043699252721969889338) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856700463) (lf 141300800766002) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116558702772373) (lf 7526956208386795044880) (lf 1062930883168059412) (lf 116558702772373)) (node (lf 3825655833) (lf 8043618172535514284062) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9298239993616737894484) (lf 5973401625) (lf 5973401625)) (node (lf 8523800663) (lf 141304022384758) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736230924) (lf 9371900831738748370960) (lf 1071939182606008342) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 8855364989270316662824) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 747686058225090572) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 8707610875103090622472) (lf 3195139) (lf 3195139))) (node (node (lf 127005338443943) (lf 9372080980121890029592) (lf 8560199067492894195748) (lf 127005338443943)) (node (lf 128107132035271) (lf 9298059828740921819182) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 909815645481811990) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 747674507313201164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 25840603766799) (lf 3211625) (lf 8781541969884674048014) (lf 25840603766799)) (node (lf 7583703081) (lf 9371909845535072895004) (lf 8707908146763358076998) (lf 7583703081)) (node (lf 16174948559) (lf 9150503904843137646664) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 1157536168196784198) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 6198817656675055681552) (lf 9224317874148572020756) (lf 12282175639)) (node (lf 1531963) (lf 7896161313535881281566) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 88520082333708) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 639585917232857096) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882882575) (lf 6862900447727854010392) (lf 945840589646479386) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 9372080988917983051816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 1157506477624295438) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 891787500929466376) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 9371657643955939688476) (lf 1044926379994791974) (lf 128104447402149)) (node (lf 119860593524939) (lf 9150548926545760272430) (lf 119860593524939) (lf 119860593524939)) (node (lf 128108608430249) (lf 1157536165243994138) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506477) (lf 891789699952721932) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1409359877) (lf 3391797) (lf 945832895481266188) (lf 1409359877)) (node (lf 128105521160357) (lf 7822176177757792567324) (lf 7453376409769309945894) (lf 128105521160357)) (node (lf 5436448843) (lf 9298239972726016966702) (lf 5436448843) (lf 5436448843)) (node (lf 136904835670185) (lf 1157554856941944858) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014783430656015) (lf 3309933) (lf 8781559984283183562766) (lf 1216014783430656015)) (node (lf 16174686383) (lf 9298239962830412316700) (lf 9224434995226674561094) (lf 16174686383)) (node (lf 16174948553) (lf 9150512912042392404040) (lf 16174948553) (lf 16174948553)) (node (lf 9372022478413690945710) (lf 1062958374515998790) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 6125012669280108625942) (lf 1253401)) (node (lf 4228341787) (lf 9298122870339612098590) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978075) (lf 141303082745889) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140443) (lf 8707502788712033533960) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 86441664369572614550765582) (lf 9297870665461944008728) (lf 1125984577425653786) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 9297942734051098345516) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 738678859104550926) (lf 14966972575) (lf 14966972575)) (node (lf 3293453) (lf 909801899438981128) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368215) (lf 3178821) (lf 9224038647673139658766) (lf 1368215)) (node (lf 4094009381) (lf 8855220867485170778140) (lf 9224416963235979001894) (lf 4094009381)) (node (lf 8707854109071898132620) (lf 8855337975369133785142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 1157552658589745188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 3408249) (lf 9224443971639603740686) (lf 44531361882121)) (node (lf 11363464596172608667668) (lf 7527046288075924013086) (lf 8707908153360427843666) (lf 11363464596172608667668)) (node (lf 14564368595) (lf 9372081006510169096264) (lf 14564368595) (lf 14564368595)) (node (lf 9445818464106941382832) (lf 1157562556744679498) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50029859676187) (lf 7379481334988652527632) (lf 9224119716864478986262) (lf 50029859676187)) (node (lf 8389107771) (lf 8855220874082240544808) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 891801246032773128) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980599021) (lf 6051207670890045292552) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319071) (lf 7600878297068635340824) (lf 9224434971037418749978) (lf 1319071)) (node (lf 178125984563204) (lf 9298086849239174463532) (lf 178125984563204) (lf 178125984563204)) (node (lf 1827033) (lf 1071945231530573838) (lf 1827033) (lf 1827033)) (node (lf 3326231) (lf 1125974681821560840) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13490135177) (lf 3244363) (lf 693632415859687438) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 7822257242551085383708) (lf 111058593857586) (lf 8707709976289488437388)) (node (lf 131405666967755) (lf 9298122883533751631926) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 1157552658723962918) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29138736029701) (lf 3383707) (lf 9224110708565712601108) (lf 29138736029701)) (node (lf 65424633159703) (lf 7600878300367170224158) (lf 1126029657402949740) (lf 65424633159703)) (node (lf 122609976631495) (lf 9150548944137946316878) (lf 122609976631495) (lf 122609976631495)) (node (lf 138555109966036) (lf 1157562558757945448) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1286173) (lf 8855337954478412857360) (lf 909809596020375574) (lf 1286173)) (node (lf 4228341807) (lf 7600959370658021179432) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1125988426656464904) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 9224065665972369047560) (lf 2105473) (lf 2105473))) (node (node (lf 125355869667493) (lf 9298086838244058185752) (lf 1062939679261081636) (lf 125355869667493)) (node (lf 15503909063) (lf 7527109347266800336942) (lf 15503909063) (lf 15503909063)) (node (lf 1925351) (lf 1044923634168954900) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 7748308127873434304524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887797121271134789636) (lf 3359067) (lf 891790796242960398) (lf 9887797121271134789636)) (node (lf 1071961176731410574) (lf 7822347314543632957468) (lf 137447141720114) (lf 1071961176731410574)) (node (lf 5436465225) (lf 9371873833230728282170) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 127554154201138) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 7748524305053594992660) (lf 30238650343447)) (node (lf 3825541145) (lf 7600959365160463040542) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 9150666042126304673878) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 630578717978099720) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939732) (lf 9372080975723843518480) (lf 8781388854094412939290) (lf 8117414157133615939732)) (node (lf 17114325151) (lf 8855392010868080934952) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 945844441829752844) (lf 8523604059) (lf 8523604059)) (node (lf 3285391) (lf 945830694041829384) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 6715326497336932417564) (lf 9224317882944665042980) (lf 1384489)) (node (lf 8560262142083443769480) (lf 7822347324439237607470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 1157555956185153558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 747674511876603916) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 2483134469) (lf 3522871) (lf 1125976880844816396) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 9371702679952213475356) (lf 891803993603883046) (lf 8560081976655523119240)) (node (lf 59928551710733) (lf 9372080992216517935150) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 88521021767706) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13892722831) (lf 3285391) (lf 8707809036785230168078) (lf 13892722831)) (node (lf 11879653521) (lf 6346436652957855711262) (lf 8707809069770579001418) (lf 11879653521)) (node (lf 6107603027) (lf 8855392028460266979400) (lf 6107603027) (lf 6107603027)) (node (lf 62129722695761) (lf 108862456643654) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84628054252200188107210760) (lf 8043492064049366286352) (lf 693636813906198550) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 9298140884738121613342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 725157614459142152) (lf 67626072694811) (lf 67626072694811)) (node (lf 138004481663163) (lf 5534689829625983565832) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 105014032031887) (lf 6862945483724127797272) (lf 8781541976481743814682) (lf 105014032031887)) (node (lf 2105533) (lf 7896044227642150830124) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 88520215904270) (lf 778321) (lf 778321)) (node (lf 3293455) (lf 8781596009781667708936) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3342661) (lf 7305586271203111387150) (lf 1122313)) (node (lf 59926403915789) (lf 6863008536317934354460) (lf 1125991174495977510) (lf 59926403915789)) (node (lf 44535523106831) (lf 7822347328837284118582) (lf 44535523106831) (lf 44535523106831)) (node (lf 1639371844329504812) (lf 90170758971428) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 675621311321653268) (lf 82209907429036952849072136)) (node (lf 103915996881045) (lf 7379481342685233922078) (lf 8781713144053909782610) (lf 103915996881045)) (node (lf 14832803989) (lf 9298122895628379537484) (lf 14832803989) (lf 14832803989)) (node (lf 974899) (lf 1157555960211685458) (lf 974899) (lf 974899))) (node (node (lf 1270064574955225115) (lf 8855220860888101011472) (lf 1044917583901769750) (lf 1270064574955225115)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 945844441561317384) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227999) (lf 7748308125674411048968) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351717) (lf 9371765728147973521432) (lf 747687701452734500) (lf 1351717)) (node (lf 47834058006599) (lf 9298239971626505338924) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1125988427059118094) (lf 1810649) (lf 1810649)) (node (lf 3473689) (lf 7305550241306580729868) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261177481) (lf 3457357) (lf 7748371179367729233934) (lf 110512261177481)) (node (lf 3154436111) (lf 9297996768450533867548) (lf 1071972167417741362) (lf 3154436111)) (node (lf 113813078204559) (lf 9298239977124063477814) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855504637150434525356) (lf 91270270599206) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645284720644) (lf 3506559) (lf 8560036929110215540756) (lf 10182981059645284720644)) (node (lf 855785096552431766) (lf 9297978755151535980574) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8191327264458147414166) (lf 9298239990318203011150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138553767657652) (lf 1126029660020228204) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 33537051025421) (lf 7600977371862391160848) (lf 945838393039405078) (lf 33537051025421)) (node (lf 4228309023) (lf 9298059825442386935848) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1157506477490077708) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 7453223270889304653832) (lf 1056881) (lf 1056881))) (node (node (lf 30239724216359) (lf 9298113859841822457880) (lf 7453376408669798318116) (lf 30239724216359)) (node (lf 5973286983) (lf 9150422825756193669166) (lf 5973286983) (lf 5973286983)) (node (lf 15638241445) (lf 1125988427461771284) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9224065668171392303116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 1062927584633176078) (lf 112711552966797)) (node (lf 3288719405) (lf 7896161312436369653788) (lf 8781560015069509140550) (lf 3288719405)) (node (lf 7583965261) (lf 9298140900131284402234) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 130852689133618) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252030385236410391) (lf 7379400270195359711248) (lf 7748542319452104507412) (lf 1252030385236410391)) (node (lf 12416639145) (lf 9298059819944828796958) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 9372026973210245202010) (lf 16711885015) (lf 16711885015)) (node (lf 1153058409375531192) (lf 8707493781512778776584) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 17044242358287) (lf 7526974227183351070744) (lf 7748380193164053757978) (lf 17044242358287)) (node (lf 516129) (lf 9150548923247225389096) (lf 516129) (lf 516129)) (node (lf 6376054815) (lf 1062938032141598732) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 74774709944328) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 7600770212876601507868) (lf 1062939679932645412) (lf 57727112241161)) (node (lf 1486237360290627659) (lf 9298086850338686091310) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445551554600) (lf 1157562553255018518) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195179) (lf 945832893065084940) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 303109) (lf 3350935) (lf 666610813532012558) (lf 303109)) (node (lf 3959808045) (lf 8043555121041219354652) (lf 909818392113397798) (lf 3959808045)) (node (lf 114912724082829) (lf 9371864822732938641460) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 747687708901818404) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837191354318991) (lf 3408241) (lf 8707908115977032499214) (lf 927837191354318991)) (node (lf 3691421747) (lf 7379454321087469649950) (lf 8707908148962381332554) (lf 3691421747)) (node (lf 119861130461395) (lf 9150548940839411433544) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279995991730552880) (lf 1157540566511796298) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 119307280507029) (lf 7379454313390888255504) (lf 7748371183765775745046) (lf 119307280507029)) (node (lf 137451705696443) (lf 9372080983420424912926) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357895706) (lf 725162012505718792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135045110511911098) (lf 7305577260705321746440) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8191210140627843104918) (lf 9297915701458217795608) (lf 8707809043382299934746) (lf 8191210140627843104918)) (node (lf 1450145) (lf 8855337969871575646252) (lf 1450145) (lf 1450145)) (node (lf 1056861) (lf 909815644944941070) (lf 1056861) (lf 1056861)) (node (lf 3440913) (lf 8781695088973470040072) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3260743) (lf 8781325797102559870990) (lf 40134926016521)) (node (lf 130304007577741) (lf 7896026204447548293148) (lf 1062958370958917682) (lf 130304007577741)) (node (lf 61028197556239) (lf 9298086854736732602422) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 91270270042150) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 3375485) (lf 675621315885056020) (lf 114908697059469)) (node (lf 846777897163456660) (lf 8043564129339985739806) (lf 9224444009022999085138) (lf 846777897163456660)) (node (lf 52232641470535) (lf 9298239989218691383372) (lf 52232641470535) (lf 52232641470535)) (node (lf 1666398940255895602) (lf 1126015366369067090) (lf 1666398940255895602) (lf 1666398940255895602))) (node (node (lf 120407194837147) (lf 7896026197850478526480) (lf 1125982378402398230) (lf 120407194837147)) (node (lf 12685107357) (lf 9150404808059149271080) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 1157552656710696968) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711701987074490430) (lf 6051225685288554807304) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1315079681447624741) (lf 7896107267041817853976) (lf 8560036937906308562980) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 9372080991117006307372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 747686058761961492) (lf 1777873) (lf 1777873)) (node (lf 3244315) (lf 8781289767206029213708) (lf 3244315) (lf 3244315)))) (node (node (node (lf 15944059559941) (lf 3342675) (lf 747675606824828942) (lf 15944059559941)) (node (lf 61027123585039) (lf 7896107269240841109532) (lf 1071984262045827122) (lf 61027123585039)) (node (lf 131405532684431) (lf 8043681238323460374586) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 108862456250418) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 6420151563962208682000) (lf 909808493555761172) (lf 117110136316053)) (node (lf 855785096552431766) (lf 7600896314765679738910) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401685) (lf 8855401042256591503444) (lf 5973401685) (lf 5973401685)) (node (lf 69827109511255) (lf 1126030759531855982) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127537679366701088780) (lf 9298086833846011674640) (lf 9224416954439885979670) (lf 85837127537679366701088780)) (node (lf 8523341855) (lf 9371864816135868874792) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1157509776025010188) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 747672308289945608) (lf 2105585) (lf 2105585))) (node (node (lf 161631833538599) (lf 9298239960631389061144) (lf 8781541981979301953572) (lf 161631833538599)) (node (lf 57729259986953) (lf 7822320302841473335342) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 88520752775190) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 8560027917512914272268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112161730035853) (lf 3514795) (lf 7453376396575170412558) (lf 112161730035853)) (node (lf 3288702993) (lf 8043744272225569259548) (lf 8707809067571555745862) (lf 3288702993)) (node (lf 7583965201) (lf 9372026955618059157562) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452495) (lf 137449758998578) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671562903) (lf 8043483056850111528976) (lf 8560235087493820203028) (lf 10671562903)) (node (lf 12416524441) (lf 7822347315643144585246) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 9372063014101892137072) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979451) (lf 5460875831733246869512) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 8855139800492854706200) (lf 747682208457998362) (lf 52228882915343)) (node (lf 1056825) (lf 9372026945722454507560) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 141296640376844) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 8560181037701221892104) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 8855148809891132719132) (lf 891803990382493734) (lf 97318121824421)) (node (lf 120410416455883) (lf 9298113871936450363438) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404841) (lf 891801247240732698) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375405) (lf 76973733199884) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1630345) (lf 3473729) (lf 8559955861018387841038) (lf 1630345)) (node (lf 19998916652) (lf 7600842270470639566876) (lf 945847189132427302) (lf 19998916652)) (node (lf 130306155323533) (lf 8855274924974350483510) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250187) (lf 1157533966891794468) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361898509) (lf 3506545) (lf 8781713106670514438158) (lf 44531361898509)) (node (lf 1482805) (lf 8043537107742221467678) (lf 8781713139655863271498) (lf 1482805)) (node (lf 14631485651) (lf 9298239987019668127816) (lf 14631485651) (lf 14631485651)) (node (lf 132507192107185) (lf 1071967772794011722) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576584) (lf 9297915697060171284496) (lf 7453232285785140805654) (lf 7969822190145161576584)) (node (lf 137451705688218) (lf 7379481348182792060968) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003542139083) (lf 1157515273314795528) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227553852) (lf 8781316786604770230280) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270367) (lf 7600842268271616311320) (lf 1044919783864991770) (lf 270367)) (node (lf 5704884297) (lf 7600977387255553949740) (lf 5704884297) (lf 5704884297)) (node (lf 1056849) (lf 1044923633766301710) (lf 1056849) (lf 1056849)) (node (lf 3178773) (lf 1062924286769856520) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10268844169) (lf 3490121) (lf 7453178238191565750286) (lf 10268844169)) (node (lf 130304812884109) (lf 9371765730346996776988) (lf 945866977925742642) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 9298113876334496874550) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 909818394999078950) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 738671706104954900) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 8043591150937750011934) (lf 9224435013918372233320) (lf 34638307680295)) (node (lf 65426780905495) (lf 9372081008709192351820) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980418773) (lf 1157555961688080488) (lf 16980418773) (lf 16980418773))) (node (node (lf 119857371906203) (lf 7600959357463881646096) (lf 8707754997987748134934) (lf 119857371906203)) (node (lf 12684992669) (lf 8043618178033072422952) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1071931486762811400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153061709118554334) (lf 7748326140072920563720) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 99517413531813) (lf 9371864807339775852568) (lf 891802890870865956) (lf 99517413531813)) (node (lf 14430052551) (lf 7822239238048180518958) (lf 14430052551) (lf 14430052551)) (node (lf 1712289) (lf 81372517908500) (lf 1712289) (lf 1712289)) (node (lf 3440925) (lf 666609714020384780) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42333143932933) (lf 3473749) (lf 8707610878401625505806) (lf 42333143932933)) (node (lf 131404458745999) (lf 9298059818845317169180) (lf 129750291808306) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 8855355991966666555450) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 115454224252961) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313385109) (lf 7600743184681767469072) (lf 1071938082557018132) (lf 116560313385109)) (node (lf 8120639543) (lf 8855274911780210950174) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 9372026969911710318676) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 5239505895649074839560) (lf 8523800631) (lf 8523800631))) (node (node (lf 86322065875085) (lf 9298122862643030704144) (lf 9224443976037650251798) (lf 86322065875085)) (node (lf 17114325179) (lf 9150512894450206359592) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 1157516373094875148) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 8781397851398063046664) (lf 3219847) (lf 3219847))) (node (node (lf 12282306727) (lf 6198817663272125448220) (lf 8781559996377811468324) (lf 12282306727)) (node (lf 128107668906183) (lf 9371846805035894243374) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 1157540563022135318) (lf 16040911015) (lf 16040911015)) (node (lf 3260711) (lf 7305658327697637818380) (lf 3260711) (lf 3260711)))) (node (node (node (lf 43432789811215) (lf 3309929) (lf 891790799464349710) (lf 43432789811215)) (node (lf 7583703057) (lf 8855419025868775440412) (lf 8781695123058330501190) (lf 7583703057)) (node (lf 14027448465) (lf 9298077857433082495048) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762366017710) (lf 945864784204152902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429659287) (lf 6346391609265000529936) (lf 1044916485330108436) (lf 14429659287)) (node (lf 33539064487963) (lf 8043735266125826129950) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 88520216551438) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 7305550239107557474312) (lf 8523833435) (lf 8523833435))) (node (node (lf 86440483642843358226989070) (lf 7379409281792660979736) (lf 1044919782925025306) (lf 86440483642843358226989070)) (node (lf 1564861) (lf 6862972516317008347180) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 725162012908371982) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 7748542312855034740744) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402121) (lf 6715371533333206204444) (lf 1062940778772709414) (lf 128104447402121)) (node (lf 128656686547147) (lf 9298122879135705120814) (lf 128656686547147) (lf 128656686547147)) (node (lf 128108474212521) (lf 945844442769276954) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359023) (lf 7748542315054057996300) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 2483101701) (lf 3424565) (lf 1044912087283597324) (lf 2483101701)) (node (lf 128104447385737) (lf 7895963154052764991516) (lf 7748524314949199642662) (lf 128104447385737)) (node (lf 6241755211) (lf 9372026949020989390894) (lf 6241755211) (lf 6241755211)) (node (lf 9150666052579048063176) (lf 1071945232335880218) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1216014783430770703) (lf 3342701) (lf 909805197973864462) (lf 1216014783430770703)) (node (lf 11879686313) (lf 9372026939125384740892) (lf 1071965570885075014) (lf 11879686313)) (node (lf 16174948497) (lf 9298086864632337252424) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 1157554859894734918) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 7600770206279531741200) (lf 693636809342795798) (lf 13745439023113)) (node (lf 3959840795) (lf 9371909846634584522782) (lf 3959840795) (lf 3959840795)) (node (lf 52232909840411) (lf 137449759055994) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067163867) (lf 8781289765007005958152) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 87421577519247) (lf 9371657641756916432920) (lf 7748524308352129875994) (lf 87421577519247)) (node (lf 1548473) (lf 9371729710346070769708) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 1157515273717448718) (lf 17114587295) (lf 17114587295)) (node (lf 3326221) (lf 9224281838754483224584) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630359) (lf 3195205) (lf 5682272792713718054926) (lf 1630359)) (node (lf 3020201997) (lf 9297942725255005323292) (lf 8781713119864653971494) (lf 3020201997)) (node (lf 1062970472298815628) (lf 9150485880549023481910) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129722466349) (lf 1157554857613033508) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398537) (lf 3424633) (lf 1125977980356444174) (lf 44533509398537)) (node (lf 101716973625493) (lf 8043555122140730982430) (lf 8781695129655400267858) (lf 101716973625493)) (node (lf 14832804051) (lf 8855365009061525962828) (lf 14832804051) (lf 14832804051)) (node (lf 9445818463007429755056) (lf 1044950573076250706) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738724379) (lf 7527055287578597376016) (lf 891795194289471510) (lf 50031738724379)) (node (lf 4094074909) (lf 9150368779262130241576) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 1157533965012746248) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513899808129212) (lf 675614714251886600) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 7896026202248525037592) (lf 1071941381629263898) (lf 1319069)) (node (lf 178126521434116) (lf 9371873825534146887724) (lf 178126521434116) (lf 178126521434116)) (node (lf 1827025) (lf 1157555955648282638) (lf 1827025) (lf 1827025)) (node (lf 3375385) (lf 5534662810227242549260) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490266249) (lf 3260747) (lf 9224065669270903930894) (lf 13490266249)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1126010965704917042) (lf 1433647)) (node (lf 114912858300559) (lf 9371909859828724056118) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127393965) (lf 1157554857747251238) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 3408255) (lf 747678905359712276) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 7822239229252087496734) (lf 1126030756914577518) (lf 93696104730989123407757334)) (node (lf 122609976631447) (lf 9298122896727891165262) (lf 122609976631447) (lf 122609976631447)) (node (lf 138555109966004) (lf 1071986464491683948) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 15944730714125) (lf 9150485859658302554128) (lf 9224281846451064619030) (lf 15944730714125)) (node (lf 4228341791) (lf 7822320299542938452008) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 725157614727577612) (lf 8389369941) (lf 8389369941)) (node (lf 1056895) (lf 6125057697579801018376) (lf 1056895) (lf 1056895))) (node (node (lf 125356406538405) (lf 9371873814539030609944) (lf 1071946878650040356) (lf 125356406538405)) (node (lf 1035945575865450695) (lf 7600896323561772761134) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15705358564) (lf 1157552657516003348) (lf 15705358564) (lf 15705358564)) (node (lf 3408159) (lf 6125012663782550487052) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95118293082253) (lf 3539291) (lf 909805195020877838) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 7896134290838605381660) (lf 7748542346939895201862) (lf 8781505959783715618958)) (node (lf 7583965263) (lf 8043735281518988918842) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 141302814277682) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47830836387863) (lf 6198808649475800924176) (lf 8781541973183208931348) (lf 47830836387863)) (node (lf 8120639529) (lf 7822320294045380313118) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 9298239994716249522262) (lf 8120901657) (lf 8120901657)) (node (lf 13872528070709319761976) (lf 7453115184498247565320) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8117414157133615939724) (lf 5829873772398985314328) (lf 738675009203240986) (lf 8117414157133615939724)) (node (lf 516157) (lf 9298113868637915480104) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 1157540562351046668) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 1044909887320375304) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174565) (lf 6862900449926877265948) (lf 8707908128071660404772) (lf 31338833174565)) (node (lf 1044953874766045320) (lf 7896134300734210031662) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66528037642281) (lf 88520753332246) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 9224119711366920847372) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 106501) (lf 3359035) (lf 5534689832924518449166) (lf 106501)) (node (lf 8560118005452542083208) (lf 6862963500321660567580) (lf 9224263840848648126502) (lf 8560118005452542083208)) (node (lf 7315496973) (lf 9371765743541136310324) (lf 7315496973) (lf 7315496973)) (node (lf 9150666052579047833768) (lf 84671053348890) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198713999) (lf 3309935) (lf 8781596013080202592270) (lf 113811198713999)) (node (lf 16174686377) (lf 6420223629252828135454) (lf 8781596046065551425610) (lf 16174686377)) (node (lf 6107619411) (lf 9298113886230101524552) (lf 6107619411) (lf 6107619411)) (node (lf 62129722695729) (lf 141300532691014) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84628054252200188107194376) (lf 6346436645261274316816) (lf 6125057705276382412822) (lf 84628054252200188107194376)) (node (lf 138001394393243) (lf 9371927861033094037534) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 1157503178686709768) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663447770) (lf 6051198663690790535176) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 122606218076303) (lf 7600815246673852039192) (lf 891797396534116378) (lf 122606218076303)) (node (lf 1515697) (lf 8043618180232095678508) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 141296774037518) (lf 778273) (lf 778273)) (node (lf 3326223) (lf 945830696458010632) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 7453160223793056235534) (lf 13745036271621)) (node (lf 90673421238059478307602444) (lf 7379517370382741323804) (lf 909835981346619442) (lf 90673421238059478307602444)) (node (lf 52232104534087) (lf 7896134305132256542774) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639378441399271468) (lf 141298250989604) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 7305586274501646270484) (lf 82209907429036952849055752)) (node (lf 12685058213) (lf 7600842271570151194654) (lf 1062964968700084306) (lf 12685058213)) (node (lf 990910679573217428) (lf 9371909871923351961676) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007699) (lf 115459526410322) (lf 1007699) (lf 1007699))) (node (node (lf 1270064576834273307) (lf 9297942718657935556624) (lf 1062931982679687190) (lf 1270064576834273307)) (node (lf 8389107741) (lf 7822239234749645635624) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 945830697196208136) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634747998) (lf 8707538817509052563464) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 29140078370853) (lf 8043618169236979400728) (lf 7305658340891777351716) (lf 29140078370853)) (node (lf 179225630408775) (lf 9372026947921477763116) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 1157562552718147598) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 7453124193896525578252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261243017) (lf 3539277) (lf 8707601871202370748430) (lf 110512261243017)) (node (lf 7449468967) (lf 9371783744745506291740) (lf 115456640434226) (lf 7449468967)) (node (lf 131406606491851) (lf 9372026953419035902006) (lf 131406606491851) (lf 131406606491851)) (node (lf 9298240007368015970476) (lf 141298385207334) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645553156100) (lf 3539327) (lf 8781397857995132813332) (lf 10182981059645553156100)) (node (lf 104465954168998) (lf 9371765731446508404766) (lf 104465954168998) (lf 104465954168998)) (node (lf 999917878962176150) (lf 9372026966613175435342) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523817079) (lf 1157562559026380908) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069837) (lf 9298077826646756917264) (lf 8707908120375079010326) (lf 51129237069837)) (node (lf 8523341879) (lf 9371846801737359360040) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 725162012774154252) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 7748371176069194350600) (lf 2105599) (lf 2105599))) (node (node (lf 1324087980348211239) (lf 8855401009271242670104) (lf 7748524313849688014884) (lf 1324087980348211239)) (node (lf 7047028807) (lf 9297996778346138517550) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 725164212468531222) (lf 1941733) (lf 1941733)) (node (lf 3195173) (lf 738667308058443788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 94568470151309) (lf 3440993) (lf 1071934784022134798) (lf 94568470151309)) (node (lf 3288719401) (lf 8043735265026314502172) (lf 909835984299442246) (lf 3288719401)) (node (lf 5436448785) (lf 9371927876426256826426) (lf 5436448785) (lf 5436448785)) (node (lf 132507191861423) (lf 141303216980018) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047977422454807) (lf 7600761199080276983824) (lf 8781559987581718446100) (lf 1252047977422454807)) (node (lf 12416622761) (lf 7600977379558972555294) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 9372063002007264231514) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 8781280757807751200776) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870935) (lf 7822122132363240767512) (lf 8560036932408750424090) (lf 34636696870935)) (node (lf 499769) (lf 9298122875837170237480) (lf 499769) (lf 499769)) (node (lf 8523604047) (lf 1157554856002420748) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 1125974681821003784) (lf 3416479) (lf 3416479))) (node (node (lf 57727112224777) (lf 7822131141761518780444) (lf 9224434976534976888868) (lf 57727112224777)) (node (lf 181424653697099) (lf 9371873826633658515502) (lf 181424653697099) (lf 181424653697099)) (node (lf 1621361843598065704) (lf 747686059164614682) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244331) (lf 1044912086343630860) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1171593) (lf 3375425) (lf 7305577264003856629774) (lf 1171593)) (node (lf 163831125229612) (lf 9297933718055750565916) (lf 8560235097389424853030) (lf 163831125229612)) (node (lf 130306960629963) (lf 9372026952319524274228) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 1157516374705487908) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3441009) (lf 8781695092272004923406) (lf 1187857)) (node (lf 3959857203) (lf 7600815249972386922526) (lf 8781695125257353756746) (lf 3959857203)) (node (lf 119861130461395) (lf 9298122893429356281928) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279994892218925104) (lf 1044946175029739594) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 119307280490633) (lf 7600815242275805528080) (lf 738672810179985430) (lf 119307280490633)) (node (lf 1126004373065261210) (lf 6420241649148895789096) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733439179) (lf 1157507576733286408) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052309766652090) (lf 7453151213295266594824) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 8191210140627843104910) (lf 9371702677753190219800) (lf 8781596019677272358938) (lf 8191210140627843104910)) (node (lf 2105521) (lf 9150485875051465343020) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 1157536164438687758) (lf 729169) (lf 729169)) (node (lf 3457297) (lf 1044909888260341768) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 675618017350172686) (lf 40134926082057)) (node (lf 103915460010125) (lf 8043600157037493141532) (lf 1071965570347876402) (lf 103915460010125)) (node (lf 61029271330887) (lf 9371873831031705026614) (lf 61029271330887) (lf 61029271330887)) (node (lf 130307900154029) (lf 141298384650278) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 3391869) (lf 9224047658170929299476) (lf 114908697043081)) (node (lf 1499191) (lf 8855220868584682405918) (lf 1126015363751788626) (lf 1499191)) (node (lf 65426781003847) (lf 9372026965513663807564) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980582613) (lf 1126015364221583442) (lf 16980582613) (lf 16980582613))) (node (node (lf 120409073885339) (lf 9297978747454954586128) (lf 7453376400973216923670) (lf 120409073885339)) (node (lf 12685058221) (lf 9297978760649094119464) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1062938031873163272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578824415) (lf 6125012661583527231496) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1315075283132653572) (lf 8855337958876459368472) (lf 8707610890496253411364) (lf 1315075283132653572)) (node (lf 127007486189767) (lf 6863008546213539004462) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 1157516373631746068) (lf 2105561) (lf 2105561)) (node (lf 3277083) (lf 639588120819515404) (lf 3277083) (lf 3277083)))) (node (node (node (lf 24740957921293) (lf 3375445) (lf 7305658328797149446158) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 8043681221830785957916) (lf 127551268519986) (lf 91277957943850287122137102)) (node (lf 8781650092566125297862) (lf 8855337977568157040698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 141300532297778) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136348821) (lf 6715299469142098378768) (lf 945837291111596052) (lf 117110136348821)) (node (lf 104465886920854) (lf 7822257243650597011486) (lf 104465886920854) (lf 104465886920854)) (node (lf 5973401673) (lf 9298122900026426048596) (lf 5973401673) (lf 5973401673)) (node (lf 69827109511223) (lf 1157562559160598638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280084) (lf 8855391997673941401616) (lf 1062931983351250966) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 7822347321140702724136) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 738678858970333196) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 7748380183268449107976) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 9372026936926361485336) (lf 891802894092255268) (lf 100617059377319)) (node (lf 7047028745) (lf 8855337970971087274030) (lf 7047028745) (lf 7047028745)) (node (lf 15638257863) (lf 141297310908438) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 8707601870102859120652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 918828892453732493) (lf 3539297) (lf 7748524301755060109326) (lf 918828892453732493)) (node (lf 7583703085) (lf 8855401011470265925660) (lf 8781596043866528170054) (lf 7583703085)) (node (lf 14027448525) (lf 9372062984415078187066) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452463) (lf 141304022384690) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985504407) (lf 8855139796094808195088) (lf 8707809040083765051412) (lf 100615985504407)) (node (lf 16711622825) (lf 8043708244528061857822) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 9372081028500401651824) (lf 16711885001) (lf 16711885001)) (node (lf 8389615707) (lf 5682236760618164142088) (lf 8389615707) (lf 8389615707))) (node (node (lf 52231030431771) (lf 6198817661073102192664) (lf 891797393312727066) (lf 52231030431771)) (node (lf 401441) (lf 9298275998224501112872) (lf 401441) (lf 401441)) (node (lf 14967070927) (lf 1125988426924900364) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 8707754990291166740488) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 9150296715071022415900) (lf 909818389160411174) (lf 101716168335525)) (node (lf 129207314784459) (lf 9371900848231422787630) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835915977) (lf 1157533966220705818) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391789) (lf 1125976880844259340) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1237135) (lf 3506497) (lf 8707529813608332689422) (lf 1237135)) (node (lf 19998916654) (lf 7822203199355556839452) (lf 8707908129171172032550) (lf 19998916654)) (node (lf 130306960629901) (lf 9150422830154240180278) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126030764565946570) (lf 909817295487451172) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 26939175854089) (lf 3539313) (lf 1062927585304739854) (lf 26939175854089)) (node (lf 29140480991253) (lf 8855193846986918133790) (lf 1062960570653573194) (lf 29140480991253)) (node (lf 1744981) (lf 9372026963314640552008) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1157555959674814538) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161560200) (lf 6420241635954756255760) (lf 7748380190965030502422) (lf 7969822190145161560200)) (node (lf 4094124085) (lf 7600842277067709333544) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 747686057956655112) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227422780) (lf 666607519560531976) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270365) (lf 8855220865286147522584) (lf 9224416956638909235226) (lf 270365)) (node (lf 5167980549) (lf 8855355984270085161004) (lf 5167980549) (lf 5167980549)) (node (lf 663585) (lf 1157552657113350158) (lf 663585) (lf 663585)) (node (lf 3227925) (lf 9224434961141814099976) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11342585993) (lf 3539273) (lf 7748326143371455447054) (lf 11342585993)) (node (lf 846773498580074636) (lf 7379535384781250838556) (lf 1044946171204288562) (lf 846773498580074636)) (node (lf 100949364644900102929465358) (lf 9371900852629469298742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 1157536166049300518) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 3506557) (lf 7748371182666264117268) (lf 1220629)) (node (lf 30239992635415) (lf 6863008537417445982238) (lf 1071984262582747240) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 7896161339924160348238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980418741) (lf 127554154315880) (lf 16980418741) (lf 16980418741))) (node (node (lf 981886983952629915) (lf 7822320286348798918672) (lf 891795197510860822) (lf 981886983952629915)) (node (lf 16980091053) (lf 8855274917277769089064) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 1157555955245629448) (lf 6241869909) (lf 6241869909)) (node (lf 1153061709118423230) (lf 8559982879317617229832) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125905692598437) (lf 7822347312344609701912) (lf 909817289648783396) (lf 125905692598437)) (node (lf 15503794375) (lf 7896026214343152943150) (lf 15503794375) (lf 15503794375)) (node (lf 9445732885817342951584) (lf 891801246838079508) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473693) (lf 7748299120674179547148) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217805837) (lf 3490133) (lf 8781397854696597929998) (lf 42334217805837)) (node (lf 855780697969049742) (lf 9371846795140289593372) (lf 1126029657402867762) (lf 855780697969049742)) (node (lf 8781650092566125265038) (lf 9371864826031473524794) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 115459526115378) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 116560313417877) (lf 7822104113566684741648) (lf 81371779710996) (lf 116560313417877)) (node (lf 3825639465) (lf 9150422816960100646942) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 9372062998708729348180) (lf 8120901717) (lf 8120901717)) (node (lf 7986667575) (lf 5534653800828964536328) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230797) (lf 9298239956233342550032) (lf 1125982378402955286) (lf 121506572230797)) (node (lf 17114325175) (lf 9298086847040151207976) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 88520081686540) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 747672312853348360) (lf 3227907) (lf 3227907))) (node (node (lf 127005875314855) (lf 6346391615862070296604) (lf 909817292601770020) (lf 127005875314855)) (node (lf 128106595147913) (lf 7896125293534955274286) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1044923634303172630) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 7748380185467472363532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 43433863553039) (lf 3342697) (lf 9224263827654508593166) (lf 43433863553039)) (node (lf 11879702701) (lf 9150566931048665137180) (lf 1044943973120802886) (lf 11879702701)) (node (lf 14027432137) (lf 9371864833728054919240) (lf 14027432137) (lf 14027432137)) (node (lf 8855513644349823500462) (lf 1157540566243360838) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782161559) (lf 6420178585559972954128) (lf 1062930883839623188) (lf 118209782161559)) (node (lf 4094124059) (lf 8855392005370522796062) (lf 4094124059) (lf 4094124059)) (node (lf 51133398278219) (lf 88520619204628) (lf 51133398278219) (lf 51133398278219)) (node (lf 8523833403) (lf 7453124191697502322696) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664234464075638292494) (lf 7600770210677578252312) (lf 1062934181702942746) (lf 86441664234464075638292494)) (node (lf 1564857) (lf 7527055302971760164908) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1157507577135939598) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 8560199052099731406856) (lf 3326217) (lf 3326217))) (node (node (lf 97318121808009) (lf 6862945485923151052828) (lf 1071947978161668134) (lf 97318121808009)) (node (lf 128657491853515) (lf 9371909855430677545006) (lf 128657491853515) (lf 128657491853515)) (node (lf 136905372803273) (lf 1044923634571608090) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506479) (lf 909804098462236684) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p38237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec3b787a9021e00b44368755189e1d142dd8399072e504c31b8c2b00e211b405d85a1011a022461b8571159d504e01685c30e9e16ec2db83970726504c1f38213185200dc59c54158a9e056aa09d41300a6178c05f874f0ea631443a88c530e8a2e2419686c50d8e035406b89ad147a068417484e70a9e1b9c0ad937b1149504e3a887550b7616c41cb838d047e192c329861708451a0e6b782271c4d1a0634185c50d0150463a78755189e16ec2d48397070a1954132845d1786196c61b540f8b6e0e641c9940d8236006408f540b9d92093c72354099d2610c476b54078eaa1d443098648a80b1f5c3bdc8b10ef5500e3a8874f0e1e14cc6e554018fc24d269a483b0a7ff0e5c1c280290046097a9fececf27f71ac473553f9872e0e14012801f04bd4fde76b86b11cdd4fd63a785830b7d4fce2a2856127d14fc614381bd0411285e9f883250642285a9f8ca0f065a29329f7c74b09b215842d053eda792206a9f5c47f07c54fa69e3815aa75f4ebc10853cf8b521d3c9e753e7870a16a40cb46418c82171a9d7c287275e083a9f2c4990a714f8e2e681c6a7c301fc03e8978a7bf076410453dd85860b147ed53db8aae108a2fdc5fb0bfa171a353c7550d4d4f664bf807b13394f5e40c837aa7ab1a2432f4ae5846e0722556cae500fe01f45564ae595ca01ec5e953bda77a0dea9e9c1bd04254f460de8072a79f116422f861b0cf94f363bb8876a797075c16653c98ee2229a9e3c5a10f7622e44364b1b96720d4c58d53c583b2097a9e1c61b0b8d4f060d3855d00da059a42cc8b910b121ce3ba88730b414efe1dc802aa77b205c461c8c511854eee1fa8538a773084401483e4a76f0dec40288b910311ed645187b4a76b0c2c4bd53b38bbe171a9d8c6150ca14ebe2e981c89ab335646ab839aa75b0a1c19b81bd047d38c67188e3307354eae0d493910b6e0e6a9d4c15b054a1ef49d3c8a9100d4e962ec85c6a74717242e34db78ba210826dacdb51b6e0e6a9d0c5d327294e7e15381f7038d4e76159939981b24e6406f539b85ea4e6627a9390a5cb0fbc972821ca72f18649cac5dd0b8d4e4e0d484f902394e460d4811ca71f06941ad8190a71b4e1c419538ba5a2210a9c4c5db0b8d4df6197937ca70f228c3c547358e8e15ac39a53858952126a9c1c8310eba210c1f7480f918a203a9c0c6190b8d4dfe3a38734a6fb1d242a7837b02b620649bdc8b90f754de63a6869526ef0dec44c889b103918ae3a4874d0c55211e09887b70eca211c1f95375917222529b9c5a110ca231443553718ba6171a431c8c510c54dbe449936d918a21429b5c7eb110322c44405369a5ca0fc29b3c24d26cb4c443f6821aa6c70acc0e44595900a201c3b7877110321ef41bd859502b51f763ee87a3911a1e8a9b0c7550ea21d3c669865919992d063aa87510e9e3034603862317c52cfe3aa875316822cec2f28b3ea6bf4d0c1d7483790d220da9aed31507e51d7e3af8000a6b70fcc9acd2e5043d4d5e126821ea6ab07440dc9353a6421f5a99bc00b19cb4cdc00093130f691fce3aa875319c91db63b687f2a6a31db441652ef8fe21da600087678ed21d9a6e5cdcb0c324bba9a7d305075d4d363b687e0a6971f841d993498eda20e23d9c16d0262021c3d9878991661e229a3c7550ea6181c30483c903ca0ebc9a2c1d1268720dc43487de98971d543a985e90bd6312a672c5e90bd63392422c8a310894d0600a81ba8fdf00543b0c7ef036e1d843e8533f8eda1f523e6c7590f9a06ea99ec1bb26774c843f55339828e002c03252e780024b9c0dd479d91621e7299bc147025d4cd63568eb09863197432c8c30a66700641085331849e086a997c25303a9372e6e592ef8ea21d3c9778710a65b3b4c2188e8ea6570f3c1d75329828e002c067532791661f640e953258b821d543a985bb0b6e175c1f18610a6470afc6f4532191621f3298fc7530ea20e4c1c686c726360ad298ec2b50d8d1e064588780a6371d4c3a884a90d894c664468800a62f0fc498ac001108a4c4e451875ea6234b440e8530f8dc2302a668c6d919a14bd600a81b6970b1d543a892f517094c3697f83a4a5cb1fc4424c8691091372e3a8874f0c2a1874977871325e613f46e58e051d924c341f988490ed21fc497283071cd54c3621a84311b46008c743530b88624c261f9930787664c1696f8842a6070fc4980c3a925ff210497bc8b11049372e97985b10b5214e427e81cb070a0e5c13085c30ea61d4497b840907e221043ac88250d8a12a424f8dcb25f7004c1d452f78b6213f42e285c30b76093c97b875d0fb220c444492fb25fe37dc21084091cae0c1c5e252ff8eaa1d4c21881d503a2198432f83b303ca1a2437086091d814bf6110821aa5f716c42d485390ea613f43a892fb09261b1297dc24f25ee1d743ec87550ea616ec2db85a9003a008c0e8845d03ca0f1c30483e6a5f30e4c1c282cea5ef1fb4421821b07e24bd63aa87510c4e18a460252f39d464bc63568e5a970b2e143118b82a5df0e141c68312a5db0b140e952eb83724ba600092e78f9a22c43ab52e5a5963b22971c40907514b863a987510d8d4b7e4598830a5bb228c3f752db9c123a7c2858eaca5b3132424e52d7849e4b2c96ac1d525a71fb4968c8b30fb14b3e21883b2a59b093c6f252cb849e087a964c24f1d79) (ReplayFast.packedGroup 6 0x2ce44d68c0f037a010c10941cf87be00b42db85bb07c61d3c3aa8c4f0ea2314c0e78c2b0c460f7c01681b30b520e641cb8393071a0e140118027077a06649d58de3188e2b3c07389ac839f0f7c01687550ea616ec2db81cf07ce4c943aec5cb0c111d662e58758839f0f7c01685bb0b6e0e5c1c981cf0bc64ee22fec0290421073e61081b31d7617f40e787598ea61d4436241cf9842079420183df005a0f242db849f27d600241d18825104e1d643ae87d70efa0f7c1e481b30e9e008c01483b90072368c7238c3700fe073a610c3df005a06cc3a78755189e1d4462985bb0b6e16c43128c211712508c49c842707ce0f8c029806d0bc628f4348874f0ea6314426c83bd188d1a463a8874f18a60cbc2a78755189e11d413e81a30ea631443a283990d214c763a8874f18a60cbc2a78755189e11d413e81a30ea631443a2839909be1a4637388a5114e1dbc3b887bb0f2a21bc0ac80ab0b4204840ba807927ce2b3a1efc5bb0b6e0f7c2f183e70e9e1d54627875318a20f7c2f3804716710f7e0d9874f0ea631443aa8c4f0ea2314c2dd85b70b620e641c983df0c4a188c5c48c2b1842109c029806b00da24e451e81a304fa153c19786910f261dbc3dd815902b602fc98e84e7135a509400c811a98431d3c3aa8c4f0ea2314c3128b890ea631442db839305ce0ba4171942f167226b460793f1004a4e42348c05300d624e40d18c2087bf06cc3a7875318a21d5462787451a723aec1ef94270d22225c3b888a7285e50ac61f84df0dcd50ae3a7875318a206cc69c942f1d760f7c3aa8c4f284e1a4444b87710fca3a1c1e4849f2856136427389ad009e2ce40f98015286b0ec4a19c3a728634bdc417542f85ce0ba459c804f135950ae0d98d391d760f7c3a78755189e509c34888970ee2229c3a98c510e8a1b9a348c1b30e9e1d5462787450b7616c42d486970d2211b423384750caa30ac61b8939084e02c422f542784f609f459c804d127150962dd85b707264e4401383e2a63b04840d9874f0ea631443aa8c4f0ea2314c3a285bb0b620e641c680bf02ca28f43739421028e229c31286230ee22e246158795084e01ac49c827d184311d405741b38b9e1d3c3a98c510ea216dc2d881b31842137c2738c3f135a12bc06a86c69843509405f931d0c421d3c3a98c510eaa313c3a88c530e8a16ec1cc8397184228f40cf854f065e5084391837305ce0ba445b88bf167226b43b78775112a1f0434b815b08e211d40298c291272013c05e4c21a84a02fc3aa875118421924325931d0c421d3c3a98c51189e1d14a1386e7114a229c456876f0ee21dd445b88970f5e50ac4d681a1021e00b4a118939285b09f423a8696a8571d443a78c530e8a034c0688c3f181e151c1948722a84f0ba417189ad01a2303aa12c7550ea23084324864b0e9e16c41cc838d284a28f40368168a84b4c74310874f0ea631443aa8c4f0ea2314c3a285b707320e4c2a7832f0e46508445b837305ce0ba43b78b39135a225408f8697009e11c46145421865e153c3738723283722942cbc8b9116d06ce0d981ad263d06cea0d80bf0e9e1d5462781b3167209ec3a98c5105ce4c7431087450b6e0e641c994250dce165c2738697135a225c08f8771005a1f940f9541b8e9e1d4c62881b316720b9c2448751263a314c3a2942128365094a1386e6a84716ec1cc8397284550a69928608a84f1d143a8874f18a61d4c628931d091206cc59c82e72842506c3aa8c4f04f6308431085bb0b6e165c26c84e30d2e311c61488970ee2171c3f283bb03e600b41f154258e9e1d54627827b0ea63144173875118421924325931d0c421d142dd8399072e229c45587710ee6225c3f3869703e611d40168939284701ac05e542189be151c37384a310b22292a0dc1b30eaa1d4461086490c96088498e874f187e506c2548dc6836b00540da83a8a8371d4c20187510eaa18441e4941b283f0a74363541b874200540dac82d267e06ea0d9c7550ea2308432484030c96088498e8753072e0e4c1c6838503ca1b1436385c72636127c14e81bd0faa1764a0d81b31b6a06d4a0ed35303a5506e1cb8393071a0e1470b8e2f28061aa471847d59c4a371c0d9c0110faa06ca9a8c7d3105721a441547d58faa4d441d4531d98421d3c3a98c510eaa313c3a885bb0b6e178c2f385e5167230a42e7864b263a0f82a08c8a911751ec63bb87b0a63b1d4c3a883970726171c36385df189306f41054c218ea61d441c9838d0b86312498e941b035a185430b85c50b8618843a78755189e1d4462987450b7616dc029823b1712308413b832d045e1fdc3fc876f0ee6225445e87230b261a4c34b94110bc6005c1f3541ba836312430b85c30c421d3c3a98c510eaa313c3a88c530e8a16ec2d88399071a05a451e854f065e1c8c45b876f112a1b149ed8653185606f42368b3904f6179c34b541b8b864b82624d417189130863a78385071a0c54610875318a21d546278c290c0e1794a0cce6706123b12a0bc5c30ea61d44a09c2b30d8d31263a98751282631242e186c6a827185c2e187550ea216ec2d88397071a08fc21186529893170c3a987510d8a185430b87510e9e314c2d885a9071a0e1406a80d7135a28f4a0983190a7a308462481270df6384aa09c74f0ea6314427382e9017e06843a88c53147a153c197812102ae)) (q (ReplayFast.packedGroup 6 0x17ac6f04a63803a019c3aa87530ea21d3c2dd85b7072e0e34023804107c2182403889bd8b8a19243ea824512a3188c3148bae92731fd403887e98b961d4c3a8875901ae1b1a09ac7550ea616ec2db8397072608241f185d90c0d019e0338acf0e9e1d5465b8751197a04d431287e917411fd62dd8399072e0e4c01f8939041104d63fa81e5026a019c56787550ea61d3c2db85a90b9618242eb931f1d0e132c7658eab096e32ba3fac1350fea1d62402c7e307491fd656780671c4e04d43a98751093e00543fa829d0fef172c36347f587521f8e9a881b88fab39ac1c983850036006472382cd1bc60afc0d946838eee1e6a181c39700ce1d3c5678751197a1d5465b838d048a2e843128682854300c469a413580ce04d456787e8826b019c567874f0ea632ec3a88cbd0eaa32dc1cb83931742189475d85e50bce31fc5aa8213009a01cc3414067959e1d3c3a98cbb0ea232f43aa8cb700ce2d542f381351742071431285cd1d7504d609a874f00ce2d543a98755072e0e4c1c281c10542311c30485d504c20b3c5f181b3039a393c3568e3685431d4c3a78cbb0eaa32dc0338b550bce095673386ad1d8104d603381338ba6071a033c25500a606b43a7875319761d4465e8755196e1d140338c7f08e217940998ba1037a06fc970413384ee1894196822f0d2e4dd43fb406784aa014c0d6874f0ea232f43aa8cb700ce00b40268951034609f423a80af0f261dbc3fb8133182a06f45d08625065a08ba099c74f00ce013c4de804d02662542033c25500a606b43a9874f19761d4465e85b707320e4c09a895100ce298c03a854f065e06f460a82e3054202fc06087e28543067c9d440678b760e5c1cc80bb00f2095402981ad159e1d3c3a88cbd0eaa32dc3a285b70b620e4c1c68067174209dc312832d1a0a34e411785d30fea1fe40e487790ee60acc3e288bd023e37240b28723137a041c09085891bc605fc0c38af2826b095404b93d10e9e068c12a8053035a1d4c65d8751197a16dc1cc8393182a0ca41718133137a047c05f82a5100e1dc43de8135282a298a09ac7530ea2034c36441338ea61d3c65d82e30ea232f41948755196e09f40d181ad0e8a16c41cc838d09ce2d0405f80c114c60594610876f100a22dc150813306f6206c3b888a70fa904ce3a78751197a1d146158af3026604d462f8cb10606150c38f4c2b8e9e0e4c1c28351069a2f8c0d981d927f20b32610c7530e9e32ec1718745114a1f5637385e30fa92d063a9874f1976139c1718751197a0ca43aa8cb708ea09f40d1825500a606b43a285a907320e1415288050ede1e4c3d488190156042c1bd807901c605e40cc8af284ab2b3c1cb838d048609523eac5bb0b6e0e5c1c98047277109563a7875319761d5465b82550bca31fc2f38b550faa25445678751197a16c41cc838d174218946b780570ba6298c9b181688fab16ec1cc8397009a02f212acc21188e1d3c6158c150b9a06b43a98cbb0eaa16c41cc838d056605a453187d516aa183c30485d505ce1d3c3a88cbd071a16c41cc816914c60cbc2a7819f0b6e0e4c628895104aa00b401887e3823e26f212ac7550e9e32dc23a827b0ea232f43a28397070a07cc3f187e50ede1dc445b87951036225c39180ad06f61a5403c825504ce2d02628c7550e9e32dc13d875319761d142dd8399072e02f4016804b03e626f43f384e70ee622ac37347d58e9e30ac60a8c21159e1d4465e8755196e16ec1cc8397037a081c5d080bd0faa2542623c5cd0eaa1d4c2ec81fb0c1130ae3a98751053a30842e686c698531aa438f4c21871a2b3c1cb874f0eaa32dc3a88cbd1d7618941218ba0981f1c447624acf8ea61d3c65d8755196e1d441c683850c9e2b3c5c485cf0c92171430a93ad0c122d5418a85e72832317a5d9c3a526a206da567cacf17131d4c3a885cf0d8d2b3e02987510eaa193c11d86210e9e1d4c1c9838d0b9e192430a86170d8a2b3c53180d705692ce63dd88b90f512b3e3a78751197a1d142d885a9071a0e140cf854f065e1c8c45f87750f82056409083190a7a317c0938cb091331dcc44c4939804202ea329c2e92841193e32985c30c9d209627394208fd30e5c1c682408fab0514110862500ae01dc6b746118eaa1d4c3a8874f19f233d45d9862300d632ea307c6110b82183a348cd27079e34d21efc3970726005c10841cf8eee1fa20d9c3df0e9e1d54627875318a2073c61485e509c611c43a88c530e8a16dc1cc83930faa172c36381b3171209dc312832d0d2e225444b876f0ee222dc45387230dce153c1748a3d135a035ca0641b38faa172c3a987510eaa073c30386c70bb218441ef81b30e9e0e5c1c9838d27e206f401682450d2226b406a82b48d23014c3a78755189e1d4c62881cf1852179427184710e8a0ba437388a70ee21a440d08795147a019c49c827d015d1a46029874f0eaa313c3a98c51039e30a42f284e30ea2314c3a294210d22188c49c806b18551f561ef849f0e9e1d54627875318a2073c61485e509c606cc3a88c530b7616c475d86250c462e24615842700a601ac0368939147a1a4417382e905c62ce44d68c0f037a03543ea43df8e9e30fc3ac85b10b7606cc3a7875118a61d5462781cf18520e74615842700a61d4c62885e5072e0e4c75d8625171201ac0368939147a4c7417382e905c6) (q (ReplayFast.packedGroup 6 0x11cc1f18c9e814f014c3a8874f0eaa33dc3a98cf50e8a16ec1cc839702f2503c5f1801901f603f400f8d03017e2c4c0d98ce901762a1c0ce82dd069a13642b686d912c2153c197937d27d2029c6a1480d8eee20326e4c2511c9534e618c8c74901323144044d0381a2503a0bcc39707260e341c293ab00a61d543a7875119ee1d4c67a85b707320e4c08d80bf008601145f1803d002e2dd430780d3162625841738d031bc2367c13c817902da4df4700815d150d3416310872299df4f1c0ac4ce38c42109a66fc4b919d132ee17486e3021e32de4568cb190ea1eba657c2730d2d32669648e44992338ec1278e8a974317a45d04bb58eaa1d3c2ee825b0cf92e267418e9908623af25a7c32f02b52a263a9874f0b7616dc1f181350d22328c09a8b89072e0e4c5da874f0b6e16ec1f18c91095204d406989bb9cce1acc754464f8c0e011c30440d38eaa1d3c06985e50c9d034e3aa874f01a6327a4a5c5b70b760f8c3a789bb18fe298c544894b05422d3a63fc39707264f4a150c5e70541317e2e7864a98a326f44354c2b8b760e641cb808d017130862d08c158f5622a443747738ee61e5a5f1c5b70b520e641c9838501ea4e4400b819890cf1ddc4334b898ea6127c3a885cf0d892d0644989bd918a1f124cbd41110b525460878b3902b524e60fc81328fd30b0c0d946918d220f5c4de41358b6e16ec1f187550ea61d442e5860f282604d23eac7550ea21d3c4a8893919ed193e2f58b748c23019c3a785bb0b6e0e5c1c986110faa2d043f483e701a2193c4cb80290422298c3118ebb1a72391c0f683d7169d265e308864f01a21fa43ea8b4100ce0e5c1c98b89132e0acc109464f8b9e193a5c4c7d50fd218440688b4100ce0e5c1c98b89132e2ed6109821103c2505c9b849d988123a8a4cbc5bb0b6e0f9c3a78a63132e188c5448ebb01a7179c5a740d18ea61d4406980d10d9126ee2dd85b707ce1d543a9874f13ae276454489ba974300d469a47e98fd218425a0c7510e9e16ec2db8399072e0e4c5a08023004e02ec9c8896513b61fa45aac7510e9e1d4c67c875519ee16ec2db83e7194a17940198d3496831d443a7875319f21d5467b85bb0b6e0f8c3f48a8919491f5603385b70b520e4c1c2801b003a00645a085cf059a06cc3ea8af309a21fd23eac7d50eaa1d4c3a78b550c4633d25aac019003a006c3aa874f0b6e16a41c98385059a1f540d9862315e613444b14b418c9e18424b1c6d919d11fd63a987510e9e33e436c8cea8c9f1d4c3a886c701ae1b12308c0670eaa1d4c3a8874f0c2233dc67c8a8b08da067c2a6864f003a006400b87f516f60b9c2f38b410b96258a5a0c7510e9e16a41c2839903322c543a98cf90e8a16ec2db83e11b3e3a0c6f08ca502f60f34567c5a10dce4f2443749638fea193c3fb87510e9e1d543088cf700ce1d4c1cb838d0c1e182402085c500e2192412287d51273189c5da47f58c9e1fdc00b801d00361d443a7861115161d5467b80670ea616ec2d4839707260e1410587f5008e172c303893912ca175402c826708be35cc412cc0d0cb6334a3fbc2b30ba6036402181c68c9f18443a987510c9e0acc3acc5d30d8d193e03387f700e2193c3ac47f78ea21d3c3a98cf90eaa33dc2dd85b707320e5c3fa80bb16f6008c045808d0bce0f8c606868119a6183c32d8ebc8eb31d443a7875519ee16ec1cc8397071a02f41228965176a016c3138d6e8c23019c3a9874f0b7616dc1cc839707260e341c2861101b6037c32982b30fee4eac1048027003e03f407d83e3017606cc3ac882519460e7466f47f780ce0e5c1c6803d00e2258c327c7550ea20e5c1c6823f0c9d18460338397071a18445c480d90fee00f403892e10ba6258e12287d512a31d543a789508fef194c3a987510b760e641cb8393071a0e149d58027003e03f407d80bb03661fdc2db85bb07c61d4c3a78393275e20946518b7912c600d434848258b6e16ec1f187550e9e0b74412869115122dd401a8960904b1d543a78745193e2d3c52f8c990c46179c26c94208ca70e5c1c9838d070a006c01293aa8c2312a4033839707260e1415986c301aa18443298029004a0b440d98825026a084a412c5b70b760f8c3aa87530e9e1d143078a630c46265c16e8a89169e297c41289ba9513179434889bd87a23a0a4cbc7550ea616dc2dd83e30c1e1d3c65189d916f200dc34846538eaa1d4c2dd85b7072e0e4c104865328520f9a329c393072e08243aa87530e9e183c53186230ca6328c4ec8b790bd226f2329c393072e082453187550ea6183c3a787450ca62d3c52f89bb05ce20962f388248ca70e4c1cb82090e9e1d1427185e51c4a391469a81e9141a194c4cb4a638eaa1d4c307874f19ea275c5ba8c9f0bd626f601b8d348c2302fc03387550ea61d443a7839707260e3400d8a630c22082c49c89bd0c0d184600d801907260e1416681b30ea61d3c00e85b70b52133457980170732066403387550ea21d142dd85b1072e0e3402880b900a601d411086110faa1924a0386150c2e099c22f83150a6e04ec567846d16821b6465189d9151233bc27281a1065e4fca5a0c74f17fe3324671865b25b52bce73993231c9d2b3e3aa87530e9e1d1467a8ce916262a1c64f8ced09b20674197846b27e518463aa87530c1e1d3c311861119d22c4c5ba8c9f01d6) (ReplayFast.packedGroup 6 0x1240718399032a2c4c0b680a7072e0e4c1c6811101ee019c1fe8c2b12c201646a4801700424eac68582090096275a07bc3e90eaa1d3c1fa80f7199d0446024816d01c6051405385b7072604446a481471af605f43fb939082fb1d543a780490b760e5c1cc80a7017225840b68d4900aa00043b187651002051c6bd8123028a275c06c80e5053a0a6c6c7411181c61d543a7839707260e341c28017004600849d580ff9a86275a07bc74f0eaa0e142d4804901c60e640ca8b1302e205b405385bb072e0e4c1c680f7116a22dc45d87790ede1dc4428886d01fe005c01080bd275608244b089d716ea4b2453140ff8ea21d3c3aa8cf70a9e067c053875319ea1d142dd8399072e02e46a48d8712c2003423480010b4210f43b584d909c64d2207bc0a70b7616c467187510e9e1d5467b832f0a9e1d14391404980921dbc45b87510e9e1d5467b832f0a9e1d1468280a70b7616c421380490ede019c45b87510e9e1d5467b832f0a9e029c3a28397071a1c8c12187d4814310943ea8066813b258404dc0170171013e17182a4809700c45ba40498e9e1d540cf80a70ea633d43a285bb0b6e0e641cb87a9114a01244eb84e705d2043401680bd12c200cc64f8c0707cd01263a787550136305c452875319ea16dc1cc839707260e341c2804902364eac06a8cdd0566137c02582e700862dd2025c399072616dc08d8611014e35441cb8385071a4eac3a787530eaa33d43a286e7264a2584168805703662ebc4b182450c8a4c6a024c8a5014e1d3c3a9875519ea1d142dd8399072e013c67484d9013a258405e9325022201240258b750c1e0b9c6b58dc70dca051c991409d8e9e1d4c3aa8cf5009e33a426c886d0f8e1d4467b854f033e029c3a280ff06d20b740d9940f01ee0444589856d0b420614050809d1a1503fe452874f0eaa026c60b875319ea013c67484d901fe21b440c87c70ea233dc197854f033e029c3a2838d070a0deca0781110dc61b640d980f7162615b41a385a118ea0c4c090932302fe028468540ff8eaa1d3c1c9838d06e609e413a8b75175e06f415a874f0ea61d5467a8745022205f4373404f8e9e1d5404d8c17114a20643a88cf7065e067c053875319ea1d142dd8399072e03e407f8b1303660b741a6837b009e044406a80bd19ba258426f827904ea1b9c5ba8baf02fb178c63f404f8e9e1d5404d8c170f8e067c053875319ea16ec2db8399072e0e4c08f804f25c2258402480b9264a183c03c8dc71ad6051c0be52e1814e1d543a7827904ea2dd49d68bae809f1d543a7804b009e258413c8b74813720643e387a90ea21d3c3aa8cf7065e067c053875319ea1d142dd8399072e0b8c97089d7263a162c26c84e319d2327c9d480f901fe2c4c0d9834d06f6061403c80b912c2026c9ba53a9872e0e4c1c68385008a4eaa04dc7550e9e16dc1c9836b04f2026c5ba8185009e2c4c07c9390a6eb1d3c3aa875319ea4c742718c9f09b233a42c587a925c2275c17188190f8e1d4467b832f033e029c3a28d5101f203fc58981b3069a0dec0c28279013e2dd40278d0aa64b012402580d2a64721b43e387510e9e1d5467b854f033e029c3a98cf50e8a16ec1cc83970db206cc07b8b130ada16840bf8079013a02e44b0531d8e9e1d4c3aa8cf505c61d1445286e70f524b844eb931d281d4c7e67486d903654c763a88753053a0e4c1c2931d0d9212a44b181b30ca60b3298ec5e30e9e1d4c3aa8cf5072e0e4c088931d01a60094108531d8b7616dc1f352e185c6067c27380c102151f9e44d87e692a306844a849638e9e1d4c3aa8cf50b6e16a46f484cf12c5206e1bd810d10361eae45487aaa5b7206c1bd4d178b9a171a603c5e30dcd02a637393ed06f5029e3a78755014e275c0548d17003e0084045808d180e1a0496d92cd1ba54b6e3a787550152029c4eb8d170046008400f8d429a2f1d3c3a9875519ea16ec1cc83970176006400e801b008200fc069860f1a863782054c74f0eaa258405485a9002e0e141cc801903322c4c00d801d014e275c1cb825f180e01ec6a18d7e8ebb1d543a785bb279e1a02054c0a90e9e1d544b080a713ae03ec3ae8c9f0066345c96d86910eaa1d4c3a783970726175430385c30b9a4f7c33e52db9a1e349c3aa874f0b7616a422f8d3f0872333a68bc01f0042350c68b475d8e9e1d5405389d712c202a407d85b70b760f8a0bcc397070a4f1207dc7550e9e1d4c2d48399072e0e4c1c28027004600a40cc821104122c4c2eb85cd02f2181c67483b901ce333c03e8d7e81531d3c3aa8961014e275c0d0805316ea00c413c875d14c64b243b88795015e02a42348079199e0ee407d52c984f200c43a787530eaa33d417484e7034216ec2db87ab0fca04340718eab07ca178c0f881cb1a853aae3aa874f0b520e641c283b90046333c687819900fa2c4a3aec74f0eaa25845ba8279014e275c018875319ea0ba427381a100a6005c00c801d003601443ae80af0f2a1dc43d58d4302191d763a787550ea616ec2db85a908d2333c22f83e10baa1d72754c1a1021e02bc713c7ab11521e526a1c7550e9e16dc2d48393070a134416a8ce901d206ca681c5bb0b62184498d85cf0841217e3ba885e82f31d543a785bb07320e5c1e1801d077a333c05d8c9f12c200cc03e8d0e81f71d3c3aa85bb072e0e6405d89610b6e)))) (q (q (ReplayFast.packedGroup 6 0x16a43298be3162a064466983f519e215142b3812502aa1ee43e188c51046219443b851127de122467583c301fa13320c8c04908ea09f40d187510e9e0e5c1c2807d0ae202ac3c888c510a210fc32a865b04c230320c1c0d9056609020a9c0490e9e1d44308806b12ca11d413e806d1516014c05f875319f21d141cc85a9070a1f040c881210f76178c2e5818306ce334c0a98b1517c606644ed80e30ee10d9e3aa87530b7616a422e84590baa0ee43034183802e008c09a4153834601f42b880ab0f221e5c462889b0f8a1efc0c1836702a51eee3a8874f0ea633e402483990b7616a41cb8393070a0a843fa801b0032005c105845903322dec6698b150bce01f46cf41918f7606423e0c5bb0b6208ec21047bb8ea21d3c3e08cf1017e0e642d483850bc61eec58a8197003e06523e0c5b10b52340c29c47bb809211d413e81a30ea21d3c3a285bb0b52151409281551bf61f043dd8875117222743c986950156195421a807908ba334a0c8c7510e9e1d4c67c8049073216ec2d4839707260e1415087f50036006400b820b08b22dec66985e71b3e064403e8b148feb01243a8874f0b7616dc1cb839304260f945bd8ba119490a863a8874f0ea633e402483990b6e0e5c1c98029004e0074105811d16f60a844ed47d5845238923e3c5d326c51de63a8874f0ea633e42db85a907260e1426782d119d606cc36c80eb1bd11dde2a78b4f0eca1c8a171c7510e9e1fd41718cea8eeb127c362477183420ba4273810b196e1b9a3b7c54f065e1c8c0ab8765917e145643a87c089b31d543a985d70c110c0e3fa8ceb13b60b8e0748de8814f029c5418a4f025227ea053c0a715c60494637417f9c121a24700417d872e0e342e985cf048903ee07d830b060e39da088c1291c2503fe3bb87ca81f7384c1848df281ef4ddc34b40d180921d4c3a78c770bce2d0a053c12702462c3a050c30b0439013e2ed867a8097391476082c11ccd0126025801d0e9e1d4c3aa8cf5071a029c2d8839900922a1c0b480bf01a2275c0d0804b005a1d142738cbb0b6e16a41c983850036006416a84d1263d012e3a7875500922a1c1c680a70b620e640b480d100961d3c3aa89d70b760e5c1cc80a7017a258407d802716ea298c0188eaa80971d543a7838d014e16c41cc8049150e05a402585bb1512109a025c74f0eaa0e6405385b1071a0124543861102d10126053874f0eaa16ec1cc839707260e341c2804901c6013c05e93ab12c2275c025806700b2342c08386111a99012e2dd80a7009616c4211404f80961d3c3aa80a70b7600b407b8cdd009e4f6c181409d80360b52027c5bb072e0e64053874f0eaa067c3a88cf70a9e0cbc01680f719ba03fc027815900b20272027c7c10eea22fc3dd876f114a1d3c3aa802d01ee337402789d70ea233dc2a7832f0ea633d427382e90e8a30a4371404f81fe012c02480e30ea21d3c3aa8cf7065e153c0cf80a70ea633d43a285bb0b6e16c41cc839707260e3408d80d5017e305c0ab87bd0f821dc43ba8807117e013c39181ad0c42091405040ff8096012407187550e9e16dc2d885a907320e4c1c28121032a2c4c0928ced0a7204444eb8d03023503de025804901c61d443a7875519ee0cbc2a7875319ea1d142db85b10b520e641c9838509be03fc090819516260494676853d0a721bbc244871f11761dc442d84a3017e030c07b40ff8e9e1d4c3aa8cf50ea233dc025804901c60cbc2a780a70b7616dc2d8839907260b8c4eb811b08461842025c04901c61d443a7875519ee0cbc2a7875319ea16dc1cc83930096048407f802d02fa337417189d702fe046a171c4df033e0ba4061810f1672055a0bfc74f0ea61d5467a817d19ba137c3a88cf701fe012c090832f0a9e067c0a28745017e055c06d87bb008601143b78b7501a6229417386e682fb012c3aa874f02fe33b429881210ea233dc197854f033e029c3a285bb0b6e16c40be84ae81ff1d3c3aa8397070a0e341c9804901c64eac4eb85bb0732029c05e8961009605fc67685310b6e16a417184d900622dd407d84cd01fe33a40738b1289b31d3c3aa85bb072e0e6405380bd12c2012407185b71a163aac02c93eb06050b8e3a78755072e0e141c6839301c64eac4eb85bb0732029c05e89610b6e16a464f8a63006603ec69884cd19be349a0bfc04901c61d3c3aa85b70b520e641c2817f0ac6159c2b08ccf162633a40cc844d09a105fe3a8874f0eaa33dc0bf8c750df60b8a0bfc17f09b103fe2d480e3070a0e640cc87550e9e2f8c011802101fd13661c6838506290da61c9838505a10b8e025812107d21d443a7875519ee0cbc2a787450a2a21943bc88b50e3d05fe27e87510e9e05fa07bc11b13ad012e02480e30eaa1d443a785a907320e140ca8b13009633b409280f71c2605fe30e870e81ef1d443a7875519ee0e341c286ef0df634e2025c04901c61d443a7875519ee0cbc2a7819f014e1d142dd85b70b620e641c9804b01ee275c08d817d817e055c3e086110eea22fc671872281ef1d3c3aa875319ea139c025875119ee0cbc2a7819f0222337406181570f7a37cc3b886b310b6128a025c74f0eaa0e142d4804901c60e640ca8b13024631d407b804a82231d3c3aa83850b5201240718399032a2c4c2db80e719d2124c26740f7871a0e1430e831880971d3c3aa83850b52) (ReplayFast.packedGroup 6 0x8c2e2874f0ea21c443878a83184a0e5c1c282610eaa16ec2d48393071a0b3c189853508ae007c57981b318622e0c5dd932d1d453096725940312952e8621482470d012a0e2ed85d50e9e17143a8870f0e220e4c1c68385059e0c4c2998a8307be26ec59a801f15e72e846e98af3058638da60bc5c5149e362ca018c159b361acc6c74c0d81a61d543a98a890dea2cfc63885eb18ad2a263aa87530ea22a22603ceb1097237a25b6cb6b0fe6324a069c7530e9e01240698b6d0bd2328a591c7550ea62c8a5ecc5e70bd22f62592cc03164a17ac5eb4be38a6212723f4c7e91d812f4e1fa864896472fec59185e717f12f3e25e8bc0978b1f2c3aa874f18c619646324bc1876620c6000883111661d6a531c38507260b3c2e285c10eaa1d443a78bd1179e2f2c5db86f317920fd43248bc50c46298a5dfc6ad1cdd2ebe3aa87530e9e2f1c5e88bcd17962edc36b86571da52cd63aa8753166a312c61285e7184d2e8657982c1058a375a59ac7550ea62ccc59a85e516592e766208b310bce310a5c1c5b70b520e4c1c2801f09a20b543084b8197961bd46024b799cce0c245e34b5d96b62d742f28b4496db1d4c3a780d316f12d563958660969f12f41618c2e8c231d4c3a786108fd33af46f08e670e561fa25a1ccc90cb2330a308c61116861b5c36a8bbe96871d3c3a9861103661b645ff48899166222259cd34b03a92c562f28b6c949f293c55bcedb0d5a39da544ccf316e617ac64e4a838b7616dc00b83e494c7391c76582c11cd5293e35486b11ce5275e38086fb0115259637f86f90115258e76484311d0d258620183f0929b1bc4636494b9d5a1aac76949278cae24b403e8ab6916f2e0c32b8b80912f2e2c50780591241219e6ae822b1c8d21463a78ba70b760fa42d884250eaa2e745d18b810cb2201a41fc40d04562002412c3cf074920666b9822b1d91201e6b9840d1d9120069b4821c8feb002c03147cb8cba196c02447c59c120c2c76b47c3924e253404089048f833a943548ea28f7f01f403f8ab48f77019c3aa8751194e195c5ce862519511ee62e285bb0b521e5c2ed84588f5f2f4c644865919051e6e556893c8f3305b43c5c08700024c4c3c547978eaa1d3c1cb83850d0219ec2ee825e8f23067c06182e5021d1af635e85c68ef31d3413d85e90d2d1dc632f83ef1092223a34ac5790e85194e2bf84ca8c232f049878bfa823b010c08e4511890e0a4405d44eb88fe154c2df44d98e9a1a5223cc2730d2505a60d38168878b0cbc39043038b0e0d943a142e389d615f423c85be859b184c34242a18b4231440c241918302144c43387ca8307068c02c854d02b505f60cf832b00ae056a0bdc5a1182a042a0bcd40103a5055617381f2826b1e6c411883e81ab227404dc8750f31022e3a8874f0ea633e4024874501aa04d42f1940f13b6068417484e70dce229c4548795112e026c029808b0082259413e84750d2a02bc32a8033006232945bd815519a605e40be41558b7616a41dc845e80831d543a983990b760e5c05d8041007e183a045c09b00a61d443a7875319f20354a0789db05d204d42f1874509ce1b9c45388a9112e1e540d0804900f205444b2808b011a3034669827308ce196c34a415184fa11d4055409b8ea21d3c3a98cf901aa503c4ed82e9026a178c3a284e70dce229c4548795034201241cc85b70b620e340b48a8b0136259413e847502aa054403c8023015602b402c8033197a4fac652415180921d3c3a8809b12ca09f43a2875319f20354a0789db05d204d42f184e70dce229c454889708ea1a5432a85bb0b520e5c1c2815102f6009c012845f04ce20920bec65b181905ee0bd80991af6041c6bf417b9a9a041c6a841518e9e1d4404d896502aa012423a838d01aa16c41cc816915161d4c67c940f13b60ba409a85e30e8a139c37388ad10ea1ebc45388a910de06842d483851a1e342c689810d02a2038c2d0819902f62c520aac04904fa1d143a8874f0ea633e406a940f13b60ba409a85e309ce1b9c45388a9112e11d434a86550f2a06841cc85bb0b520e5c1c2802d003a006c00c8017015a066422f8267162a334c0408c0c81370e642dd8397013602f209ac0d507321d443a7875319f201242d48393070a503c4ed81350036006400b8199162a055465285e51bc203941668c5282ab04d400e81538b7616dc1f041358e9e1d4406a940f13b61d443a783990b7616dc1cb83e716aa32944b28691004602ea06ac0d50ea21d3c1cc85bb072e0e4c3e381350052008c00e82090176259415085cb09b104d609a87510e9e1d4c67c80490b7616dc1c9838502a6172c1f08ca50d22179400d8de11c8a399c16682bf18a5054e09a931b02a504d606a87510e9e1f1c1cc85bb072e007c00c80270176259409a87f482a716a42db815309961d443a78393070a060a0a9c7510e9e0e642d4838502a903563a9875102a605f406a86c483071de41688b1518a62f8c18140d582a605f430887510e9e1d4c67c83990b7616c41cb84a9084e18dc36385c701aa276c0c88183003e006405c81351295060e3a8874f0b6e16a42668369030506463a8874f0052009c97c83c503070b8c6294155804e008c3bc81991629054e308815308361d3c3a8806b12ca01b45458053017e0e5c1c6818307d2012423a81a30ea21d3c3a98cf90b6e)) (q (ReplayFast.packedGroup 6 0x2f8c07d47e997f603423f0c38507260b3c3a985b70b522bcc26881b318321b5460f46e5837a1b1a0efc7530e9e077c66881b283bf1b543708c3281a32a0c03c85bb0b520e5c1c6838501a217642ee85df08be09943ec831503be2d0c15e86e516f23b120efc0d10bba176454181df01a2177c2d485bb150601e42ee845f009a17143f089bb16862b2415c47e1871a0e143ec831501a2177c2d485bb150601e42ee845f01f62f145df41df84a23af2068c04d150601e41cb8393070a097c06887d90096176c2eb87e91912077a3ecc04d0b8a1d443a7838d070a1c4438785330625012e541804b191216a42dd807908be0e5c1c2825f009a17143a8874f07260e3418a87d913762b245f78bed178e1bd44538eda8fb30e341c283151506012c64485a90b7601e422f839704be1d543a9874f01f62f1c5e58bcd17a21b943ec86570dae2c92025c397070a2a0c03c825f0eaa1d3c1c985d50d020eec7228c7f1d06012c1678429167212c430847d99506322459381d502a71f6445987ed02a63a4c21c8ed682a7054c3e2830b087237da0a9cc89043d03461cb8385150601e412f804d0b8a0e4c1c680d10776322415e8153076e393c1678e7328060c5458a8eda82a70e5c1c28a8300f2097c06883bb19120af42f1815287770e5c1c28a8300f2097c3aa874f0d021ee47278e73194a1f841268edb0612298a068c397070a2a0c03c825f07260b3c06885db19120af41dd861081a3178c5418079009a16dc2d485e10f7232943f080d101f62f8c29884d10202050a068ca8300f2178c2f087b90fc232941c28393059e0e5c12f875301a22db45fc82bd166a2cfc5ae86d7181a17a462c4b6d81a20e141c982cf0ea616dc2d48af309a2307c36a8b9c96bb09347294b438bbe17642dd85b700360f9215cc75505722d0c2f585e719052d0e3aa8753199617a464246d18da21fca592c5d51da52c7e0f681d2914f0b3c45349bb8a621002453cbbb0ea61d3c5f786d717d51f8602685c50f2f1d443a7852f0e1d1d1600a83a88da31b8459a404d950601e42e287510e9e0e5c1c2804d0bb6177c13387970962322436881e50e8a18447278eb103a21f6445987ed26ae0bec3888ca28e8b01342ef92f88da32a0c02685df0bb632243cb8079070a0e5c13385d70b8a0e4c3a287e112961b4476089bb086a3a8c20088a71db60b3c6528e73162b0c245d7494b8ea61d3c7228e4f13762c544a549bb8eaa1d4c58f8beb0bce2fa2368c7e10e8a2a0c02685df0bb632243cb8079070a0e5c13387530e9e26ec58a86d118152c563aa87530daa195c60149bb8ea61d3c5f786d517d5252e0248c0b0bce2caa3f0c745150601342ef85db19121e5c2588079070a0e5c13385d70b8a1d443a78429076e0af47228ec10c220adc0ea87e10fb2205445988910fda19849ab872b05f6303a3cbc04d0bbe0e5c2eb83930f2e24d600e8210914f14d46e54797950601342ef85db191201e41c2839704ce175c45383bb0f2d229e54180790bbe0e141cb85db04ce175c1c98b2303bf077c7604797857a26ea3a2c04d0bb6252a0efc2cf0c21013602681df004a301a0efc397009a17741c28a8300f209942db85a9099616ec22f87450f2e077c4a587cb0872184474747978b5216ec5418079009a177422f85b709960e5c1c282650e8a176437283e10fe51d162ee85d90eaa1d4c3a78cc3199233145a18ed31d7a1b5c2f38c2f03be2d62372ce8308723af225acc25199112ce58a8ed28733196476942bd8ea62c9215cc7550ea62d72026ca8300f21d4c3a787450b7616dc2d4839707260e1426582cf009a178422f82670bc632243088e8f1c9e39cc7588ed308722f9c5dd8bef17d612cc25a82b9057a328c37286ef114e1cc445488c8809b0e141c982cf0b6e16a42658a8300f217143a8874f072e097c3dc8797194a1c440268b6d185609343088a63061239ca026ca8300f20e5c1c2825f0baa0e4c16785b70b52132c5ec8c7f194e08445fd838507260b3c03c87550ea60e642d48af30332310462189350bca01346114ca7870a0e4c16787f3173a2fe45794b9d8eaa1d4c5ce4ca58b8a1d443a7838d070a0c541898c6f8a6a1c3a5b6ce9316da3b6a615cc2b1c9d2fee1cb839326652fe62dd85b700320f925ecc5d50eaa1d3c30886811d1e393c760842917f12c9e71d84391c952b265648c6f1d152c965928bd9164e179458e4bf98eaa1d4c5fc8bfb0766179c9a24ca38d5e3b6a64ac7550ea22fa43128bec991309346e44c2b9c7612dc72147f38ea61fcc6154c7f849a391263ac3b318e34b7c3f64ac9886a10e473d4935926a01ec5644b6d896e3ae258ace8b096e3ab23f9c75316da1fcc58a4c6f88663a7a5dfcbbf1da530ae5b68c950bce2d223f4c38507260b3c2eb85db077613245798c2b166a1fa2632c88b1065318e3aa874f0f5d315e9af81d498a7305c419488b9146222a628d2d1104d312e31180669863143c1f94b258eaa1d4c5924c2b9ca63b146138b34985307543b3c0010ece1f7a613ce77057e37b260bc8a31116198260aced3097a3792603cc07182e3a3a603cc15180d2d0e3aa874f16862f9a612cc2f0dae331260bce7f0976376260ac4b7097a37725b6c75516d92a0e541874f0b8a1d44527870f0e220e341c283130a66008460a4b8389722f02541ca4f182e) (q (ReplayFast.packedGroup 6 0x2f464eb821c978f2f1c3aa874f17a2195c5e54c0b98163b129a2c02904114cce3b381d2a64b10d42188d92a64709441278d8a916f1d543a788b6919722644654c0b8e563b02601c7cb0eaa1d4c3a78c030cae302a74cc61526e139ee74c83cf1cf52e1e11d87c68def1bdc37e808a916f2e9c45b8b86974f1f2c3aa874f174619645d3531f8c2e106c1fe4c63857a1f2c15c4bdd8eaa1d3c63187cb17ae195c5ee43df80420f7a98ec3cf074a4c6ea1883aea63317442e353139a7e3af40f68e4aa61f4c3c69a81eb1a414c3e0f481ef1c894c1e2e78648a5f7184c33d52f9917e1c8a970c1a310da21ac3b987ab015a0dcc087416382c6059c19c80dca5ab0cf412152c989e213a41e352518a66126a7a3c831075d3cfe21883ee9bc337846ef839a9daf1c7c75cc59727ad3ac620483a907e23ab624f84fd09353aae977821c9d3f051c0328e938f061d7a73fc07f015939de24f84989cdf17542e34e678962395e299849c98ff088463f412d8ec61edc0964d67866e09fc1cd4d659ace35941cd4e43a5de086a71bc4810d4d380600092f725c537ee14586a29bef4f243734df3a6e6144a6f6c16b01e537a61e88f3e9bbb4ef43994dd987ae301a6ebc84507e1374e17782109b93004c6cdcca717cd365e1028d8f855204ca6bfc22b00c5333e667884a9af700247a34d738eda22426b5c0290046416a6aec3a91a9b127c24d4d4380121d7a69cd3190ec534c600480131e1d349e97481b69a271c54388835f0d290b5e1e88c0685a70b5c1bf82d29a17004c85e496189fa2582682c129010d06462b381909a07127c67ccca7075133d616282c1205533ce27e84b1093933c628c85250b7d33b6059806e96f30574454813d01b6037c1878311034a2de2674cca70749338e002876299bf12043514cd38d1217b20afc13d034e057c2df415382a61fc23c3c7871059334616281d4999f1db410d4bcd83d22f32662c2510435330e0038768997b13f41f94cbb849a075265bd2d5043532be99d821a994f4bdc0004ca580161da2651c22903753216126821a964b0bec5924939856624e263fc1e5038931be1eb8f3a98b310cc98383ee81e3041c00280f10f461d8a620c0050ed5309e1878c2698670aa40fb8132985f120c05d4c2786220e6a612c4fb01b9307e15681c898330bec10e48a5914a303e2cb871e981b00143b44c07881200241d24bfb84522f625fcc29d0d952fae0048f2497cf102425092fa97b307bc5e6c007036d2ebe13992da973b091c10d4b7985e20e6a5b6c6190bb64dc2493c87311992316115840d0c5d22e62199383076122ce3ad88b1a5be0ec2454c15d0281228e21983b291431a4c44dc89910d906460ce8190911b19744934777833e1dda441c749284116560cf85948fb319543ec43038e9e0c0a3b7c19f0edd21ee9f093d890f3012c9e74875833e4df2434c04b268d1e46270879088f31d3423c411d85ea04721e2c749078920f63a68cae8dcf1d2c3734159833e05620abc19f02ad056e0cf815a8e631d1c39847338e8e1cca397c7470e5d1b8e3a586e28e3b1d2438e40af834602ba055c1a301551a5e3a68696821f0684087410b8342042a084c1a1021104360d0810c8e3f1d2438f47238e921c8a38dc7490e351c863a487208d271d34349481590ea20f23e4c8750f911dae40a876a8f4b20543d24787902a1e1a3bfc8150efd1e16434878490a7226c429484d913621323fcc89b0ff1216e454885a907722a441d480b9152202a408c8b91021219646288648f6f22343db47a1911a1e8243bc8a311051e0e451878290e322cc43d477d91661df2437c8b110f11ad645086b48b4321dc2d0486d90e21682435c86f0b41207e43685a0903b21ac2d0437b903e0dea3abc81d06f500063ab80008ed71dac000475b8eb600023bcc75500961d3c33d4181833a0602056c1a3015906160ce81848da31874368447188e21de234ac74f0d2905460d1815096bb1d34a16475d80961d725a1c4f127d52cfe23f93da966b1f2c9b040bd835602f205dc1ab017505960d38164817306ac05c4163834e058a0b3c1a702cd06660d28198832b06940ca46a58eaa1a92351c7550d45047e0d4811e823306a408c411b8352046a3a1c74f0e851bb63a986ec832706940c94197834a065a3a0c74f0e811cfe3a7873e8e7b1d3c39e47278ea21c9a288c1ab0a212c9e19e93c08fcb22a43f24b258e321c52410c37b0b424f344104817902e0dea411c37b10462082058c0b100e5118622d846124ca1acc95b44618d5e1ac4927445b8d561ab4354925084d311842d3845a84c7098c1c08268962b127c3c74a838d5a395a0efc5a90b76117c7698da71592077a531c1df0f9618423fec8c50ff9229e96f87ce896b0a7436441df83be1d4c3a784b48fd336ac25e8d7e8fb32b242188d968ec71d8c00047b9a8660eba3c7c015074d1e363a8874f0e211b463a8874f18dd0eee2e585c686d320543c7415390d21e32068c4bd0765013636880d280970e5c1c980d10096175c2ef8934809703440f080d103ca013454180790b8a16ec2d48397071a0e1412f87d9062a012c2f187e907760da422f8c890f722b2459389bb02a607423dcc7510e9e2f1c5f78bed17761bd46138e5287771f6402585e30fd20e341c28315009a2a0c03c85b70b520eec3dc84d10fc2) (ReplayFast.packedGroup 6 0x2fb20d9c29d02ff057406f411198064d8408885c30f2e4ff2088c7c5057204443bc817f0cb21a242e985cb1c4a1fa410f417f8b861e5c0888779070a0e3418c93610e9e0e5c04586250fc22e4a088c17f0732170c3cb838d070a1f1418c811107ea06cc3e287798b861de20d9d3610eaa1d441cb838d18e6317431487e1172104460d985c30f2e0e141c687c50632012415c865507321d541cb844d04ca1e341288b811796044460041b3893a06cc2db85a909a105fe1cc81b30b520e144a38a5b02fe2a0c2e187970f8a1d543a88b11071a0e1418c8e130dea2b720bfc947057219543e285cb02fd296e4a382b90caa0e640d985a9070a0124045862300ce0fd452d8a838122066252dc0490116188c033862526c21d3c1cb838d15520904121806d0b9a04f40bf49478366170c3cb874f0b520e341c28121032a0c644a380fb15c5251e2e18797070a0e340908319036616a40ca82b90eaa251c07d8adc928f0e141c68121063216a40ca87510cb21a244a3830b0de22b824a3cec50b9a38c4719889784361fa600a92ee8f8b170c4a38a5a8f671a245d8478da6c2368c6d78dab0e56012434485cb1b3d0ae62e1894714b61e5c02587550e9e1e3433e87c505711e363d983990b86251c3cb9361072e0e343c685d304821fa422993f68fd316ec1cb8073003602ea3d9c399150613f42e1894714b610a40d98797071a0e143f4807906322a24225875d048e03ec1cb838d26c2090c2dd8079017216c40b38ab70f66381444b8d54956f0e5c1c693610486378c6a888978456225a544c397071a4d841218385063216a40ca8de51c1220640b687c515451fa62e1894714b60e640d9879726c216dc2d48397071a0e1418c824327ee114c2258d831b26368c6d78d4909a20c2c3f4822b17192a0e2e1894707fd296e29883fe928f0e641fa849d036616dc2d483c309a124860a9808690f31bcc57147e18ba609021ccc5c30f2e0e341c289bb062e0e642e189bb0ef31e5c07d4399870a170c3bc839707324eac3f043998b861de43cb93f685734d8476485d31c5608a400a8eaa8367170c3cb8397071a0e140d987791376009c18c839901f6007c13287e100323a2c9b08ec90b7616dc1f18d3f07a2002415c8ce88fc32f145e343998b861e5c0d989bb004e0e141c6831901f6007c2dd85b726c200641f185c30ef216a41cb838d070a065c13280bb073209040df85cd0d2200945ee931316750e6655188b716fa248403d8da68367170c3aa85bb004e06cc012878d10f106ce2e1879700961d543a785b70b520e4c1c683850042007c3c682d509a219f424e853106322bcc07d87e1036630741cc8bb69173094464a472f84a2333a347c5bb0b624d84210468d886617f69a783ee85731d543a8868c81a74d8473582b90bc64d843aa87510b7616dc2d880d308420f842fe868d8c4e18a464e45fd8eaa1d4463c862518f9034e2f185bb0b6e0f842fe875305721d4436380d315063a3a2fec2b90ea61d4436380d315064bcc3aa85bb0b521a343478c9d0de217f432a843108ae320a347c2b90ea61d4436380d326c20e5c1c686890bce1a3c5cc93c716991a3e54186f10bfb012c2e385fd1db51a369b087550ea61d441cb838d19362e5c650868d0d121a3c12186f10c46014c63d806d00d6296c4a3854f065e1c7c45a88bd11861dcc39780ab0ad622e2541d3610eaa1d4c3a885bb0b621b3c64d8ca10c46108463d40d3a6c21d3c1cb838d01a64f1c5cd42b980961d543a785bb0b520ae49e88a830c3219f433d8247085211645da8b771cb638fca0186b31d292a0e15c8c630b7616a422b8bbf25e62a24996843115052a269b087550ea6332c3448e6a85732a2415c8ab69807300c99a8e6298071aac73942b985723a8c9e98c6307924d8402587550ea616ec2d893ff08124f6421080671966171c32c85fd8c323b4a15ccc630792178c1cb839327fe4f6460182b90bfa034c36d83c30fe50ae62f18ea50571300e3aa874f0852300c340802300524f7e6448da6a7b3178c75282bca7a74d84735cecb0d5a39aa9e8ca89156d4f3e36787309c634d841cb8393071a0e1476782291c614f36607881e98c7179402486cf18c60f3c7474c63809617942e380490d9e2a241e48edb0c323b4c63185bb0b52008c22e4c638bc63a949ff8c629ce71acc7394ea5872e0e4c2fe4c7788123a922fec01d0bf92a2654480490de231da677c19f0656017c6774c778ea21d5454486ef071a0e144b2831518e52ec6378804895132a242f286ef0ea61d3c1c6838512ca1bc418a8c76951317945448bb1279e189c2dd85b126c21d443a993cca79f4d849fd53cd884232e25e8cbd117431d543a7821b17420fca5d8c7510ea62ec49b08397071a1b1c9e3c1bd04812dde3a8874f16ed4d669ac83eea78b07ac0e84b778e1e1c4427e82fb26b52a261e487530ea22a242f485e516ed024e0498458a78307e40e253bd874a4bdc3f54bb3802a2eca9dcd34d10fd333e66783eea75f0e5c1c293ab84ca4ea60108260a707232c349478d80961d543a78397070a098412f84530cf51b461c683850f1a1b44189537d83ca4bd29bbc397070a008c0148266a6eb07ac0e9537384a607429b1c61526bd4d86527861500964d7e2e785c68fdf1fbc10e4b818eaa1d445c053498b2e207a9a3c6571809))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa20eec04901a64bcc9b08ebb1712076620483ee82230e341cb93610082090411092f3009200a400d8021188e034c7418d9f1d7610cc08882470812333a088c04901a616ec2db83e50b5211643ae8ebd0d222f72020c04926c216ec2d480410222086401480d308b207740e28c4703b2367c75d875d159222e475e41dd8092086401480d3004a0444020804b0eaa1d4c2db85a90ef218240ee81d909a21d742dd85a908b20e6453181de84330444020804900961d543a9874f072e0e4c1c2825f043212c41ef84b30c121de4069802705aa0e64308804d0c520ee43404399a6c20e62259c04900961d543a9839707260824378820a87bf08642588111072e0e1412f804100924d843aa874f0b7616c41c981c50966009c00e80bb04220b541b384210d0201cc314861107bd12ce02481c5043204441cb838504be01049b085bb0b520e4c06984590eba18a4327821109663a1c6c98ac9192912ce024875500961d4c3038111072e0e1412f875d0c520864258861f185612cc3ec88688c9f0e5c1c9838d070a00641038de11d0612f4760421984320444020804900961d543a986c301a61a2c32787788de3011c30346c3872e0e1412f87550e9e009c00e878d0d161a3c314868107864efc3f9468f857a0ef45914629a6464f7a10cc111072e0e1412f804125e601249b0804b0eaa1d4c3a785bb0b620e4c0e28629003a02ec108860706ce0ef4210868100e6086440c8867049e2f7a314c049038a04441cb838504be4bcc9b080d30eba18a41038d9f1d763a0c64c8b8518b1187e2dd8397022202ec1c2825f0eba010402493610096171c24c849d0c3e2d0c29980731b96219a314c5bb0b6e01243aa804b0ea607141cb83930c520842088c04100920084011801701a60444345c04900961d543a9839707261de4104860887bf4d84765822b1ae9044601185bb002e16dc024875500961d4c1ef81c48083012402587550ea616ec2db8111038a0104011801707bf0f7c314c3e30c0d138e7258de507db30540bc82c51da50b9e0e88e4a8083012408881c525e64d843aa874f0b7616c41cb8393008200a49ff801d017608441b384210d0222dc0398da71912201c5bf41118092012c3aa875302220b9c0208d8700524ffc00e878d1c2e3474304824d1c4a07b458b42e78092012c3aa8753072e0e4c0108023002e034c10486091c490446024804b0eaa1d4c2dd85b7072e0e4c08880210046005c104860907ca4c3c3488b188223012402587550ea616ec2d48397070a0104014802727fe00743c68199017618249878a8d121e2c5c03d8d8b1a1e022e5e6800725d10106979804900961d543a9839707260e341c280d300821d74123825f03b24fe410d86091bc21fb46cf8e831d824b7c21980d0808316ec2d484590092034c9799361072e0e1404582651b4e3af4564804110a21a3c039409398da048c54040498b861d543a7804b009219f433d81110b7616a49ff809284ab0494552421988124d842058d6e811f08a42048bb2811716ec2d48397070a117413288b68093172c02483970726174c033c2130036082a024d3d3009210243144049977e0124045825527a61a2403382190ea61d4404782e7195232e41da8cad0daa172c76042e782221a3a047c04901162efc12a865904321d4c3a8808f26ee3022047c04902224d843a885bb0b62023c2108c7c811f2efc9e982550d12012404586590d16019c10c83ab0222138c0478815115a04449b087510b7616c42108b5305ce1b9a047d3610ea216ec2d885a907b210846548be116a611740478035129d09562dd81110ea21d5402493d326c216c42108cb513b2102437b4049a7a62efc2e580490d120952024c5cb0d861d3c3a885c30e1e13f431485bb022216c49b0842100ce4f4c2e9840900921d543a98cb316a20fb442092f70d9e3b0471785eb0f651b0e02485cb0b7604442d8936108424f4c2e98bbf0eaa1d4c60586f118ee38cc00a8cb316a21b0c2f583a48def04449784067977e04449b087550ea216ec2d884210f76019c37b865719691eee314840927a51bde5df93d30b7604442d8936108421bdc02485d30eaa1d4c65987bb0d9e38ba3ddc5bb022216c49b084210eaa0e5c1c6824104522e7a3d9c01507491b0e173882910ee18b437886cf065a06bc60986c31956151c26f871f28361b8a37bc657189518a608892f284334f4c2e9936102222efc2e187550ea21d3c2dd85b7072e0e3412086f70e1e1c4427e82fb0c521f2c3dd822904321fc442487b308120fc23ddce2108623872314c5d3071a0e5c9b08241022216ec2d4845727a61d543a885b10c522e946668627084232a2314c5d3071a0e5c9b08241022216ec2d4845727a62efc2d886290ba60e341cb9361048204442dd85a908ae2efc9d788b68def044437b87c08f67172c1f08b891cf61a245ca46f78ba60e341cb936104824f4c5df87550ea21bdc21894091c3a08a43d9808b0cae2eb23d9c11127a62efc2e587b317111bde2e9838d072e4d8412081110b7616a422b93d3177e16c437b8ba7166a18a631484210f751bde2e9838d072e4d8412081110b7616a422b93d30eaa1d4437b8e31174a2e8c3118cce8def1bdc4b2935a8f2f057403a478d872e0e4c00e93448ef34d843ea8eba87333b2c1148e2e8573022c3aa8751268e) (ReplayFast.packedGroup 6 0xe360d281a7071925ae0d281a7035225ac092897a982721cc45686e2981705440a3810a981329fc0918b0a9807048c2a78b0c930706940d381a91306048c4b94c018b7a0e5430086a6929b06940d3894d014d2fa605687730ead25362d9838b0dde1c9c5f086f312992f860d281a70e021bd41c946f3834a069c379838d871a2b82064c01301920ea2372c3630cee1d0a2aac5550dc92f7e11381b680c3067c0d180608cbf094432f4bdd8aaa059a5e8c73f0d861d0a0b4c06d02d102f614480bc97974cf410e4bc7866e0ad2490c921043d2f161ff84770801199e30a87250e2911ee333847b0d49201e0048806977f10d49ae4751893e037a308c4770c2212743a8849a976b186c2004bb183f6182a5d6c5bd0b6610845d24ba78d6637c25d2c1ab034e01c25d1c6b31ca92e860d581a5072a0e0c9d48094973f1aac6d44b9b8b7a16cc2e385c9084d2e666cc85311b01019e00e85b9035616f40d483e100ce01425cbce110d5238325cad353036d2e4e0f48bb297231be43174b8d9bea0f4468c4b8b8356069c0374b89835606940d3809507ea01c2033c391072a019a5c2c7ab25b52e06197871e96fb1abc6e64b798e1a2d4a5bbc77b00012d4e1c5838306292d460d581a903ca00c40288d0886cf030c0608366966b127c14e80e096470f5c1e78d24963308ec0e44b1787a2012a579ce3d058a376a571c5c91cdd2b262198bc0956f10e49954aa984fa11d426c4aa785d2139c0868aa39c4e02b2176c07b06a20612140c2ed0502075c1084a8d85d21b8a544d38f06b6065c263857b093908e611c823306392a0e11882370639298e204877094b711341fe4a4f8e4a1c424f2c5d90c15276630d845307f9275e23e89698aee117a4b2c41b047601ca4a5c94b12c7258c21a8439245d258e9218433246d253e1b28587032d252e83790650862419a4a3c1fb0b9a0bcc0e3490f8af21c2c39f467b8cf61a1414286a69173174432841698aba05a245bc55902d121a60e482ef0389219e10181c690a30f44919481983f607123bfc77f1059201e1e883a48e531ca438b47f3820e00ea3f4c60504251f8e297849c8fc310d41f947d9905221141f747d58aa6108a3e5c1fb0bb218323e2c1471a211f0625083a88f770f2402847a5862a04ea3c6c3cf0bda0ebc41b887c8ef317142e086510c961d7624086a48eab16040c9475381e60ecc3d288388ea313a43a7c57d07351bde1ad857b0272065236cd2d125be0ec436c81d28de30afc99946e5867a059213bc62504ed1b4627686ec8d871864348c5d50775166e2c885990b361bd41a48ed68d1f153c2cb937b0e420c2c0ac427784ee1a4a08fc4fb05f2047a08dc4fb0235198e31986630d4517ce35386a30e4e17cc30c83ba8d170cec2e386190e4d193e29783fe8c531a642ea861f06c619ea30fc5d50d3219fa308c5530aae126a2dfc07500e20a2405d45bb81be036c17893908b6f1a6432645b18c2a4e8a020c0411acd16a60208b7882bf01040af44eb808233c2271c041184d12ce02084ea85c70104171439b808216fa18ec04107350c6e18d837d06390fb665383a687bf4cfc97a43b98dc21982020c041149e1874368439988060e5e21483fc8727024c586438d824a29321c2d321036d0d9e3f183a685cf0d5439940ed8f4603b215ec57306aa208215cc9f101ca25c212ac9e501ce25a20efca6115e2048c62d41dd8a6604f2088cb8b1422048c55240fb84aa2842069c9df154e049c55140d180fa01ec667404d8616087a025c4bd058a05e2024ca9b16b201f448c404180921d543a7839707260e1408880d1004e4ffc00e8023008218a4340836707864efc10882d5009609346cf804d1b55012e722804d1c9d0106068801d27fe0444020822125e61d543a783970726086c3f8882b01a634840258e4504221a3c15e83b90d02252c725404ba6c2391c024804b0eaa1d4c30383c9180d034e024804b0b8e0104110821b01a200749ff8111071a0e5c9b082410b7616dc1c980d3042203ec1f382bc81f71fc469a8c0d282e371a069c0410442086c3f692d10092012c3aa875303bd034608880410092034c0ee801f01a2091c07d41df8c1207940e840fb8442086c3f692d1072e0e4c1c6838501f639146f081d5058a3b0207dc38d072e4d84120804900961d543a9875105cd03460ee801f0092034c088838d072e4d8402082410442012c3aa87530ea21d3c15c81df0cfa1a0430c809101f620cc0688e8305cf1b9430440d18092012c3aa875301a2181c10cc3c9075d03461cb8393071a0e146f080d11d8103ee020822125e64b74422821d17420bec27e814301f5077e15c92f30092034c10c804b0eaa1d4c3a8874f0b7616a422b81df19323244304860703ca0f2417383af10664b74422821d07e60bec27e89d70e26394a173d2cd049e0fb20efc7550ea2077c5f642b98092034c979804b0eaa1d4c3a784290d022e24304860703ca0f2415c8e3b19224d9215cc43109c508669b087550e9e3aec743821908521a044b1421980921d5402587530c0e0f249b08e470e9e21a41d7940b106619f430c92dd108a2f4476741dd8222010411092f300924d8402587550ea616ec2d48397070a097c22c875d0c52086c3f687f125be4b4442481dd0c12181c0f283c905ce0ae499281df075e3a1a0efcccf0c46)) (q (ReplayFast.packedGroup 6 0x55463584e705d209140d38a47035624ec0d28adb03360e2c1ca827d08ea05c40858327065605240a68c11171e3aa401893c7167905c60d489af035624ec0d28adb034e0d540b9816f06a20d340538aa71792306c60e802d00620a0459e410b82e211d413e882106f6052c0a7809b196205440b6810a82e309f40bb817502e20dec04d8cb11815055612280a9035226bc0d381ab1276069456d894d1502055417282e1167a30446008acb18d2029c23a8573035226bc0d38a47034a2b6c0cd86bb0d72319c049854909c24f32122c0a9034a2b6c4a681a70b7a0e543a687470e92341c63480a701261c0c35186a70cca0eea0aac0a916162a040aa81a9135e069c52381ab1276069456d894d03360dec9eb8cb10b2e1ff459e80310f22091463347fd81522c2c5408155035624ec4a68c010ffa11d46344b0b834a2b6c0d3835502b52a060d380a9148e069456d8327065e304435c80928ffb06a44d781a7148e069456d819b06f64f5c6588597048a319c2a484e1018620840b8810a8b3332c404d84e514fd091635b80930a9e1c7a0aac1ab127609e413e8b3d180231a2054c94d035606940cd89830152048c191890d02aa16642c884e109ca139c57e8ae91616091417e87e7104609e413e8a9d15022c223f3c1a505c21aec55e42fd834a230435b8b84848b06940d3834902b72b2c0534155834a02a409181ab121a0c8c4c1894d034e056c54e803104f20b9417e80a717d22c2423a8acb1616179c0aa80af1bee1e520aac2e504f200c40d281a707160e540298057028e034c08782450f5a06b43f3815487470b9413c803106f61ff404d83a297d306ac0d2890d033616f41ca86a30cd6145457b8095156a11a43df834519fa2fa217ec98305ca06ac0d28123121a09e40188323033616f41ca874706921ff4411837b028e233c04d80af0b1a11d43998b090caa1a8a0adc1a50152048c4c1894d05fa056c17482e116162af46008b090e5b06940d381231596029c0d5890d08ea0c8c2dc839103361ae43768c03161a1c4c2f18ed90e3e22f445f889910e61cb45544acb8b7216ac1c8838306872f44376415b8152048c0d281a702b60d141a18349156a2b2c053866383ae198c49386730b560e0c38a873e924f0e541c182608cc716ac1c585b307061c9c3818c1d18c61d0a28ac5bd072a19b4351415b8152048c17e81ab034a24344a6819b034e0e2c2de85b3072a056c13a827104fa034c55a8b090cc61a8c54086550cde19b45748af7014e1c5c239856f0e4e1ccc601892682b702a409181a502b62af44c181ab121a066c17e832325b61eac1bd809b14fe145441188c1188e1b040c18afc82b7066c054812305fa0c8c96d87ab130603040ad810e8307030c087818318b700bc6744c4781520c8c091894d034a300c5c2c71f16192a062de83950c061a9a53fc03308e61fa608783a3828e02ba17ec1a50e9a1d2c5848c011615056e0d280a9024606ac4868983071616f42d9839500662ba40ad874d0e922c242f98b0c82b702a40d28123130606ac486802f0ed620b401980c10646066c0d3837b0a2a060c0ef815b07450a9630e85c682b716f42d9854902b6014c21340a993060e440d581a50336069c1ca81a913e623d41a380a915020bf435c86b714560384537831f05c2031c2708cff0ffa28246008a7d04fa4b6c3d593a7021e0a940168033035a1fa452b47fd806209e45c2810e85fb16cc1c581a701522a0439381a513e60d1c4c185bd072a29fc17484e7188e1a9c53e8c5b0e061ff4190831f05fa28545158c731412179c7324c7387160e549e347fd834e06ac47a847504fa139c174874b0336208c40b837b115e26f43fe809b0dce2a342f285e714ae31cc0d381ab11ea06944f985b90b7a15c42b6817514d229d405683b5005a0f92639c5ab07061d0c32a81a7141206ac47a827d034a27cc1c886d3146e318c51182ed00f6095c07181cb05a9318e1c883950cee075c9b8820a98b7069c0d588f5072a16f40548a81130629fc17484e7188e1a9c53e827d0e9606944f98347129a066c053857305fe208c46793ce988f069c53f874b0b660e2c39381a513e60d1c0d588f5033616f41ca85e30d86172c37386a3115e29f413e882306420c7c50a8a2b183a1c5c2e293c70c1130762d5838317a102a60d281a713e60d1c0d588f5130616f438c8325183a29fc17484e7188e1c4c62d85e3015209d4138827d142a288c53e866d1bf502a627382e90e92066c0544c5b8e320ba42738c470e261d240d381ab11ea16ac0cd85bd072a0e0c3538a7d04fa11d44118c5b26f2317632a874298b7230438c8713129a1c740d383950b7a1a9c53e85e514ae069431181df0b7216ac2de85b307061d0c21083e108962ed2623c749034e06ac47a81a513e625342d5819b0b7a0e541c18ecd0e7e029c2b98c470bc61a9c53e827d0d123772623c1a70e9206ac47a819b188e29f413e80a8988f06940d389f30ae616f41ca86a30caa1ccc6fb88c8983b1c644c185b9072230743898c470dd9312e35d8a6e988f25340d381ab11ea06944f98c2b1a8a00cc0188a570c0a2822615c017003236b40b68dea984f01440188d44983b1c642d583830e861cfc30c8714929b16ac1c186ef0e7e2532609c19b182530560d581a5120209f456e4a4b834a069c56f81251495) (q (ReplayFast.packedGroup 6 0x1ae436086bf13ee27bc2e382e909ce14fc3818873014e0d2417f837a82a316cc1c58727008e069c04980a9025206ac0d2812711ca05544fa827d0e9a06a44b3894d033616f41ca838313c60c7c1708173014e1c5c1a4861d06f6208c04d88cf0e6619644f0826500f205440298425048627ac02d80d2808f024c0d381a50b560e0c2b280a70e86069c04980a9024e04a40d2856313da159405385b30cea011c192831f13f2278c0adc6bf0d15011e05480930252049c0d281a70aca029c2b189ed0cf227841a286550352259c2b089f1159627dc17481ab11ca05544fa847504fa16e40cd85bd26f2178c2f285e713d227741da804707c9055604980a9024e04a40d281a70b7a0e5435181550aca158c053866b13d9055604980a90252049c0ad8155034a069c2de83950d461a9c0bb89f9064a150c3a4894d03364f320adc1a50352069c4b384e509ce27a40b789f682ab02a40d280930252049c0d385bd072a1a8c353817713f20c943a48655035623940d48967129a066c2c6846908e627b44f4815b0cde05bc05389e113ee0d2413882e91bb902a6049894d035606940cd81a7071616f42d9839512d602a44f38901048a055452582e902e2163423a846908e62b7456a8ad10d46056c33785f30caa029c555838d06a609c41978ddc82e30694054809312d6069c4f381551496139c1228545033605c405385650a2b21cc45681838d9e2a320b8c5ab07061d0c122809312d6055452584e7034a069c05489e70a8a066c0c18873115a0ba42de839502e21a9c2f186e682e306940548245012625ac0aa8a4b09ce069c4f385450336060c2d087b10d060ba40d589010b7216f460a817114fe2b441408343805a0f9a140c7b10d061fa20c1c09302aa292c0d281a7015225341c585b3072a1584283856315b22b540ad8add030605cc338867506860a043938ecd1d860e3431285e701a6171c54981bf04810d0e0d283b508962b442f28e96850316e42d584cb0e2a1af424d41838b560e0c3a181718bc602a40d2809312d6055452584e705d2069c4f38545129a05dc1c6832f0501056e2de83950cd61a8a0aac245034a02a404981a702e2060c0aa856502b509160d280a9034e16f41ca874d0e8e2b740538c1d0d4d060e0d280a9034e024c4b585b9072213945688acb014e060c376816f182a069456e8171035624041ca83830bc61814549803105ca02bc3ca809b0fca22740f884d90396195432c82611555060e0d281ab1202069c4f385bd0b66014c02c842715a505be2de839502dd05c60d281ab120216f41ca847508e62b74568816f8bfe1a9a0aac093034a069c05489e70a8a06ac480896b033616f41ca8873103e168445f937b0d061ec40aa8add0d4e30042ff8a9315a209e41728a7e82ab024c0d281a70152279c2a281ab120225ac4a6827d034a06ac48081a713ce2e0457086b70d722b5c55c82e1064e29fc0c140a9812625ac0d581a50336069c1c585b3035204942b388eb02aa029c3a3816f149211d405487270e2e18740b88a4b0d6e1ae45228a2901c214fc27080c7103e370442c850b094505c62d9838b01521c9c0aa87170c3a069c04981250b7a09140d38093024a05bc52481a502aa029c3678170848b15042108a40815302a40d581a701260494475816f149211d40d28155014e1d1c2b3896b129a066c1c687130a863b3476a86891d86091452582e909ce2b3a122c1ab034e23ac6158d45006600c451f860513fd02a60d581a701260494475816f149211d40d28155014e1d1c054856712d625340cd838b0b66195439988cd04ae1c9c1c6854310e6139c1228a4a84af186438b4245918e165c466819b034e150c38f88730652138451486bb148905be0d281a702aa029c05481ab01260494475856712d625342de839503521a8c35386550bc605dc399871311924f240b78a4b180217fc61389fe82df0ba427386e682ab06ac0d38093024a23ac4a681a50b7a0e540aa8a490d461a9c28a866b1432025403d86c31b59055605480930b7216ac1c8838302aa05cc0b78343149505be32a81ab034e04944758a1900f611d413e874d0ace25ac0cd84e702de21cc40e85a10ffe22744de868304ae136417680ad0bce03940e9802f0ecd05be0d385b9035606941c585bd0b66150c526872702ee1c0c0b785db0cea02546ce85e507c228fa0b9c5ab07061d0a0aac0930b560e0c0aa874282e3024c4b584e705d206ac0d3812511d611d43a68567182505560d581a7024a23ac2b3896b0caa19cc33b8679148601f40b781551596292a0aac4e702a905be0d385430a7e293435e8a4482ab06ac0d388eb08ea09f43a685b9033616f4439881d0b4222749b6868309b2110405685e30bca0eac01683e5147d02a60d581a701260494475896b034a0dac1aa817302de0d441a680a7143228b428a8acb1492292c23a8aa70062198c4ff4093834a069c0548adb02e231a4049835506a2029c28a8bc88127069c0548a47034a2b6c2de839502e231a435186a702ee024c197854f0caa06a44d7815518d6139c1748245035624ec4a6819b0ffa029c2b98733119a233c439882308d209c4630866f17911ff62de83950d4606ac49d81a515b6066c28a866b17923184138857108d22082173c57305cd0a0645286e682ef0e2c2d986c30e4d05c60d480a9135e) (ReplayFast.packedGroup 6 0x260c02386210b72066c0d385bd0eae208c9eb837b0ff2213444c88c126f632c42cc8ae902920e8c0a780931042300c2a6814b03be043c31d802d0cfa0f9c2f180f6812704fc0858123034a2a7457481ab121a0c8c02386210b7a0e542c483270d2619f430186a502fa0e4c39080930cd619b43df8af682fb06ac0d2813f0216048c48683231306011c31081a70c7a034c02b822f02fa00541b343278b1201e40d2813f0216048c0d5890d008e18842d581a70b7a0e0c32a843b15ee117422f83e90c2e0ed41db8b030ad6029c3a087150be62bc402c8410829f066c085832327ae052441188c10eae22643b981ab034a04fc091890d008e18842d581a70706053c055858900ae016406981df0c8e18fc1c9867d0e42091437780930caa1d020a4c1ab034a04fc0858123121a0c8c0238621034e11bc23a81df0cfa18ec31f839301a6015c347410b827e011c0d581a50336069c2de839503522b6c4d7893b02920c9c33986250e96139c2e7866702e2029c1aa810b18d21b9c2f186a50c261cbc630847b0b8d1cbe0cd813f034a2b6c0d5893b035226bc33986250e96139c1938149034e011c3338171014e0d540858c690ae61884234807d029e09d45c7863d0726153c43992f8829f1d5c4108773029e02aa381c54f0e451b9e3a5862111061b9c63688af0c7a208c13a8b8e8ce704fc5858327029206ac49d81a9135e069456d80470c42066c0d3866702e2029c3a3867318d209f408588230b2213844608c670e461adc6364673834a069c09f80470cce05c433980a6864f05240d5893b035226bc0d28adb027e011c310819b034e0dd417482e10c4a304456580a70ae61ae435d839318ce153c27080c30e461ddc45f805700b221cc5c781df08ea18fc6344149827e011c1b78371065605341938149065e2e3c6088c6d0c7a31a438181ab127611d40d489af1d5213842738c670d761892381cb8f008e18d460881ab127606a44d78391072a00b40188033167a315435fc1bd0bf6084a35ec72308de4d2207bc27d08ea03da338c1a7035623d4523813f008e09d413e8a150c7a19f2286c63b0de505ce23a889b16b902960d281a7027e011c33386bd018e04940b880a70aca1d1c0d589010a8a25ac0cd81a90d6e1ae40708ad71572138406182e10149031e09f86bd12d6011c3338621035606940cd81a7035223ac4f381710ace029c3a386710d6e1ae40708a45145214fc27082e1018e02966e6850f0a1a3704251861702e6218442c8d4b0f62207c052810e8ce306940d389e706aa159c0d588eb12d616e41c881a9071a1bcc2a1871b116a22f446188990e66195437685e316ba292430085ff0ce227fa35ec0470cce04fc31085b9072206ac0d281a70352049c09488e512ce05c405387010aca0d2435e89f9064a1c7445a88bd1186226439986550dda178c5ae89f50c0217fc33889dc8d7b06940d481a712ce1adc35c80e113de278c345c0c71b9919f60d281a714fa048c5844663834a069c09f85ab07061cfc05385b907221bb44c18047035606a434c86010bfe014433b8663006200dc4a14677834a069c5048123153919ce2dc83910dda06ac49d81a9135e011c34c86010bfe2cf4338c0510062198e6a28d410e5634ea320c61326bd189609f862518d50e4e09f81a5034e0e4a312c1a5034e3022311c13f034a069c60d8abf024a28b2302c0470c2a1c5438b85ab070617cc2ee87428be71854320459b8c2a2b8a09fc0470cce06940d3813f172d136e30986990baa19f2212c61315c50d0e2298bb484ef0e541c1825f0bba099212bc5bd072a0e0c33486a50bb20982122c27d0d2505e613e8475114105de30b817388360ffa0b8c5ab07061cfa0b7c2070389011e0d281a7027e011c0a8415b886605561268cce82a338343568df0815310d4397409381261bec37a8b0e812721e456d4047834a069c1c585b3129a024c0548129024e011c0a8865502aa029c12b83490e4e1ccc4fc88c70a860c94607415582a2195402381a7012602a409481ab034a049c472815513ea11d43a6819b071616cc0b7817102b62aa444e88730a8614fc4fc89ef0e4e1c0c35e415b812602a4094812702a2011c0d381a502aa27d42f18171034e06940d489670b7216ac1c883830e7e1bb430c89f705d217944f4817302b6150c29f89f90d7a27ba0adc17102de19540d381ab034a239423a827d0e9a06a44b3819b0b6621ac43687ab0ee6226408780af0d26002c3af878302ee27e40ad86bd13c6031c4f7417784ee188c03241738b7216f41a14171834e06ac0d288e508ea09f40d489670b720e442ea85db0bba19dc33a86ed13c202544f689f700fe36a46c88d9d1b1217942f386d900961d6c0178aa682a316ac1c1874302a2171402381a7012602a409481ab034a049c472815513ea11d413e874d0352259c4a6819b071616cc053871706921c9c7668ed513f21a242a183250e3e3b0c45f88c10bb2175c43988231ca23a4426d84e505ca0b6c0bc416f834e06940d4896709ce2b2c4fb4151808e069c04980a9025206ac0d2812711ca05544fa847504fa1d340d48967129a066c0a889f90a860c9438f88bf10e6138427389ef13ee1aec56589e3014e0b842cd4151808e069c04980a9025206ac0d2812711ca05544fa847504fa1d340d4896703360e2c2d9872702a2)))) (q (q (ReplayFast.packedGroup 6 0x6ac475809d12d60ba4273874b0c42066c062810b1492028c1b88275141e18fc31e8a410d7a0e32051c1a7033625ac0d588eb034a279c2b3810b14920d54051846f018e1434520410b84fa11d405140c5834e04fc0238667012625ac2a185410a7e1414280838d148a3ad43609385145237340628cf88213011c1c88395005a084c10885d103b6171a051c0a30b421a0c05640c78356069c47586210336164c2378a410c7e18ec50b838d10462304390409f834a06ac480819b0bc6180c04f40c1806611cc052c2810b41027e0b98adc813b0274049813f013e04940d2812715be15140238621034e16f41ca866702e20294053838d0aca1bcc1978723116a230c060836b182a1ccc30086550d49030604f813f0126049c09281a515be02941c6832f0a8a011c3108723117a226404e81ab120216e41c886ed0bc61804063869715b90276049813f013e04940d2812715be06a44bd81ab1202151402386210722066c0d3838315260b9413c80310cce05c405280a7071a1d1c379832f0e46351445d88c10f56208c3c8834f15ae188c35d8ab901820424071809c818f11d42398add0bfe2b4204fc093027e031c04f40e1801e33e204fc1a5034e292c09489f6812704fc2dc83910356069c0498a4711ea038413c827d141219f404f86250c021bb204fc0470126038409f81a7148e06ac47a827d0cfa027c13c8a0904e2288c1b981a513e606a44b983910706139c085810d01c603949e58a368217024c07086710726069c0d588f504ea2854023813f148e09f433e863f14c2152c1b886210f52165c0a58720814705b40ba8c210219027e0d381ab11ea09e45048271144609d450a81a912e60e442de8395005a00cc051809f14ae180c10982110d4a08ec12d8d4681c306940d3809313e606a44b981ab11ea291c09f804707220e540a4817d02da03841b78321063e285451586350d721894273810b021a00b4018803314121afc52b410b808e069c049814902fa01e40d289f3035623d403d8a2300fa29a40ef8a4701c20c7c51586b90c4a04fc1908a150c7a19f405382fd02ea042c1a386210f4e1eb4461889903ae1a5c2f3867681c306940d3813f012605240be807913e606ac47a807b144601f453481df014e1d1c0b68a47068e06a44b9819b01c2099c312814f25b61eac08684e10d6e29ba133c4e705d2206a0efc395070619e413240e185fa069c04981a513e606ac47a817d00f6288c09f817500f205245238347035225cc02385ab0722066c1ca802d006200cc5048a5701c218943a582e9102e4b6c46193c903be18540eb80a70dca17ec98c821283af069c1ca83830e621ccc36b8655146e075c13342fd834e024c0d2813f05fa291a0bec1a70126291c09f81a502fa0bf637781710dfe029a0bec1a70126291c09f82ff0352069c0498973029206ac47a817d006228240198a5701c21894174874b148e06944f9802d068e011c2dc8391033616f41ca92db2792077c30a85fb07ca084410985df2631077e0d481a7012625cc070862509ce069409f8171151a1b3c05340e18352069c0498973008e199c35c86b7145629bc070868a82fb052408581a70126291c0d289f3068e06ac47a8047033602b404d817d0c4a053c35c86671456341c18f837a82fb069c0d5809311ea042c0d289f3035225cc1c88383154e038c07282d1146d053e0d481a7012625cc17086b91455052608581a7012606ac47a83930292152c0a781df02fa02b20efc1a9034e25cc0d588f50066316a0bec14b034e024c5238393064a011c310817d0f25053e0d281a7012627cc0d588f5072a0e0c03c807b1446099404981a7034a27cc0d588f500fa29a403d8a23027e053c053814b0216291c02386210caa19bc17393830cf905f62cb871c829f069c0d2813f072605242a581df012627cc0d588f50b560e0c0a78a6902fa01ec5118679124e18143a0417d8126069c0a78a69072605242a38a6f034a04fc2a581df0b12291c1928749021627cc1a381a912e606ac47a819b15961894174875706f61dcc3e480ad030a00b401980e714ae29d41da8b42829f069c04983930292151c53781a5027e152c0ef8589148e0c943a4810b13e60d1c0d48973035623d40cd807d1596189417487570ee6214c05680ab005a00cc0298a57167e2d0c1f483ab087905261c9814902971bbc2d58383034a069c09f83930126291c37a873f014d05260d38093148e0c943a4810b034a27cc1a381a912e604fc023862103361c8445f88c110460ba4170862514562b2c053857310e61384625410b834e024c52381a513e60d1c0d48973035623d409f80470c42066c1ca859d0b2611bc23a846903be19f4534863f0c6218ec1c98a1702161c84460882305ca0ba450486250c0211ec9af410b827e16ac0d281a707061bbc37a80a70cd61d02049c13f021605240a583050125052e0d581a5027e042c091890d008e069c3a687490cfa2c3431d863d15e201dc02c8cfa829306ac0d2813f0216048c486827d0cfa011c0d3827501a618e43198271156a095c2e34093834a04fc08581230646260c0cd81a70126164427084e715fa189456587e7014e208c17e86b717c1024e0d2813f0216048c4c181a701260ba41708625157a2b2c05386b90e262f84331872d0cf9024e0d581a5027e042c091890d0646) (q (ReplayFast.packedGroup 6 0xeba36cc3cf107220b41d7839901a51b5e25284948dab08a4367c7690fe2321235fc43917811af69c380868d7308a46424639802218e235bc2bf26e91a4e183821c8d1f0c2410e468b879e19f635592568cf31aac92e46778d663d9a339d31b100d19c635686b123e519be8e181ed235919b67a486b11ea519ae35986638d564722327d0650c871ab483e463d8d66419231dc3d703de2eca282c5050c5918e614f8ca28c6b18a4318c6ad0d62429a314d0730d5241c2312d0690c471ab4848461f8d62424a302c6ab0d6641c22d0c4030b41180e1e883ae8c030f3c98d80d28bf74ba45fd45f3894200540f7810707ae042c3bf803a8bcf12e41d945e5849e390a2d0c2210b3b025c03945998d56475a2c9cca7021516466eb88288b1b142c248876b10a9159e1e7932125ee21bc97a80d30c4e17b22b2c4b90761059603780730aba05922b1c41f073515360f581e91e05152e0ae80da8a8b0c9c1cd844307f9150e2d785570b7d14fe224832680eb01bc61780748a770cdc1204515879e22ca286c22925cd141e17884ef2721111619c8337088a0e2419c8337017601ba15ec19d0579141643b87d08a03229c1d744e7883a02de05b8072898716d4268446f884216fa19ac1370669111603a848300dd10f61ab831c864f1054193443b87a20ec219ac33502c910462008bc50e9d0f1641683a6832715ec0c943b7a07a410c218903a876b40ac1839026874706a40d380d8847b08f411a831c8727093c9e2438d8aa2155c1ff4371879e0ec21b7c445082a0ff21b5c4c309310d9e297817106ab184420043478a164c5a19ec4030e890c9e20c839a863f14ec0234305a7224e4c17ec4ef078d0ba61e48ce8857b1d1c15e41738e9a05ca07bc1a301ed05e60d18178850315346774267865e1dda084c5d50211031613e80c4813f09cc04f40938666024a12dc00d17bd09163a4876e842711d4122420f8a9e2e02106c20f071e08320efc6130c3d076e309862883af173440c41838456086a0bec5cd0f9505c630e864e823b06a408e41698a9e0f12051c5d10145053e19e81688297174458c411b85f2046a0a4c35d121d04fe1e781278db217ba085c00907ae0e9a084c6990c11034e1e787b2818f10e41298b38818b11d405580d50489030625e83b0814f09fc12f40a5851e17d423d40a38476071204fc65b09b1027683c909708624202049c70d0629011e2d581a5034e0e0c0238621027e024c04f81270252029405380c1014616242c6856313da02744fc83250e4222f444c80c50e82185438a40c5834e06ac0d288e50caa19ac12289f4813b06940d3813f014a029c049809f0252049c02380c10146158c4f680c70a0e16342c4809d0352259c17481ab11ca1d2c310819b02e218542f985c713d6190c069805b0822213c18280c4818f16ac1c186750e8503063778170814704fc04f8305034a069c09f80a5014e0274049809f024e06a4094896709ce06ac472874b008e18842d583830182227c06380d3064209d405185930a8615044fc89eb0c7627d462e86928147230431081a50336069c2d08721014627e2063c1a703560694472819b018e1684237847513d618fc4fa40c7834a069c06340c1813a04fc049809f024e06940d481a70252259c17481ab11ca1d2c023819b018a034c06080c78a8615044fc864713d5030609f81a7034a024c04f8129033602743a58127035623940d4896705d2031406980a5014e139c02386210b560e0c06089f90c7a27d462e8178818b0c8413a88228183027409f8093013e049c0d281a9034e04a44b382e909ce06ac472874b008e18840cd83250e42208c45f827d04ea21cc4fa80d308de18fc4f540a5813a04fc049809f024e06940d481a70252259c17484e7035623943a580470c42066c3808565069202944fc8543064a1c8445f88c110e6208c237847504ea27ac4fa863f01a5029604f834901261594380809d027e049c0d281a9034e04a44b382e9035623943a580470c4216e40cd85bd014a15044f5863b0c8e27d4069827d064203dc41185e30bca233c4f487330e62195c36a83e113da0ed44f840a5808e04fc049809f024e04a405183490aca1c0404e81a50352069c4b384e70e96066c40e88c3279d028e0d381ab034a2394237847513d618ec4fa409f813a1d2c049813f008e18840d581a50336069c4b584e705d2199c05181250a8a24040b880a70aca027c019847301820294439837104ea22fc39180d30c7a0e3204fc093034a069c09f80470cce028c0928171014e15940d589010a8a02744b584e70e96066c04f846f0a29027e049813f014604940d28ad1034e011c2e7866702e2029c2b28545013a25ac17484e70e9618842dc85bd072a2b4c04f80a50c6218ec1c688830bc60f849c486a4814b06940d5890103362b7460a84750149027e0d28ad103562404273874b0b7216f401680311526027c1f340a3827e024c4b581ab034e23ac0518033005e03142a08ce8818b024c09f81a5034e279c0d588eb12d6011c3338171014e0d542b3809d05d2139c3a5819b018a031c45688af10e6208c23784751482292431f863b142d031e2738182818b069c0d588eb027e024c4b580a3006628fc01889ff008e09f413a82711492283c50c86030c660422051c1a5034e04fc023866702e2029c04989e70ace) (ReplayFast.packedGroup 6 0x391e06c80dd0ab2059a722c5d70b8d38ae00381e926a90e361c68e2a9c7f18fc6fd481391122d52353c89910251a1634286810baa1a9a467c4870d49203640688ce9c771b3436284f71c670bcc3764e3180e211f404685be9c5f041c00280cc9b1717246c543558b8a0d541ff4e2b89d21042713c3d51e8d389621880c4984b30943654e2188160fc270ec31506b604f270bc24d04a2486a709c5d70775382611386ce9bcb0bec6f24b81856604ca3d4c00f0f5105ce0d1817282f31d340bc40f78e9a03da3f9c0050fe513e66238b8086cf18741b342678e92099a04fc467013d04262e4810886df186c1b744b380261da217ec4f905f90f761ee84b29c0b057409d4df7810e13f46f5c2fb02d6050a6f2c5351151378e30a85cf27650cfe143833f0485378619983129baf1c943874dcb80b600e26e3c03500c512162428dfa9b5f17646d5c61d0775369e9c885ad02cd368e10381c69b3f1c949d84d93858232ea6c5c6990c0d361e1e7925698cb4f5463283ae9b071924332870e94531874514474f8c3a1d3a6bac2c5197535be922925d263e3fd26b3c6b30a8935560e381c903ee2a0a18fc31f1fe91836306828f0d453546007876a9a93081c0514d458fbe4dca5e9cc1d0e4a2f4a69fc7250c9134d6988875a9a4f142c1f94d2188fa0a3405d473d8afe1cf2659c6171965347639286670e221de468cc3810d29343e1858f6e99971a6430548678d8e219c6654ab980262ae2685c24d211d341e1b2874299ff00247a84c0b893e302a67ec767265d30763928c1d0ccd33ee3b38cba99e31c943664cef8c3a4dc2665c4f30dd932e63589292996b05b40984cb3888611241cd84170a3e0ffa658c40b044e200218fc1e501450c5e1c185b307160c5c18f4cada2461ab488c4caba83a06da53eca7d23ed14161148505036d32a63b6896a994728548fc4ca18d5a1acc90e4c9b8d66285264cc7df03a5325618592029923093c41d4c89857e0b0c90e4c7d86163aaa63bc16d18ee1d8a4d7c16d135e1d8a63dc00f0ed131e6355926098ef1e8c0794c738c3a1002636c6b30d5e498a635d37f030a03fe07f88ce98c3093c3b487df0fe23182633c2b318ce1f1a634c6b314111f9e00787e698cf071c11081e526c9318e1278c61843631fc0e84c5d9eca316e3568f8e95c32b8491e4c559e26312e3568f1e988f1ab435892c698831ab48f84c2f8d624292615c6b1228d2e3e5c786ad0d6246aa614d2590d52495a613c6ad2339308692386a9248930763878c1b86ba1d0a60ac55b084d304e15781c898231b343628c0f85e61b4229fc61d0a7d302e14e86cc98131ab49594c038d5a1ac48814c01910200025f4d2dd1a852f868e486a923952f7e8708bcb8d52437a5e4c307057e4b5a5cbd1330d5244d25cad2030d5248025c7d183170b1aa48c24b81a4c21aa49314b43849e2cfe15f8c28967b10d43cc4b19a5de4b2a587c54524612c363598b0b8d5a49e2584c6b324cd2c0e355913295fb12840858c41105929360f58a4c95ef0c1c977935695e31ab48a24ae98d66188a571c6b315c31ab4948486d90da458256fc789010d2b5e0048ad695bb42f435690c295b746b435691ba95b31ab47a84ad787ae33a256ad1bf15a71ab48ef4ad1a37a2b3e35691d695971ab48294abda6d618b2490c16d060e24822b1c41d0ac520ee114821a8f7b20ec3de479984a21e6255cc3d70fe52ad635886ad25892a9e35690fe953b1ab49144a938d5a427a546c5cf0b964252540c39b09d6129c24a4a7f83de1d0253ec6ad242929d6356906094df1ab48514a698d5a4342530c251043d295e35690f09447173c5114a4d8ece4dca525c6ad255d29268b486ad22e9291e14c8bca948b1aa48c14a43a2ee2906356918e947f14d40bb4a378d5a43e2516c24d278928ae1108b9c945314d41ff4a238b9649ea50cc5cf2469285e3559174942b1aac9004a0f8d56459a504c6ab248927fe3b393c493f310d43b849f78d66278a4f9c6b30fd127a611489dc93cf1aac83849e38d56460a2a2c6ab247114fe29f85290a3a15124eec2511c8526be3db813093070c1c965453f880214fc1ff4973857e4cba4b5c2290d2525360f681d09287004c1f6493b88121d5a493c43326b9243e0f58d26921b10cc984429b860e0a6a480c5a50331214e2e7885291eb4bfc41248eb8b9e23aa457c5cf115d15961e7856490a7174c42948eb8b96453a457c5cb243d22b62e785cb254920c64188564914b172c2e792949143212c79f489b802a003c7e94883801e21e61e78ce890db1ab48b3486b84560192429c5cb23cd213e115821c8eef05b43bb47878f0e0192426c5cf0b96494a410c00d044e4b9a40dc2270ed2206697387f1052f0a5c10e48178d6e07ac3ffc7d726421d023fec1eb04b51fe60f58b9527891fa635590de8fcf103c67c46e58ed20c1c37247cb801e004c7dc47bf85161a9a3d8c7b111811eb60f881cf113d1ea620788248ea712f416187528f4f08440e147958872094c3cc477f802a342a3bbc4bd01e51dbe00a801321751d5e1e7801319d11d3e29a84008e971ab47af474180220a7c0dc472fa2f61cb635691988ce70f4433947238d5a4aa2390c0070bf51c762018ce88e270a7c9734701a3821bd635691e28de7004c86146e7a3821ac48f246e58fe208721cbc403072e))) (q (ReplayFast.packedGroup 6 0x39b47038ec7060e10244004897911a191422e86471d32176c73686ad1da1223622e8221111a225c7248e6d049a086c3f692d11b263b4244bc7c1112d2aae3099318912f1fe430c85db0c6522363e08023173e366222ec22108ba009c0118d891b1a35f412782bf196d1fe62d585b30a6e2c8a3e0c1a5034e0e2c1c181dd0f4918ce323838b072a4c645d6824288bb16f432a8647072a009c22e86a51bf6175c319931888bb0e0c2d586550e8609442de807908ba0e541308391034a06a416a87c1133a2abc5dd80e51bce37441608dd48f830e441c182d50356069421a888d1d422bcc5e147af886210d46c8479b8c2a3072347c24d0ff1191e0ad839507162e9411f46458b5616cc29e8b228c7f1acc3568eae8c6f00540d581a919d200041e4932126fa0142266c43907651156023838b07060c4a1fbcd5f1a9e354c18389ae83c300dc46f415b82b60e541c58067048618fc32386450c6e16cc2de8423080607821dfc1ab034a11520f0c395071608fc12182210b7216f40f084cd07ee0f8c1df9318899b06f498c85f90d8d0fde1c185ab17a206940d3838b038e182c15985d70baa0fdc26683150276225c3b487f119d21a4c5c644cd8b560e2c1c18bd30e220f863a7831283c30e541c5823f048607840e382b307c2127c1fb8cf887c316e41c886ed0d8907861c883950422078498c415b80ce0e2c1ca82430c8e191431b823f0806056c0e08d03035606a41f081bf00a10f8600e85b90b7a0f8498c85f70d890c6612681d08383004c0078d4a82b70e541c5823f034e1fda033c2210806069c1c1806704762eb40ad81c1002e029c0aa83f5099a1fdc5d685310a5e122400b838307160c6400c868f00261da43f8879b1bde0284728479b8f3632146d6479b81421b3c5cc468f872206941c58395070635e46da8dcd1b6236cc126830b02da2aaa266cbad002e16e42d5820900320074266868f0f361ebc009874f16f91ebe1c881a507160e541c1879b002635e46da8db11b6636fc12684b902da2aca347cdc300261eba0e0c06702b608ec1108403034a069c1c5838303821f043478047164607741894b2396a6011a347c23b04422eb4297853107ee225c97786930d1e384244bcdf118fa39d23e0c20900cd07060e0820907ee1ebe3cd8e410d9e36623cdc76b0ebe20b496e87c107220e2c1ca83831af232146da43a385f63aaa0e0cbad035606940e08453012a091c10483f71c85082615983a283832eb41ca838304c22e240aa415b8042056c13b806704762eb41048d1702b6019c11d8bad04ee006c20180290eea1e6c0e083a307ee33a23cdc2090b8d056e014806704762eb410485d302b51dd65918d3307a23a021fbc00900263442104c38b07060fdc30e8315008d056e2de80670476056c9ca8e3e82b716f42dc801b07c616ac1c1939508be1dd42e385d90e86056c3cd8d9d1a663a0421c83d104111e6e2de85b907c62c8c34487af17ae197464f47758b7a16ac22f85b907c606ac0d28e891a7636941e88455955a08244928081120508260d581a50f35056e2de85ab08be16e41f18da11a6e3a1476383d108721eba033c06708060e2c1ca8241083618dc322863f0411019e11084030b5616f42d983e90842108c11d86370c8a191c31f80672766056c70d80211c52361422c8433199e091c2ee867e82bf13f417d804682b700542dc83910b8e1764376877519f105562dc85ab034a0e2c2de8383008e057c18940678b6616f41f48423084218fc32386450c6e08ec11084030706019c22a80a702b610a444b8e1502aa361244bc221002a0fbc420932125ee06ec60583a882b716e41c881df0cfe176c376815b002a225c10e82fb008e13f43ba9302912f00543f887eb10564c841d481bb093e2fe20adce151b0a056c70d44558b6616f41f48423084208ec11081ab034a115400b8095048e225c68d8be90435115620185bd0b660fa421084230476019c22a84290806005c7418d1b1c363a1e1e885fc9d0710a420180151cf74c541f7406787d216ac0d581a50b7a0e541c1826100ce0254011845680cf0fa41108e2900ce39ea714ce290152361273dce7b015234ec7248bcd2676321273dcda51a1a3624657c24f195e2f32033c2210b5616f41c1801d002e019c053845903be39ce7358e8901523642735c8ab1b4a36245d9c24f0862333a455c4330152333c1268e488413088470f8209002a006c00b8e3d0d9e3652104ce1f04124ecc4554b938626011a455cd290b7216f41f18e7907a22ecc0f281ef13ca3a5a104cd291c3e0e441ca82091c7a2e4c1e483d707a23a5c4558e78822b045425580da9b4717346d142f785ee0a1c1084e63879e50d2465c40b260522ae2eb860a8da31bb436884f30931167e21c866089df13bc27a84988b1f416482f843120ad06fe0de81bf0d9905be2e6816e86ef0eb41ec436d8b3e0ddc1b6858f0cae136446587328f3f0a0c340478d8e4a1b1a371c5c10b8a1922313c38105a1137e2e981c4894f1e0c3cf446d850e4b5221ec4a709350b760f58015079e18043c6843d075e1ee4236882f107221bc9a685ef03a6074416e84df08f222ac36986e288f322641278478887b1804313878c85d70bac21e4e5b849e0742729c7250c2a199c38885790aa214e255ecabd0435393e24f80dc9c972c7c0f694051571) (q (ReplayFast.packedGroup 6 0x69c0d48e9b1c3e1f9c59a88208f9b00bc0d387cd1b823a6c0a3840f045628423e6cd51109604841c583831c4213f45c943e58d820e440d581a707160e541c187cd005e01dc3af8d6325ba08741f28d59045222366b6883f8b9e367a1f2c75f25ba087c123876b109606ac0d380770d82069441f8d47012a10a40ec83e51ad920fe0aa8b3d26ae35c46ad87f98c324e823e6c1ab034e0c1c01780771abd1f0e28789ae80b306ac0d281a7154a277c02c88fc8f8309443d7d2ef043d1e963e688408e1b184c9c4412d82da04b2360c38b07060c540d281a702761b0438681ab034e1ac40388d768e1b019c6af46c187160e0c18a804709fa1b0473a8df1001e0c2c3b48ce50fe236ec0508209044e3862360c6b10d5a3b62323c7f1110a2e4410e42d1834a069c168813c8c8b0e441ca893482ab01740aa463f80ba373c25e8e0c8c67348c3568d408bd72ddc01c453d974e37f222ec4351a4d11662508cf888af17549c04455963a2444019898882232ca45af808115410176088805c849306ac0d281a704921f0c22a8b7f00ae286a22ac07b00fe2bba02ac05526ad095e00a81b88223044416882568007000c3b542d18a6214d4168425784ae0444068c5b30b7a019c2118e59005e357c27e81a5034e04ec06882fb0e122de4658883f1c3222e473443bf88064c0a088c2570222397c3558e7082230e2c1c1831304ae37c42d585b300ce0efc017853d1cb2357c0d281a70b7a16cc211840b0222089c1158e191cd20f962e88d9e877f095c2978e7504ae1aa473840679716019c5d2437b87160e0c29780470f820c4a191c02f00ed0c5e00381e925d50b8621885fc85ab1c341dd42d185a206940d3838b07061e92168c5ab062d095e12b86ad0032350215bc1e500a1095e356863f04ae09de004826187a20984132c49f07d9098624c84b11165095e0138e8c849306ac0d2824904ae098402f88fd0102247a130c1ab034a069c474808111c9095e0d281a700b601f402c89de8493092402c8260849306ac0d3892300be23ba0cdcd0907a23582017c02f0042066a10cc43504a22d520dec5dd1555066e0178025005e00a41c180d1072a066c13282770c3218ca0cdc5ab0b7a11641c1839105a2191c017801b03c606f42dc85bd07ca16ac268838307220b440cd8d7d1a1a36346d48d9d058612f41ea8c22833708642198d2903363a5a0f1c1fb0bb2078a10cc5ab0b7a11642dc84d104320e0c1c882d1033639946ef8b4f1d7d08661c1839105a2348c68a8b4f1a8106f62dc85bd07ca36443ba83be833716e42d585bd07560f5422c83e5077d05566ea86ad1bcd0496201880080ab4b4c65d402f80aa007c0178e350d5a3932068c6450f821fe2017c45d005e39543568e8c805f0154068802f00ba04940d281a702760bec27e8647044206ac1c583951002087420187f1174a212412183f30ba2184c214809502aa1924334863282ab0e2c1c187090629049602e8055002e1174068802f0c8e16e42d583910b7a16cc1ca83830c8a14e430c86330b82175410883e50dda0b5426881c7093204940aa819b1b9e0c1c6ea419b835212f416289a71662308c62180370bd634ca0aace71060e3832092c4fd044206ac0d2838b072a200410e84030fe22e94424824307e610a404a82570d821b8a068c05508ba191c0d581a51cf2034412380950852005c694812504123702092c00502470f447a340d180aa38f400f8ddb25fa1fb496881d5057e396202ac0551b2a38f41268221043601546ca8e3d049a117473c8383014e06ac0d281a90fda4b7c9688cbb03a20adc0f280d11a5200ac08184b1076200dc01a88d481a306ac0d281a900a20f2400c83b11bb603a4075897880ab11742d585bd08b20e0c053864700aa03442018ba50816351a068c64708ba0e0c05385ab0b7a116402a822100ba13f440082fb01a236041838d8c81a306940d3813a80bb06940d3813d08a9015611081ab034a069c06884331c72321412687f11092015447f88e900ba0fc427e8125027a37d202ec22108062e946b0805d0d9d015664287f11092093421981a5034e01f44f0805507e2100c02c8ba51ac1015627e86cf00aa05546b040d18442048c130821925ca333c1f780d106460d1412682491086211471c92df033601543af419b834a06a443d83af1a0206ac0d2819b03520f2401984731a3e02bc028809b037a0dec1708aba843309840d481a510f608842018ba500b2356c6b08c85049a1fb496f92d1043109860d281a7143a01ec4f64123844206ac0d281a71252241c477824d0246100c5d2840b1ab5048e0d281a725ca0bec091813b1bdd00be323888d047616ac2de845d08ae2e841ca838304c208840d581a7005e39cc3d78e891c9236946b88433049a22aa3d7ce73072a0e0c13081ab034e1ebc44b8d891a8e093c455ca1d00b224a244bc395070609840d581a70352094410d8a1d133a24a43f6805925be4b446ad8d610433074410c8b50805f16ac2de8457005e3a72446c38b072a090c0d581a700e2100c2d585bd08ba115c5d0838304c208844468e891d3a22ac6d2488d8b5616f422b802f015239ac6c8402f835606940d48e791c7a365421c82530d9e26744948aaf196e00bc0728d290032376a22ec647111a19145b68383111a0e2c189804709fa225c22e82211d3a) (ReplayFast.packedGroup 6 0x1ffc4c880eb13151ffe07280e716611f7654d897701d22a423e2c74d175d0dee23a837a8f77469c88582c522e51dd670b905a8ecb0cc41ac81548e3b1a6497d46fb83720e9c14e8e4e8d8308ac46286fb043919be218824f26b51916004800f1dc118fe2ea85c9199518de7a486b31e9d18ce1628f6c8c232d040c245bda44207bc8dc45b98cde07a40f791fa8b6742ec0f690c08b573db43558f648ac70f3c7b0453f83d63c4229ec3011ec20f3c7b3430187ae21420c0d13b07ae3ca207fc3010ae60c1c184818101fe1cc2275c229199d138e0f486f0897712a424c44118ffe074a1fbc227001a390a1f3c6b322990f76126824f01890e8e85e86b3217d055e3b28156873714741ff4395802a4b8a1c8c40b24810e361c68ff7060e3f321c6c30b06123f221c5c035015d0e0e3598fce86f709f405643678016051c09640f383aa1f7407942ef870e0bbc7234355a6960742193c36f0a3a056a191c33102a900be017838c863b00bc20842eb805e0d52174c02f05d50b8e01783dc85a300bc6aa42b9805e158a12dc02f196509260178a80847b00bc29f4239805e0d9a104c02f064d07f6017823c838300bc54141ab805e08e20d4c02f0c2101060178040834f00bc27541a5805e138a0cdc02f05c5057e01793f482b700bc1cd4155805e0c720a8c00f1cc503ee03580bc81a30ae451a40c988660fba02ec5d70b61016e2188c3080b3212479f402f80b60b4402d802f00ba032420d861700b2175c5cd405980ba00740aa815100b6017401180591b3a00bc064841b1ad205b42dc81ab034a16f40d483e71a66026448188d3006e23ec014864480b3054402d802f0192106c02e802308062b5c00e8d091a1a003c02c87c500ba0074017840315ae016c064841b034e06a4684800f112d0326017815b0b7a16cc064405d805e056c2de85b300ba03265c5842680bb00bc0ad80c90ba201740e24067820e338c3d080ca80bb032402d802f083601746b0840303ca03446928ad71d0207ec0338e8c81a335840078155003638e43788e548193017470d805b005e106c6b0800f080606ac0d480c903ca03ec71c8ce903d2034207dc05b005e106c0648d61001e100c113801b1a4a350c67487831b8d03463dd8d248193358412d8c7b0fa5019e0aa8e3918f60b1464c405d80b600bc20d815500ce056c201805d0b7216ac0d581a5035203ec0af876b0eb61da441c882d25a21f4c06480d109a205bc0cd83c900a207940fe8017038212f49768e151b1218dc0b6805900ae242a0e0c25b1c59066e0aa802f08061ecc0608e2c81a3016c017841b00ce03ec0af80d107a218ca064c05b005e106c07d815f080603240cd8ce88193016c017841b01f6057c3b487d30ed620b40af802f02b6100c1c881ab034e0e2c1ca8383035205bc6ac87b30e8a0f2424f805103ca036c00b81b91a96351c064805882bf00bc0ad8015001e00246ab816f1a1103ee02d802f0836056c07d8015001e07043e38d5681f700bc201876b105a2094674875f0f6a00bc20181a703521dd467c849f01f63a9c25080db1b8903ee02d8155093613f429780171d8636741858cb480cf00bc20185bd0b6637d403384271aa603ec00788791bfd03ee02d802f0836354c0078df5080606ac0d480fb0c7e057c0fe82e900a1057e02d802f0836354c0078155035606a46f788b3079201440f286f11be103ee6a9800f171a034638e802e80bf100c67c405b8b6616f40178067084501660aa87630f6e057a023c05f025d00be0238015001e016402d81c11aae00bc3e3405b8356069c19140598d820dec023800f002a004c1d18ba50412355a023c6c102aa0e2c1ca838301a228a407d805300b609240b68059047e0fdc189804709fa04b40a3820907450fde1bd86c084931b04068837b0d820344514853c80b71b04068861d02e20ff421482491b32008c73e876b10720ebc1e8805a849309240118b9e8493055412484bb09723a32124c0d10d8218741fe842917822e8a07dc6c101a2019c0aa839107160e541c180fb1a8e008c4ec8ba102e235842148b831ac903ee514805d01f618741ff40fb89fa0fda068c1ab034e03ec06882490646354a124c24901a21b041c881ab034e0e2c1ca8383005e01dc6b18d4b115635946e4888c9157069c36081a503b90926068802f0356069c03b86c1072206941c58395070604ec17d87c7107e35646b682291d5503460688249034e06a444bccf9093e036a124c02f0d82102c207883f1d35034636080d10816103c74d802f107d034607d86c102aa06ac0d28249005e236c44b81070ed61d7c42592dd01a237e41f7883f0852380c455809481a306940d381dd00b61acc068813c80b7005c696405980b6016244bc1a70352225c4b648db834a069c6d981dd0747370c3598dba84931b041d1802f107e00bc3af92dd00021e041248e9b0456086c6bf807b00b10926017876b10960fbc1f8842909fa0924023824711730bec3d748ab84562e721d1cd95005e0e8a44bc1ab0352266402b88da87471dac42583f1107e13f46d0804704560e8a0afc16d0256057c09647cd844220fa02dc1ab034a069c02d89eb00ae241202dc1ab034a069c02f805b11c90f962f886ec81f70f94360802f107e1f343e38d51109606940d388970816388427e850b01f64e141138e22912f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9438886650b8d015e5c485cf0e4a1b1430a864b041624cc179805704db3a6415a40578b9e1c9436284ed09ee13ec37484d3107e154c30a864b09022e2417986210dde0524388833500ae055423d82e90eca1a941ad8655050a335c66c8ba917e2322c4e48a6d197e30e457d832f04da153c15e428598be0b9c1428a7914f629544b88a131442299c51a89f1065a09b415ec46505b60af2142c19f018626d44e989d113821d1c38d8873117d015e135828f050a0a444c08c5f06a6325c5d589d116de257453c82e5006e015c19580c312a10d4e3a4871b117622f4460885b0ee6128c1c589711426281c51081a1065a0b94411835314f50e2e06189b5133623844c8805708e60e2a4c0ccd7163633645d48b6317e227245368749065a0b941a98eb902d124ce179861516fe199c1ae833102aa1a8434e86698dda169460e420b8416134c5fc420b9816082a158c2d91265082e5c482b3056202fc41f86150b9e1c9432584810d8a0bcc31086ef1846154c0ad86e909f613b424c85c702921c44621853918aa106c32a85dd0d3a19a45ee820b02aa0d041ad898105ce317e2a4854714f10b9e17384a293032fc44c08cd715f633645b189c9175209bc196857305ca24ca173c85710be230c45f871b160a0b9c6754c558d4a0e041894c43826e036a0a4c6150b9e1c9432581490cca3472611cb89056218542e787250c961b141798b7f0cce0d740aa869d0e85302e2d28bf98c2a173c392864b0d8a2e2417983e50b8d2fa62a3899697b3142c5df4bd38c3a14bc1fc4baf9f5208ac8274bad886a34143f0481394c2094440987ec974f08840b74ba5814600fc4b24ba387a210c47a3413380260054887911921560acc359911f0952174c08ec133184a047406e4ba1879e334a5cfc2bf1c95019e00280668ab3057403744438a620fec2248443093612744d384e90ab2056a5cece5b25a64cc25cdc2c103a5031e25e82c5018d1bee27b83e2807700243bd932125ee00ec08286fa968f1c9462f46fd8dfa198259dc1710c3a14bc201840108524c724d6c251198a35cc9ea47518f024bdc03283a9028a1d424c3c1e903de4332406c9ad01d6261a39ad0af167642d20c0cb4716ae06045b142c78dc20d3c16d80e90e6a203416347358dc21cd25ccc473103d06061d68180972728cc53686e114e52cee25b90b0965743e435990de930306740d089809637068c0cf88f0931b1cdc376838f0d4918461a8861084170a3c105495b84de00c473f453f9e3614fc78749338e8e37722b5c5690ad62d8217cc4fb05f21bb246fc6650e850d2e58d834f06962caa0f0c8df03c224fa46fc035006226ca072c95b1212237c499835301ca18422dec98d0b7a3d724c6c1e903d63e52489cb3b131a00cc4894735869e1cd25c8cfdf1f763f9c4888fc6948f0a545234b8d8afe2dfa5c5c82528620dc25c4c5cf19e12dfe30a8dd696fb148c2d385a313760fec30b84268e3b175438e42f785661f1c5c082f70d9503660ae80d88aab01c42aa807290a3186c2ed83c710a20ff25bcc23b083a20fa5bbc403107d2d562e086ca96a7142c49348798b0221e2077c7a301dd2c8e4bb83b0906b07ec5c046379de21ab47724507957600540048b2300523d2c41a8f490c6e008477c850701ae126424d84b109fa1ac44868f5304723d32283c835157618dc01284a90a0e12ea41acb23002a00247a48abb0d663d3c41a84b1097520d65918009002a3d245a98f35004a3c943598f4f00423be40b68abb00523d2c3588f5304723d344518833106a1ed43d180ef020a03640a2830702552d4e00a8b23157619140bf84a90c6f005459180090c6d2d463aa849c86c31d941b0813a964700245918b4f1eca002462d4b4f80122d063598b358d563db2598c2ad02a92c8e55d8b231662174c25486ca96630acc55d4b2395760094159888d09520372579c6cb111a0372577c43918c91936309864c81e70b140794abb8026002462a464d8ba24c7c20d823b12ca114c288864c8f3310e43cc4ab387a233a24cbc71f132e128a174c33105d12abe2bb847702b52a962e693a495470df41c4825e9523103c115862e9507331421c8c71075d2a062078806943710d420583ee920f241c0e8450187aa14045ec4a1194220f3c6f44a1198de46224f5c43b2862201a4f0d41d0371277e0f582c1283a095a4d3c13d10f205024ccc15d1152008c43c813c87b70f6c1e3498b8cfe0de40274989893e49424bcc4fd260525de2588e77074d25b627e8d5c8d1b1024346480587ae07bc402493583d6095a494c83710560e661d783990749242e298890b0939248e05a8070923f4514264926e922312a4928416382c6036a283c50701b5242e2e18531005e126a483c07f007124160ae8e3091ff14bc24d48fd81da1d8a0cac36503290e6e30e839a91d30b640e682c682f706842a480c302f51eb623880350bd21eb2308c57301021974635409f813e02041a886108883119c32d809f26de1102472c34d0ae20612086c03305b61394086437986c61cfa06acaa901aa0dea1bad2e106ea0de4087caa3021d1c0e197870290e715bc232887291b7067c2a7934902d11e7e148879e91571ba40ad4469833a11a403e88978ae20a82446c2f909f64e4243cc35b033106562c3819490a3155c23f815a8fff120c07d47dd8fba) (ReplayFast.packedGroup 6 0x15da398cb6716de2d7c5b9854902f10f9e2b483e68def23dc06189568ceb05a40618cda82f315a40bc442d91c2234446e88d905ce238a1fac5cf0e4a2e2436282f905e61bb430a8649085a1c541fa806d9712015c19b85cf0e4a1b1417987ad047601b406d82b4885b03942e787250d8a2e2417986ed0b4a0d743a186750c8103962e787250d8a2e2417986ed0b4a16d42d68c0f0c2a19245bf86f7085a03941fa842281cb2e242e787250d8a0bcc02b86150c921bb438886f70e6203923b2ca2f0dc2297a1f3c46510f503960728b890b9e1c9436282f300ae18543248c0f0dda16b42d2871116fe1bdc216813709fa0bec17c833702aa0ba41ad8103047e0acc3d687e307ce034435687650d563fb40a390d68ecb1aac8bd43e787ce441c359910887cf1aac7e29337216103965c485cf0e4a1b1417980570c2a192460786ed0b5a16943888b7f0dee10b409b82f9066e0394398815505d20d6c08191330f5a1f8c1f347318702378237bcb7f0e4a18543888b8900ae173c36282f30a6a069411a87ac826f04dc59340e58e4a18543888b7f0b9e1b145c482f30dda16d42d68c0f05f2192402b80e5070208d46f085350845039639286150e222dfc07186f70b4a16d42d68b8900ae173c36282f3034a0ba4068842d01ca16ce07d84bf802e02e2216c41b27c9039639286150e222e242e786c505e61d945bf86f7012a015c19b82e9034a08fc3d682b30fc62cac0728fb7028e41120c2c4d5100a22d446189bd1012218c39887c90b66067407581850aee12fc474842d17dd16ce3a489fb162616cc57c47c98e9230dc51e85b3189d011619b82f302aa0d0402280e30f92201445a88c3137a1cc46648b0717fe02040c247c997fa2c146758611198d011619b811b111a02fc159823f00a601ac02280ab12ba2ff464b8ce7188a0c8e13e83228157201413388bd14ce288447989f114aa1dcc040826f08e602aa337c33705e605541a087c50cde2bec66b8cd5187229b40ce87490e0609ec16c832f1d711f163e482d910ea1cc45398bf719c2337419788e91016067c3e24875918e23242cb880b11d2287c0b48bf48f9330fc5638bbd0c2230b2337c33705e605541a080e3023602fc159823f00a601ac3378a3304ce30f2337c0eb05b224244f78b0115fe09f443a458f8cde2d8c5978a9901d6163a337c6590e62231c46685970f9220145b78b37154204445af80eb11c919665b88b7b16c22dd450684d50e9216ce23388da8b1f2da454c8b210c222d5a158c19f138a271c4ce89a513860cbc32c826f05610ede1db858f028e3ed47d7866f1f5901ee4f688ef00f62872072c1630186039229fc53f130e16ca43dc4d50aed203626e88da900b151c38d45778e92151c2bb47ad8b5a16d421146a18b4e108a334c33704760ad22bbc81f0b2e1c6a27dc1a309ae2e621f2c5a30aa630721c5c0eb013d0d4e1b1804086470b640e687ac857b1854392828b034a055438a87110e721cec29082bd0b6a1a7c37642bd91561a92142c6150e4a1c445bf85530af604e429c426d8aa615d40ad425596fe199c39d832280af18542e787250c961b1402b85f10b61015e5c487250b9e1b1417980570dd90396072825515ea01ec5f2425580fa01fc55840e592a60394495416390f62374469808111a903a68179035205219bc81640d181a2095407580e912cd052685490b3100a3c32052cf1f21fa201486140578b9e1c94362826d107e05245bf8b890c2a1c4402b85a50aa613f419882fb09121854325848105e618840b182b5038a0a14052828f0bba069410885390032005c1f4841b057a1acc88390ad266e3f0a15ec9f30d661aac8c18d6f06ce41c20b1c4fb0b4a154c1a985390836058a136c83f02922dfc2a98b890e4a1854388833100ae12242e7864b09021b14179826d06a60af20a4c83f0c2a173c392864b09021b145c4838b0aa615e40ad86e90292171a1c5c83f0c2a173c392864b09020bcc333835d06620554350869d183a16944c640578b9e185402b85c686a714b409b815b09f6036a15ec48106260af462a835905990cb691891cf24e6439440b92068417346435240578c2a173c392864b0d8a17c402b871502921c4202bc5cf0e4a1b1430a864b0be20be402b84b1041612645c482b30662173c39286c50c2a192c2f8883f09020bcc14e86210dde0d4c1c0835d06220d6c352847b16fe177437685530b4a14e420d8bdd06ae12c4081832d225644548a4914d13be447a1a9cb890662173c39286c50c2a192c2f882f302aa1a743348c4306250cb626984f706590af62a985772775082e41f8b890b9e1c9436286150c9624cc19882fb0be2015c25882f3056a082c2d284fb050a1a742ee85db02aa0ba40d2835b02060714108849905790cb619680eb01d225fc4be896705ce2612196c255065a15b4073880d134626944d5874708ca236a196cac515822b34173c56908ca1d2446d42bd8aa613f429c841b002e0b9c19690f900260af2196c4bd06571ab491842e7a1623f1488487cb19c90af6848914d135e4662142c55309021a9414780a3084614d462a420b9712173c39286c50c2a192c2f88e3280af20fc30a85cf0e4a192c24086c517120bcc10589330aa6015c0ad85790e220cc41f2826c80af20fc30a85cf0e4a192c24086c517121ba402b83890662)) (q (ReplayFast.packedGroup 6 0x2872055c25308722872022c5cf0e4a1b145c482f300ae1854324806d0dd2057c08680e900d603142e385d9084a05e42fb817b01021884377815b0abe039c12a85790a5204dc02280510846014c0fe823506820344337818501550346133874901c9011602b87250c2a173c3248255026e01b40af86c50dd2056c294852d0af213f4073855f17120bcc08680e900d603143a485c70bb210940bc85f71c8a05ec040840304421884377842300a607f411a82670682011406880e5972620142a380ab117a165c3b2889908e213ec47b40d19f423dec7af8bb31f09011606880e3020603943e28185008903961338b93100a02ac45e8765113211c401a88f681a3099c04a888d01a2078407280ab030a058c01b876484ab1c9430a85cf0c921b1403686e902be2e24179805702b62dfc12a873b046a108c39286150b9e1924362806d0dd2057c0868b8900ae0cdc1f040fb833e1d2446d887b09ae3232073c425060615ec5bf406b89060a2407d806b097d03165c485cf0e4a1b14179805701d2185403685c70bb210940bc85f70c921ba40af810d02f60204310813501ce056c2af80c481cf188439286150b9e1924362806d0dd2057c0868b8900ae05ec04085c70bee0bcc2ec842502f203a409a8e450bc6118c2d38413183a0654385809501ce339c6028c4d162233dc07586e10c21039e13d82850d2e227440a80e701ab196c03f82a101aa417c15981e920a104d66438c3517da25541918ccc818b01b42e787250d8a18542e385f70c921ba40af810d02f602042f180c5193a257c6738cdb180a1374232803504f201fc1bb8135015903163928b890c2a173c36282f300da171c2ec842502f217dc72286490dd2057c086817b0102178c31080c505090a8632d807f20410a164a4895d126e24bc1d681cd0cb6482a062c27b0342227440a889326da119c06280e797ea2ff45ed84d5006a0dda062c4670cb601fc21f80c507d2039a0d1c7150af21c420d0c4670d2d05ee30a85cf02e717e42e3415f884a0682086c477155e057c5bf40818b9e1c94362806d0dd2178c30a86491712015c19b82f30c421bbc04085c71c8a10942ec85f702f206840d1871116fe03a409b826d0aea118c24184d101c605cc07c835b02aa09ac086828516ce2dec5a68b37141626543a384dd05b62d7c2b7817a850b20143818a04821b22ec45e87ab11321a5c5a589931236043459941a38bc61884377830306a615fc329815b09a24944231848301c62c9c0b9c1730b12068c44a85970e362d7c2b88aa08347068c2b8891716ba2d6a0d1ca9f107a2a3a0b9c1a314062d1448b8b5b16ae2d7c2a784dd02e5068e14281a316e62ca404f8aa0850b2a64590809f16c9068e0ce88050aee22d426e89bd152a2c741768914810301b42e787250d8a185404085f70b8d02060408725171218542e786c505e601b44f2863f02f2178c32480570c421bbc0ca82cf08c6120c1428353033a068c5ac8a9b16922d8c5b7857105cd068e0d185690ada2a5a0d1c1a310f62d7c5b98b4d165204441d6844083472cbc54c8b2116ae0e2c5b2419d833a068c47d4285859e118c142806d0c7e173c0ca87251712185436282f313ca05e42f1864900ae1884377871101d204dc1a583130ad6163c150874906ae1b844fe8b2d101a2cba1abc65916d10c4e5ac8b7116922d8c5b78b6b06da15bc173c4dd0aed0b3e036863f0b9e182c0ca82850e4a185432481a117121b1417989e502f2175c37480570c421bbc0ad855f0af214b43888b2701d20d2c2c7842300a601ac3348095017e0b3c5ac86ad12950b3e1508267141a1b844fe42a196f61b8459b428580da18fc2e787250c2a19240d08b890d8a0bcc02b8b7f0cce30741ae85a703fa108a0d0c61507c9065639286150b9e19241818499050905e66898357059d03a61ac804081cf014c21140e5876a03a2040c06d0b9e1c9436286e90c2a19245c48057066e104c20b874f02b614a45bf86670e760c4a036c7250c2a173c3248b8900ae0cdc36282f30c421bbc37682f9181e38ec2da85a509a603941a983f500da106c3f1874f164e039c04093ad00a21f240bc8655183a341c3a1870b012a0e041af823f02061f74159810f1226115412883b4821f3c8c76f81471e19020659381e500a202040ca81a1006e043c150842d05ce15a4232857708d2257a173ca6b05ce3332234c1a10ad215dc5428c050a92030c03f8374885b29dc67382e78f221ec40b442a192ae29c466d8cd5198211cc3a482a0821f00dc087419583ca01442168473032a25bc4e589cd139226fc3a682a18ad2236a0cac473034606544ea89cf05ce270a0cac035021f17a47cb86ab1f1102065938081085a26cc4dc89b5136e26c40d1873081cf0a242d9408183422c9c4048081032a007c4a740818102323449f8c8b1902323c5ea8ae70e9a153c07340818a92030c0408945192632746418bd715d61d24073c35101ce11a2040c74d021e249449e890308ce0d440408941034215a407382a0821f09ec1728031155a11d4087480991da29645288a5514ba294c398c47505cf15a443d42139372030c64741798f92084c48a8b4d16922d2c5a2854f02f1084e173873108e61d2438188db117a22641098b6b0ad22d6a173c919122e0b9c48e47c9940628044738a05140e282c2b484650346) (q (ReplayFast.packedGroup 6 0x362a086c5d318cd040e126843303a24e2c1f740fb802a1024114930325c613fc414882d25ba21dc99f821d043618bc97a81bb068a09bc192871f05be3ae207cc4ed02b503a6549906c81cf2ebc11382291f65039621c8433253903467ed86ad1fc9031618387ae81870afc02a40bd8d5a3c22055c3d11165027e255803081030a44467407f88a61d3a03ec22908122eca03dc4331e8d01e60f58227173901ae197820f0a9e055a02bc24f22b501268a682c1225501161268251244100de0d3849c806742742078fb480631c942e786150d8a015c018828b0066171c2f8847a80672e2402b80310516173c39286c505e60cdc0aa804505d20d6c1ae8b7f057a0124019848726c617c43768c0f0b5a169401b8669097e02f2024c5cf0e4a1b1401885ff1c7500ce02b80310b9e2e2419b87250d8a0bcc1458155008a0d745bf84fd05f6185403d82bd0c421bbc03c809500fa01ac16685dd0bb61bb417c8c0f189216b42d284d30fba01440818037033a060433483350f961f24087845500660204024811100fe0f9c48a4081a01e3e9c672902680672d1448b8033131d01f65c48057066e173c39286c505e600c41458155008a0d745bf85f105a9011630a85cf0e4a1c4439c804480f70d8c1ac871080f3079402b80310b9e2e2419b87250d8a0bcc1458155012a01ac34c8739059a17742ed82f9181e0342036cf090d5a3bea035c0570062173c5c487250d8a0bcc1458615008b171c2f886a50b6a1bb201bc3370566126411f931f0a7100c65c480570b9e1c9436282f30c2a1884377864900da178c374815f021a05ec04085c71c8a10942ec85f702f200c438a871103460c0c1a9869502b601ac1a0846301ca194c268848924a2038c59380ab00f6067c03e80bf018603ec0b1804500f205a41b982d9117a00dc46b4045826a26144ea8045134101f62a480e7026a027c251885710ba26f444c80c516223134472807d12bd027e2c584dd15da327404f8bda81cf15240cf8079065e05a416c8997116a162c26e89bd12622b041768bb881cb1c945c486150b9e1b14179806d0b8e176421281790c92057c374803103461c5438886950702015c19b810d06a601ac15c83030bee39140bd80e501f60acc11f40e5812a03460288103005501e63a4832f02d222f44608899104603141378279125901162b8809e80631c945c485cf0d8a0bcc02b8045017e00c41ae8136806f1dcc44c80ad018a00d44db403181a22e242e787250d8a0bcc02b8045017e19a430a864900da1ba40af810d00d6171c2ec842502f217dc0bd80810bc62dfc07d803108c6056c2948422806302fc0a782f301d20cdc31086ef01ce09ec06280e5113e225403c81cf0b2e03e40b182e5056a06b40f981e1006e00c4402894881cf039c13c826f0dee235207dc11b0032047a07cc57b06b604e40cb40e7830a039c07c8a2481cf0b640e680e714ee29ac54389750cba0b1a073c0e711761f940f881e10186273c4ea89c30ad203ea0c2c9a91876030c51c40d19712173c39286c505e6015c02280bf0cd21854324814f00da1ba40af810d00d6171c2ec842502f217dc722817b0102178c31080d516fe13f4136857508c6104c26584d124a2034409bc1ab178d03e65f980c3133d039e33a870313a903963a680e7018a067c44e88950b2e1c0c09a819504260684061854910e6276a068c0e301d20bec377834106b603f405580e500f706540b488b5117a26f444c80c500f502ae05580d114ba23e45428a27064628ea072c0950186058c1db897f056215cc4e340d58afe306a022c06d084a185402280d516fe15fc60e40d5808a173c39286c517120bcc02b83370c2a192403686e902be0434074806b0b8e176421281790bee39140bd80810bc61884377826d0aea1c2c09b846309961344244925101c603940c28135032a152406a80f90342128c430885d0d062264062895f180a256c4ea41a189c213744dc40d5812a03520cacc8f19b630f44ac832317e903560cf8549032a09ec0d0889d10be128c26e8bdb01aa25220cacb11193a257c6028cf706a201f426e8747112d061607186210a9e05a445a88bb117a26f442d8899030a031403d84a30b1613744a28bd705da2baa03dccc115fe30ec03d8956830b0d6c6f040e581c6039407c835b1512055403c826b01ce29ac5428a8714b223dc53889750ade137401a854706e9039e34b8893113a2254461809b0b2e061440280e70269061647881e10159039e5458a3b069e15bc32b873281cb025405580d1026a23e454280d5144d034638d88050b1229c45328a1f013e27ba055c8b5117a26f444c80ab018b09ec34b40ab94d628e44fa88f700f701f447240458b9e1c943628b8905e6015c30a864900da057c074806b0b8e176421281790bc6188437780c5008a118c2d38413183a1c2c09b807b01562e4c40288bd11324f940d2826b0d2e2a1c51c86e114ed02ae39286150b9e1924036815f00ae01ac21280450826169c60e80c50c42034203dc7250c2a173c32486c500da1ba40af810d17120bcc02b806b084a065404a8c1d0b8e17640bc8e4502f6020420182210c4202ac03d80d1848a04849f240aba4564854054906080f7025403d907d24de4a1c1298435143901ee04a80ab2542428c219807a815702ac843843105c223bc5358a310646) (ReplayFast.packedGroup 6 0x229c11e4417821631444a64245848a45e2209c3d705f90fe6967843118a50fd6507916287cf146421e43e5879e1a321f0c24d03050ede41c934d105e21bc0f68b1f0da617ba1d0c3b70762122c247859107410ede417883325ee21141d083b5891a0fc21d1c3ff178a305204ec09d07464a5c219927c874710e421a926881f315d407c4033849e093401943998d624b021cbc227001a3aaa1c5c6b11e150dde8fa86b1241d0dce15f837286eb093c9504373a696074a1b6c19316a10d9e11482271fe10d8e252815a86c3091c3d7402f893600bc24e435f8bba19021adc35b06120c1c8d2435ba4be0c2c8bf435996fe160c3cd411989de04621abcf571f1207ac7a7427f888e09fa1a9c251049e41621a8c655049e1dd218ec53107f64b6418e433796aa0cdc36243418aa6155c24b42fd8d120bf219dc33b060e0c2c91d433ba2ee0c248c8433786761c9a121c33704850c76226844285fb25349dc834084db0d746f0425b84da185c12d83fc84db185c20b841304da0c72175c5750afa0fe2171c15b034e131c24e42cd909620b41f8848d25c5097e79f9305259d095e42582cc833f14c41754195801e004c7df4167801e103c17e41359496492a027c135009e11820afc22b0d2504d609a844b0bb64b245da85230926057a09ac04f0896176c30d81670b4e04d41fe416782ce126a0bdc523033d059e291851702cd059620b816482cf056c260849882cb104c0ad41358902262a06fc67b06f21cfc33f83811c6d029618480c2809f02940278239004e037c0cb914a81bf0294027844b18e613f411c801d01be1d3c01181351e023cf47c58f1906ce4c7c7744135803a037c55d80a5009e112c11c874f004600a40cb9195211a4abc87b921902da0b1408388fc814b112c30d83fd0806007406f8135014903be355909e814b037c02786ab032e43fa027c5db0896186c1fe8403003a037c02784b1078e0f2455d8ce8809f112c30d83fd004e08e4027874f0046007406f80a501de100c09acabb08b103be7c79199212203bc8a640a58896186c1fe84030472007401380df014a2aec3558f2d19d20f5c3619148814b013c3618239003a00a406f844b0e9e008c55d86ab014a1ab409a82c51c964922052cf57058a029209acd6b01de45b2052cf0118ee3cf2027c621089631cc28e8529004e08e430d83fd06a2056c2018167003a00a406f85db009e04d41e384ed0d8602920a4c2c518ed02960d68abb0cf614fc38286c9053a06e40a480a50f9e1f4c968882b25da0e9478883d7219904d60d68abb0806176c1e482e309ee0e9433d853f105a1c1499f84b504ad013e225874f01be186c1fe8027047231cc29483510c421474213804f003a06540b283a30b9a04d20b2ce370f7e0e240b2404f8896186c01480df0e9e176c011867f009e1ce4551817b04bd0d462ed85b508fe133c1e3434b801e1e1c1d242fda77a060a06fc44b0e9e037c2ed801d004e0bf40b380db028a008c6398029047213f41a5835106a642448cc812d22990d4e356912b22f604b4834435180123d5c7c78f3d1e020d3e02a8f6486972d3c3598b030d661aac838812d23050d060f685ec860b3bec1268f5485fb0bc4182423d83d2095a06fc44b0bb6037c1c3816701ba0bf4013801d2721059e2ed844b02cd037e22585db01be059e9648027047231cc29484cf02bd037e225874f0c36037406f82fd047a059c5ee855d07f10cd614f8820864f09344a6432383ea07dc0aa42d183ea07dc2e982d106270abc0aa4303879e24a217cc4090c5d0bce11487ee81af035c45b405585820c1c02a42dd85ba1402176c29503a50ba621c8c7514c10b9e3568fee85cb05b407942db896213f448642d98ed6212c1f98cf31781025e16d88a505be2a3404b8a230866214c00a935d09fa0b7c546809714460b6c452843310a600545e084b1091e12744564097803a00a401382d9115e0b944754077812e01da16fc2df002e0b62172c85303d20054378884c85bf0b7c0118a2285bf214c00a876b07a2214c00a8839105a10ec1d384b1093e122c24c88ac820b041402842db85be22bc16d82d910a6005400b8a8d003209344758b3f10990b7e16d801b05b10b6e16f8a8d10a6005416d88af03d20a8216dc2db0052288a16dc2db105a20e442980150b860f441cc42df85b620b441c88530b86008c51183d1072e1eca16dc853002a1daa16cc5cb0b9e3e4a16ac015059f1d7c3b58845059b20b475842c78b9e1b34328849f067909e60ef82bd085209e215ec6130b9216da15ac41b13b10ac615f8cfa8543093469a412580de01c41108124850b10d4128935a828f10340a3800b10d50a0e35691bc84ff11440ad427b8d5a458213cc40307dd09be0f68e5a81df05b408380ef19c509ae15f82c32375099e35691ec82a7054c042425584a22482122c6ad232508fe1618c76842707ac00892e90e8107f6005876283e7004452641f1844e243a0f0c2291359073e16081848377338c3d08e2e83470bec39441a18c1a181a0cfc51702b5067624f8030832f176c3204195804614420c2c00703d227820c0cfb1044e41320bdc27f050605920bcc38106c105a6729803082c712ac612415f889621420abc1ad0b7904e60048ab2826f0f5c2b141358c3a4e2208fc529064d046e2ec8bb082230054322410f8baa)))) (q (q (ReplayFast.packedGroup 6 0xd3e00a85bd069e3e3a02ac1350c3a17bc03c861d002a1dac41c87690fbe1d6c3be85fd002a1da43f885df049a20ec7b480551f39181e21d9431085917fe0c0808b1e0117f600a81e90c060f4448345f7897a05221f0c6c3256504d609a83e1002a01e42de80150c4a08d412680551a6a07ac95445f1893e398a093c76b0eb621fc093413587c2005403c81350b7a189209ac01500f216f41f0824d002a18743b487f1107604d42efc5df077516f63f188ff0962127c5e08cf90b6710a42018bd287c318741f085f10b7a07ac2d945f187c2085e00a87690fe21f7c18c824d03d61aac92b9007060e089c10b43e18c3a0f842f7c3bb002a17543b487f10d5641c44c190a287c318741dd8079002a1da43f885d50bbe1aac1f08795003232448ab45df8b8200540188725093e33e4201883f0dc608842f8941f25cd0f8680583e12585160e0ce8cf880f300542c180230bbe160c03c801d009e17bc2db824f0ed21f7c35593c5213117be15081eb03d219da2efc5830b87175c6d545bd8d5642622dbca6f20dd16ce00a87690ed64bac3e9882d053a06dc11080e7058f1c94163459184521a3a061c3070185163e3598589a46a08a42c4458b8d5a3fea2c4c6cf20c9160e6b380788af3127c01892808aef1acc25bd2330782419223dc5d50aed109e83281b11ec10cae3568f7a81e71ab489f407981e608e403c832a85e71ab48024235a4923fb42b4906880f3175c2ed823500f20034003801d1dd101e603c872318122934011862280f3492492680791fd908d62ed85d70c3a109c52d83fd08f61c8c0f5823505e511ee924924d20d200545264427884e106c39181eb05e70c1c35682f3255d109e20d84032492493492581eb002a12da1e0c1eb054108d6392883f0dc608d423d42498a5e109c30e8401178a0f042248248884f130436b43a38c3a2f1420085d506b20e8c21387150e1e168c1ae8bd08aef48dc943805520f515ce1608cfc836307a46618d4481e718741dd80f3047206c493984cb04524d8c93a41b1804606c484584cb04524d8c84641b1849e15cc00e8577099606c45264577a4923e2400380c48ae7093c00e8e2b1f124f143eb9321126915c60f586f081e718741dd80f30656013c0118239211e09349e287db25ba20ec2b6d36325590cae11c832b24f115a600682270d1d03ce079823924e503ce0e5804f00464a9c84b802722a21f8c0b684b1257e0114079455da34e17748ba4493886203ea225c9f70e5e09ee0698b8e827f12a401840d381a609ec122886d0926157409f83cf002a29242ee844b08c710c4280413f8aba124c1e783ab03d600541769183027e118c4138b1500611576249855d1492177c521455d8aba176c521455d889600541c94493984e45f21fad3850aba12ea07dd35d091e2f02069cb8f0ad20fd413d85d501a6469c355919681a717642498245002a034c8cc824f01f6468c45c816881a715c4218824f0ada034a2b8c5d7231e1aac8c343f587ea15a6122856904f515be67d856d8dbe1b741fc45698baa21b422585690862005416c456b8d5a3d0a2b4c5d714850efe37184fd077d158e1e885008abf100c2fe455d896213f4985454f8452206229fc6990c9503c625e80f08a3310249ac450588621802280c7b9075e127c419849b108a32f227fc80725fe0322238c43105b10b3696f8602852f33cc1f9427b84f611a4166827b852e01f4122827b233a4d8c8d18029231e0f94010904484f74d8c14b807d048a09ec00a8029004a11c420486ad22fa441c8bb84bd171511561e780c0888f10c45e74297852e11a4166829789fe21b412285b1088e468c8c7840908aa212c14b9182888f172c22b8447048a16c403e86ad22fe102411480a9004240e227fc02900f913ee00381ef25d513de358904689db089c04544e1a08e005c7a244dd8ed6228226acf450d623ce214bc229267e1db414b934089a70f443f943938ece0e4a267d1910d6245da265c24f26621fb496893c4898f122c45944bf83d60bb225bc6890a090bb63b492eb0fbe0bb225ac2bf0309125e007931c8927285c8b644718d5a45fa233c1e908e101f603e846708d111c63b38e5a88d346ac3589182827f21c48be917703d604fa233c07d05990f7e1109340859b1ab45c242958816220a07dc409002a1dac16640d383aa2ce43ed86db182d01f612280fb00fa463c8b3917507be46740f5918326c6468c204856701a61f5c4169375267e0a5449a43dfa2ce16c48d184090d860f7c8d344558d863cfc8d3407d81f601f422a446588061f3203ec24500fa21b49b184638d5a45f48bb917f03d60f3c047407d848a09ec2d886c30d5a45dc8bf807d23010f7e1148bb281f727dc07d824507be459c8ba919d2306009c88686b70fbe4d8c415801d234637647a143df81f64d8c13d8455002a0914356917d22f645fc0f5822907be095a22ac6ad22d1110e20580e081f71bbc12285b10d86110c35591a71c16383c8b39175234608a407d8409266212349b44443848a0074221444ba34e111e356918088871b0c2d8844322e645948d08f4103d2005411480270f7632aa221c5b108861ab47a1916722ea468c0048229049e291c65b44438b6245fc8b4916122f63ce40f48e5b002a4d3412b4441896e10ea21fc387273110b61e8878e8847127ca1a423d8876) (ReplayFast.packedGroup 6 0x4264851883f0442132a1ecc3e107b1106602e863c87c30f8420c87690fe21ae43b487df049a4f140629252883310643b487f10d721dac425845d049a0314361925a883300ac3b487f10d7249044c186c325390f8601583e10aee1064285876b10960fc423286ce88331da43f887df049a4f1491f8983032e4a5a1f0c05d1acd0f76356926e87b300ac0dc43a38d5a4a0a1cdd2430d5a4a821abcf6306a31ab47c2434fa4de1ab4917431988120d1a11ad06703e71ab484341b98d66419a0d4c317126a0f620c0c6b31ff1038620584a101c100ae11c81b900561bd401581b9238100ae0dc818103e600ac29a8a290e9e06a4201844d0852005c585867318b500ae11c81f3005606e439641f3830206e40f985350e9e28a40d4844d2462100c2148673063107ce11c802b037245ea0c0c239030200ac0dc81f30c4606e40158181046a1cb40f9d069002a45ec51f81d18daa492a0c0c1b9002a07441a7874f145214d42148403035207cc0c0931d06ae0d4484543578e9e28a429a81a9049a2cfc7048fc4830306e41a78015145214d43a781a9046a41dc0c0804f0bca423a11ac74f0a6a10a400a835683e728a429a874f035208d20e8c015037207cc1a7874f145214d4214840303524c7433981d1145214d41a8423586a208d21a7c02b037208e41cd903e83e706e40f985350e9e28a40d4834f004e41da1a7c027037207cc29a874f145206a47fc856906a249ca0f9c02b03720d3c1d18a4103e60e6a1d1d03f03e640ea1cdc0151c123f2a1a7c02b037245ec8bb81f38a5e4b620dcc34f0e9e28a4214840303e60e6c0dc8017074506e635981f3069e06e41ee839b0e9e10a482491110bce2e0c419801325ba42f46f2935687bb0d3c1cd81f31452100c3a7842900320e8e35986731e910e6e0f9834f0e9e0e6c35981f3069e06e451f9049238a46f4126804f003a170c8e38f490826470a0f9c1b9069e07cc1d18a2908061d3c2148673002e2d021d1c74f085228fc1d186b313ce00545c186d5225d0e8e51f80190e9e10a451484030d6619cc00a8efb0daa3da20f9c1b9069e07cc3a7844d00fe28fc00b86b3069b48d47b09237045232ba0f9c1b9069e0e8c3a78535147e18741a6804f089200744cc8e1303e61acc0f48015054240ac80a85f320d507ce3598efb1ece3dac0f98f12874706e41a78a3f004e0d3600a858e83cf1b3c21c822901ef093c36783030ed60a843ad8a4d19fa08941a6889103ce1e2432f80f701090e0e8bb804f2301085e11593308373085c1c181b9145214d43a784290d66100c7e7800f263a0d448e143838706085c0dc874f073711342cc4383842e0e0c10b81b90e9e14d435984292092003c1abc24d0f5e37ac18141b9842e06e450743518c3a0e8c1dd4217842e0d3c113800d1452100c3af878300ca05143b487f10a6a30640a0434f837227da181c24d0f1506e624486b30056015203cc3d11251015633191c0805708e40dc8055005601e430e8015002e0c0c62d41b98472015401580790372001c18c41b98372187406d92488633005c7b241b98c3a06e4181c12305e710a41fe8403027106e600f86c30372005c7c6824f0ed21f7c6688f8e8373005c79641178c3a045c1fe84010a52082208bc45104fe08241cd4055847201e40158055002a045c0dc82b7897e422a0dcc75b0efa4b7c3b487df0ed6045c30e85fd0db2030c15b4117802a1da43f886ad13060f8202ac02b0472015403c861d002a045c3b4876b0fbe1b648458d752551045e00a82390c3a045c0dc82b706061f7c18c9068856f45240e8c0191f1106e60e581eb06ae00648a44117802a18741e88929249241a43ef832681b71dac36c405580aa00ac03c86c301b600542de90690f2a493206dc0db002a16f489540db802a036c36181e90c3a00541e889290fbe07440e5823906a2493206dc01901b608e478086d51f15036e0bb852f1ec900ae359807901b600ac00a88310d56005c1e88f6c81b701e4179802b003e005400080171e4e07a41e8803a80d34f1441d925280570bcc02a8079069e005425c80e30756072c30e876b10621da45e0885507921f4c21483fd0802106420a84fd0a52056c248849f0056045c06e80db053a01a415b81b8869f00543ad92d10efa1dac3558839226641c400c85fd1ed90bce17987e9002201e425086ab002e1dac416842d1ed90bce17980790d561fa400884a10ed620b46c3878e85e7015403c87e900221dac416861d09421d1420183ff07fa14a436183ab0242117c23e855480ab01541a78079002a16f41798fec869f015410b40398bda0f7401c405580f2015400687690fe21f4c2de82270ffa4cc4349834f2491015602a8079002e003435587690fe21f4c2ff85ef0ffa3e5a082c3c9020917fe006875b0efa07a41e8808b1b9604e22f7c6c3044e4cc47d045b3833a427a1a7c6c324990b9e1739006842f1acc09ac6ab1fe9015609a807900aa085c1a785ef0b650d3e00a834f1e022cec781434f869e00542de421780aa04d400a80790ed21dac3ad87df10721df410b8139011617f42018221107e039a10bc0150ed21f4c10b8f030ffa3b721a7cf890ad23ba202ac135002a01e402a834f0c1601e409a8055069e16ce1e8801502723d1c2d985fe8c1716f4780434f869e17be0f480150541177e7b584251ed1)) (q (ReplayFast.packedGroup 6 0x1a40db806b01ce103400e854d05d9039e356902304264262035c1e7005601b42258069036e07cc03583c101ce040483b8027003a40c42718f0087830a7c18b86ad20fa00742b48f0081cf406c80b805d0b1101ae0f3802b00da112c03481b703e60f0420685d70d5a16c40738a47195607a47db86ef017e01ac00e8f04881b244483b43c180d206dc1e085d70d5a16c4073871320450f067d68335202d04060ae8100845b0aac06c41018a66395c0ee88a9020221e20f3c6b300d106de03480f7849a1ebc14c8cfa80d700043c0876b110e1034116862f00d60192034c015005603dc0f3806920ce41b483581eb045206dc3e9882b10921814758906880d30f0403443b98b224902034c0f703ce00ac036844b247e0ee49249251093e494c034882b07290ee607b867c869b10d427e935c83cf03dc015806d0896079c835860520d2494424f8e57096214cc2f381971cc6419218cc615107e2d1c20186870ee1079e0f380f7005601b42258319069a093434793c504421f7c3ed884925ba087c17d866712c220fa1a6d2491cae12c4299834d032e1c943208b7f24661ce439b88df18b2100c371434d8c42112492a431981ee0f0433e41e781ee00ac18c906681ef1b0c07b85bd005601b422581e70756252c1a6906f20da093c20484ea869b178c126834d0daa1bbc925925b1cae12c42c788a2869b1b5433c41e781ee079c837906520da093c114883b0fd64c845e6801d1df5079e2de80f703ce0d341dc86b904521fac3b69321179a007412b8f648773112492d434da46a48e42bb834d0032449a0f3c545003a1aac93081b11ed903de015806d089616f42cd80f683474c041f740f781ee279c2f7906881ef03dc0f381a30bde49320d1c61504a60ee42b7924f1cae12c417481a307f115be129856e877313f429987e10772493a0f3c1e718f117be2998e570bcf199c06a8b7e8bcb1a1c32f40f78b9218543108e45129603dc91b45bd805601b422585bd1cae12c483386ef049a179491785e724821ae43f692df07661b0c4b145e7a45e419c2f18621084a490c4a5858f0765179602e8027248244a492285778aee35d2084c1090d7600c22dec02b0b6f282491e458f90664e1c96e888b08722984662865f010a19841a4822516ba1a9c1864577a5a61ae22b8c9e720d114a63028624860731a457040ef886a0fba036c0ef00da0c0c25cc3d1000e1dac459882d08bb12c473b842c87bf15dc8334303802a0f7c294806d060603bc015845d097204fc16787690fbe41b42f386b7212912e622e902f210207ac83386b70fae04fc2b3908288bb08d423882cf027e12e21efc015060614a403680ef005611742de87690fbe17942b8876b105a1da43e98031093e0e9c67c83cf080641ac41f829f07bd1176181806d01de03a422e4577805607ca294c01501de01b4181802b0aee14a400c8471059e3c1c2128f048aef1da43ef80191e123bec2a68b9a8ae30b3c84a858903d6163a294c0191dfd03a623882cf01d112e6361909c81d316dc21280e8896b115c810406d860603bc015806d0aee12d425c85710a52001c0f48769059e1f7c2f792ed027e427a2f7c13f0bcd14a60038528897303bc181806d0aee001c0f4805d004e12e42f3876b19861f7c976800704ae427a2f3c2cf206512e6015830300da15dc013902f20ce001c27144b58aee001c0f484b5004e1da43e987df0bca1d0400384b88bcb403c80a86b7203916f680c902f2102205c83344b58aee001c0f4805d004e12d42c4858f8ed21f4c167874120d91626167901e896b40648179067053e12d22bbd065096f001c265406d860612dc0364571899212ea2b4ceff00ba0b3c7824555a0561ab481b4529a05e42042b89066897341c4835902b03d61d9c97644b786060074327445d860600ac11a444d8d5a419a181c01506050b6e9c282db0975109e9a18602864f3dc40138f2a86072bdc18180ef00560c9c3ad92d10efa1dac41c85fd05b23d8a193c75b25a203bc181802b084e113425b8027064e1172226c02b01de0c0c213875b25a212e2213c75b25a214a42aa81e9084e017401382cf225e4bb492e4427884e109422645558a523d8402e82cf1ed114a63ad92d11ec607a4917802722524bb492244cb83d20bb225ccf611ece07ac01381d30c663c9a23dc2cf2501117e3ad92d11ae9109e213923688a3009c8a24303802a2bdc1814419a2861adc94b43b98772210a181c01508320c0c0158419063200648948795248610943af92dd0d7245042fb929e85b310cc16c4419802a1064228875b25a2009c1e0845da25a35d492b43198eb64b4418c4451883212da094c435025110660158418889b0b3c91a4419883200743af92dd0eb61e243b5884b0b1209342d8821f175a11ea224c43501ed106600e922e87c305b43a943d990664b7466240ef802a03ba0e8c6191c2503be0e8862501de00ac0e88ae1060710cc094c24d26ba0c0c09487ae8773094c21992df25a2222445183b9265d07460e88604863328b491f41d1805603bc5a98c688373122c3c740ef837203bc31241b981de06e40e84069849a1f7c3f8806883a3093406281d0837303bc0dc824d018a0f0492441b98c2a1724722824d018a48c2077c02b07c20f640dc831901dd0f661f0841907b218f42858031032e127c98186ab0806) (q (ReplayFast.packedGroup 6 0x8648ff407d80fa175c555421380520a8c0e8c07d0b9a115c02e876b0ebe0b3c425938720ba489c12889dd086a03bc50d80850442100c2ce8fe280fb00a401383d722320fa410985d700ba0f5c215807d03a20b3c9138b3d20b910ae928849f1c0247f21ebc21300ba0f5c16791b687af084c02e86c30d5a48a483089e9245507460e88212866f170419b417986fe05e2177c2f505dd0ec630a8b4686732e94326411b8b9a046a06bc33901ad00ee0d6803a8727003c3a84351802a380217bc5d305ed0cb60048ba2865347ec3569222864f0c9c14d9202864f1ac45ca43179596412216ec2dd23950bb684f86a921410b7e91286a924450b7635691f2842700a410942c78d621ab496042bb8d621ab48af421384260a8e358829b8d5a48b211ec51b0879089618587c284473fdc3548ff4842b3dbc3548f6c842700a45ca41ed8b4e11ba0e7c76b039b20b424583a6807307b41eb8dd9007225320d4c0051e9102c605886b3026302c401d86f4816302c401d86628163470401dc015007501ae69c829a807700ec0158329089601ac488821280d700ac01d81310652112c0e780b100da01ac00f83ab00021ab43ce92a91cae4944274849f21fa0a7c0678145084e1342098c131035201ac0e780b100da24440119272835300ec0158329089504c6035801f00da00ec0e7821500d600ac0e6844b0ed21f7c11181310ec61e8c000879d24a2127c72b84b1053e1ab406781a922a5088e0f48b9b0de2454a0e6c3070ed21fc410e81cd053e06bc37890b2839b1da440180c5053607341764215839e00ec058806d00d6072c8a4832d21ea2d0c00092a7264218642ed863905be171a0e7c4bf0075049e00f9144807700ec09380b100da01ac01586ef039e07ac1e7804b002e3db416e8215011e10ac66187df10fa1ad49e284790bd908560259244839f03a40f48b1724ad04c600b8f1a807701ac01d8007004607c201dc06b004604c4093806b03e2073c0f583d7007600020e7c1eb21a630343ef92ed2471049e0368351225a07ac0e7806b002e3c9c00383d5024e44ca0e7c1cf00d507c600b8f6083cf007c856413180da01ac0119232825f005c7cb40eba6c61c9434d86e281631acc05840e9802e3d9a058c01501d208f419387690fbe4dd415d81eb25d60a7448789ff042a092c1148225044608843ad92df03e20e4c035802b0aca03ac225812f016204c40ae8797062e05fc21384ab057102c63ad92df0aca243c11084a115fa33e420180b103cd04c61518dbd1b724eda097cfe91fe2065c7f940eb8ec61edc2858131025e03ac2c684a10b2a0a8a074c06d00d600ac91f801501d20f3c1634351803e01aa193c06b0d56007c89942c7805601b491f81eb024e4912140c4290abd06e60dc83b0847b01b433e41dd881633e20e7c023003e449a0accc792499022e3f490d680db01b4163891100da0b1c035802b039e022c0ac801724a2127c72b84b10242178c00a860703ba0a7c4a18bc108e200047008cf925ce0f341e5842f0f3a0b7c06784571a7a0a020eece570962494424f8607189506a60a282bf1bda07720acc08b005601ac03682c7039e005c0369251093e048400a823d053e06a40ac423d802a01ac01184648353089c20581b4811700ac035806d058e073c00b808b1cae12c4928849f035200443038e0108e2177a0d4c6071e25022e035806d0056073c0d49251093e008c0088f611c0233e422e808a839f395c928849f0962005c24681cf064e0a7c258823d06a10c9e3038f16839f295c14f8e57039e0afc0c28350839f0c9c0e7891e891b494424f8e5709623d8c0118607245d0b1e00a821384260b1c26583c18d66316a163c21300d60b1c1e08f6503d2493c58b8467803e44aa163cb35058e0f4400088b309164bdc21641a38806068a163c06b058e022c18bc229004648d2163c615062e0004045829d25ee0884163446589963c5222ec22116ee48d2224c431049e2ce2213c52d031e04f20d9c49f036510362ab84ae880b123471041a98046434a0acc76b0ec64b9c67c8769105a1e841128407080a1f4c3c780cd019e13940ac87bd035101b600a806c8783008c918434794ae4352036c06d068e00ac22583c108e20b3c25c82130652177a1e0c06d068e00ac225806b002e12e43b48f630fe2260c4b58f81084a0e6a1d6c8371056117421d42f98862109c72d406d8056112c0368347075a1bbc0b4832905f2492a194c76910061fc406282ed0d2607340d7829a85f31dac4258769110a1fc4204896b045214340ec8ce907e2398472e82f9065210bc21583cd0a064f320b4c7690fe205a401882fb093e08742328cf8875b48f43b487f10b96260c4b5928f251a1a641cec61500621c9424f805f0c910d1e1a3802300d50d1e10986c3068e132c19543479ec2119c91b41b78ed6212c2058e211d5a33e20a6c14d17d101b635980150056112c03681b6856f1104922406d80da28220dbc1b703a215120dbc06b036e084e00b806a836f079c23381b683cf008c7b041b7804648da074c023245d01b6285806c81cf077c51582bc80db01b41a3839d098d01b63b5935d10aa20b424883ad0f1d01ae00a806980d600ac036844b00d206dc0f986ad01ce03a472b92510962127c731909881d31acc15b40e78d5a1acc074909080d7079c015806d0896) (ReplayFast.packedGroup 6 0x12c426084c50eaa1cf400e83bd0786035c356825281af05b406b820907f613f412a823f029232544d7425584aa0b14161846c84a746148b48383058a09343958bc281af05b406b800f18f608fc0a487f123fe0d4c90140d786360e349ee8abe80d301f45f1807d12160c7429880690982131412d8209134e126c06b834c849301f430e806904924dc203ec25300fa421c129807d08990316062824484a70a6c12982e4853701f4129845100d22db4129829b00d201f41ba810d248a4a8487880131685094e1ef841100fa094c35680272251094e14d806900fa1ab49218253021a4354009848a85cb01f495186b124890a6e172829a88332624122441196da01a214dc07d05350f7e03e86a90d5a491a1a9c30b14c10b9603e802905c908360078fd883630c2c3e0406980fa01a402781b1248a06c4034804f00fa46fc01491f70076083218fc6c3247d06c603481b100fa013c56941b180d206c4034807d009e1ab414dc029242906c6358803b009e06c2106c6a9248d06c603e820c80d301a427c80690c6a0a6c0348be1053600a40348353172a1aa40d8831e86a7480c0d8842a853701a4338806909f201a431886b100520d4c034801505360f7c2988027003a457c8928f33058207a42089385216d0f7e1ed86ad23550a6e00a8b4305350f6e18387c086a701a41a943b986121f021a9c07d06833084358820d8d5a4a8a036c6b1211101a611c807d00da226c014820d00d247748df91df0ae646c2034c07d113601a453e42e58d5a47da106c3df20b104b6889803b223901b6013807d047213ac014820d025a14cc72b85e706820b948fb806d237d0d0610682e5247e47dc1dc91be85cb2b4c1068069242627a4908420da0b201a4825412d89d608e413d807d005213ec17284b1093a13f40968145135e1da43ef816d06da007410685d700ba0d042df8e3107b50836131820d08320d4c54783070b723d8a27dd11300d2447220cd213248610648ee42e598ee0b9490a82c323ed13ae11c807d005213ac01d8ad489d700548d842e5807647748ef911304a60b92272c28d00e911fe00990b888f3004c867446580123cda0d4c1a91e26001c85e41a9802206a203ec01d00f90956561839f1581064e00a86f28187064c24e40bd886a095203ec07d157601f4061847f00fa002405e40c388ca139403e8507004e030c23680090a0e0c1408640c389d6030c356847881870024061856a89d7141c004874a88cb119403e81010012003c31b44e580fa124400a800915b1138e00a8d30899300540099012898f1aa48704491802a00247a4448d802a35ea23fc0091df511e60048f3088cb0074232807d08f200247b7447988ca01f4354846f80123db2236c0091ea9119600e807d0d62002422fc6ad1f491176004800f1de110f6004800f0a0e3b8a215c01d1edd0c7e00e8f6c8253006c283407d804e04a403e855481a71f7c3f88c6280fb01f409480d3063e1744386842b20e241bc162876707af093c0ea431f863e01f409483d708571ab45a190a287af034c5b6812908de18a218fc129059e41b2094c42b00fa10f40698129063e1192094c42b00fa10f409483d70562009c8ad843504a60c6411086ce88571ab4215807d087a1da467d888f004e44c421a82530dba1982215c45f00f90f5e21e842b08ba0f5a232c02722650f5e3b583d71096009c077840922ad117621e80d300fa1da43ef83d712e60c7a215c45d004e10aa22ec43d00fa0b14356845c887b04a45b680d288571ab4167912e825304a421592d909fa1dac42587e109f104a60948465172d10ae09482130bb604a403e8641004e1da416787df1b26455a094c07d025210ac3b5846d058a49849328253087911b603e8cfd09f10c7e3b5884b0ed21f7c2368cbb058a498450d831f26e511b6167845d058a4972215c0e308fe01f21e3c6cf18fe0a821a6c1c708da0722094c07d0252117c2ed86550855099e15393e2825301f42ed80d315560b3c35680a52589034e03e83c70076034c824807d078e00ec56580d380fa099c1e3803b08f2034c88b91f1069a4b62069c03b07d212342648e5701a62bdc09491c6891b1ab4888447980fa099c1e3803b08f201f41e38267058a00ec67e86ad238d11e68e4847923e1099e03e83c70076176c167936304ce47121e3c46f0c520f1c237807d004e2e5c27c8253091649943b5843c89170b1467e43c788de2f842ed864108de01f41e385db004e190435491350aee497a1e3c01d078d11be237863088ff0aec623847984a62cfa237c02708cb01f415882ba820b1024082445d99fa0b3c92d43c7a3923db492e822903d21d8435c43418682108423f8477078d10f621a884b11221bf43f0442f96620722215c2cf01010f5e16792c284331ab495d4213804e2e5a0e8c027057501f6014807c832f497c354925c81034984320925c80fb0334193807d01020b3c3b5884b16da1ab4915922901de286c2018fe5047620fa082c7d9074901f603e80cd94ea415203ecadb064e01f4040c769059e223c8fe81970b9e0e748ff8687086a197a03ec1d1064e01f41678081027e2a72040c769059e1dac3b187d3105a1e84356922921a200c40cb85cf053e1d0424f839d09f607943c780cd010204147af41d1865201f601481d1059e1dac448821320aa480c90091fd00fa))))) (q (q (q (ReplayFast.packedGroup 6 0xf4479e44b38db216747ca447b8d663c021eec6b3181104062198c30800f04041ee80070aed0e8e35883a287bb1ac4080800707471ab494543798d5e3dba195d0730d5e41a218cc6b30c3d040612a80078202001c8de82d580d20152080c00700520c646d7922f020248c424582d524690c66003802924660c649178379065628649cb432b8052001c8329233063248bc1bc832b24690de611484090c76006c7b0432b815248da18cc007005204ae6b382392461042e3b68cc4820300a46b340078052001c56740a98b9e185421a82510632088466280a90fda100c44485e51a7d001e01486430bc600a41bc810b0d66001c00d848b0656172c08085cb07464e5c3b4875f0fe24e1c422812b08f50e8e7b99275198608a43f886c3198a49da080d26724d604049cb822921c649b466284b30fe1001e00d810b0d6617642f1802926c6172c2258007272e112c01283a3002a0f6c2ca9280874749dc05e9138800f3dc49cb800707b649b2195c011000e179a085c5e300521acc1ee810b0746006c1959273272e0b5404b432b802a15e4928849f0b260caa2bcc0151ee6164c0ce857887470d7c2258b0b002a0e8c2cacca904ad15e67b9872124e9042e1ee86b30bc600a400d8015021615e42ca8cc30ed61d7c01887f110964e1c24f812b0b2649f22bccf731ef23dd421a81e10bde3dda085c01508960cac3b583db0dca20b493e82290af2042a2f3cf7302023c521eec5e300520f722caccc30ed61d7c42587f1270e04ac940872124f90de601486b306f216547fc43798052089c00d86ad06f23dea2f1c0290bb708e458645bd82fe13d406c45b98d5a2caa2cec5d90775166e29a874f027a16144d3459580d2162a2c7c30b072d163678686391e5d131626290008a9f1da42a745898d5a4a1a079c06901e515de91d85738d5248e22b5c56b0d523db42b7c00708c515ae7b7800708c63dba2b4c0171f4915960d491d48abf061c09d44fb87a213ea2aac6b124e1153637586d08a8b007c28644cb85561e32264c2290c5d068e018883f093e068a262c00d103511466958d2f103911262048138887f127c2164407881e33a21fcc18f0a6d0cc618a8331087d0f7e3598cb881db041c0768ce286d7492492587a91fd90d261e783d11efd0ba650883a4835319540d442dda3ae0a0e0348282858701a456741a9832206a40348ad0835306a400e82c283530b7416182e908d2470485e8f4903524124250876b0eb61d7c425882d0f124b7408591c30b8646fc5ec812b22c10ba601182c281071acc04142c383220b0a16ec19108a201a41ef42c3a37a1acc8e7428589fa211a135c3cf164509a6298802e84c70b0c3bb41918322471c0c88c4084bf12941b541918996112412f83ab05ba0fa4134843107c60ba41288191050a098c1698bbb04d646b406391c8850b0f8c16e812908e106461f4911103220a1413d42e988e20fd4264425f87c60b7422480e309960fa418b819104f6097c14283f50efd0a1614283070989097e1f1847105b9064612886ef086212240908e5709620ba4985825f259e0fe41a484071066064435e428587d213f42998285060e09ea265c3e305ba112423883f500261dfc86283090995112616e83e3003e005c1f480210a8a11c45f58491091a0afc5e484491cce09ea2a2c32d0cd9118e1e88462898b131424e451b87a250d2286c5310936127427484d10afa2df2285c3d10a071274211849a85bb0b7456a44fb9cae4944211c4b108450b7616e83e289d719c45f044cba186404c21c881285bb0b7435486b123910b7611c82dc898b12c417443e38cd61c020e7c1cf116506861f181a08983100c339448b8bb216c2237d38d010911a635986f485fb0f5417e44658872197a228c4510d521aac8f24451a3e61abc8f1444d802e3d2a215c4391e8d104665287f103050fae21483fa87870f0c8df43dfa3b21aa48eb43c3a35a00ac5f043bd8c2e09fc0b283fc87070f54459408380d21bd403480290106001c35684cb2439020e00e80690d62020a1bcc00719862062095c7e1086a09446fb8a6081073d5c01d8f9080ef100c3af87b5270e05b44d7812b07d6051403b808286eb01a47c74167881e09341158167157a17a49b3429985321eba18ec06919410b9611d80a303fe1de215dc6ab0942437a14dc03b08c1096e0348b6d08c101266448049223d09560348460849332848fc40c3801e030a034c02300d108fe0ef83790e3906de00781b684271ab491541d1801e232a0d8c5e7093905261478778828f07fc0e240d788122b5a061c40b261a3882052ce93028d01a603482490c6901f615d8b9680d30924034821304920744034c0e300d209240528469049200a4052807d009e030c930920124ca0c2c58c801d08dd030e03e804f01861da43ef80d70d6225cc96340d787b648aa061c16d01c60b4c034831b0012035c15f80c3060e1d5455f40d7803a3d7a052c3ab00fa092401480e300d2035c05286ad22d2122c1c140a5801200742328f45014a3ce206bc029049201f402780d70ed21f7c3568d7523fe06c490140d782da035c03e804f049200a4071806905a6098c18d80090292007411f42538d523fda11fcf6f08da0c14162830b176d052607182d300d20c6c16180c3860e030c55f40d7875601f402782490052038c03482d304c6) (ReplayFast.packedGroup 6 0xf3c62b813f00621b7c3bf85f0826b01a4945405f80be0baa03bc22100ed02068ac842522a900d62bd8198800f04a401a808117c2001c01a808120920b348df8433026a0ba48e1848b059e4712174c3cf0a010b3601a8081026a08e45f040fb886603ea09ac0350102470401a8663010300d43388007006a064430c859d000e00d409a82390252020215bc2db15b902060c893970ed6020413482cf23b509ae3b58269905a20e41354135806a11a208fc1351fd9032630e811f07fe1004227820881031dac4168097079e01b64bb88b280b70284931403580360054003806d006a3bec02d808109f618d2040c06d006a41a401a806d13cd00d601a835f000e016c036803501020324219812281933dac2498f650bde15aa040c03506be016c0648035000e01b41d5826907a202044b187b9093e494461040818c2e02044dd882708520b32134c05b1ec6078630b8268819301b406485b7006a173c2bc40c9806a01b402d80070b560f4423083ab00620ba424f87b8806b001c036805b006a10cc0f085631ed21024064884125ee0e5424f92510429078621981230b5500d6036805b006a078415b8f6324820d0436185fb247d078603685b7006a01b4003805b08c21b0c3a78a290852100c98e81391ecd00d6036800700b600d40f08301068214c424e84b1087620bc97b808086033d8c7b48f6b0a6210e424e84b104520f641d941e189f6078201ac03508c107be636924c806b01b402d800707560ba40f08035248613045144035800e07bc01a924083df0eac1748daf145207bc201931c83c30eac1748f631ed23dac6d781e11ecd0ba6214874f12c507be92a803524a501b603681ef00b6001c574863524a2127c0d982e9194e10b2174c3511e0906ce1af85ee80db06cc02d81ef000e0ba477f84fb00d90ba611c85310936127424f84b10a360e2a0f7c00703de0b640f7805b000e0c0418c86b105d10c663b487d30ed620b41808e5724a22444258849f0d7e0c6436183490f1d0c662f4863921dd0c0629882b7270a1274258876b0ed21afc41687d301023c7431c84b285d312e47c342b7921615e20f7c00700b606cc15b86b30866048473d81ef26b90ade003805b03661bbc3598121086639ec9ae85410ed620e4564807b0ac2135c235851310ca180c22841b3800e016c359876b0ed21f4c230882d036600c424f826d085a3df2136c5cf0a6a1d3c2bc8358836720b4136928d1efa2a041148639085a3ff497381b321d909b64438daf0a6a28a430e84030db24a9411484c9164a3aaa0f7c5410d622b2403d8f911d6e3acc2b083d308d637ca06dd09b084a4282040c5311a9a10b202dc05b0922016c04080071e72278c25c917a8103016c00380811df6036c8338139065a1024837835f20d9036e02d8081000e15c477d8139080605c4314408180b6001c04080db0ed6212c0f782771ec604047b741ef8ed21f4c3b5884b107207bc1fe826d07a201ec1ef426d97f6041418f924283df3d8c2198e7b26ba076420184fd1ed220fc0a9c66704da2dfa06dc081000e016c13b87690fe2036c7b780a10452054c7b440db8c3a36bc06d8f668103001c02d80810ed620e40f74081810211820dcd25f0d5e492a040c00700b606e43b487d30ed620e41d58daf060210ac0408bfb2492110492b4081856e177432080810882492a15bd24d088249820dcc76b105a20e47b281b91ece36bc1bc41b9875604dc0dc410588660f4408241538ed21fc430b8221044e3b940bb841b01b614bc7b38f6f057a0d4c7b540358452331454181530fd600d41c24153887209440a98cc483df07bc15b84330c050ade5a98f6483df48f415b8f62834723fc21187e282d3495c04ec6ab2491016e00a8007075605a402d844b0d6613dc81f8ef71b5e14bc8209385202229fc9a882e880b705a4003833503460c1c3b5875f25ba25ac02d809d00da098c1af832d185d027643f8839075607cc1cb81ef012e4e5c18c848b013a180a18cc4712139016e3b5884b1dfe3c141af86e51e0e088479f805b080620fc78541a386321d7c96e896b0ed620b40d1847a83df0f540f78e270bd638942f6433582d210fc003833509720e2a19ac52f270a14bc3af92dd12d60cd42f38138866b3c1477a8177066a3b7221fc16915d1098e35890a0834710b424f80310d6642320b4c00704c6112c3b5876910961f4c3f8816907b625ac21f843326ba040473d86e509fa08849c285e30b1a0d7c0d18fa28b1b1b941108307072e3bb403b80250b19178e41c8602887f1da43f8896b07b60f7e25c8f8306be3e020b4c00704c6112c3b487f10ed6212c1ed830712d605a42f283de82d3001c131844b0ed21fc44b5876b105a20e421f843316a605a430185e2887f001c3598f7d087e4a322f4d29d1f0610fe21f80308bcb087c219810116a61b9412392b11f224ad411082791c4e4aaa131c00704c617941d5876b000220e4416932105d21ac47a283fd2352186c1af859d234a2fec8cf42e99b5e0ba42f3c40302e11796131800709721da43f8896b07b61dac25985dd0c36171c06d809689673e6c30b84b28af317749e14263800e098c3598579004a44243b58839018246621fec4390c05098e003876b0ec620e43d180250d66098c09c84030c061184214861d07f9098e79682631f1d178e4b58f8a8af3)) (q (ReplayFast.packedGroup 6 0x3fda07fc0ff15bd07f61e39066814b08ac367876b014a00042088eab110e1e0412588c50c5a01943fa832f06f60c344088792811b2e94046896501464c7c0118d20828f17440a340f1858a03c208ec11d03f9051e0aa81ab028d096e30d8e6e84b309643cf8094842f004c1e3419582aa07040a341698c32017209ac00f00263ef2025c003003a174c025404f8d621ab409a404b8d5a000c021804f0096003c0ca404b8d621ab40258169047240320b4c04b04b608e407b86b10d5a429c10b812313b205a4960421781ee1ac413080172149012e35686b3200a096c35686b301ee09842308ae92566276436184030095013e356804f001e010c0cac0131f81013e001819501ee1ac4356821705761dac41682c11ffe4024806804f0812115c41290068583000c3b5882d109603dc3568017056e421a15dc6ad002e41f210bc00301ee1ab400b8631210e085c7db425b802e03dc3214217833a110a0cac6b30086065400180f7002e2ba20eac4091049042610381091b4505a6201888282570f1c83741238c3601762ea9370809f1da435680d32015000e2e981230006013c7b080690b55013e35986ad06ea3dea001c2c10246010c55d81d5025601a402180030c3a013c722815902d2093c209841705760172001c0690006047a02ec06900ba492c0ce8416800701a4001876910961fc42db8b6d0886096c0ce821684b710142214217a496085c926412b8256096a137cc61246d096e7f4922f0086434c205831f036e48c20eac33f00d21ab435982c1024640140218abb00d21ab435987690fbe097412d826f03aa175c95441d58ed21fc43ef806903aa008c1bc8182867f0b0409185db0d5a3fec3568b0d05e706dc93742c182460b0412a8576858309541d1405d80d2492c02e924883ab01a417982c103aa093c2b642f380d24d8c95741cf8f5a1032091c1cf0c6e073c091804315760cfc179836b1ec6102c26e88831ed6115c7b3436b95761ab413083571f42102c22b88831f2d09863b487df04c10cfe11c82f3842a0a66358845e84c3093c14c83d6839f048c0218abb04c1048e0218abb08c2073c0918c5d07a20bcc7df8ffd0272250c204849f0062400a179c3d11aa204e4416840b081e0e9c0ce928c8247010c23081cf18ba18741798122839f1acc3558abb1eda0f440e7433988a608fa08ec7a12651010e02180dd8ba6037205bc415016d037606e84a90566047219ac0692471048e0048122863300242b140dd89520acc25d80fd01b90a0e1418e468087010c23042f787120e1c15682370f4d0bbe0ae8e1d11510b861568ae48087174c0214287a4663fa4832816724690a0e6d39398840b003c203417385ae4ae2024c3cf05c1010e0e580430091058e1e78283076e1b7c21d410d9056212415b404389522e04159817305ee010c06e40c58632002406240c986d648c2025c8832551012610281cb009204343e38b81056607941438159066a013c3618b0f02d20f3c02586c30c0a01fc00b816301920bba024c20503961ab435983390f8e2e04159822103ca4acc19a8ae900fe007c8cc80490d264c9c3f6433986720acc586833500462ba219cc655040a18742e381cb07561f1c5c082b30bc20cd41e9833f15d1023619c931f011a2592102c393040a04340ac8b6d161d0e4e102810d04bb1acc3568b0d04b64aca102c2050f8e2e04159823b03ca09741c985b7066a05a41e783950097493c834804b08cd0e5635583a1081249721c9c25d040a1f1c11d82b30d5a1acc9488335255e4aa45748409002e2b5c7c7410d849e043212ecb8103ca0acc1038393021a093c12e43938d5a1acc7c7833500122ba43788394840b08141c985b702d20a5408f43938d5a1acc3e382b304424a44802840b0725081610285b7076609763618158840b2e04100820703ca1f1c11082b3040a1ab435983c325223e3c19a86e50de20be45749199229a4acc12e81a507390ece21880d300b220dc424840b07660fcc2478fec80b30164069428380120a0c58f43df801e060c3b6825681d303a483542b7801e102c4b68e20837f003c15b417389524e143e38b81056606fc365870702e500e6004803887b305540d283d5831a381204cc43901310f4e5c082b30e4a4d8c2fc8758866b071c19a81c88787003c0048ee8877707040e24393801e0e4c00042ef85de084219cc339263e25944eb817680f3002403c433f8c3a0eec2fc86cb0d8e12ac08b833e873b061c2af8e0506990e5600f914c84bb08142e6825d0e7206ac0e281c904022cc212ec4db040a173412e8259035610ba1c5c00918c10e160078c6086f3093c6854189846207040d281891c090a3e147821086b3034c8c04353814240e21a8c42903b50d26184884e866b08840f29366863f004c22c4319801213ea106c01504190c5e30a8d3e860306442b2426783224752102c20504cd0bae010800685d3173c1ce42cd8456191a0c9c193062d0ade6a8826883db168c0f640efa62a03ba0c9c193000e19ac8d981310dcd03ee00980fa8133180c04c846e821f13cc0874283a69a09a20c9c069032606448eb81910505064e003806915a2064c2758adb00562b5430c8691056e1ab48f683e523d10ade8e183e52389064e275842515b600ac0c98ad30785064e219824d059a03dc35682b7017e064a166d1c92386) (q (ReplayFast.packedGroup 6 0x16400180a502de08842058bb321ba184c02e40a5808600b48698fbd052a436202cc043005a0d1c01680cb02c6032c01680cf01e2032c01686ad008643a435885d30086049c00b8409014a016425a9024824f174c021840900b205a422b812682d31ac42248f2081e3032c01680cf019600b4078816380862a9a078c0cb0d5a03c2093c4491e3903c6021802d21d243f420483e515ae408c00b8f1e81af1acc06b40cf80d2033a06bc6b121f5033e3598043146d032e016804321b610240658069003a435c55d8cf90ebe21141da40cb808600b486984090196033c00b80a52029033e2048f13157604144f59015097a079a065c04321be00b6065802d003a033c002876900d20eac2e980d304b9033e03483c0819700b4034801d0ba611842d58b6d000a31840ac40c5803a000a039c0d702e500b6016834f005a032c57180cb0d5a00b403980cb0ba6004c1e39087002e3e1435880cf2546093c06240cfa542115c95140cb805a01cc2e980130196318492140cb8ba6115c1a04073805a0d3c0168303005a174c03980130196005c1e381f2819701cc00985d3078e00b435683572532421c5cf812680e700b42e9801300e6005c0fe4073a48a48fc0b18f62805b00b406580cf0ba601cc30a8725014608ec32585f526c501ce065807302d203c40b7822100261b3c15d40f182d203c403986ad0ba64a1c1c58f7a82d303c403981690ba6005c00983c718c229ba0e6cd970ba607041dd81c904020c4a0b4c6ad0ba6004c630876b1f424b0c41682d681e3032c0b480ce819700b406781cb01e2032c0b9c5d302e503c601680cf0086072c06580d78c32174c39280310296028c11d80f102a219442ab82af055207fc25781950b4a1ce45bf8711034a14e2065c0cb00e6035c00b86ad0ba6085c83e40d78d5a4a0c93f80d71ef506e6943913f1792463a0b9c6150e4a052c051823b02e6192c154828e8293174c0a441518ba64e0430c8725006208ec5bc864b094a19940d38b7e8197032c03980cf002e05420b9c72505ca3a620a8c1510d5a174c10b909882a324ec2e986ad00260f3c1e385b3128503ee359872281e318642e980f0819700b406780730ba6032c07d81498c2a1c9474c80a30476052432540fb8196014c2e980130d5a1dac3b4875b18c220b443f87df0efa03ec01c817281f73e5c0ea8f9a8197174c0e58619019603c6392814b014608ec32582a90d3a0842065c05300261ab43b587690eb620b443f87df0efa032c01c83d1180e4aea065cf9703aa3e72039c0cf00e6032c00980f11ec205bc11086cf002e4192078c5d30716115c91b40cb819e01cc06585d308ae005c00983c718c241ba065c5d300862aec3b483c701a6174c22b906f1ed6007c89880f124c101ce03980132466174c06783c720ca07c456b85930812127c018923480e701cc0658151249203ec83541518ba6004c1e783c70ed622cc0e6906880e7005c03940cf82a20e8c067415182a2033c2e98013078e18c20a8c01708c2054406740db81b642920a8c27705310206040915c819f033c2bb412b8ba60f1a067c12b019d029612680a48257005c00981098ba60f1c31a40cf819e00b408480130ba61dac3b4884b01a604ac051823b03ca34d4123827903dd04ae009876b105a04ac1e88c07037104ae7b48be71ec90426067802d0026174c1e3876901a6042400f812b028f0b3c212906c8213004c000877b0ba61da406981090c42028c21285df03ca134c898410980260b3c7b4912f01e24972067c0730196005c0098108819701cc00b80130ba60f1c3b5826920d501ce01680cb0026174c03983c720d241ac57e8efa80e7004c02981cb028e1dac3b1814b014608ec41687a1053a374c1468ced00e6051420180cf104a128492440cb8026014c2e981cb078e1dac3b48763000220b443f87df0f421dec0a3814b014608ec14e8dd3019641ac01c8efa8197004c00f8ced028a032c13480e9020e44b20a3c0010ef61da43ef876b10fe20b40a383d10072301c92941479ed207547b3411d8ed609dc13480e88213174c1e3832a81c310cc41c884b052e228a052c4330ba60382016c02d069e0424052802d16190426052802d161d029602581090ba6029422b802d1fd2102c08e8031093e000c2f7816f1b4645dc110829d04c1047601681090ba6029422b9237246a3fa412783de821300b41d18576814b012c0168fe9245e15cc91d85d30006080c0528031093e074427e8b7f0cce0d74081c1ab1826051a052c02d0006005c143402d809600b405292431fd6174c1c240a5805a02940018feb0ba6040c92087250062042424f923f02a216dc43384b1053a395c08e41038ba6103c22b8883247d02961a0802d809602940218135005a040c2058583008604d40528103014a102c2e9805909f1040e2e98c611fe50296052802c81c3040c63f8cce814b174c0218135014a000c10180e10e4a00c4084849f03a2219c27e82af16fe1ce40a340e1814a06dc23040a5884a3fd47f783cf04a60994018402d809600b405280e11fe1029602181351b3500b60018043026a174c01683c7002e41b2016c409058a010c09a8003005a1dac42583f10ed21fc444386c101490b1602181351fda0b3c7f842038406363a160c40b09fd098699c84a72651002e0058e9e823b0474122424b994a) (ReplayFast.packedGroup 6 0x1fe400340f98ba615e2078c0cd01bf000c01d819281af07e40e340d3897a0e0a067c069272e49c2065c4f1095d03262998457036102762e8809c818f174c61982d1077500ae001802a818b47ec28a91f4816f0d0c2918338813b0c8c0d58c1e8133094404c4055816e1acc04e800300aa0a6c04e40b98b8a17046c140b78bba092405b924f0006478c01d86b1256d02de001813108b5028600181308073005401c409d813a02842ee8ca08143177450a409d8bba0922045c4311d0d01e6662920a80af1acc90340518062483a026c04d00760954017404d80060b54017403983260024226402f805e00e401d8576807300bc00191bc8067000c3b4876b059e00043ef887d105a474c3bd842500724742017c051053601440178057006601e400a803b03961da43b584b90fe209a4026808b044208a405b863526ae0d6c98f8177013a25a2045c6cf0c6901e600a85310936127424f84b119f22f0420183ea8067000c019827b00ae014400a803b0ed21dac3f880790452212c134808b013a252c5e084b1093a13f41f9834080f31b3c0509072806700bc019823d00ae014400a803b0ed609a403c82210452022c273809d12962f04258849d0932149c1b1409d884a30a2045d24101c241b203cc7690fe21b3c9989067023a051c83740338066014202bc051002e00ce01d84b9042900be028803b08c2014402b8015007600bc9c2853100f2022c113803280f3005c03c803b09da027203cc4b91dc900be0288079005e005402b80b9044e00ec019cc7b0d9e1fc41a99072805f014400a805700f202e429881e1005e126c30d849f002a0fdc0198cf8817300ec7d5824d01720e343d740b983c20d9c3674079817201e402840b980a2022c11380570076151405c824b037e1fc492c9331003a498a05cc58f148902761cb8d0f09a9022e01d822280af015c14d407980762f7a02bc03b044600ec0db8340809b0c147b7804d1e71014600186632382000c0c9801704ee3d22025c6130a7e28ac0ef4043802e2aea016c61b0686114c4ec801d056a0dbc29185170412037c252849901f20cda011cfd7084a3f5200ec5cb04b5000e0018069003a008c2e18460800700b4025800300a100b600e80230006012c02b84610d8618742e980430ae20564069883700f213342d5802d078e0064009873480af000c2e9804321a6085c832404b803a08e402b80030095015e00e8239000615dc011801d024613e40218635005a2e5c00c8abb021100b62e98043018e085c86f40038006008c04586c300ae00b41ee40578006008c04586c302b200b602185d3002e2aec63040038006008c0e68381003a02340218123003e005c016808b022e14bc0b885ad0dd212946398cdf092a10a40cd84b10c1e079404e86ad03720d541b98056813b010c55d85d3178209ba045c043002e2aec2e98c61011500b6046801f002e048c0e685d3033e14c4016849b093a072425286bb09a2169c0d0408b803a008c09184f8805b08f4298818d027a126c0a784a500590146021809c8047008c0288043011602762dc801301ee2ba2045c01d0472008c028804b8086300c00980f70c61008e011808b00a2007400181cb013a18749b885e1009603ea04ec08b058e0142045c023003a072c04e85e119de022c230409d80a2022c00e89d90806195402185b90eae0972045c051003a000c2e981cb009617841528003003a023435686b1188e4b14945824f05fa15a2028c051013a41ac011808a813b014402190d9002604aa045c05124ae0274028801d0006174c0e5804b0bc20a94614405180a201a4045802300a3014405c808b8ba6010c2b883c70026022a05cc01d0472010c084801317bd016610185d30382304c0ca4051802e00742e981cb00a201642f082a508c1016600e89d90806010c55d813719d1014600e80030096174c00e81cb0bc20a940218abb18c213e2025c08d0ba6186c1b783430b8e14bc28b817b094a153419b402d84fe0fea001c0c50096010c028808b008600b4001805b003a437c263852f014901460018019005a0164018801d0006016c052852f0086147425784f509e216d40098381002e02e402881e505424ccc67a9070814b2dfc1ae866680b30164230405b8406174c0814059805a000c00e861726e2072c05285e102de088402c801300b5029600e85d304b6004c08489d9080633a461483cf00ba0cd2016c04b005a010c09a85d30192029463090dc819300b4001804321b63ef486c801702ce4052016c04b018a00b202ec6a9247500b602e80a50ba600b408f838502b10296091801c80bb00b45878043026a00b43b5882d0192128434583a680b7174c3af876925ba034c02d835880b30064286402d803a08e40218003026a005c084401d805a00740218346803b01640168043019601a405285d726c6035c0658059014a175c9b1805d039a00740348043005a174c7898abb21ae4384284838b26ba0d4486e40cb814a016402e823b0146032c74c85f50761032e021802d00b2029421280cb00ba08ec0b780a303ca1ac4875910105f23c82065c043005a016402e823b014a05bc0e680a303ca434c78982f907a2437415e828103b5029605280430396017402c8073005a010c60140a5808600b40e5805d00b201cc8708043005a2f2a02ec0c50096010c01690d31f7a)))) (q (q (ReplayFast.packedGroup 6 0x75c30a809080e329f405386b30166199c17d8071004e0224865801300623aac3af80010442211497b883f0806107c4128f3f019612bc90b810f243502ce0138533033a148427e80890b9e00c439284af09e61b1c14e86b32196004c059911f003e249c06640b383764d747ab84330157005c06640718062395c2528070814f029c00780ab0062199c17d8eab04420ec441f848127b502ae0538a7d09fa06740e840a794fa022437781210d663f7c5c88e570962004c56480cd002e02ac77140958d663f7a044c0891bc60c72044c0ed014e0bac2e8808904da027a046c11b0df61822044c26d012a0bac0d98089011a2c22053c2eb014b17449cf861500621c9415984ab154a0292044c61507d202242e782eb00621c94552809f273e0acc25580a58dda1d6204fc2eb0c2a2a943928031036608cc11d81cf062e30cc0d581a5014a1c442908739041616d4257408987d20224029809583660bac049c031107e1f1c0e74089907e100c04486b3004e06cc01882eb21ca127c063801312f20292048c725018e0ec438887390eb902260d9818080eb494472b84e90a6601c630a872526be199c5bf857f01aa0ae405c406f8ca2192c24087d480af251c3044005a25a495c7b390d9247e001422340559ed6495486e913124c200140694041a41a1ab48fa403f8d5a013201ec06901d900d602691f4804f03f423080270f2e00d429a81370aa614b40ad809f084100d60ae813d006a009c09b87970ab205fc06c85bd0aae015c0ad818f031602ec1c79390806b057409e8027006a152c1788074806b22a4188830f02ba04f401381370f2e15642ab82ab02aa0a4425583b102b610842c2874e804f009c1be803511520c441774035806a14b40a0403582ba00d42d685af0aa2154c2a58071007a05742dd801f0b7d00d601a803f004e0df41c0824101120c4430a8e0506ca293a01ac03f004e0df41c0824102ba05dc20d931f0a3e14ac038890508fa00f409d815a804f05740208027006a0ccc18a859b004e0574020803f05d6088401a82fb06660c5406f806f080629f440084fd134e168c09e858700aa2dfc210406f80aa01040ae8027006a0ccc03881090b7e055401e822c80ab010401f82eb02ba009c01a8333062a037c17d82210b4e269c27e80930e1214d453e8801080601c40848487260e0902013c041003201bc01384450121009e04a82ab007e0bac04a829d00de0104053822102ba055408a81090516062c10480270032057402a815b0a8603d42a54055880600fc0c980fd05d616bc23b808901be015453e80cd002a04ac3d283ee811303f4044409580de024607a80d8811314dc177406f804e006401f82eb0082029c110815d1c0a04f417d8333062a13f429a870b0a4214b406f8a7d00de16f4044815a80df0aac020803f05d63814199831501be057409e853514fa13f417d815505120492020c01f02ba024403780b3016a01c423b82ab00820252059c15d012204f400b8e0506621484213853500de02cc0ad409182ba063c04885ad095a04c2048c18f01fa00fc037829d04420574048813102b6127c05a8071080606d41f140558c320152048c141012201bc2da80b3813e02ca02ac0550cfd02ce01f81350a7501be00b803f02ba05fc06c85bd095a007c9cc888d071e0e1c12085cf09960c547028145031e0ef201fc15d0226005c01f88a9027a06340c383310f8e08c40e085a9054e058201fc7c7007e15ec702852d0226005c0ae8237062a0dfc00f939c807f00fc2a88146807f058c3cb811300de02cc0a7803f01fa14dc0ad85bd054e06941ea81c082c7044c03780b3029e00fc00b80fd0aa636dc3ff853705c221a41ec406f829e00fc0ae806f00e208ec2a98420829f044c00b815d0b6a02d4038801f08ee16ec0a7816181b24e6c5c0403f8226057401f852b02c21054491416182c200fe089802102ba04f401f809181221d3a0b0c51f02b60acc2de414f82ba01bc08982a7038206340bc80948227044c001814f02c2009419341138226053e0ae87f6822705740a781130b5a16d42df8163134e14d4210823b014613942ac416382ba0454089c14f02ba058408981890f2e04dc0ad85570aa6152c03a813c8227044c15380d882c305741598b8101b20bd49cc414f82ba14b409e85850e9e2e1c0f64147856605fa0a2c0fd115238142a883f8828303f4230413b8956152a07ec4a901f9022604480cc826f1564241879681fb152c25d80fd270a13bc2ba806909a10226092821d0a2211f43f88681109204ac1f9407581ea05742ac8057011201d49c88381120104d621081088263066400b85ba8213057403882890f2d00fe08482ef0b9a00fc17b4057807a156201fc161070e0df40e082ad038600fc0374011802248243588639241e4cfc0988a7d0472015a098d2090d66095c90340ed8d5a4832033c2fb0282050c0a2816b00ce0a4c07641058012041201ac141006a04ea095c12b240a10d4905412b887210cc9094127832246ba091c1170a5102762e8939f035602740e2405b814a016a08fc6870235047611081d6822f03c431a410985c20bba081d06101e21aa483140fb80260b3a078c0f100d2193a078c0fb047203c40348235020641bc4a583f5202a004c2b1801b1df5040e11c823501f61ab485183f52046004c23840fb81e2) (q (ReplayFast.packedGroup 6 0x14600880250242000c0088051012a007c08b80a70192000c03482d901d9029e06e8003002629a4863409189fa054a02cca9d23f9014601280108083007c0664035a3ea3d5408291fc8023004406e804100362aec0198011006a01043b580e10087008408b40418066004401a80dd0006010486380fb002647f43b5842504d247ea020c007002200cc01a80030546037400180691cae14cc30c9251094a13442d387370b0215f438b82fb062201040078abb002601647dd40419cae12c430c8023159203c412c83610d0900d62e9800300d200d49cb8040806b000c034837701ba01a41af803521a603ec91a403581ba0d7c358806921d603ec9424011800e00cc034804305ba010c03480350076008c48882eb23ea00448644035808601a4175804f0069010e021801500860bac3b58655059e09a402880910d86029c02691fc814f0c9c05084b90d623e7c00b80da8123494c90f86ad0121014621284b901c203a4356811280870bac02180a700a21dac16782690d6202d48f386c323dd02d6212802323d5029e00b819280a3138c0138110808701348d6403380d200cc0288a7d009a0424019800700a229f402680a70d62010c4888027098a4782021c04d057e1ac4021803b002a43cc050829f2112061400b8f868087064c8f080430d8614cc8ed83cf0a05029e0288a7d009a029c615405185d600ce04a85d30229001e003800300a2033c028802101ea04640038051016a000c092803304d60b3c90f403380060024065803309fa4e1402140338012000c1f8884325be005c0194125800e048600181068233040400341078d860c9a05ac425016904060018cac816b000c0db80d1000602d419340f5800e000c06a802100a1033e0108a7c80a3001c2e9800300d20db407a805114fa091483a9137019e4e5c0b6830b00360c6c06e8f7102320404871405181ea0db400385d300a20d7c9cb811700360374034812506760c6c267811900d2041c090412580d244f455d82ce820f01a40b6897b020e03ec7bb4121a15e43ac55d822480a303d4003800300d2040c8b5911b00a20374864405180d2000c00980fb044a4824193805102a2127c2218fdc8203041c4bd40f5800e174c00180f5022e040453e8115a72e0d02080c2db0202006c55d82d882030b6c219800302020b6409983e100264342080c655220a11fc1678bcf22e2157432040f5800e000c07a824522d20d7c00d811722fe041479c40f586da001c2e9800301ea29f49cb801b063603747b18119022e44a492390d5020e05b49da40f5800e174c07a835f272e006c06e8abb022e1d7c49388450a1e040407d925e81eb001c001810305b6431c00982d8800f112c08a8193000e03d4090804d019a29f400a82d88243064c092803b002a0482092c307000e033453e843305b21dbc099938502da0a1207ac069022a001c2258035000e064c07a842500d21ab493f920d007202ca08dc069006903d6003819300d200e407a811b14f903d603486b101e9045617581148237005403491f50b2a482208ac44b022a005408d803b024301ac03e411b822a01a40208015064e09ac3618328822b2b6c034802f00d200fc8eb86710d8647a400b8cff04d501ae02686e5057e01aa080d0e102024052089c12f2131043e0f583cf0ace2e84417887d06e220ac2588e770f1d04268e6803b0aa903f6015804e81ef01a483240f58076028483f40ef82fa121430440e785920b2c0aa40578b9a015c4a3848502f9036600b848c81a7034c86640d580d20102069cfe1004e45ba065c409002e3d6a064c06923ea09ac8fd40c38ba60baa02bc1f70bb2015a05dc43d0046032405d8b530185032606481b71dc50326219856281873cdc1608fc681773d5c1608fde816b05440a440b3897e0132058c3dd02b1029e04a812c814b2d0c02640a181ee013204fc5cf062d02560018a7c80970fa43b48e7b0fe210a402580e7047e156c350409384a210c45418ccf073e2772048c6b1012101ae03581af0de1024601d92c0811301a42bb40838006092203fc8f51e7d01d60d682ea80e7094421a89dd01de16840424071961a2c3a029c3c10b5500ce7af84551eb1008e02986b3004618542ce805300662852029c0230b9203240298033012247e2029c05300461854552803300e1014e01982eb00a601c603882391941014e01185c905d600cc06491f88067000c01d80230b9203241f14023804600cc041804d00460eac048808900d2328a019c02300d20eac04880030112328a011c09100e608e40118a7d00e201d40db8fda804701cc928849f1cae12c411c80030076037c019819100ea127c3108003002e04447318cf923b6102c01140338006473401c807f00a6009c00b830100663d2a03fc003007207747e84073812201cc0208003007616640504073812601fc048807300e228a42018a3f0a6a025409c805b1eb1025651484030e9e10a424b809480e702448fd80730e9e28a451f84290806125c7ed4073812247ec1e791f914fa01cc7ed800f018613f4247838300b63d52039c091004e01ca03fc0930122328c3598091012601c451484030e9e10a403f8601242d01fe0c88193235a01fc0384093800602c2048c26d01221744175409185d602440d98093014a027a048c5d10476028c41f886903ea069405181f50476) (ReplayFast.packedGroup 6 0x4c06e8c02805f00140de8001188e038c0648066803b00740028327000613aa006c069005e003400282eb006e06f427c40378036001410a850705d6001423180310682001430b8aa5185100c6283826a803b007402680310d5a10943588005006e4b02018c01d006200de00a826a8063010401e80050d6202d484d401d835a0bac006c005064d001e2d384c2800b001400d800d000e185498c8069003a14bc02885e0803b001c02d8004801b00140038d490916000c018805b001a127c27e8a7d003207440008fda800b00c42528007001a014400281b116f2069a006c52f0fc62e340394005827e00340008031093e2aec00380030c2a01a402881b109fa007455280051fd20744917400580022aec02a826b0009007653e91ff08e2046a006c031094a1c941f38615000e4c642e8800300d20b8c2d38b7900e601440d884fd00de088401285e114fa1a7c04f840307e2212c3b6801f01e202ec03c4007801a00dc0348007027e0c02003c00f004608e401883e7094a001c171869b05d1003601b82eb00760034036805f14fa00742d885d50062129402381a70361007601b82eb00760034036805f003a004427e81b080bf185403487e311fe13a424f805f09a1007653e801d001a01a40e8849f093212c4062406d80da00dc006803b05d60f9c12f81b105c614bc0238a7c80db00ec01b82eb004600c41f3825f093e0b8c2d3869b00e60ec453e809103a100de1758069006e064c036801d009a036409391af0ed6109413491b480db00dc00f8192806f0bac01d801500620f9c252806d02b6069c5c6803680db169c039806d14f901ce01884a50e4a4d8c2978165017206c2036c04701d6107406840478062127c392936300d217840d8869f077d0106015800303220054050803d022d00ae01580b3005629f400080470962010462c84090d5a0c9c02c80a92455011e0158a7d007a033416c802b019a011c0c8801309762aec867816f0442024a023c02b0426005400080e30192010201ec01f000100ae01280018d5a007401582eb000200f402381fb038e028c0eb801b0d62012c13b8fa4809707ec2ec806908ae03bc35d86e90936126429284d0808f00740108117007a0074015801b008e012c2bc8239188e0b1c1e7842a80971dac070826b2531011e283801c8003000400e86ad0036117201ec0c3003900ce0e38627048500063af884500024bdc3b4888500660074175803d008e012c03582b70d5a4a7a025c047007a00ac13587690fe200cc0db92950692057c3f384192535011e01e8033008e1ab400e802b05d61744135875f108a4a642058f3f257e4e5c1cc4047803a122c01582eb0036174401e80330d621ab49518fa508160cb402592c6807b1da44428033003a0bac01e804704721ac4035806d0c2e1672036c02b00fa1d6c96f8f9f07a20304962406b8456103c102862d0792047a023c033007a00ac13587690fe201ac0238f93069208e47cc40478056000497b8a8107a209ac3af87b5074e04e424f8403093605c427e853106b6466c0238eaa80d7007401582eb006600f413581bd0d5a3e5c95f809900cf0084091403d80360072019c02b00024bdc01983d100d900e60f18a2b03ad00ce015826b0d62007417580330b9a006c779845704723bbc2388ee68067007400d8eea805700ac11c804e805700cc034858b003a006c00e802b0042004403e80690a0e1d7c4228039007a045c0358073231a019c08e86e480e701f40348bbf086a2cf43e084fd03b20cec0d8918a80d73de459e8f3a80cf463493e83070dca01dc56b403d803a008403485070eb61e240138067007a439c039901680cf3de40398efc807b1d6c3c480010ef60074015802100fa01a401e8eab0442075c26f81e5157249f40399078807b01a4184806709fa14cc9ae9289086a41fa01cc06924da41d47b887c107b60ee41229271004e14cc03390e28067013c11c80690d5a0bca015c2c300ea0076019803901fa00cc01c803d00d600ac001801d002a1ab435887690fe24b144b591aa803b1ac40c9819113b20074016840323d6220c7ec406b800614c4035849b093a127c25880150ed62f044168429067a0fea035c1930686064201ec039006601f4001806b01021ac400a803c8103064c15a819080d71ac4001802b041a00f40c981911fb2276405b8403110647aa01ec02b05621da43ef86f10c2e188415f937503d2025c2e3819f00d6138201cc03304720a8a019c033007a000c0198069007200cc03e80a50d62000c034808100760044133408180d2004494440338066020403e80030022064401d86b10156005c00a80a51f4502ae008807d002a00ec05080a52149020653e803300fa0044040847105b202ac7ae408194fa02041fa84311576005c08180e1017a09441b4876d08fe087c043832705f605ac299814281033d7423c82db002e045a019c07d0066004404080090eb611c496f83d1018248aa040c003096e0642019c09514fa01f415f8033032207a40e983ad0fbd01f6040807d15e1032635680a680fb08e403e40b5802a0282059c239064d029e128876b08721d6c3e0889101fe1982040c0f30102006c35683e91e620044196915a8103040407983e9016a029c079803b002a02cc2a784710d62020205ac2eb026603cc1f4847100224482053c0110321))) (q (ReplayFast.packedGroup 6 0x41c000400d8012001c00a800d001e0f3c2818011059e29f429783268023001c01b400f801200540038005243e0b3c53e823905bd00360348007001d0026003800b0326000c193800b0326000c0038009001600440c9400b801600f4026400b800e0014005803d23f9002e005803d0019004600083e900a100360038fdb001a046a005c00b003e0044000400b800208e4016400785d6000407c8050800300640098007035a0bac0008009847229f2000c007003200240008041000a06b417591fd045247fc00580cd002e000400480410032001c0d682eb23fe15bc7aa400b82160382003c013000e0024000804100d2064401580f1003a006c11c80391296002a00ec013005603c411c801c805700040098019001201040028239004247f48ff8a7d0812022c015401d8002064400c80090082001403491ff14fa0944070876d04362e9c01a40138032002400080410026006c5ca401380260064004800100823dac7aa82eb03ae0084110850713ba3bea009c00107a2007400984f8803b006419340138002002417581d7004208845418116800f00040098191000e00240208005002a00648fe801d059e29f2015c0171ea9007600c800701650066004800100820132009c013000e0b4c00482070006007c0668003001200040208f55000a47f423683d1020a0c9c0d18a7c8027001c00480010082000c01885cd038e071411082b305a6431c009801f13ba0332003c00905d6001c0eb800905d607ec2e6800500ae0094019400780120bac0fd85cd0bb2001403480c70702075c0e380ef000e1a8c00c400b8012000402087ed0eda4b7c07083af07a23d8a000c00b0012001403482eb0b9a07ec0eb8025038e00040258576803307ec00d85cd0bb20232003c069055e1aec07380070931002e034800b01a9003e90686ad0235002e02680030d5a003c1d14009801201a40058019246601a491b8005246a1a2401080f704a2022411c922f1296298a00cc00b0012046a005c00900d20e8c00580210d5a0024034920d0006003e01d91d68017002400580f1001e1ab4128800500d249fc9418689047249bc20489f8801f002403485888017013c004c019000200940078009032200542a780188013006400080e30012003c0058003003e48840668045019210e419380130472034c53e83070a310066004804d23f60064004802120d64954012912d003a4364013917d02521e6200ec01308560f4400d8f668033002400582e680130074007802b008600ac11c8009009a0c9a004c2390002006400482a30006043c0c84009800209ac004801f1e0d00ae1e7802f005600c4000826b0032005455d80dd032100c602691fe805f006c018401d879e003c017801d0d1a025453e8191002a164200ec02f001e00fc08b800f002e011c0c88003003e000400e91fe808f10241e7808f0a0a055a01fc09514fa0644087804d007a4212017c021022e0f3c007868d073600ae1288aee803b1024024400f800a003c10c9252801f002c007801d079e06b4002802b24b600848368a8304a22adc21c8833270e4b74445808514c211942cf8275064211d437f822f24be1fec11c809b24820c64057402b8056008400080e3000a1ab408b80a7258500ae00080190a0d00760018036801f00140c8801505d6003c02c81eb00760014026803d0542098a007c00524a6487c01e80a12129002e015801d001a002c007800524a645fc92d802f0a62006c2858f68805f003c1c8807f248100ae015801d001a00148fe402b809a0076006800b001e1ac400e83cf001a0014000800f005608e400f80f101ca3d1a015c00d000a2ad200ec0050056466c95e8e5709620072015c00500824ae200ec001000a195435f8041003e4252006c40f0016003c11587e7001a0d2c03283cd07960f3c3c187850fa21fc44428183109e2a4431683250a8e09cc00e84d9112a165c37c871e803b151c38c87f10306213c1a28325093e08ac244865526620b3438f8be9116a02fc24c880f061a18e401581a90ba63042006c00f001a3004548400d801a081410788bd11321dcc2078139001e0f2c1e7801d1d2635fa00ed2ef0456060c13880ad0ed233144428aa90c59003600786f925de213a005c00f003a103c67c801d081e00340078489093e1264258800b074a22c4413400b881e08ac00783cd0ed6221c548802f0f0a1fc442782ff00162fa2017d339029a019200ec02f003a00fc01bc00500b100be00282eb005e00dc183823924820e44028925b0116006c7b44037805e08e402382eb000a49041c8810d0fe2087411085d300a24f0401b925a808f1ab400e403781163da2017c00d000a2ad492f401d803a009400e802f00020034007800505d6497c63d826b110a01ac92c402f803a003c002876b105a00bc11c81b7253d00be00787e7059e2a0424f88ff00363e1200ec00f000a0074001804d0dca08ac11391ec803b0014193801d14fa23fc24f87e72451007600780052452480412b876d02bd0036007848906160034115840f109e1fb43f887eb0f121e14415888100c2018c03293390f522a041d283a90c5618b42398549079a09f4251886110ba21643418899103e0dec26c843702ea0944043400d8dde00143588196800b007400680692472001402e401d801a0014027400d803a00341758005005e) (q (ReplayFast.packedGroup 3 0xec001400580160bac0d68003801a000c003800f0002006c004800507a2014a002c009000a006c09185d315760004215807b016215e4181400f8052000a003c0210005001649c802500020014003802308c1001e00285d1273e02741be82b3001d0016012800500520022002c8350756174c3e382b31866035c1108005004e001c24f8af2801f052c1414003801a003c0018c9a801f0004041400d80020f8a005cc9b00020922004c00100e1001e283800714220fb2003c6e50ed614f41e24005869a4e62000c001000a00241148007002a1b3a003c00b022d001600580050002037c1768001016a0022000c007001a) (ReplayFast.packedGroup 0 0x8461000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38237 : (runProg 6 (evenMask 217) (s38237,get4 s38237 0) p38237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h34 h50 h57 h67 h85 h89 h98 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38237 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3559,Z7015,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1028,Z5078,(R (R Z7586 u89 89) u123 123),Z1028⟩,⟨(R (R Z1923 u69 69) u97 97),Z5577,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2672,Z6328,Z2672,Z2672⟩⟩,⟨⟨Z320,Z3810,Z7146,Z320⟩,⟨(R u96 Z1232 96),Z5185,Z7787,(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5761,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2837,Z6578,Z2837,Z2837⟩⟩,⟨⟨(R u67 Z556 67),Z4773,Z7289,(R u67 Z556 67)⟩,⟨(R u21 Z1477 21),Z5296,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2302,Z5903,Z2302,Z2302⟩,⟨Z3121,Z6741,Z3121,Z3121⟩⟩,⟨⟨Z747,Z4930,(R Z7440 u89 89),Z747⟩,⟨(R u96 Z1645 96),Z5423,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),Z6110,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3372,Z6858,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3619,Z7049,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1095,Z5109,Z7619,Z1095⟩,⟨(R Z1971 u98 98),Z5662,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2734,Z6372,Z2734,Z2734⟩⟩,⟨⟨Z360,Z3839,Z7166,Z360⟩,⟨(R Z1329 u58 58),Z5206,(R Z7813 u123 123),(R Z1329 u58 58)⟩,⟨(R u34 Z2145 34),Z5786,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2879,(R Z6622 u123 123),Z2879,Z2879⟩⟩,⟨⟨Z618,Z4802,Z7328,Z618⟩,⟨(R u32 Z1521 32),Z5333,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2331,Z5980,Z2331,Z2331⟩,⟨Z3182,Z6763,Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4977,Z7479,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5480,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u48 Z2471 48),Z6150,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3417,(R Z6879 u123 123),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3661,Z7076,(R u67 Z174 67)⟩,⟨(R Z1143 u85 85),Z5139,(R Z7707 u89 89),(R Z1143 u85 85)⟩,⟨Z2002,Z5694,Z2002,Z2002⟩,⟨Z2777,Z6422,Z2777,Z2777⟩⟩,⟨⟨Z471,Z3879,Z7209,Z471⟩,⟨Z1375,Z5248,(R Z7842 u123 123),Z1375⟩,⟨Z2217,Z5819,Z2217,Z2217⟩,⟨(R u122 Z2991 122),(R Z6668 u123 123),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4862,Z7372,(R (R Z669 u69 69) u73 73)⟩,⟨Z1572,Z5370,Z1572,Z1572⟩,⟨(R u48 Z2350 48),(R Z6022 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,Z6789,Z3261,Z3261⟩⟩,⟨⟨Z927,Z5030,(R Z7515 u89 89),Z927⟩,⟨Z1808,Z5529,Z1808,Z1808⟩,⟨(R u113 Z2506 113),Z6202,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z6915 u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3715,(R Z7105 u123 123),(R Z268 u5 5)⟩,⟨(R Z1196 u85 85),Z5160,(R (R Z7728 u89 89) u123 123),(R Z1196 u85 85)⟩,⟨Z2029,Z5727,Z2029,Z2029⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6507 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z511 u66 66),Z4745,(R Z7247 u89 89),(R Z511 u66 66)⟩,⟨(R u32 Z1425 32),Z5266,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z5852,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3018,Z6717,Z3018,Z3018⟩⟩,⟨⟨Z714,Z4900,(R Z7400 u89 89),Z714⟩,⟨(R u96 Z1606 96),Z5396,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6066,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,(R Z6830 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u67 Z972 67),Z5059,Z7545,(R u67 Z972 67)⟩,⟨(R Z1865 u98 98),Z5557,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2626 u123 123),Z6272,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3506,Z6965,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3572,(R Z7029 u123 123),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1036,Z5083,Z7600,Z1036⟩,⟨(R u34 Z1930 34),Z5584,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2676,Z6336,Z2676,Z2676⟩⟩,⟨⟨(R u67 Z331 67),Z3820,Z7151,(R u67 Z331 67)⟩,⟨(R u96 Z1241 96),Z5191,Z7793,(R u96 Z1241 96)⟩,⟨Z2083,Z5767,Z2083,Z2083⟩,⟨Z2841,Z6586,Z2841,Z2841⟩⟩,⟨⟨Z586,Z4777,Z7300,Z586⟩,⟨(R u21 Z1484 21),Z5303,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2312,Z5954,Z2312,Z2312⟩,⟨Z3141,(R Z6746 u123 123),Z3141,Z3141⟩⟩,⟨⟨Z762,Z4938,Z7455,Z762⟩,⟨(R u96 Z1649 96),Z5453,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z6118,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,Z6863,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3635,Z7055,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u21 Z1102 21),Z5116,(R Z7625 u123 123),(R u21 Z1102 21)⟩,⟨Z1977,Z5671,Z1977,Z1977⟩,⟨Z2754,Z6386,Z2754,Z2754⟩⟩,⟨⟨Z374,Z3861,Z7174,Z374⟩,⟨(R u122 Z1348 122),Z5221,(R Z7821 u123 123),(R u122 Z1348 122)⟩,⟨(R u122 Z2172 122),Z5794,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6632,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z634,Z4818,(R Z7345 u89 89),Z634⟩,⟨(R u32 Z1532 32),Z5338,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z5998,Z2335,Z2335⟩,⟨Z3211,Z6770,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4998,Z7485,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),Z5488,(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6162 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,Z6887,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z184,Z3668,(R Z7084 u89 89),Z184⟩,⟨(R u21 Z1151 21),Z5144,(R Z7712 u89 89),(R u21 Z1151 21)⟩,⟨Z2014,Z5701,Z2014,Z2014⟩,⟨Z2781,Z6434,Z2781,Z2781⟩⟩,⟨⟨Z478,Z3883,Z7218,Z478⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨Z2230,Z5827,Z2230,Z2230⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6676,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z677,Z4866,Z7377,Z677⟩,⟨(R u32 Z1576 32),Z5376,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z6032,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6795 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5036,(R (R Z7520 u89 89) u123 123),(R (R Z934 u66 66) u81 81)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6216,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,(R Z6935 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z288,Z3756,(R Z7121 u89 89),Z288⟩,⟨(R Z1200 u85 85),Z5167,Z7770,(R Z1200 u85 85)⟩,⟨(R u48 Z2039 48),Z5743,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2820,(R Z6514 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z522,Z4754,(R Z7263 u123 123),Z522⟩,⟨(R u32 Z1432 32),Z5272,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z5859,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 Z3092 122),Z6724,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z723,Z4909,(R Z7412 u89 89),Z723⟩,⟨(R u32 Z1628 32),Z5402,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z6078,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,(R Z6834 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z992,Z5063,(R Z7555 u123 123),Z992⟩,⟨Z1871,Z5562,Z1871,Z1871⟩,⟨Z2647,(R Z6288 u123 123),Z2647,Z2647⟩,⟨Z3515,(R Z6983 u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3591,Z7038,(R u1 Z43 1)⟩,⟨Z1040,Z5093,Z7607,Z1040⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨Z2680,Z6346,Z2680,Z2680⟩⟩,⟨⟨(R u67 Z344 67),Z3825,(R Z7156 u123 123),(R u67 Z344 67)⟩,⟨(R u96 Z1247 96),Z5196,(R Z7801 u123 123),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5773,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2862,Z6598,Z2862,Z2862⟩⟩,⟨⟨Z593,Z4785,(R Z7309 u89 89),Z593⟩,⟨Z1508,Z5308,Z1508,Z1508⟩,⟨Z2317,Z5962,Z2317,Z2317⟩,⟨(R Z3153 u121 121),Z6751,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z771,Z4946,Z7460,Z771⟩,⟨(R u96 Z1653 96),Z5460,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),Z6134,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,Z6868,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3644,Z7061,Z158⟩,⟨Z1133,Z5130,(R Z7698 u89 89),Z1133⟩,⟨Z1989,Z5683,Z1989,Z1989⟩,⟨Z2763,Z6398,Z2763,Z2763⟩⟩,⟨⟨Z380,Z3866,Z7181,Z380⟩,⟨(R u122 Z1352 122),Z5228,Z7826,(R u122 Z1352 122)⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z6648 u123 123),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4839,(R Z7349 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5357,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,Z6004,Z2339,Z2339⟩,⟨Z3234,(R Z6777 u123 123),Z3234,Z3234⟩⟩,⟨⟨Z900,Z5013,Z7493,Z900⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5506,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6170,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,Z6894,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3680,Z7091,(R Z193 u66 66)⟩,⟨(R u21 Z1164 21),Z5149,(R Z7717 u89 89),(R u21 Z1164 21)⟩,⟨Z2018,Z5706,Z2018,Z2018⟩,⟨Z2785,Z6446,Z2785,Z2785⟩⟩,⟨⟨Z497,Z4733,(R Z7225 u123 123),Z497⟩,⟨(R (R Z1409 u89 89) u123 123),Z5258,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2240 u123 123),Z5836,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3002 57),(R Z6694 u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z689,Z4875,Z7384,Z689⟩,⟨(R u32 Z1580 32),Z5386,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),Z6040,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6804 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5045,Z7533,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1822 34),Z5541,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,Z6950,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3761,(R (R Z7126 u89 89) u123 123),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1209 32),Z5174,Z7775,(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5747,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2827,(R (R Z6526 u89 89) u123 123),Z2827,Z2827⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4761,(R Z7270 u123 123),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5280,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z5868,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 Z3106 57),(R Z6729 u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z737,Z4915,Z7418,Z737⟩,⟨(R u32 Z1633 32),Z5407,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z6086,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,Z6848,Z3333,Z3333⟩⟩,⟨⟨Z1014,Z5067,(R Z7562 u123 123),Z1014⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5566,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2659,(R Z6306 u89 89),Z2659,Z2659⟩,⟨Z3524,(R Z6987 u89 89),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3615,Z7045,(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5104,Z7613,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1959,Z5657,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z6358 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,Z3829,(R Z7161 u123 123),Z354⟩,⟨(R u57 Z1267 57),Z5201,(R Z7806 u123 123),(R u57 Z1267 57)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5778,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2867,Z6608,Z2867,Z2867⟩⟩,⟨⟨Z613,Z4793,(R Z7321 u89 89),Z613⟩,⟨(R Z1516 u85 85),Z5317,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2327,Z5970,Z2327,Z2327⟩,⟨Z3158,Z6757,Z3158,Z3158⟩⟩,⟨⟨Z775,Z4957,(R Z7472 u123 123),Z775⟩,⟨(R u96 Z1657 96),Z5471,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),Z6142,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,Z6873,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3651,(R Z7071 u89 89),(R Z164 u3 3)⟩,⟨Z1139,Z5134,(R (R Z7703 u89 89) u123 123),Z1139⟩,⟨Z1996,Z5687,Z1996,Z1996⟩,⟨Z2773,Z6414,Z2773,Z2773⟩⟩,⟨⟨Z403,Z3875,Z7189,Z403⟩,⟨Z1362,Z5236,Z7833,Z1362⟩,⟨Z2204,Z5814,Z2204,Z2204⟩,⟨(R u122 Z2985 122),Z6652,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z660,Z4848,Z7363,Z660⟩,⟨(R u96 Z1557 96),Z5362,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,Z6012,Z2343,Z2343⟩,⟨Z3252,(R Z6782 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5019,Z7497,(R (R Z907 u17 17) u50 50)⟩,⟨(R u67 Z1798 67),Z5522,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2483 112),(R Z6189 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3451,Z6901,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3708,Z7099,Z262⟩,⟨Z1184,Z5153,(R Z7722 u89 89),Z1184⟩,⟨Z2025,Z5714,Z2025,Z2025⟩,⟨Z2796,(R Z6502 u89 89),Z2796,Z2796⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4741,(R Z7242 u89 89),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1418 32),Z5262,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z5842,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3009,(R Z6710 u123 123),Z3009,Z3009⟩⟩,⟨⟨Z695,Z4887,Z7391,Z695⟩,⟨(R u96 Z1600 96),Z5391,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6048,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩,⟨⟨(R u67 Z968 67),Z5055,Z7538,(R u67 Z968 67)⟩,⟨Z1843,Z5548,Z1843,Z1843⟩,⟨(R u113 Z2605 113),Z6260,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,Z6958,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z300,Z3793,Z7139,Z300⟩,⟨(R u32 Z1218 32),Z5181,(R Z7780 u123 123),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5757,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,Z6570,Z2833,Z2833⟩⟩,⟨⟨Z545,Z4766,(R Z7276 u123 123),Z545⟩,⟨(R u96 Z1458 96),Z5291,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z5872,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u57 Z3112 57),Z6734,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z741,Z4923,(R Z7436 u89 89),Z741⟩,⟨(R u32 Z1640 32),Z5416,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),Z6102,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩,⟨⟨Z1018,Z5071,(R Z7581 u89 89),Z1018⟩,⟨(R Z1918 u97 97),Z5573,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2663,Z6318,Z2663,Z2663⟩,⟨Z3531,Z7002,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3560,Z7017,(R u1 Z36 1)⟩,⟨Z1029,Z5080,(R Z7587 u89 89),Z1029⟩,⟨Z1924,Z5581,Z1924,Z1924⟩,⟨Z2673,Z6330,Z2673,Z2673⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3813,Z7147,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5186,(R Z7789 u123 123),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5764,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2838,Z6580,Z2838,Z2838⟩⟩,⟨⟨(R Z561 u73 73),Z4774,(R Z7292 u123 123),(R Z561 u73 73)⟩,⟨Z1479,Z5298,Z1479,Z1479⟩,⟨Z2304,Z5930,Z2304,Z2304⟩,⟨Z3133,Z6742,Z3133,Z3133⟩⟩,⟨⟨Z748,Z4932,(R (R Z7442 u89 89) u123 123),Z748⟩,⟨(R u96 Z1646 96),Z5427,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z6112,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,Z6859,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3620,(R Z7051 u123 123),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u21 Z1096 21),Z5110,(R Z7621 u123 123),(R u21 Z1096 21)⟩,⟨(R Z1972 u98 98),Z5666,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2748,Z6374,Z2748,Z2748⟩⟩,⟨⟨Z365,Z3854,(R Z7168 u123 123),Z365⟩,⟨(R Z1330 u58 58),Z5211,(R Z7817 u123 123),(R Z1330 u58 58)⟩,⟨(R Z2159 u58 58),Z5787,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2890,(R Z6624 u123 123),Z2890,Z2890⟩⟩,⟨⟨Z621,Z4805,(R Z7330 u123 123),Z621⟩,⟨(R u32 Z1522 32),Z5334,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R Z5986 u89 89),Z2332,Z2332⟩,⟨(R Z3184 u58 58),Z6764,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4992,(R Z7481 u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5484,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2472 112),Z6152,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3427,Z6880,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3663,Z7078,(R u67 Z175 67)⟩,⟨(R Z1145 u85 85),Z5140,(R Z7708 u89 89),(R Z1145 u85 85)⟩,⟨Z2004,Z5695,Z2004,Z2004⟩,⟨Z2778,Z6424,Z2778,Z2778⟩⟩,⟨⟨Z472,Z3880,(R Z7213 u123 123),Z472⟩,⟨Z1376,Z5249,(R Z7844 u123 123),Z1376⟩,⟨Z2219,Z5824,Z2219,Z2219⟩,⟨(R u122 Z2992 122),Z6670,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4863,Z7373,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5372,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R Z6024 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3262 u123 123),(R Z6791 u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5032,(R Z7516 u89 89),(R (R Z930 u66 66) u81 81)⟩,⟨(R u67 Z1809 67),Z5531,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2507 113),Z6206,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R Z6921 u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3716,Z7106,(R Z270 u5 5)⟩,⟨(R Z1197 u85 85),Z5164,(R Z7729 u89 89),(R Z1197 u85 85)⟩,⟨Z2030,Z5728,Z2030,Z2030⟩,⟨Z2817,(R Z6508 u89 89),Z2817,Z2817⟩⟩,⟨⟨Z512,Z4749,Z7257,Z512⟩,⟨(R u32 Z1426 32),Z5267,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z5856,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3075 u58 58),Z6718,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z719,Z4902,Z7404,Z719⟩,⟨(R u96 Z1607 96),Z5397,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6070,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,(R Z6831 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R Z984 u81 81),Z5060,(R Z7550 u123 123),(R Z984 u81 81)⟩,⟨(R Z1866 u98 98),Z5558,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2628,Z6276,Z2628,Z2628⟩,⟨Z3509,Z6966,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7032 u123 123),(R u1 Z40 1)⟩,⟨Z1037,Z5086,Z7601,Z1037⟩,⟨(R u34 Z1931 34),Z5585,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2677,(R Z6341 u123 123),Z2677,Z2677⟩⟩,⟨⟨(R u67 Z332 67),Z3821,Z7152,(R u67 Z332 67)⟩,⟨(R u96 Z1242 96),Z5192,(R Z7796 u123 123),(R u96 Z1242 96)⟩,⟨(R u57 Z2086 57),Z5768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2843,Z6588,Z2843,Z2843⟩⟩,⟨⟨Z588,Z4778,Z7303,Z588⟩,⟨(R u21 Z1486 21),Z5304,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2313,Z5956,Z2313,Z2313⟩,⟨Z3147,Z6747,Z3147,Z3147⟩⟩,⟨⟨Z763,Z4940,Z7456,Z763⟩,⟨(R u96 Z1650 96),Z5455,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z6120,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,Z6864,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3639,(R Z7057 u89 89),(R u67 Z139 67)⟩,⟨(R u21 Z1105 21),Z5122,(R Z7628 u123 123),(R u21 Z1105 21)⟩,⟨Z1978,Z5679,Z1978,Z1978⟩,⟨(R (R Z2756 u50 50) u53 53),Z6388,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z377,Z3862,Z7175,Z377⟩,⟨(R u122 Z1349 122),Z5224,Z7822,(R u122 Z1349 122)⟩,⟨(R u122 Z2178 122),Z5798,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6636,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4819,(R Z7346 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5339,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,Z6001,Z2336,Z2336⟩,⟨Z3222,Z6771,Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5000,(R Z7488 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R Z6164 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3434,(R Z6890 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z185,Z3670,Z7087,Z185⟩,⟨(R u21 Z1159 21),Z5145,(R Z7713 u89 89),(R u21 Z1159 21)⟩,⟨Z2015,Z5702,Z2015,Z2015⟩,⟨Z2782,Z6436,Z2782,Z2782⟩⟩,⟨⟨(R Z480 u9 9),Z3884,Z7220,(R Z480 u9 9)⟩,⟨Z1403,Z5253,Z1403,Z1403⟩,⟨(R Z2236 u123 123),Z5832,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6684 u123 123),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z678,Z4867,Z7378,Z678⟩,⟨(R u32 Z1577 32),Z5378,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z6034,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6797,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z936,Z5038,(R Z7521 u89 89),Z936⟩,⟨(R u34 Z1819 34),Z5538,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6220,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3467,Z6939,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z289,Z3758,(R Z7122 u89 89),Z289⟩,⟨Z1201,Z5168,Z7771,Z1201⟩,⟨(R u48 Z2041 48),Z5744,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2821,(R Z6516 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z531,Z4757,Z7264,Z531⟩,⟨(R u96 Z1440 96),Z5273,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z5862,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3094 122),Z6725,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z724,Z4910,Z7414,Z724⟩,⟨(R u32 Z1629 32),Z5404,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6080,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,(R Z6835 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z993,Z5064,Z7556,Z993⟩,⟨Z1873,Z5563,Z1873,Z1873⟩,⟨Z2648,Z6290,Z2648,Z2648⟩,⟨Z3517,(R Z6984 u89 89),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3594,Z7039,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1041,Z5096,Z7608,Z1041⟩,⟨Z1953,Z5621,Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6348,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u67 Z345 67),Z3826,Z7157,(R u67 Z345 67)⟩,⟨Z1255,Z5197,Z7802,Z1255⟩,⟨Z2110,Z5775,Z2110,Z2110⟩,⟨Z2864,Z6600,Z2864,Z2864⟩⟩,⟨⟨Z594,Z4788,Z7312,Z594⟩,⟨(R (R Z1513 u85 85) u89 89),Z5309,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2318,Z5964,Z2318,Z2318⟩,⟨(R Z3154 u121 121),(R Z6753 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z772,Z4948,(R Z7466 u123 123),Z772⟩,⟨(R u96 Z1654 96),Z5463,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z6136,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,Z6869,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z7063,Z159⟩,⟨Z1134,Z5131,(R Z7699 u89 89),Z1134⟩,⟨Z1990,Z5684,Z1990,Z1990⟩,⟨Z2764,Z6400,Z2764,Z2764⟩⟩,⟨⟨Z382,Z3868,Z7182,Z382⟩,⟨(R u122 Z1353 122),Z5229,(R Z7828 u123 123),(R u122 Z1353 122)⟩,⟨Z2191,Z5811,Z2191,Z2191⟩,⟨(R u57 (R u49 Z2913 49) 57),Z6649,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z647,Z4842,(R (R Z7351 u89 89) u123 123),Z647⟩,⟨(R u96 Z1547 96),Z5359,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z6006,Z2340,Z2340⟩,⟨Z3235,Z6778,Z3235,Z3235⟩⟩,⟨⟨(R Z904 u17 17),Z5014,Z7494,(R Z904 u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5507,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6174,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z247,Z3684,(R Z7093 u123 123),Z247⟩,⟨Z1167,Z5150,(R Z7718 u89 89),Z1167⟩,⟨Z2019,Z5707,Z2019,Z2019⟩,⟨Z2786,Z6448,Z2786,Z2786⟩⟩,⟨⟨Z498,Z4734,(R Z7239 u89 89),Z498⟩,⟨(R (R Z1410 u89 89) u123 123),Z5259,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2242,Z5837,Z2242,Z2242⟩,⟨(R u57 Z3003 57),(R Z6696 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z692,Z4876,(R Z7386 u123 123),Z692⟩,⟨(R u32 Z1581 32),Z5388,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z6042,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6805,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5046,Z7534,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z5543,Z1827,Z1827⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6244,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3495,Z6951,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3762,(R Z7127 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z5177,Z7776,(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5748,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2828,(R (R Z6528 u89 89) u123 123),Z2828,Z2828⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4762,Z7271,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5284,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z5869,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,Z6730,Z3108,Z3108⟩⟩,⟨⟨Z738,Z4916,Z7419,Z738⟩,⟨(R u32 Z1636 32),Z5413,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6088,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,Z6849,Z3335,Z3335⟩⟩,⟨⟨Z1015,Z5068,(R Z7566 u123 123),Z1015⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5568,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2660,(R Z6308 u89 89),Z2660,Z2660⟩,⟨Z3525,(R Z6988 u89 89),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3616,Z7046,(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5106,Z7614,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1960,Z5658,Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6366,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,Z3830,Z7162,Z356⟩,⟨(R (R Z1275 u9 9) u17 17),Z5202,Z7807,(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5783,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2869,Z6610,Z2869,Z2869⟩⟩,⟨⟨Z614,Z4795,Z7323,Z614⟩,⟨(R (R Z1517 u85 85) u89 89),Z5328,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2328,Z5974,Z2328,Z2328⟩,⟨(R Z3179 u58 58),Z6758,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z777,Z4960,Z7474,Z777⟩,⟨(R u96 Z1658 96),Z5472,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),Z6144,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,Z6874,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3654,Z7073,(R Z165 u3 3)⟩,⟨Z1140,Z5136,(R Z7704 u89 89),Z1140⟩,⟨Z1997,Z5689,Z1997,Z1997⟩,⟨Z2774,Z6416,Z2774,Z2774⟩⟩,⟨⟨Z404,Z3876,Z7202,Z404⟩,⟨Z1368,Z5239,(R Z7835 u123 123),Z1368⟩,⟨Z2205,Z5815,Z2205,Z2205⟩,⟨(R u122 Z2988 122),Z6656,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4854,Z7364,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5363,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,Z6014,Z2344,Z2344⟩,⟨Z3253,Z6784,Z3253,Z3253⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5020,(R Z7499 u123 123),(R (R Z908 u17 17) u50 50)⟩,⟨Z1799,Z5524,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R Z6190 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3452,Z6904,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3710,Z7100,Z263⟩,⟨Z1193,Z5154,(R Z7723 u89 89),Z1193⟩,⟨Z2026,Z5720,Z2026,Z2026⟩,⟨Z2797,(R Z6504 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4742,(R Z7243 u89 89),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1419 32),Z5263,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z5848,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3011 57),(R Z6712 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z697,Z4888,(R Z7393 u123 123),Z697⟩,⟨(R u96 Z1601 96),Z5393,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6050,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3319,Z6813,Z3319,Z3319⟩⟩,⟨⟨Z969,Z5056,Z7540,Z969⟩,⟨Z1850,Z5549,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6262,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3501,(R Z6960 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z308,Z3794,Z7141,Z308⟩,⟨(R u32 Z1219 32),Z5182,Z7782,(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5758,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2834,Z6572,Z2834,Z2834⟩⟩,⟨⟨(R u67 Z546 67),Z4768,Z7277,(R u67 Z546 67)⟩,⟨Z1466,Z5292,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z5879,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,(R Z6737 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z742,Z4926,(R Z7437 u89 89),Z742⟩,⟨(R u32 Z1642 32),Z5417,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z6104,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3351,(R Z6854 u123 123),Z3351,Z3351⟩⟩,⟨⟨Z1019,Z5072,(R Z7582 u89 89),Z1019⟩,⟨(R (R Z1919 u69 69) u97 97),Z5574,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2664,Z6320,Z2664,Z2664⟩,⟨Z3533,(R Z7007 u123 123),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3564,(R Z7020 u123 123),(R u1 Z37 1)⟩,⟨Z1030,Z5081,Z7597,Z1030⟩,⟨(R u34 Z1925 34),Z5582,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2674,Z6332,Z2674,Z2674⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3816,Z7148,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5188,Z7790,(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z5765,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2839,Z6582,Z2839,Z2839⟩⟩,⟨⟨Z565,Z4775,Z7294,Z565⟩,⟨(R u21 Z1480 21),Z5301,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2305,Z5934,Z2305,Z2305⟩,⟨Z3134,Z6743,Z3134,Z3134⟩⟩,⟨⟨Z749,Z4935,(R Z7443 u89 89),Z749⟩,⟨(R u96 Z1647 96),Z5429,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6114,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3378,(R Z6861 u123 123),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3632,Z7052,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u21 Z1100 21),Z5111,Z7622,(R u21 Z1100 21)⟩,⟨Z1974,Z5668,Z1974,Z1974⟩,⟨Z2749,Z6380,Z2749,Z2749⟩⟩,⟨⟨Z366,Z3859,Z7169,Z366⟩,⟨(R Z1333 u58 58),Z5213,Z7818,(R Z1333 u58 58)⟩,⟨(R u122 Z2165 122),Z5788,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2891,Z6628,Z2891,Z2891⟩⟩,⟨⟨Z622,Z4816,Z7331,Z622⟩,⟨(R u32 Z1523 32),Z5336,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z5994,Z2333,Z2333⟩,⟨(R u122 Z3189 122),Z6765,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4994,Z7482,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),Z5486,(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨(R u112 Z2473 112),Z6154,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3430,(R Z6883 u123 123),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3665,(R Z7080 u123 123),(R u67 Z176 67)⟩,⟨Z1147,Z5141,(R (R Z7710 u89 89) u123 123),Z1147⟩,⟨Z2006,Z5696,Z2006,Z2006⟩,⟨Z2779,Z6428,Z2779,Z2779⟩⟩,⟨⟨Z473,Z3881,Z7214,Z473⟩,⟨Z1380,Z5250,(R Z7848 u123 123),Z1380⟩,⟨Z2226,Z5825,Z2226,Z2226⟩,⟨(R u122 (R Z2993 u121 121) 122),Z6672,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z671,Z4864,(R Z7375 u123 123),Z671⟩,⟨(R u32 Z1574 32),Z5374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z6026,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,Z6792,Z3264,Z3264⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5034,(R Z7517 u89 89),(R (R Z932 u66 66) u81 81)⟩,⟨(R u67 Z1811 67),Z5533,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2511 113),Z6210,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z6925,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3733,(R Z7119 u89 89),(R Z272 u5 5)⟩,⟨(R Z1198 u85 85),Z5165,(R (R Z7732 u89 89) u123 123),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),Z5731,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2818,(R Z6510 u89 89),Z2818,Z2818⟩⟩,⟨⟨Z518,Z4751,Z7258,Z518⟩,⟨(R u32 Z1430 32),Z5269,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z5857,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3077,(R Z6720 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z720,Z4903,Z7407,Z720⟩,⟨(R u96 Z1608 96),Z5399,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6074,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3324,(R Z6832 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z989,Z5061,Z7551,Z989⟩,⟨Z1869,Z5559,Z1869,Z1869⟩,⟨Z2645,Z6280,Z2645,Z2645⟩,⟨Z3510,(R Z6969 u123 123),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7036 u123 123),(R u1 Z41 1)⟩,⟨Z1038,Z5087,(R Z7603 u123 123),Z1038⟩,⟨Z1934,Z5586,Z1934,Z1934⟩,⟨Z2678,(R Z6342 u123 123),Z2678,Z2678⟩⟩,⟨⟨(R u67 Z333 67),Z3823,Z7153,(R u67 Z333 67)⟩,⟨(R u96 Z1244 96),Z5193,Z7798,(R u96 Z1244 96)⟩,⟨(R u57 Z2089 57),Z5770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2852,(R Z6594 u123 123),Z2852,Z2852⟩⟩,⟨⟨Z590,Z4779,(R Z7305 u123 123),Z590⟩,⟨Z1489,Z5305,Z1489,Z1489⟩,⟨Z2314,Z5958,Z2314,Z2314⟩,⟨Z3151,Z6748,Z3151,Z3151⟩⟩,⟨⟨Z764,Z4941,Z7457,Z764⟩,⟨(R u96 Z1651 96),Z5458,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R Z6126 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3388,Z6865,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7059,Z141⟩,⟨Z1114,Z5127,(R Z7632 u123 123),Z1114⟩,⟨Z1984,Z5680,Z1984,Z1984⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6394 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z3863,(R Z7177 u89 89),Z378⟩,⟨Z1350,Z5225,Z7823,Z1350⟩,⟨(R u122 Z2181 122),Z5805,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u57 (R u49 Z2908 49) 57),Z6640,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4822,(R Z7347 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5353,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,Z6002,Z2337,Z2337⟩,⟨Z3228,Z6772,Z3228,Z3228⟩⟩,⟨⟨Z883,Z5001,(R Z7490 u89 89),Z883⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6166,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3436,Z6892,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z186,Z3675,Z7088,Z186⟩,⟨(R u21 Z1160 21),Z5146,(R Z7714 u89 89),(R u21 Z1160 21)⟩,⟨Z2016,Z5703,Z2016,Z2016⟩,⟨Z2783,(R Z6442 u123 123),Z2783,Z2783⟩⟩,⟨⟨(R Z483 u9 9),Z3885,Z7221,(R Z483 u9 9)⟩,⟨(R Z1407 u89 89),Z5256,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2237,Z5833,Z2237,Z2237⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6686,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z679,Z4868,(R Z7381 u123 123),Z679⟩,⟨(R u32 Z1578 32),Z5380,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z6036,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6798,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z941,Z5040,Z7531,Z941⟩,⟨(R u34 Z1820 34),Z5539,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2552 113),Z6230,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z6945,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z293,Z3759,(R Z7123 u89 89),Z293⟩,⟨(R u32 Z1203 32),Z5172,Z7772,(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5745,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2822,(R Z6518 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4758,Z7265,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5275,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z5865,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3103 u123 123),Z6726,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z735,Z4912,Z7416,Z735⟩,⟨(R u32 Z1630 32),Z5405,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2408 48),Z6082,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,(R (R Z6837 u89 89) u123 123),Z3328,Z3328⟩⟩,⟨⟨Z999,Z5065,(R Z7559 u123 123),Z999⟩,⟨(R (R Z1892 u33 33) u53 53),Z5564,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6292,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3519,(R Z6985 u89 89),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3613,(R Z7042 u89 89),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u21 Z1044 21),Z5097,(R Z7610 u123 123),(R u21 Z1044 21)⟩,⟨Z1954,Z5624,Z1954,Z1954⟩,⟨(R u113 Z2712 113),Z6350,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3827,Z7158,(R Z350 u69 69)⟩,⟨(R u57 Z1258 57),Z5198,Z7803,(R u57 Z1258 57)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5776,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2865,Z6604,Z2865,Z2865⟩⟩,⟨⟨Z595,Z4789,Z7313,Z595⟩,⟨(R (R Z1514 u85 85) u89 89),Z5312,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2319,Z5966,Z2319,Z2319⟩,⟨(R Z3156 u121 121),Z6755,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z773,Z4950,Z7469,Z773⟩,⟨(R u96 Z1655 96),Z5469,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2463 48),Z6138,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3394,Z6870,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3647,Z7064,Z160⟩,⟨Z1137,Z5132,(R Z7700 u89 89),Z1137⟩,⟨Z1993,Z5685,Z1993,Z1993⟩,⟨Z2769,(R Z6406 u89 89),Z2769,Z2769⟩⟩,⟨⟨Z383,Z3873,(R Z7186 u123 123),Z383⟩,⟨(R Z1354 u89 89),Z5230,Z7829,(R Z1354 u89 89)⟩,⟨Z2200,Z5812,Z2200,Z2200⟩,⟨(R (R u57 Z2916 57) u58 58),Z6650,(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩⟩,⟨⟨Z648,Z4843,(R Z7352 u89 89),Z648⟩,⟨(R u96 Z1548 96),Z5360,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,Z6008,Z2341,Z2341⟩,⟨Z3236,Z6779,Z3236,Z3236⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5015,Z7495,(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z5508,Z1796,Z1796⟩,⟨(R u112 Z2481 112),Z6182,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3445,Z6897,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z258,Z3706,(R Z7096 u89 89),Z258⟩,⟨Z1168,Z5151,(R Z7719 u89 89),Z1168⟩,⟨Z2022,Z5712,Z2022,Z2022⟩,⟨Z2787,(R Z6498 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z501,Z4737,(R Z7240 u89 89),Z501⟩,⟨(R Z1411 u123 123),Z5260,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2243 48),Z5839,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3005,Z6698,Z3005,Z3005⟩⟩,⟨⟨Z693,Z4881,Z7387,Z693⟩,⟨(R u32 Z1582 32),Z5389,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z6044,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6807 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5052,Z7535,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5544,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z6250 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,Z6953,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3763,Z7137,(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z5178,Z7777,(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5749,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2830,(R Z6530 u89 89),Z2830,Z2830⟩⟩,⟨⟨(R u67 Z543 67),Z4763,Z7272,(R u67 Z543 67)⟩,⟨(R u96 Z1456 96),Z5285,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z5870,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3109,Z6731,Z3109,Z3109⟩⟩,⟨⟨Z739,Z4917,(R Z7421 u123 123),Z739⟩,⟨(R u32 Z1638 32),Z5414,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R Z6096 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,Z6850,Z3337,Z3337⟩⟩,⟨⟨Z1016,Z5069,(R Z7579 u89 89),Z1016⟩,⟨Z1899,Z5570,Z1899,Z1899⟩,⟨Z2661,Z6314,Z2661,Z2661⟩,⟨Z3527,(R (R Z6990 u89 89) u123 123),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3617,Z7047,(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5107,(R Z7616 u123 123),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1966,Z5659,Z1966,Z1966⟩,⟨(R u113 Z2724 113),Z6368,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z357,Z3831,Z7163,Z357⟩,⟨Z1307,Z5203,Z7808,Z1307⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5784,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2870,Z6614,Z2870,Z2870⟩⟩,⟨⟨Z616,Z4797,Z7324,Z616⟩,⟨(R (R Z1518 u85 85) u89 89),Z5330,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2329,Z5976,Z2329,Z2329⟩,⟨(R Z3180 u58 58),Z6760,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4971,(R Z7477 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1723 34),Z5473,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2468 48),Z6146,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3412,(R Z6876 u123 123),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3658,Z7074,(R u67 Z172 67)⟩,⟨Z1141,Z5137,(R Z7705 u89 89),Z1141⟩,⟨Z1999,Z5691,Z1999,Z1999⟩,⟨Z2775,Z6418,Z2775,Z2775⟩⟩,⟨⟨Z405,Z3877,(R Z7204 u89 89),Z405⟩,⟨Z1371,Z5242,Z7836,Z1371⟩,⟨Z2209,Z5816,Z2209,Z2209⟩,⟨(R u122 Z2989 122),Z6660,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4860,Z7365,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z5368,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,Z6015,Z2345,Z2345⟩,⟨(R Z3258 u123 123),Z6786,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z920,Z5028,(R Z7513 u89 89),Z920⟩,⟨(R u67 Z1800 67),Z5525,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2485 112),(R Z6191 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3454,(R Z6906 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z265,Z3712,Z7102,Z265⟩,⟨Z1194,Z5155,(R (R Z7725 u89 89) u123 123),Z1194⟩,⟨Z2027,Z5721,Z2027,Z2027⟩,⟨Z2807,(R Z6505 u89 89),Z2807,Z2807⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4743,(R Z7244 u89 89),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1420 32),Z5264,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z5849,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3012 57),Z6713,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z702,Z4892,Z7394,Z702⟩,⟨(R u96 Z1602 96),Z5394,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6052,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3320,Z6814,Z3320,Z3320⟩⟩,⟨⟨(R u67 Z970 67),Z5057,Z7542,(R u67 Z970 67)⟩,⟨Z1852,Z5550,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6268,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3503,Z6962,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z309,Z3799,(R Z7143 u123 123),Z309⟩,⟨(R u32 Z1221 32),Z5183,Z7783,(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5759,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2835,Z6574,Z2835,Z2835⟩⟩,⟨⟨(R u67 Z547 67),Z4769,(R Z7281 u123 123),(R u67 Z547 67)⟩,⟨Z1472,Z5293,Z1472,Z1472⟩,⟨Z2295,Z5883,Z2295,Z2295⟩,⟨(R u57 Z3117 57),Z6739,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z745,Z4927,(R Z7438 u89 89),Z745⟩,⟨(R u96 Z1643 96),Z5420,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z6106,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3352,Z6856,Z3352,Z3352⟩⟩,⟨⟨Z1025,Z5076,(R Z7583 u89 89),Z1025⟩,⟨(R (R Z1920 u69 69) u97 97),Z5575,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2670,Z6322,Z2670,Z2670⟩,⟨Z3536,Z7009,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3566,(R Z7025 u123 123),(R u1 Z38 1)⟩,⟨Z1031,Z5082,Z7598,Z1031⟩,⟨(R u34 Z1929 34),Z5583,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2675,Z6334,Z2675,Z2675⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3817,(R Z7150 u123 123),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5189,(R Z7792 u123 123),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z5766,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z6584,Z2840,Z2840⟩⟩,⟨⟨Z567,Z4776,(R Z7296 u89 89),Z567⟩,⟨(R u21 Z1483 21),Z5302,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2310,Z5951,Z2310,Z2310⟩,⟨Z3139,Z6744,Z3139,Z3139⟩⟩,⟨⟨Z761,Z4936,Z7454,Z761⟩,⟨(R u96 Z1648 96),Z5430,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),Z6116,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3380,Z6862,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3633,Z7053,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u21 Z1101 21),Z5113,Z7623,(R u21 Z1101 21)⟩,⟨(R Z1976 u98 98),Z5669,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2750,Z6384,Z2750,Z2750⟩⟩,⟨⟨Z372,Z3860,(R Z7172 u123 123),Z372⟩,⟨Z1347,Z5217,Z7819,Z1347⟩,⟨(R u122 Z2168 122),Z5792,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2892,Z6630,Z2892,Z2892⟩⟩,⟨⟨Z628,Z4817,(R Z7344 u89 89),Z628⟩,⟨(R u32 Z1531 32),Z5337,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z5996,Z2334,Z2334⟩,⟨Z3208,(R Z6768 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4996,(R Z7484 u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),Z5487,(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,⟨(R u112 Z2474 112),Z6156,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3432,Z6885,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3666,Z7081,(R u67 Z177 67)⟩,⟨Z1148,Z5143,(R Z7711 u89 89),Z1148⟩,⟨Z2007,Z5697,Z2007,Z2007⟩,⟨Z2780,Z6432,Z2780,Z2780⟩⟩,⟨⟨Z475,Z3882,(R Z7216 u89 89),Z475⟩,⟨Z1385,Z5251,(R Z7851 u123 123),Z1385⟩,⟨Z2228,Z5826,Z2228,Z2228⟩,⟨(R u122 (R Z2994 u121 121) 122),Z6674,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z676,Z4865,Z7376,Z676⟩,⟨(R u32 Z1575 32),Z5375,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),Z6030,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6793,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5035,(R Z7518 u89 89),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1812 u97 97),Z5534,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6212,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3462,Z6933,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z287,Z3741,(R Z7120 u89 89),Z287⟩,⟨Z1199,Z5166,Z7769,Z1199⟩,⟨(R u48 Z2038 48),Z5733,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2819,(R Z6512 u89 89),Z2819,Z2819⟩⟩,⟨⟨Z519,Z4752,Z7261,Z519⟩,⟨(R u32 Z1431 32),Z5270,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z5858,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3078 u58 58),Z6723,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z721,Z4904,(R Z7409 u123 123),Z721⟩,⟨(R u32 Z1627 32),Z5401,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6076,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,(R Z6833 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z991,Z5062,Z7552,Z991⟩,⟨(R Z1870 u98 98),Z5560,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2646,(R Z6286 u123 123),Z2646,Z2646⟩,⟨Z3512,Z6970,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3589,Z7037,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1039,Z5091,Z7604,Z1039⟩,⟨(R u34 Z1943 34),Z5597,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2679,(R Z6343 u123 123),Z2679,Z2679⟩⟩,⟨⟨Z336,Z3824,Z7154,Z336⟩,⟨(R u96 Z1245 96),Z5194,Z7799,(R u96 Z1245 96)⟩,⟨(R u57 Z2095 57),Z5772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2853,(R Z6596 u123 123),Z2853,Z2853⟩⟩,⟨⟨Z591,Z4784,Z7307,Z591⟩,⟨Z1502,Z5306,Z1502,Z1502⟩,⟨Z2315,Z5960,Z2315,Z2315⟩,⟨(R Z3152 u121 121),Z6750,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z765,Z4944,(R Z7459 u123 123),Z765⟩,⟨(R u96 Z1652 96),Z5459,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),(R Z6128 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3390,(R Z6867 u123 123),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z152,Z3642,Z7060,Z152⟩,⟨Z1121,Z5128,(R Z7697 u89 89),Z1121⟩,⟨Z1988,Z5681,Z1988,Z1988⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6396 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z3864,Z7179,Z379⟩,⟨(R u122 Z1351 122),Z5227,(R Z7825 u123 123),(R u122 Z1351 122)⟩,⟨(R Z2184 u98 98),Z5806,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6646 u123 123),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4824,(R Z7348 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5356,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,Z6003,Z2338,Z2338⟩,⟨Z3232,Z6774,Z3232,Z3232⟩⟩,⟨⟨Z894,Z5007,Z7492,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5505,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6168,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z187,Z3679,Z7090,Z187⟩,⟨(R u21 Z1161 21),Z5147,(R (R Z7716 u89 89) u123 123),(R u21 Z1161 21)⟩,⟨Z2017,Z5704,Z2017,Z2017⟩,⟨Z2784,(R Z6444 u123 123),Z2784,Z2784⟩⟩,⟨⟨(R Z484 u9 9),Z3886,Z7223,(R Z484 u9 9)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5257,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2238 u123 123),Z5834,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3000 57),Z6688,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z680,Z4874,Z7383,Z680⟩,⟨(R u32 Z1579 32),Z5381,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),Z6038,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6799,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5043,Z7532,(R (R Z957 u3 3) u17 17)⟩,⟨(R u34 Z1821 34),Z5540,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6234,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3489,(R Z6948 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3760,(R Z7124 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1206 32),Z5173,(R Z7774 u123 123),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5746,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2823,(R Z6520 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4760,Z7268,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5277,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z5867,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,Z6727,Z3105,Z3105⟩⟩,⟨⟨Z736,Z4914,Z7417,Z736⟩,⟨(R u32 Z1632 32),Z5406,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2409 48),Z6084,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R Z6838 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z1005,Z5066,Z7560,Z1005⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5565,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6298,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3521,(R Z6986 u89 89),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3614,Z7044,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5100,Z7612,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1958,Z5649,Z1958,Z1958⟩,⟨(R u113 Z2713 113),Z6352,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z3828,Z7159,Z353⟩,⟨(R u57 Z1261 57),Z5200,Z7804,(R u57 Z1261 57)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5777,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2866,Z6606,Z2866,Z2866⟩⟩,⟨⟨Z606,Z4791,(R Z7318 u123 123),Z606⟩,⟨(R Z1515 u89 89),Z5313,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2326,Z5968,Z2326,Z2326⟩,⟨(R Z3157 u121 121),Z6756,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z774,Z4951,Z7470,Z774⟩,⟨(R u96 Z1656 96),Z5470,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),Z6140,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3395,(R Z6872 u123 123),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3649,(R Z7066 u123 123),Z161⟩,⟨Z1138,Z5133,(R Z7701 u89 89),Z1138⟩,⟨Z1994,Z5686,Z1994,Z1994⟩,⟨Z2770,(R Z6408 u89 89),Z2770,Z2770⟩⟩,⟨⟨Z392,Z3874,Z7187,Z392⟩,⟨Z1360,Z5231,(R Z7832 u123 123),Z1360⟩,⟨Z2203,Z5813,Z2203,Z2203⟩,⟨(R u122 Z2984 122),Z6651,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z654,Z4847,Z7362,Z654⟩,⟨(R u96 Z1556 96),Z5361,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,Z6010,Z2342,Z2342⟩,⟨Z3251,Z6780,Z3251,Z3251⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5017,Z7496,(R (R Z906 u17 17) u50 50)⟩,⟨Z1797,Z5521,Z1797,Z1797⟩,⟨(R u112 Z2482 112),Z6184,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3446,(R Z6899 u123 123),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z261,Z3707,Z7098,Z261⟩,⟨Z1173,Z5152,(R (R Z7721 u89 89) u123 123),Z1173⟩,⟨Z2024,Z5713,Z2024,Z2024⟩,⟨Z2795,(R Z6500 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z504,Z4739,(R Z7241 u89 89),Z504⟩,⟨(R (R Z1412 u89 89) u123 123),Z5261,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2247 48),Z5841,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3006,Z6700,Z3006,Z3006⟩⟩,⟨⟨Z694,Z4885,(R Z7390 u123 123),Z694⟩,⟨(R u96 Z1599 96),Z5390,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z6046,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨Z967,Z5053,(R Z7537 u123 123),Z967⟩,⟨(R u34 Z1834 34),Z5547,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2604 113),(R Z6252 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,Z6954,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3764,Z7138,(R Z299 u66 66)⟩,⟨(R u32 Z1216 32),Z5179,Z7778,(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5751,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2831,(R Z6532 u89 89),Z2831,Z2831⟩⟩,⟨⟨Z544,Z4764,Z7273,Z544⟩,⟨(R u96 Z1457 96),Z5287,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z5871,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3111 57),Z6733,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z740,Z4921,(R Z7435 u89 89),Z740⟩,⟨(R u32 Z1639 32),Z5415,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2429 112),Z6098,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,Z6851,Z3339,Z3339⟩⟩,⟨⟨Z1017,Z5070,(R Z7580 u89 89),Z1017⟩,⟨Z1905,Z5571,Z1905,Z1905⟩,⟨Z2662,Z6316,Z2662,Z2662⟩,⟨Z3528,(R Z6991 u89 89),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3618,Z7048,(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5108,Z7618,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1970,Z5660,Z1970,Z1970⟩,⟨(R Z2731 u85 85),Z6370,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z359,Z3832,(R Z7165 u123 123),Z359⟩,⟨Z1315,Z5204,(R Z7810 u123 123),Z1315⟩,⟨Z2136,Z5785,Z2136,Z2136⟩,⟨Z2878,Z6616,Z2878,Z2878⟩⟩,⟨⟨Z617,Z4799,Z7325,Z617⟩,⟨(R u32 Z1520 32),Z5332,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2330,Z5978,Z2330,Z2330⟩,⟨(R Z3181 u58 58),(R Z6762 u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4975,Z7478,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 Z1725 34),Z5477,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2469 48),Z6148,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3415,Z6877,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3660,Z7075,(R u67 Z173 67)⟩,⟨(R Z1142 u85 85),Z5138,(R Z7706 u89 89),(R Z1142 u85 85)⟩,⟨Z2001,Z5692,Z2001,Z2001⟩,⟨Z2776,Z6420,Z2776,Z2776⟩⟩,⟨⟨Z459,Z3878,Z7208,Z459⟩,⟨Z1374,Z5247,(R Z7838 u123 123),Z1374⟩,⟨Z2214,Z5817,Z2214,Z2214⟩,⟨(R u122 Z2990 122),(R Z6666 u123 123),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4861,(R Z7368 u123 123),(R Z668 u69 69)⟩,⟨(R u96 Z1560 96),Z5369,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),Z6016,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3260 u123 123),Z6787,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z922,Z5029,(R Z7514 u89 89),Z922⟩,⟨(R u67 Z1801 67),Z5526,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u112 Z2487 112),Z6198,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3455,Z6910,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z267,Z3713,Z7103,Z267⟩,⟨(R Z1195 u85 85),Z5156,(R Z7726 u89 89),(R Z1195 u85 85)⟩,⟨Z2028,Z5724,Z2028,Z2028⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6506 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4744,(R (R Z7246 u89 89) u123 123),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1424 32),Z5265,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),Z5851,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3015 57),Z6715,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z706,Z4899,(R Z7397 u123 123),Z706⟩,⟨(R u96 Z1605 96),Z5395,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z6058 u89 89),Z2401,Z2401⟩,⟨Z3321,(R Z6816 u123 123),Z3321,Z3321⟩⟩,⟨⟨Z971,Z5058,(R Z7544 u123 123),Z971⟩,⟨Z1854,Z5553,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6270,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,Z6964,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z310,Z3800,Z7144,Z310⟩,⟨(R u96 Z1229 96),Z5184,(R Z7785 u123 123),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5760,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2836,Z6576,Z2836,Z2836⟩⟩,⟨⟨Z548,Z4770,(R Z7285 u123 123),Z548⟩,⟨(R u21 Z1474 21),Z5294,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2300,Z5887,Z2300,Z2300⟩,⟨(R u57 Z3118 57),Z6740,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z746,Z4929,(R Z7439 u89 89),Z746⟩,⟨(R u96 Z1644 96),Z5422,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z6108,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨Z1027,Z5077,(R Z7584 u89 89),Z1027⟩,⟨(R (R Z1922 u69 69) u97 97),Z5576,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2671,Z6326,Z2671,Z2671⟩,⟨Z3542,(R Z7014 u123 123),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38237 ok38237)
