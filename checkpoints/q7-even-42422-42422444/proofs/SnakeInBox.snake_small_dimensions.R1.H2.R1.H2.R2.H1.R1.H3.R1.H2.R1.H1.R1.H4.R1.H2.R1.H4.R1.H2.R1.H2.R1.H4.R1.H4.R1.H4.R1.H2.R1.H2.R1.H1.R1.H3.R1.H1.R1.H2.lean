import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s20878 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9371765730346996776988) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 5503336481) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 84670314594330) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1056881)) (node (node (lf 7600842263877932630150) (lf 8855337967672552390696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 882780299258789896) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 9224434979833511772202) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3391797)) (node (node (lf 3959676955) (lf 7896107283534492270646) (lf 3959676955) (lf 3959676955)) (node (lf 1548465) (lf 76973733462028) (lf 1548465) (lf 1548465)) (node (lf 23757471850) (lf 9003074068540780544074) (lf 23757471850) (lf 23757471850)) (lf 3244397)) (node (node (lf 22542605918217) (lf 141296640376844) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 90165456699414) (lf 114912724082829) (lf 114912724082829)) (lf 13724936103172250681428) (lf 7822320286348798918672))) (node (node (node (lf 110511187435657) (lf 9298113862040845713436) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 141300800831562) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907539) (lf 90165456715812) (lf 65427317907539) (lf 65427317907539)) (lf 3293449)) (node (node (lf 7674638256168252833928) (lf 7379508371979579588652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126003273486385306) (lf 1125974681821560840) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853205) (lf 137447141326898) (lf 14832853205) (lf 14832853205)) (lf 3293509)) (node (node (lf 85837127663781805736230924) (lf 9372062982216054931510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13691846853) (lf 738668409717555214) (lf 13691846853) (lf 13691846853)) (node (lf 68727060930637) (lf 1126034055449460852) (lf 68727060930637) (lf 68727060930637)) (lf 3506553)) (node (node (lf 1342130966965370923) (lf 1157559254585868308) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523139655) (lf 4698030102) (lf 44535523139655) (lf 44535523139655)) (lf 2039929) (lf 7822131139562495524888))) (node (node (node (lf 13624500363) (lf 6862999530218191224862) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520925860) (lf 141303082827884) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 1098968476951674916) (lf 5973401625) (lf 5973401625)) (lf 3522841)) (node (node (lf 46731190542357) (lf 8855337969871575646252) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 1062926485121318924) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1099008059235991602) (lf 6376054815) (lf 6376054815)) (lf 3293515)) (node (node (lf 105014032031887) (lf 9371900864724097204300) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135164195684672269221896) (lf 78070829072398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1974447) (lf 3506559)) (node (node (lf 59926403964941) (lf 141297579507738) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448785) (lf 134148203790358) (lf 5436448785) (lf 5436448785)) (lf 139654890217690) (lf 7822320290746845429784))) (node (node (node (lf 918828891648401546) (lf 9298122870339612098590) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639543) (lf 1125974681820774408) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 1098971775351799850) (lf 16711884953) (lf 16711884953)) (lf 3326245)) (node (node (lf 1253401) (lf 8855274920576303972398) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 76970511974412) (lf 17114325179) (lf 17114325179)) (node (lf 1056863) (lf 1098989367538040902) (lf 1056863) (lf 1056863)) (lf 3440993)) (node (node (lf 1315079681447624741) (lf 9298239994716249522262) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119860593524939) (lf 81368558256148) (lf 119860593524939) (lf 119860593524939)) (lf 7986913395) (lf 6420223621556246741008)) (node (node (lf 6936768500368374268044) (lf 141300800765990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1126029657402867734) (lf 5839167571) (lf 5839167571)) (lf 139104664395965) (lf 6641539521041959993372)))) (node (node (node (node (lf 1122313) (lf 7896107269240841109532) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 8657895474) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206597) (lf 882790196339834906) (lf 134705007206597) (lf 134705007206597)) (lf 2105585)) (node (node (lf 1187857) (lf 7896134297435675148328) (lf 1187857) (lf 1187857)) (node (lf 67623924883483) (lf 909801898499457032) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126020867820175514) (lf 107757643006002) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522875)) (node (node (lf 120409073885339) (lf 7896125297933001785398) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105521) (lf 666610813532012558) (lf 2105521) (lf 2105521)) (node (lf 66527500509225) (lf 134148204068946) (lf 66527500509225) (lf 66527500509225)) (lf 3457393)) (node (node (lf 89464347826477860678565896) (lf 693632416597884942) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849485) (lf 6979633174) (lf 121509793849485) (lf 121509793849485)) (lf 139104664330421) (lf 9371864802941729341456))) (node (node (node (lf 900812294115631238) (lf 9371909845535072895004) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7717953587) (lf 1157562556744679498) (lf 7717953587) (lf 7717953587)) (node (lf 65427317907527) (lf 90167872733220) (lf 65427317907527) (lf 65427317907527)) (lf 3326221)) (node (node (lf 679957) (lf 7896017206044386557996) (lf 679957) (lf 679957)) (node (lf 4094124061) (lf 639588118403596300) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 1098989367538040882) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 8117414157133615939732) (lf 9371927876426256826426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 179225630408775) (lf 9224137726864941989902) (lf 179225630408775) (lf 179225630408775)) (lf 13429788193594314407980) (lf 3277179)) (node (node (lf 837765199746654346) (lf 3355713558) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912858300559) (lf 129749620244502) (lf 114912858300559) (lf 114912858300559)) (lf 113643749955257345633878072) (lf 6715371531134182948888))) (node (node (node (lf 42334217707533) (lf 7896026205547059920926) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 630578717978099720) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 107757643005990) (lf 8120901705) (lf 8120901705)) (lf 3473693)) (node (node (lf 117110136316053) (lf 9371864818334892130348) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091037) (lf 693631313126834188) (lf 16980091037) (lf 16980091037)) (node (lf 14967070935) (lf 1126034055449444402) (lf 14967070935) (lf 14967070935)) (lf 3375445)) (node (node (lf 999903581619609754) (lf 9372026965513663807564) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 119310502109321) (lf 78072305565710) (lf 119310502109321) (lf 119310502109321)) (lf 2089135) (lf 6420151563962208682000)) (node (node (lf 97318390292621) (lf 1157554856941944858) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 1062960569982205974) (lf 14027448525) (lf 14027448525)) (lf 2072701) (lf 9371864807339775852568))) (node (node (node (lf 25840603766799) (lf 8855211866882985787432) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 693629116385280008) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195859) (lf 9224254835848416624682) (lf 67626341195859) (lf 67626341195859)) (lf 3260711)) (node (node (lf 84628054252200188107194376) (lf 7822320302841473335342) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325167) (lf 1062926485121548300) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 134148203888710) (lf 1827037) (lf 1827037)) (lf 3539297)) (node (node (lf 1315079681447624741) (lf 1157554855733985288) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1679437) (lf 81369363791892) (lf 1679437) (lf 1679437)) (lf 8255365235) (lf 9297915697060171284496)) (node (node (lf 26941189349415) (lf 141303082745894) (lf 26941189349415) (lf 26941189349415)) (node (lf 63228026216531) (lf 738675006787321882) (lf 63228026216531) (lf 63228026216531)) (lf 9445872510601273245884) (lf 7379454319987958022172)))) (node (node (node (node (lf 40134926082057) (lf 7822338307344378200092) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 107756837699617) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716100) (lf 84669375234074) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3350935)) (node (node (lf 82209907429036952849072140) (lf 9298113868637915480104) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001394393243) (lf 1062924286098554888) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869901) (lf 107760058925106) (lf 6241869901) (lf 6241869901)) (lf 3440961)) (node (node (lf 981871590655615114) (lf 9371900852629469298742) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734412161093) (lf 1062927584632946702) (lf 46734412161093) (lf 46734412161093)) (node (lf 8255283307) (lf 1126029657402867794) (lf 8255283307) (lf 8255283307)) (lf 3277173)) (node (node (lf 96768365985928) (lf 1157554856136638478) (lf 96768365985928) (lf 96768365985928)) (node (lf 130306960629957) (lf 882798990016725014) (lf 130306960629957) (lf 130306960629957)) (lf 136355885252788) (lf 5829873772398985314328))) (node (node (node (lf 10403029131) (lf 7895963155152276619294) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412517) (lf 8658010194) (lf 64324987412517) (lf 64324987412517)) (node (lf 14899937495) (lf 1062939679261245476) (lf 14899937495) (lf 14899937495)) (lf 3408145)) (node (node (lf 417819) (lf 9371756731943835041836) (lf 417819) (lf 417819)) (node (lf 4094009373) (lf 9224011624975863758860) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 129749620506674) (lf 14832738461) (lf 14832738461)) (lf 3408201)) (node (node (lf 17044242358287) (lf 7896161336625625464904) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535120453701) (lf 78070828908558) (lf 44535120453701) (lf 44535120453701)) (lf 132507057627309) (lf 3473789)) (node (node (lf 102266259726474) (lf 5503197206) (lf 102266259726474) (lf 102266259726474)) (node (lf 999913480378728590) (lf 107756837699606) (lf 999913480378728590) (lf 999913480378728590)) (lf 2056315) (lf 7822194189957278826520))) (node (node (node (lf 112709673787531) (lf 7600959365160463040542) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633159703) (lf 693629111150755848) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 7919517734) (lf 14564384969) (lf 14564384969)) (lf 3408159)) (node (node (lf 954862087519273109) (lf 8855419034664868462636) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228341791) (lf 738667309400621068) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 107759119515716) (lf 14967038159) (lf 14967038159)) (lf 3473751)) (node (node (lf 270365) (lf 8855392031758801862734) (lf 270365) (lf 270365)) (node (lf 972891882211803272) (lf 1062927584633618446) (lf 972891882211803272) (lf 972891882211803272)) (lf 1974385) (lf 7895891089861657165840)) (node (node (lf 130303739125925) (lf 90168610930724) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 129749620506646) (lf 14027432137) (lf 14027432137)) (lf 114852675792889672658288700) (lf 7896161310237346398232))) (node (node (node (lf 1215997190170869775) (lf 7379517376979811090472) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639129) (lf 74771488718856) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 8707773023381373927466) (lf 67626072629275) (lf 67626072629275)) (lf 3522857)) (node (node (lf 972878685320454280) (lf 9150548926545760272430) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1056825) (lf 882782498282045452) (lf 1056825) (lf 1056825)) (node (lf 1810649) (lf 134148338384966) (lf 1810649) (lf 1810649)) (lf 3260771)) (node (node (lf 12081004709) (lf 1157509776025010188) (lf 12081004709) (lf 12081004709)) (node (lf 59929625469003) (lf 81369363955732) (lf 59929625469003) (lf 59929625469003)) (lf 8255332403) (lf 7895981161854204739600)) (node (node (lf 11879702699) (lf 141298653249578) (lf 11879702699) (lf 11879702699)) (node (lf 12470512453668972429395) (lf 8707628899397204787226) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 14093889002893308837950) (lf 9297915703657241051164)))) (node (node (node (node (lf 92919001325703) (lf 8043708243428550230044) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686289) (lf 17247649862) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 9224434971037418749978) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 97316511015053) (lf 6641611587432091074604) (lf 97316511015053) (lf 97316511015053)) (node (lf 138001260044443) (lf 1125974681821446152) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 6979895346) (lf 6241820701) (lf 6241820701)) (lf 3547567)) (node (node (lf 15944730714125) (lf 9371909859828724056118) (lf 15944730714125) (lf 15944730714125)) (node (lf 178126521434181) (lf 693632412638461966) (lf 178126521434181) (lf 178126521434181)) (node (lf 8255266859) (lf 1126029657402867816) (lf 8255266859) (lf 8255266859)) (lf 3408249)) (node (node (lf 58827026571307) (lf 81367216168980) (lf 58827026571307) (lf 58827026571307)) (node (lf 8117504253868195217548) (lf 1062942977795899414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827109511223) (lf 6198817661073102192664))) (node (node (node (lf 11476787339) (lf 6862963501421172195358) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 141303619682408) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1098968476817178660) (lf 1777753) (lf 1777753)) (lf 3408153)) (node (node (lf 1946361877) (lf 8043618180232095678508) (lf 1946361877) (lf 1946361877)) (node (lf 12685107373) (lf 76969169567756) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 129749620686898) (lf 8523604059) (lf 8523604059)) (lf 3539273)) (node (node (lf 52231030431767) (lf 9298122893429356281928) (lf 52231030431767) (lf 52231030431767)) (node (lf 57730333745223) (lf 78073244827662) (lf 57730333745223) (lf 57730333745223)) (lf 131957301805228) (lf 3383707)) (node (node (lf 33538124898341) (lf 141303619682326) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965263) (lf 1126007667169984534) (lf 7583965263) (lf 7583965263)) (lf 69827243499579) (lf 7600878297068635340824))) (node (node (node (lf 112711552868493) (lf 7600977379558972555294) (lf 112711552868493) (lf 112711552868493)) (node (lf 1507511) (lf 74772293795848) (lf 1507511) (lf 1507511)) (node (lf 16711885013) (lf 909820588183666730) (lf 16711885013) (lf 16711885013)) (lf 3522847)) (node (node (lf 47830836387863) (lf 9150404811357684154414) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 765688907164893196) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 1126007667170279492) (lf 14966972575) (lf 14966972575)) (lf 3539291)) (node (node (lf 1319069) (lf 8855401042256591503444) (lf 1319069) (lf 1319069)) (node (lf 1486246156383649867) (lf 1098956382323769358) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 111225898279994892218925104) (lf 7822122127965194256400)) (node (node (lf 130304007577741) (lf 1125990077601628196) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399313) (lf 129749620686870) (lf 14027399313) (lf 14027399313)) (lf 139105067245757) (lf 9298122867041077215256))) (node (node (node (lf 113809185431687) (lf 9371765736944066543656) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622837) (lf 1062924286098292744) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356811) (lf 1098971775352061994) (lf 138003676356811) (lf 138003676356811)) (lf 3309867)) (node (node (lf 50029859676187) (lf 9371765743541136310324) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 1062926485121712140) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 1098989367538106442) (lf 2105561) (lf 2105561)) (lf 3211625)) (node (node (lf 161631833538599) (lf 141296639983628) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551661581) (lf 84667898478614) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867093) (lf 7379481334988652527632)) (node (node (lf 11745452175) (lf 1157554858015686698) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158293) (lf 84667898675226) (lf 64327135158293) (lf 64327135158293)) (lf 2105473) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 1130630) (lf 9371783744745506291740) (lf 1130630) (lf 1130630)) (node (lf 3288719401) (lf 10805198898) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400518164) (lf 1125984577425653786) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105599)) (node (node (lf 7600842271574581174410) (lf 9298059825442386935848) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 32439015923739) (lf 74772294189064) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 1098971775486558250) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424565)) (node (node (lf 6107160603) (lf 8855337975369133785142) (lf 6107160603) (lf 6107160603)) (node (lf 2105533) (lf 1125976880844521484) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 9224434997425697816650) (lf 66528037642313) (lf 66528037642313)) (lf 3285391)) (node (node (lf 57727112241189) (lf 1157562552583929868) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849541) (lf 90167872618518) (lf 121509793849541) (lf 121509793849541)) (lf 13724918087124272185396) (lf 7896107262643771342864))) (node (node (node (lf 110512261177481) (lf 9371900838335818137628) (lf 110512261177481) (lf 110512261177481)) (node (lf 32439284441139) (lf 141300801011786) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 765702101304426532) (lf 65426781003847) (lf 65426781003847)) (lf 3178765)) (node (node (lf 188437) (lf 7527082324569524437036) (lf 188437) (lf 188437)) (node (lf 1126004372998013082) (lf 639588116256112652) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 111056177938482) (lf 14832853197) (lf 14832853197)) (lf 3342661)) (node (node (lf 86322065875085) (lf 9372080996614564446262) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228717765) (lf 78070828810254) (lf 14228717765) (lf 14228717765)) (lf 68727060930605) (lf 3187075)) (node (node (lf 102816082665643) (lf 141297579147286) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 111055640870934) (lf 43435743043599) (lf 43435743043599)) (lf 66528440393833) (lf 9297870665461944008728))) (node (node (node (lf 1155085) (lf 8043591150937750011934) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 1157562559026380908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385289) (lf 107756703334438) (lf 5973385289) (lf 5973385289)) (lf 3375389)) (node (node (lf 46732801187861) (lf 9150485875051465343020) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 76973732970508) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 129750291808306) (lf 8523604047) (lf 8523604047)) (lf 3457357)) (node (node (lf 122606218076303) (lf 8855419052257054507084) (lf 122606218076303) (lf 122606218076303)) (node (lf 99135754527527676485877768) (lf 78072305467406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17114734767) (lf 3539327)) (node (node (lf 59926403915789) (lf 909811795781828634) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 137447141326870) (lf 7583965257) (lf 7583965257)) (lf 139654890217658) (lf 7896107267041817853976))) (node (node (node (lf 918828892453707914) (lf 9371927861033094037534) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825639449) (lf 693629112761401352) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 93466407616554) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 13745439023113) (lf 9297996778346138517550) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 909804095509250060) (lf 12819292335) (lf 12819292335)) (node (lf 761945) (lf 1126010965704917062) (lf 761945) (lf 761945)) (lf 3473761)) (node (node (lf 160531650773029) (lf 9372081014206750490710) (lf 160531650773029) (lf 160531650773029)) (node (lf 113263389532298) (lf 81369363562516) (lf 113263389532298) (lf 113263389532298)) (lf 8255348851) (lf 7379454313390888255504)) (node (node (lf 8707709976289488486540) (lf 10805198886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 63228026200147) (lf 134148338384918) (lf 63228026200147) (lf 63228026200147)) (lf 9445872513900345131228) (lf 6715326497336932417564)))) (node (node (node (node (lf 22541666230281) (lf 8855337961075482624028) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 17247830066) (lf 3288670225) (lf 3288670225)) (node (lf 121510330671253) (lf 9224254827052323602458) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 9346855575561) (lf 8855364989270316662824) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665754) (lf 8707773004689676255240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 107759119401010) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3350935)) (node (node (lf 120407194820747) (lf 9371864823832450269238) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105505) (lf 693632409685639182) (lf 2105505) (lf 2105505)) (node (lf 1621361844068098120) (lf 7919698002) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3482023)) (node (node (lf 97318121808009) (lf 1157509776159227918) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871693) (lf 134148203528214) (lf 130305886871693) (lf 130305886871693)) (lf 138555110105300) (lf 8855391997673941401616))) (node (node (node (lf 900812294652502150) (lf 9371927859933582409756) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3959873587) (lf 17247830098) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 882795692421578788) (lf 65426780905495) (lf 65426780905495)) (lf 3211535)) (node (node (lf 221207) (lf 8043591158634331406380) (lf 221207) (lf 221207)) (node (lf 4094074925) (lf 639588119879991308) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 111058593857586) (lf 16980353237) (lf 16980353237)) (lf 3260743)) (node (node (lf 8117414157133615939724) (lf 9371864833728054919240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 179226167279687) (lf 882783596854001678) (lf 179226167279687) (lf 179226167279687)) (lf 13429734148749316948012) (lf 3391869)) (node (node (lf 102266259734699) (lf 10804936726) (lf 102266259734699) (lf 102266259734699)) (node (lf 14966972619) (lf 134148203626518) (lf 14966972619) (lf 14966972619)) (lf 140754200461496) (lf 7600815246673852039192))) (node (node (node (lf 42334217805837) (lf 9297978755151535980574) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 639585917232857096) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 5503500326) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 117110136348821) (lf 8043708252224643252268) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 693631313932140556) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 137447141720114) (lf 14967070927) (lf 14967070927)) (lf 3424597)) (node (node (lf 8191210140627843104910) (lf 9372062994310682837068) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118761216090308) (lf 1098956382189273102) (lf 118761216090308) (lf 118761216090308)) (lf 1695919) (lf 7379382255796850196496)) (node (node (lf 130304007577771) (lf 1157559254988521498) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448521) (lf 111058593857558) (lf 14027448521) (lf 14027448521)) (lf 68727732084845) (lf 7822347312344609701912))) (node (node (node (lf 43432789811215) (lf 9297933724652820332584) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 738665111182671880) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 93463991861290) (lf 67626072694859) (lf 67626072694859)) (lf 3309863)) (node (node (lf 119309428007061) (lf 8855337970971087274030) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114325151) (lf 1098955282677383180) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 7919517766) (lf 1827033) (lf 1827033)) (lf 3162467)) (node (node (lf 99517413531813) (lf 1157559253780561928) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162635) (lf 81370840186900) (lf 59928820162635) (lf 59928820162635)) (lf 7986896979) (lf 6641602564839673528336)) (node (node (lf 34637770743847) (lf 141303619682342) (lf 34637770743847) (lf 34637770743847)) (node (lf 6107619411) (lf 765696602404110362) (lf 6107619411) (lf 6107619411)) (lf 69827243728991) (lf 7600815248872875294748)))) (node (node (node (node (lf 1188989886728896521) (lf 9298077833243826683932) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702697) (lf 107760797139012) (lf 11879702697) (lf 11879702697)) (node (lf 990910679573102740) (lf 1125984577425817626) (lf 990910679573102740) (lf 990910679573102740)) (lf 3416479)) (node (node (lf 82209907429036952849072136) (lf 8855401018067335692328) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015911211163) (lf 1098953083654389768) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 1126007667169984562) (lf 6241869853) (lf 6241869853)) (lf 3473729)) (node (node (lf 981886983952629915) (lf 8855401025763917086774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463857270853) (lf 1098956382188781582) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 7315742795) (lf 134148338384978) (lf 7315742795) (lf 7315742795)) (lf 3211639)) (node (node (lf 101166412497032) (lf 1157559254183215118) (lf 101166412497032) (lf 101166412497032)) (node (lf 130305886822541) (lf 93463186325526) (lf 130305886822541) (lf 130305886822541)) (lf 138554908508340) (lf 6715317487938654404632))) (node (node (node (lf 11476770955) (lf 9297915704756752678942) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 17247944786) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14899937495) (lf 1125990074983956516) (lf 14899937495) (lf 14899937495)) (lf 3440913)) (node (node (lf 679963) (lf 7896026213243641315372) (lf 679963) (lf 679963)) (node (lf 8389107757) (lf 666609714020384780) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 134148203888690) (lf 1826911) (lf 1826911)) (lf 3424585)) (node (node (lf 34636696870927) (lf 8855392028460266979400) (lf 34636696870927) (lf 34636696870927)) (node (lf 48933166964805) (lf 78072305303566) (lf 48933166964805) (lf 48933166964805)) (lf 139104127393965) (lf 3506557)) (node (node (lf 1417261) (lf 10805198870) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 909834881834975254) (lf 1712209) (lf 1712209)) (lf 69827377979483) (lf 7895981166252251250712))) (node (node (node (lf 95118293049483) (lf 7822320294045380313118) (lf 95118293049483) (lf 95118293049483)) (node (lf 12752191671) (lf 74770146312200) (lf 12752191671) (lf 12752191671)) (node (lf 16711885015) (lf 7919697958) (lf 16711885015) (lf 16711885015)) (lf 3440927)) (node (node (lf 116560313385109) (lf 9150666019036560490540) (lf 116560313385109) (lf 116560313385109)) (node (lf 8523341883) (lf 738667310205927436) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 1098986069003223108) (lf 17114587351) (lf 17114587351)) (lf 3359067)) (node (node (lf 270361) (lf 8855419053356566134862) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 78073245270030) (lf 1663051) (lf 1663051)) (lf 13577380161132188991568) (lf 9297843639466133225488)) (node (node (lf 130303739125901) (lf 1157536165915082788) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948557) (lf 134148203888662) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672121417788) (lf 8855392002071987912728))) (node (node (node (lf 1216014783430770703) (lf 7896026211044618059816) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622839) (lf 909801896485994504) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 9224281857446180896810) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162411)) (node (node (lf 7969822190145161560200) (lf 9371909855430677545006) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1056817) (lf 909804095509413900) (lf 1056817) (lf 1056817)) (node (lf 1810641) (lf 137447141720134) (lf 1810641) (lf 1810641)) (lf 3309923)) (node (node (lf 30239724216359) (lf 76969169657868) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 1125981278891212820) (lf 59928551710733) (lf 59928551710733)) (lf 7718199347) (lf 8043555114444149587984)) (node (node (lf 11879702671) (lf 93467146076202) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 882790193923768346) (lf 1744981) (lf 1744981)) (lf 17114816735) (lf 6641602571436743295004)))) (node (node (node (node (lf 110511187370119) (lf 8855364982673246896156) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686381) (lf 141303082745926) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254355) (lf 9224470999834437779482) (lf 65426915254355) (lf 65426915254355)) (lf 3547567)) (node (node (lf 114908697059469) (lf 7600842279266732589100) (lf 114908697059469) (lf 114908697059469)) (node (lf 855787295844155546) (lf 9224434961141814099976) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389369933) (lf 129749620408370) (lf 8389369933) (lf 8389369933)) (lf 3178821)) (node (node (lf 85835946946058649289785356) (lf 9371927874227233570870) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178126521466949) (lf 693632413443768334) (lf 178126521466949) (lf 178126521466949)) (node (lf 7181262891) (lf 1126034055449444456) (lf 7181262891) (lf 7181262891)) (lf 3424633)) (node (node (lf 1342104577880981547) (lf 81372517908500) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8707854109071898132620) (lf 93466407550998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528440148023) (lf 6420178589958019465240))) (node (node (node (lf 13624270987) (lf 7600833264370896437278) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460757) (lf 17247944808) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401685) (lf 90167872995364) (lf 5973401685) (lf 5973401685)) (lf 3424537)) (node (node (lf 3557007381) (lf 8855274919476792344620) (lf 3557007381) (lf 3557007381)) (node (lf 12685107357) (lf 76970511745036) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 134148204068914) (lf 6376087583) (lf 6376087583)) (lf 3162443)) (node (node (lf 86441664369572614550798358) (lf 9298239987019668127816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259986953) (lf 1125977980355887118) (lf 57729259986953) (lf 57729259986953)) (lf 138554371571884) (lf 3408255)) (node (node (lf 24741897609229) (lf 17247944726) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 5503500310) (lf 5436465169) (lf 5436465169)) (lf 114248139091603013227069530) (lf 9297978751853001097240))) (node (node (node (lf 112711552966797) (lf 8043699237328807100446) (lf 112711552966797) (lf 112711552966797)) (node (lf 1556663) (lf 1062924286098063368) (lf 1556663) (lf 1556663)) (node (lf 14564368537) (lf 93463991697450) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 47832447000599) (lf 9371765740242601426990) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 765688907970199564) (lf 12819325111) (lf 12819325111)) (node (lf 17114587295) (lf 9003074065242245660740) (lf 17114587295) (lf 17114587295)) (lf 3318163)) (node (node (lf 1319065) (lf 9298122900026426048596) (lf 1319065) (lf 1319065)) (node (lf 1486246157188956235) (lf 693635708220522516) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16175177937) (lf 8043483056850111528976)) (node (node (lf 103915460010125) (lf 1157562554194542628) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 134148204068886) (lf 16174948497) (lf 16174948497)) (lf 139105067180221) (lf 9371909843336049639448))) (node (node (node (lf 96217938927759) (lf 7600959370658021179432) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416524441) (lf 1098953083654127624) (lf 12416524441) (lf 12416524441)) (node (lf 122610245001371) (lf 93466407878698) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 3959660571) (lf 8043618184630142189620) (lf 3959660571) (lf 3959660571)) (node (lf 1564849) (lf 909804096046317580) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 111058593923146) (lf 2105553) (lf 2105553)) (lf 3309929)) (node (node (lf 1384489) (lf 1157536164304470028) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 84669374873622) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727597867061) (lf 7896026197850478526480)) (node (node (lf 12819226767) (lf 1157559256062263338) (lf 12819226767) (lf 12819226767)) (node (lf 64327403610181) (lf 84669375070234) (lf 64327403610181) (lf 64327403610181)) (lf 1056895) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 9597689991) (lf 7600959364060951412764) (lf 9597689991) (lf 9597689991)) (node (lf 3288719377) (lf 8657715250) (lf 3288719377) (lf 3288719377)) (node (lf 119311307415701) (lf 882790194058133530) (lf 119311307415701) (lf 119311307415701)) (lf 2105597)) (node (node (lf 7600842271574581174406) (lf 9371864816135868874792) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 67623924949035) (lf 1062924286098456584) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967399051418) (lf 107756837699634) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3473717)) (node (node (lf 50031738740763) (lf 9150485880549023481910) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 9224434963340837355532) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 1098989367672602698) (lf 66528037642281) (lf 66528037642281)) (lf 3408241)) (node (node (lf 57727112241161) (lf 141296773808142) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 3355754518) (lf 130305886871749) (lf 130305886871749)) (lf 13724936101522781667380) (lf 8855337954478412857360))) (node (node (node (lf 110512261243017) (lf 8855401011470265925660) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691421747) (lf 1157554860163170378) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 90165456814116) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 221205) (lf 7600869300864496861228) (lf 221205) (lf 221205)) (node (lf 1548349) (lf 639588117598289932) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 111057654333490) (lf 16980353243) (lf 16980353243)) (lf 3162439)) (node (node (lf 121506572181645) (lf 7600977394952135344186) (lf 121506572181645) (lf 121506572181645)) (node (lf 14228750533) (lf 765690005334343694) (lf 14228750533) (lf 14228750533)) (lf 62129722466349) (lf 3219847)) (node (node (lf 96218878664843) (lf 17247289366) (lf 96218878664843) (lf 96218878664843)) (node (lf 12322848423588720590862) (lf 5503336470) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 113643749955258445950943320) (lf 9371657641756916432920))) (node (node (node (lf 24740957921293) (lf 7379517371482252951582) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 141304022384758) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901717) (lf 4698030118) (lf 8120901717) (lf 8120901717)) (lf 3391773)) (node (node (lf 99516339658901) (lf 7600977387255553949740) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992669) (lf 693631311784656908) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 1126029657402867762) (lf 6375989279) (lf 6375989279)) (lf 3457359)) (node (node (lf 855771900802187406) (lf 9298140910026889052236) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 99135754527527676485861384) (lf 1062927584633339918) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16174932143) (lf 5756068777307456864272)) (node (node (lf 90673421238059478307602444) (lf 1157536165243994138) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 111056177938454) (lf 5436416017) (lf 5436416017)) (lf 138555311210682) (lf 8855337958876459368472))) (node (node (node (lf 918828892453732493) (lf 6641602578033813061672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639541) (lf 7231817306008113594376) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 1125993373518676010) (lf 51133398278219) (lf 51133398278219)) (lf 3211559)) (node (node (lf 84628054252200188107210772) (lf 9371783754641110941742) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 76971317280780) (lf 12819292319) (lf 12819292319)) (node (lf 1056857) (lf 6979993670) (lf 1056857) (lf 1056857)) (lf 3490145)) (node (node (lf 160532187643941) (lf 17247830049) (lf 160532187643941) (lf 160532187643941)) (node (lf 119860459298954) (lf 81370839957524) (lf 119860459298954) (lf 119860459298954)) (lf 7852679251) (lf 7600815242275805528080)) (node (node (lf 8707709976289488437388) (lf 17247649830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 1126034055449444374) (lf 6107603027) (lf 6107603027)) (lf 9445872513900345000124) (lf 7895918118056491204636)))) (node (node (node (node (lf 40133852274697) (lf 9298059818845317169180) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 141303082745906) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206549) (lf 909811792090808346) (lf 134705007206549) (lf 134705007206549)) (lf 3252619)) (node (node (lf 26939175854093) (lf 9298086847040151207976) (lf 26939175854093) (lf 26939175854093)) (node (lf 94905178124558541550600218) (lf 909801899438981128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1062957271447273522) (lf 1810525) (lf 1810525)) (lf 3375425)) (node (node (lf 120409073901723) (lf 7896134305132256542774) (lf 120409073901723) (lf 120409073901723)) (node (lf 9445588753034933305504) (lf 78068681195534) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621357445551554600) (lf 137447141605458) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506545)) (node (node (lf 101716168319113) (lf 141296774037518) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 7919157270) (lf 130306155323589) (lf 130306155323589)) (lf 138555110105268) (lf 9298122862643030704144))) (node (node (node (lf 900812294652559497) (lf 9298239962830412316700) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7717969971) (lf 141303082745938) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151126) (lf 909817289648947236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 417815) (lf 8855247897879028072492) (lf 417815) (lf 417815)) (node (lf 4094074909) (lf 8707502790911056789516) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1126010965704917042) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 8117414157133615890572) (lf 7822347338732888768584) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 179226167328839) (lf 78070023602190) (lf 179226167328839) (lf 179226167328839)) (lf 13429788191944845393964) (lf 3416479)) (node (node (lf 95669055742090) (lf 17247387670) (lf 95669055742090) (lf 95669055742090)) (node (lf 122609439694991) (lf 7919255574) (lf 122609439694991) (lf 122609439694991)) (lf 1153058410180837560) (lf 7895963151853741735960))) (node (node (node (lf 1207006484530069517) (lf 9371765731446508404766) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 65424633258007) (lf 639585919380340744) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901657) (lf 6979993638) (lf 8120901657) (lf 8120901657)) (lf 3522845)) (node (node (lf 98966516727957) (lf 7896161321232462676012) (lf 98966516727957) (lf 98966516727957)) (node (lf 4228341815) (lf 693631315408535564) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 107757643022404) (lf 17114587355) (lf 17114587355)) (lf 3490133)) (node (node (lf 999903581619609742) (lf 9372081008709192351820) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 972891882211803272) (lf 78073245089806) (lf 972891882211803272) (lf 972891882211803272)) (lf 17114456239) (lf 7600743184681767469072)) (node (node (lf 103915460059301) (lf 1157562553523453978) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948559) (lf 1126010965704917014) (lf 16174948559) (lf 16174948559)) (lf 114852675792889672658419804) (lf 7896134288639582126104))) (node (node (node (lf 43433863553039) (lf 7379481348182792060968) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 74772293926920) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1062942977796128810) (lf 50033349713947) (lf 50033349713947)) (lf 3326247)) (node (node (lf 828750302635262088) (lf 7896161322331974303790) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9371806279240076607646) (lf 76973733199884) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827025) (lf 137447141425222) (lf 1827025) (lf 1827025)) (lf 3195235)) (node (node (lf 11544101029) (lf 1157503178955145228) (lf 11544101029) (lf 11544101029)) (node (lf 59928551710789) (lf 1062930883168059412) (lf 59928551710789) (lf 59928551710789)) (lf 7986896947) (lf 6862963493724590800912)) (node (node (lf 25841409253391) (lf 17247944742) (lf 25841409253391) (lf 25841409253391)) (node (lf 7718232147) (lf 7231889373497756303386) (lf 7718232147) (lf 7718232147)) (lf 115457138711704186634616894) (lf 7822176177757792567324)))) (node (node (node (node (lf 1188989886728962057) (lf 9371864809538799108124) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686383) (lf 141300398358596) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716052) (lf 84670314856474) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3449251)) (node (node (lf 82209907429036952849055752) (lf 9298122875837170237480) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001528610987) (lf 74774710206472) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 111055641034802) (lf 6241820749) (lf 6241820749)) (lf 3506497)) (node (node (lf 981886983818403978) (lf 9150548930943806783542) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1459212463857270853) (lf 1125977980355657742) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 7315742763) (lf 1126034055449444434) (lf 7315742763) (lf 7315742763)) (lf 3252619)) (node (node (lf 101166882300040) (lf 1157562552718147598) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306960629901) (lf 93463991631894) (lf 130306960629901) (lf 130306960629901)) (lf 1135043461982617780) (lf 7822122132363240767512))) (node (node (node (lf 13624254603) (lf 6420241643651337650206) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 141304022384722) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1769687) (lf 909817290185850916) (lf 1769687) (lf 1769687)) (lf 3457297)) (node (node (lf 679987) (lf 9371765739143089799212) (lf 679987) (lf 679987)) (node (lf 8389107741) (lf 666609716167868428) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 7919517746) (lf 6376087639) (lf 6376087639)) (lf 3457353)) (node (node (lf 52228882915343) (lf 9298113886230101524552) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259987013) (lf 1062927584633176078) (lf 57729259987013) (lf 57729259987013)) (lf 138554573168844) (lf 3539325)) (node (node (lf 26941055131685) (lf 17247649814) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465229) (lf 107757643005974) (lf 5436465229) (lf 5436465229)) (lf 69827377979451) (lf 7600842268271616311320))) (node (node (node (lf 112710479093899) (lf 7896107270340352737310) (lf 112710479093899) (lf 112710479093899)) (node (lf 12752191671) (lf 882780298318888968) (lf 12752191671) (lf 12752191671)) (node (lf 14564384921) (lf 882798990016790570) (lf 14564384921) (lf 14564384921)) (lf 3473695)) (node (node (lf 116560313417877) (lf 6863008546213539004462) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228243487) (lf 76971317182476) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 107760059039812) (lf 14967038111) (lf 14967038111)) (lf 3391835)) (node (node (lf 270353) (lf 9298140911126400680014) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 1125977980356329486) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161132188794928) (lf 6198808649475800924176)) (node (node (lf 97318390243469) (lf 141298250874916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 7919517718) (lf 14027432081) (lf 14027432081)) (lf 114852675792886373586534460) (lf 9298113859841822457880))) (node (node (node (lf 87420906365067) (lf 8855256902879259574312) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622761) (lf 74772294025224) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357895706) (lf 93465468354602) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195179)) (node (node (lf 1269787) (lf 9298239972726016966702) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 76971317444620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 111057654399050) (lf 2105565) (lf 2105565)) (lf 3342691)) (node (node (lf 161631296618535) (lf 76974471397388) (lf 161631296618535) (lf 161631296618535)) (node (lf 59929625468997) (lf 84665750994966) (lf 59929625468997) (lf 59929625468997)) (lf 2007157) (lf 8855211853688846254096)) (node (node (lf 105015105904783) (lf 141298653347882) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327135158341) (lf 84667093368858) (lf 64327135158341) (lf 64327135158341)) (lf 17114816703) (lf 7895981168451274506268)))) (node (node (node (node (lf 110512261111943) (lf 7896161312436369653788) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653521) (lf 17247944774) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254343) (lf 1125984577426210842) (lf 65426915254343) (lf 65426915254343)) (lf 3178761)) (node (node (lf 7674638256168252850316) (lf 6715425585324827770924) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261226) (lf 1098953083788886024) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241755165) (lf 134148203790386) (lf 6241755165) (lf 6241755165)) (lf 3195205)) (node (node (lf 85837127663781805736280084) (lf 9150666024534118629430) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 693632414920163342) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941613) (lf 137447141720168) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 1342130966160048171) (lf 141297177133076) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8707854109071898083468) (lf 1125993373518610454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975031351) (lf 7379409281792660979736))) (node (node (node (lf 11476885643) (lf 8043555122140730982430) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 141304022384744) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 1125990074984054820) (lf 5973401673) (lf 5973401673)) (lf 3473689)) (node (node (lf 5704687637) (lf 7896107278036934131756) (lf 5704687637) (lf 5704687637)) (node (lf 16980091067) (lf 76971317051404) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 7919697970) (lf 6376054863) (lf 6376054863)) (lf 3195211)) (node (node (lf 86441664369572614550798350) (lf 8043708269816829296716) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259970569) (lf 882783596988366862) (lf 57729259970569) (lf 57729259970569)) (lf 2089201) (lf 3441023)) (node (node (lf 59926403964965) (lf 1157515274522755098) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448841) (lf 6979895318) (lf 5436448841) (lf 5436448841)) (lf 114248065300118170422165562) (lf 9371765728147973521432))) (node (node (node (lf 774704907479523466) (lf 9371864810638310735902) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655849) (lf 1098953083653898248) (lf 3825655849) (lf 3825655849)) (node (lf 16711885001) (lf 93465468092458) (lf 16711885001) (lf 16711885001)) (lf 3195173)) (node (node (lf 5838921751) (lf 7527109347266800336942) (lf 5838921751) (lf 5838921751)) (node (lf 12819325103) (lf 8707628891700623392780) (lf 12819325103) (lf 12819325103)) (node (lf 9371950412022486253726) (lf 111056177938502) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3375457)) (node (node (lf 1319057) (lf 9371909876321398472788) (lf 1319057) (lf 1319057)) (node (lf 1486246157188972619) (lf 81366410772500) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175177905) (lf 6198817656675055681552)) (node (node (lf 130304812884133) (lf 17247387686) (lf 130304812884133) (lf 130304812884133)) (node (lf 50033618231379) (lf 7919697942) (lf 50033618231379) (lf 50033618231379)) (lf 139105067049149) (lf 9298239960631389061144))) (node (node (node (lf 113810124972175) (lf 7822320299542938452008) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622825) (lf 74774709944328) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356763) (lf 1125993373518938154) (lf 138003676356763) (lf 138003676356763)) (lf 3391789)) (node (node (lf 6107144219) (lf 9371864822732938641460) (lf 6107144219) (lf 6107144219)) (node (lf 2105535) (lf 76972793937932) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 1126010965704982602) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342697)) (node (node (lf 26940786663461) (lf 1157554856002420748) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 1125984577425457174) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528305913909) (lf 9371765723749927010320)) (node (node (lf 855780697969082510) (lf 141298653642794) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 64327672045637) (lf 1062934181702942746) (lf 64327672045637) (lf 64327672045637)) (lf 1056893) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 9530572935) (lf 7822320292945868685340) (lf 9530572935) (lf 9530572935)) (node (lf 7583703087) (lf 6979731489) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771093) (lf 882790194863439898) (lf 134704738771093) (lf 134704738771093)) (lf 2105593)) (node (node (lf 7600842271574514024582) (lf 7822347321140702724136) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 67623924949019) (lf 909801897023062024) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029609626) (lf 909834881834975282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035)) (node (node (lf 6107389979) (lf 9371846809433940754486) (lf 6107389979) (lf 6107389979)) (node (lf 2105529) (lf 666610811652964366) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 129749620686930) (lf 62129453998121) (lf 62129453998121)) (lf 3441009)) (node (node (lf 57727112224777) (lf 693632410155433998) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 5503238166) (lf 112713566560397) (lf 112713566560397)) (lf 139104933028053) (lf 8043699229632225706000))) (node (node (node (lf 900803498022609030) (lf 9298122869240100470812) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3959857203) (lf 141300801126474) (lf 3959857203) (lf 3959857203)) (node (lf 65426781003799) (lf 1062939679261081636) (lf 65426781003799) (lf 65426781003799)) (lf 3293453)) (node (node (lf 417813) (lf 7822230229749414133804) (lf 417813) (lf 417813)) (node (lf 4094124085) (lf 7453124193896525578252) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 1062960569982206002) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 8117288054694580748428) (lf 9371864826031473524794) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 8707628892800135020558) (lf 47834058006599) (lf 47834058006599)) (lf 68726792233005) (lf 3244411)) (node (node (lf 102816082649227) (lf 93461307203606) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027448523) (lf 6979731478) (lf 14027448523) (lf 14027448523)) (lf 113643749955258445145505848) (lf 6420223625954293252120))) (node (node (node (lf 42333143965709) (lf 7600878300367170224158) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 630578716099051528) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 5503336486) (lf 5973385241) (lf 5973385241)) (lf 3440925)) (node (node (lf 117108525703317) (lf 8043699245025388494892) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091053) (lf 7231817308207136849932) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 134148338384946) (lf 8523603999) (lf 8523603999)) (lf 3293523)) (node (node (lf 999887088878043278) (lf 9371927886321861476428) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 114912455598217) (lf 909805197034340366) (lf 114912455598217) (lf 114912455598217)) (lf 2089167) (lf 5829855753602429288464)) (node (node (lf 97318390292645) (lf 141297579786266) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 111057654333462) (lf 7583965201) (lf 7583965201)) (lf 139654822838458) (lf 9298059816646293913624))) (node (node (node (lf 1171471) (lf 6862963506918730334248) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 693629114103578632) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905995) (lf 882798990956462122) (lf 52232909905995) (lf 52232909905995)) (lf 3227943)) (node (node (lf 84628054252200188107210760) (lf 7600959373956556062766) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 76972793675788) (lf 17114325175) (lf 17114325175)) (node (lf 106390194915959185433296928) (lf 129749620506694) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795)) (node (node (lf 160532187676709) (lf 141303082745889) (lf 160532187676709) (lf 160532187676709)) (node (lf 119860593516682) (lf 909808493555761172) (lf 119860593516682) (lf 119860593516682)) (lf 7852679219) (lf 7895963147455695224848)) (node (node (lf 1433647) (lf 17247830054) (lf 1433647) (lf 1433647)) (node (lf 7718215763) (lf 137447141720086) (lf 7718215763) (lf 7718215763)) (lf 9445872513899808129212) (lf 9371657643955939688476)))) (node (node (node (node (lf 40134926016521) (lf 7600977378459460927516) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 17247944754) (lf 7583703057) (lf 7583703057)) (node (lf 134704470204565) (lf 84667898839066) (lf 134704470204565) (lf 134704470204565)) (lf 3318163)) (node (node (lf 44531361898509) (lf 7896161319033439420456) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916399583387) (lf 74773770682376) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869909) (lf 1098986069003108402) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 837756402579759242) (lf 7896161326730020814902) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1613893) (lf 78070828679182) (lf 1613893) (lf 1613893)) (node (lf 1621361843598065704) (lf 129750291808338) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178869)) (node (node (lf 101166882300068) (lf 1157536164438687758) (lf 101166882300068) (lf 101166882300068)) (node (lf 114912724033677) (lf 93461844148246) (lf 114912724033677) (lf 114912724033677)) (lf 1135043461982617780) (lf 9298239956233342550032))) (node (node (node (lf 9597722763) (lf 6715371534432717832222) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 7919517729) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 90165456977956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293455)) (node (node (lf 679959) (lf 9150395803058917769260) (lf 679959) (lf 679959)) (node (lf 8389107765) (lf 639588120819515404) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 6979993650) (lf 16980353229) (lf 16980353229)) (lf 3342663)) (node (node (lf 1302559) (lf 8855365006862502707272) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 909805195020877838) (lf 1646665) (lf 1646665)) (lf 139104396091597) (lf 3441021)) (node (node (lf 102266125508746) (lf 17247551510) (lf 102266125508746) (lf 102266125508746)) (node (lf 13893197967) (lf 137447141163030) (lf 13893197967) (lf 13893197967)) (lf 140754200232120) (lf 6641602569237720039448))) (node (node (node (lf 1207006484530167821) (lf 9371783745845017919518) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 65425170161703) (lf 666607513118081032) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 134148203888678) (lf 14564384981) (lf 14564384981)) (lf 3359007)) (node (node (lf 116558702772373) (lf 9298122878036193493036) (lf 116558702772373) (lf 116558702772373)) (node (lf 4228341807) (lf 9224065668171392303116) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 107759119417412) (lf 14967070879) (lf 14967070879)) (lf 3424599)) (node (node (lf 270367) (lf 7896161339924160348238) (lf 270367) (lf 270367)) (node (lf 118761216090248) (lf 1125977980356149262) (lf 118761216090248) (lf 118761216090248)) (lf 139654084542638) (lf 7822104113566684741648)) (node (node (lf 95119232770189) (lf 90163309215777) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 6979993622) (lf 14027448465) (lf 14027448465)) (lf 114852675792889672658419772) (lf 8855364980474223640600))) (node (node (node (lf 43433863667727) (lf 9297942731852075089960) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 765686706799460360) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 909820588720734250) (lf 67626072694811) (lf 67626072694811)) (lf 3457321)) (node (node (lf 972878685320454292) (lf 8855401021365870575662) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 466993) (lf 1125976880844259340) (lf 466993) (lf 466993)) (node (lf 2105567) (lf 1126029657402867782) (lf 2105567) (lf 2105567)) (lf 3228003)) (node (node (lf 12080971941) (lf 666609719321985036) (lf 12080971941) (lf 12080971941)) (node (lf 42336231399437) (lf 882786898744475668) (lf 42336231399437) (lf 42336231399437)) (lf 8255332435) (lf 7379472327789397770256)) (node (node (lf 97318524510351) (lf 93461844148257) (lf 97318524510351) (lf 97318524510351)) (node (lf 7718264915) (lf 765696604551594010) (lf 7718264915) (lf 7718264915)) (lf 14093889002893577273406) (lf 7895963154052764991516)))) (node (node (node (node (lf 110510650499207) (lf 7896134290838605381660) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686313) (lf 1157554859760517188) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834291348) (lf 1125984577425915930) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3482023)) (node (node (lf 79724190736521) (lf 9298239969427482083368) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001528610971) (lf 1125974681821265928) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369941) (lf 5503500338) (lf 8389369941) (lf 8389369941)) (lf 3522881)) (node (node (lf 1286173) (lf 9298122883533751631926) (lf 1286173) (lf 1286173)) (node (lf 178125984563269) (lf 693632411296284686) (lf 178125984563269) (lf 178125984563269)) (node (lf 8255266891) (lf 137447141720146) (lf 8255266891) (lf 8255266891)) (lf 3277175)) (node (node (lf 828759099802157192) (lf 693635715132768276) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8707854109071898132676) (lf 93465468026902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69827109511255) (lf 7895909108658213191704))) (node (node (node (lf 10403045515) (lf 6641602572536254922782) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 141303082745960) (lf 101716973625493) (lf 101716973625493)) (node (lf 1818839) (lf 90166933471268) (lf 1818839) (lf 1818839)) (lf 3490065)) (node (node (lf 1220629) (lf 7379535393577343860780) (lf 1220629) (lf 1220629)) (node (lf 12685107381) (lf 9224038646573628030988) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 137447141425202) (lf 6376087631) (lf 6376087631)) (lf 3490121)) (node (node (lf 34636696838159) (lf 8855401035659521736776) (lf 34636696838159) (lf 34636696838159)) (node (lf 40136939708425) (lf 1098956382189010958) (lf 40136939708425) (lf 40136939708425)) (lf 138554573168812) (lf 3359103)) (node (node (lf 59926672416811) (lf 141303082745878) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465225) (lf 107760058925078) (lf 5436465225) (lf 5436465225)) (lf 68727731871803) (lf 7379517368183718068248))) (node (node (node (lf 95118293082253) (lf 8855337962174994251806) (lf 95118293082253) (lf 95118293082253)) (node (lf 12752191671) (lf 74771488489480) (lf 12752191671) (lf 12752191671)) (node (lf 14564368585) (lf 93463186391082) (lf 14564368585) (lf 14564368585)) (lf 3490079)) (node (node (lf 30238650343447) (lf 7896026214343152943150) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 765688905822715916) (lf 8523341871) (lf 8523341871)) (node (lf 17114587343) (lf 1126007667170099268) (lf 17114587343) (lf 17114587343)) (lf 3490139)) (node (node (lf 1319071) (lf 9298239990318203011150) (lf 1319071) (lf 1319071)) (node (lf 58829174317131) (lf 9224434964440348983310) (lf 58829174317131) (lf 58829174317131)) (lf 13577380161131920359472) (lf 7379400270195359711248)) (node (node (lf 130304007577765) (lf 1157554857613033508) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 137447141425174) (lf 16174948553) (lf 16174948553)) (lf 139105067245805) (lf 8855401009271242670104))) (node (node (node (lf 87420906365063) (lf 9150404808059149271080) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416622745) (lf 74773770420232) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139083) (lf 1062942977796227114) (lf 138003542139083) (lf 138003542139083)) (lf 3244331)) (node (node (lf 32437673631771) (lf 9372062977818008420398) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 76972793839628) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 1062960569982271562) (lf 1777873) (lf 1777873)) (lf 3178857)) (node (node (lf 161631833489447) (lf 882782501436162060) (lf 161631833489447) (lf 161631833489447)) (node (lf 51132458639373) (lf 882790193923571734) (lf 51132458639373) (lf 51132458639373)) (lf 68727597867123) (lf 9150359758868735950864)) (node (node (lf 12819226795) (lf 141298653528106) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 909811792090644506) (lf 46734814781461) (lf 46734814781461)) (lf 1153061709118423230) (lf 7895990175650529263644)))) (node (node (node (node (lf 92919001391241) (lf 8855392004271011168284) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 141304022384710) (lf 16174686377) (lf 16174686377)) (node (lf 65426915254295) (lf 90163309232164) (lf 65426915254295) (lf 65426915254295)) (lf 3211529)) (node (node (lf 7674638256168252850312) (lf 6862999537914772619308) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9224227824150619963546) (lf 9224470989938833129480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369885) (lf 7919419442) (lf 8389369885) (lf 8389369885)) (lf 3227973)) (node (node (lf 85837127663781805736280076) (lf 9372026953419035902006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924391109) (lf 693632415859687438) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129722712141) (lf 9224471044914414518380) (lf 62129722712141) (lf 62129722712141)) (lf 3473785)) (node (node (lf 1342130966965354539) (lf 1157554856539291668) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1695823) (lf 107756703334422) (lf 1695823) (lf 1695823)) (lf 13798705064518622036022) (lf 7600770210677578252312))) (node (node (node (lf 13624369291) (lf 7379481342685233922078) (lf 13624369291) (lf 13624369291)) (node (lf 846777897163456660) (lf 1157559260491448428) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8120901719) (lf 1098968476817358884) (lf 8120901719) (lf 8120901719)) (lf 3490073)) (node (node (lf 29139004497941) (lf 8043681230626878980140) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 76972793446412) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 137447141605426) (lf 8523604055) (lf 8523604055)) (lf 3244363)) (node (node (lf 86441664369572614550765582) (lf 9298113888429124780108) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135754527527676485877828) (lf 882783597793673230) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1974479) (lf 3473791)) (node (node (lf 59927477723179) (lf 141297579343898) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965261) (lf 129749620408342) (lf 7583965261) (lf 7583965261)) (lf 140204713140443) (lf 7600959361861928157208))) (node (node (node (lf 918820095555379338) (lf 7896161313535881281566) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825655833) (lf 74774709714952) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 1062942977795964970) (lf 14564270233) (lf 14564270233)) (lf 3309861)) (node (node (lf 47832447049751) (lf 8043618181331607306286) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325087) (lf 9224137725765430362124) (lf 12819325087) (lf 12819325087)) (node (lf 778333) (lf 1062960569982206022) (lf 778333) (lf 778333)) (lf 3408225)) (node (node (lf 1351717) (lf 9298239993616737894484) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 81367216078868) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011597390000) (lf 7379409277394614468624)) (node (node (lf 130303739076749) (lf 17247551526) (lf 130303739076749) (lf 130303739076749)) (node (lf 63227757764691) (lf 137447141605398) (lf 63227757764691) (lf 63227757764691)) (lf 139104664527037) (lf 6346391615862070296604))) (node (node (node (lf 113811198713999) (lf 7896107275837910876200) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 1125974681821003784) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 93466408058922) (lf 138003407790235) (lf 138003407790235)) (lf 3375413)) (node (node (lf 50031738724379) (lf 7896044233139708969014) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 1062926485121810444) (lf 1548473) (lf 1548473)) (node (lf 942187) (lf 1062960569982451786) (lf 942187) (lf 942187)) (lf 3178861)) (node (node (lf 31338833174565) (lf 1157559254048997388) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082885) (lf 90163309215766) (lf 114912724082885) (lf 114912724082885)) (lf 68727329169461) (lf 7600959357463881646096)) (node (node (lf 1450033) (lf 111059332055090) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 1098962979258777626) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1056889) (lf 7896026204447548293148))))))
set_option maxRecDepth 524288 in
private def p20878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e46eb858b12d5375e3018607124224442228605124615e42fc85a90e3e185c337871b0c2a18cc304891f1baa14844858523116a03141848303123209040f2815f147206242ca816b10f1090602180590efa05541204dd5818a28da6e9c32b1ba30c64510cd490d49246e134826b10f200943de4919841a083c43c80230ef911be06286030c12247c3028923063a10464858521146d0cfe07a80c50c06181c4908609123e181449185f909f613e427a830b060602dc20b81290aea20042d48dcf02321c6c29185210c2a22d44858633073a01643be820f04830f1c04a40c58c06181c49086090c0a13e427a8535018a1114224844d1222241c3de831d0822104c064858c818b182430285350482147430186071242248c2fc84f909ea13bc6e880b7018a15d42bc857b122223e420880c901960c3c1c2831d0f7a20044838153093e0ad419f86130c8a1cac08e85d301ea120c48d846f08e2288219fc6030c12247c1e18607124209ac0a985f909f213bc31c86b10e32039419f85a7085610cc48c40c59ba202dc120851d0c06181c4908609123e181449185f909f60c2c18480c51002054424f82b51b9e1754177826904d61cac39988790f7a184c30c87050c96156409083c3078e010c483877d004a0282062cdd1016e182430285350a6e090428e86030c0e248448f85f91ba616a438c871b0e42184c30a86190e561c1c31f80c50f7a054c0748009142a1df410783c70ab103163028603124617e406380c5122223e424b82af0ba9374e13582650f7a031447c4dd18c12181429a85370c0613d418583031ba2374c400805b0259374e120851d0c06181c4908609123e181449185f909f20c2c183849f056a17546e7872b05de09a4135861310f21ef438280f30ab200941e189069ba3180c30389210c0a248c27c84f50aea15e420a89109b9f0ad424f85a90baa1c646e6c72d0e55372e2268dc981de1ef26bccd2d033d285627d830b0612016405049d58cf605da46dc65f0d431b6c350466193aa28540b086611af20c6a120c6030c0e2484304891f0c0a13ec27c8503120e090429a858b063a0d2a120c6030c12247c30389210a0a21e41848307032a180c30389210c0a248c304891f0a0a21e41838537048223e42bd8503120e007446d41318e3a1cba05cc6050c06248c3038921122215e4304891f0a06241c2828879003a009409889db01a602e26e3c61b0c8137160b5818e93f3127c09049d78a021a6c4dcc7230dd526864fc897d0376275a05cc9a10c060c0c27a830b025a20044c980b90f79264e27c830b060e03ba098c9eb1396180c277830b05fa26e40a4884d0262264c01c800293f7078c4f5c03d0005236e4d1800313d6180c18482fd007a00dc4fd899303fa07b446d4dc38c12181429a4a2d945a02bc4db4dc18c0a180c2e14dbf8062000a35dc36f0d7535c600986630c3b1c8c30e466d8cda35c41954dbd806e000a26bc60309ae13f26ddc493096a36926dcc2f50b4e369c348434d87a20d326d2cda5024136de17e84ef029536d62738d890e6e1b726d9c68104690b8e17182528f3701b4035879a869b0c741a64daf88ae1052428c3cb099636bc42884fd06be36c622b832489530c7425483988abf18242af4daf8942128c19247b58f3e01a43da4d2b8d1e0bd2473c5011a560672428c3cb076120fe428806d00d620fa428c85100d2239a6d0cda105e936b6018805c9b5710fc6d24da98c361ba26d3c6150e35369627386450e5a1b7a6d1cd93023512c60ac84b100b604aa372c6190dca139a6d0c68d0e6f1ce439b4d9f8e5a1a026cec2f50d021cb43474d9b850e31524edc217057e05ac0f049d993b2276c1864d99824208d43238d978e3a1a0a120c16b057e09026cac2bf042e0c32076c15b01d905160ab81449b27192c17a86190d29364625785e89b1f033406a845b1b1935466a8819e81e3056c22f80f09b1b056c0784d8b82ae0b7c0a24d618a0235840ba462d8e2a18b2343c7390d0d17c62fd84c30be136262fd85f09b0f1cb43224d858c02155c17a87090e161a4a6c1c72d0e09360638a87268dff1c8c37f4d7f847a05c269bc4fb06160c2402c809c8d5b1b6c356460d8dde183469b4d7d83da06826bdc1650cf7356433146118c2219ea6bcc6110d4535de28d835d1aa206826bacd4f065135ce308866c9ae31844357462b8e4a18aa6b5c3a31ad535be0ba8d6d8d5a1b6c335491d8c12181c2838509123935ae2898d539aa6140235fc7150d7d35a630886609acf0e1c1924d6582ce356433946c78db61b1a6b1c5011ac3199439286ec937f060c0b249a3937e02b405889a29abf0cd419449bf937e02ac4d64d5d86e6355a6adc24913753566391865a8c471c8c3114d578a26183e307835a9a5334a435f4d55812e0014017808091ef167447b4d538de61b041ae46bb86b61aec18b4d518cf21b0636d86c09447274c0c18a228c1f1b04280860f0de5353e35386bc9a9b0db46a5c35b06361aee35d8d498e461a6a6a3c02f012e02026a2c17b02e9182e33a860b0cca05d26a1c25102ed35060178d3f800a000a69ec02f000534ee1b6831a9a731bb4353c7250d4d34de33b819e9a6b140469581a09a671c5433b4d318c1a34be37785009a5b1404695c6771a531c543774d278cea349639286649a470f0c10685070aad) (ReplayFast.packedGroup 6 0x994302894d055e18244a48505110a140c49580b7046a1a04309863900aa002401287c9089a03a200ec309060e00740ca46458b2a180c303894b0c1225241a8850312561414442846f0f12370c302894d09ea0c2c18188c90a4625f451f8045102a35fc09645958c06181c4a5860912920d44281892b0a0a221423787891b8618144a684f506160c0c2bd857911fa25040b588c9026a2054065812c88df13ec1858309004602821cbc0f30f910d461818dc30612180c30489490c0a253451b85231192078c1a88a390b960e5c51e4411945602d450543978c0a180c2e18299141602c44e343518c0a181c505858d047a0cfe053899c861f14046948358853f181c302858c8487181c301894b0c0a253418383030aea15ec2bc88fd1282090c05b80cb019220543e48151093e0ad4090844d04d603a4120c6450e5a18e20c4c6170e1101e603c8002827316c43018605129a13d4277830305fa0a7c24389270b6e251a09ac1170366148c022806512f9031638586b481730c241838d3f0329012630486070c0a180c2fc84f909ea248c48f89210092241c1e184490a0604d419f80b90f7a054c1358189116a082429185590e0e185431d86b3018a03a41208344818b0314021860301721ef4024890709f60c2c1848009001a02843be40c58c06182448f8049120e0f0c30389210a0618144918189116a148c2fc82090ab21c2430b86e30d261c1c30a863b0e0a184c33e8645067e031451f857b11f20acc05c87bd04d6054c09a8449060e0c0c0e2815f048602dc06580e5027220020c4c6030c12247c30389210092241c28180c50c0a248c0c4841084830c3c05b84168313180c303892101721ef413581530092241c2248609123e0f0c1cb81890086016c02c88010efa083c12086310c6618d430986150c2e191431d86930dc604e40734189872e180c30389210c0a248c1a8857b11f202e43de826b0c12247c02489070a0611241e180c509f613d41848303073a0794187815f02d60d1443c86b9041a062430d867086a3180c303892101721ef4135833f0c12247c02489070a0611241e180c50c0a248c2fc84fb09ea28fc2d485210e3e242c30b86b5072e0d141a8830f07390e5e30180b90f7a01244838009001a28543be40b9826a180c304891f0c0e248402489070a0611240628605124617e4184830308de0e5c4c980b70192031c47c8801055e09942d480b90e320794309815f1b650e5e09a86030c0e248430289230af60e5c47c446f8c06182448f8607124201244838503018a181449188b50a4628da1cbc0c913250d4602186030c12247c30389210092241c2818449078617e413585a90e36185405c81530c66200402b877d041e025205cc0430c06182448f86071242012448385030892181449185f91b9e02e4290877d00b2242a19fc575026a0fcc3018609123e181c4908049120e140c22480c50c0a248c27d84f5146e148c29088b512160cfc1ce804300b2016c3be8801017209a4132887911f205ac330433f8c06182448f86051246031430389210092241c2818a370a42242c29188b50aea04d422484f906160c1c207833f0086016402d877d100202e41358dc8867f180c304891f0c0e248402489070a0626743028923018a28dc29188b509f213d41858309060e0c0c0f2812d100237240af86030c12247c30389210092241c28184490bf209ac05f85a911f21c7c0b5861710f219bc1068011031104d602483230c0a180c4918607124224442bc8609123e01244838503018a13ec27c84f5060e0d444858397073a00d4021833f147e148c45a805900b61df4400813504d209ac43c87bd000600646c643518a420c4450b433f8c0e18142c540e381c626da05cc6050c06248c15a849f0c12247c1e3820f02aa181c49085f9061602e209ac6050c06248c15a849f0c12247c1e3820f02aa181c49085f9061615e422280b98b521c6438d86130c2a191431986e1023e024427380f5026a019c6db884c80930124004805589f613e41a74049818a180c30389210c12247c302892309f613e41848307067e141443c804912d20d440cb85230a4222d4485816b063a23e42ca857b12d501263018609123e181c490833f0a0a21e430289230bf22464012801d00461ef43be8153078e015448585210092010c04a86370c321c342aa40498c06182448f86051246148406284f506160c24181897d008e012440088b513f604aa02ac6030c12247c3038921067e141443c80230efa00943de801d1236246406284fb09ea0c2c1818055073a0e6c18e846f017222d40228801025625fe01f80028173180c304891f0c0e24842828879018a1814184830303ca02e40b5859488df181430189230c0e24844888579018a182448f8309060625f44bf85230b2a22d40b581e480ab180c304891f078e181c490844d02a6010c04a86310c6618d430986150c2e191431d86930dc6039c09c880100aa000a09cc6050c06248c2fc84ef06160bf424f82b509ce047c17a813901ea0524426433f818a180c30389210c12247c302892309f613e427a830b060e37542918521116a242c6ec8dd708de0e74021805900b61df44008155041e127c15a82410c62184c322811f024202dc6e5833e9bb3180c303892109f20c1c135891b1b1a1ef26ebc6030c0e248448886051246)) (q (ReplayFast.packedGroup 6 0x166c47945599ac605e227ac6f50a010ec63768500834f007427d84f90c2906964f48a410496283209ac3690c1d012e19a8316803b198427d84ef007201041d8801d0c0618142e18609034e153a00ec30b007200f46db8033061213ec04e80410c12181430184f509de121c1d8854f03ce06940d38537073619bc09a801d145227845138a250a2215a428086ed0e4a19940ba817b02da288a00ec4f506060c2c0958671003a156423887730f0e012c3ad4135807200f402080330c12180c27d84ef0762153c0d286050a6e19bc27a839b034e079c243830b1b6e04d40bd867d145227845138a250a2205d42b48d628cfb13d4181830b025619f4338c97d12e2260c4c0867112f119f600e855908e21a3c4658819009624f22acca1f14860e8c1b9893d101e03e442c401d939a27044e483a306e6007449e85b9124904d601c803d008200cc304860309f613bc1d8854f034a181429b866f09ea0e6c0d38487061636dc181812b061202740b6867d026a271451489e1144a274c2ac8a23038621ac2da8866826b13d4181830b025604d4341467d8cfa25e209ac6090c0a1a04238868f12a6255440c813511951a3e1d1806b14360dcc42d468186120c1c18182fd143e290c34089d88d0725c44e089c9137a1a061d183730386231233ec97d12e225ec4c189810ce311c42b48d6a8cdf13ec27a839b09de121c304860512da263c4c58995132211c41b9866e8cc319843278037134519be4a289430a46231a330c03f134519662808d390651193e27d84ef0762192e304860306120bf40fe854e8c830544060826701d1184e07483430c261902322c8d911ee23c231fc3d1094613f22abc6010aad18ee0ad814c8c730f6404e4637840e155231ac589095617922e9c2b50ba518ce27484ed07350df622884d1079613f2104c311077a0df209fc4e7041204fa154c151055203fc08e46318a660c92072c44101b2039230dc155008e127409041c584d6113427381c501c9186622a80ee8c2f19b40bb4615800600141a746138d321ae2306c0c1093204da2fcc70d0dce18da2e7c20f078e02422cac7330af71b9c32545598ab220ac40181050fcd15662ac884f01f224a22bcc521148515de30d86588ab303fc07b886288df0a240cf424182a209021cbc44502a209ac060824181d2090408e43518d360c6a19fc03b000504de0a98136853f1c7431d42658d220bd2123c63b0e3a18ca121c6190d9908d6373863e841305ac36e41c58c761c7437041978c2e18d20b5c7390c9d006e00d8d8c826304c436541398082000a09bc0e904820482099c7250e2504b60448012803308f4066801902dd038e5078d5b13d9015e46d816480ab00e469f401d81c601546e1801d0c060c0c18481e5016e181c4a586091292015c442850512ca083413480430c0a25342fc89a301ea048c40a82b51b46282c18382fd13ce091c1a840e38c0e180c4a586091292038c02bc05506120c1c0c7401d80aa370c3018607129618144a68609129213d41858309060e0c0c4648523146e140c282892b110a00740cb800900461e2409a881500ae26844f5812a80af182430189490f120f1c6e18605129a232429189670566082402a85f9008601841218095006600d401886310272184c39585ce80ab015c02a816c818f34e42804055818e015411e86070c06252c304894900ae038e4428505067e282a02ac055039e06cc3038603129618244a48057110a14146e18605129a038c2bb89f7146e14542e58a3d0c0a180c2e1850105021832071c6070c06252c304894900ae22142828a38818f05bc02bc0550086057c3018607129618144a68609129217e402b892b0786140c06388c902d623f42bd829f1471031e1048523056607142ac8d830cf9015e02a804302be180c302894d0c12252402b800900461e240aa820f078e025431886130cfa031c47e816b1192148c15981c4818f180c02b80250f92008c3c48607129618144a6857b0259015e02a8dc30c06181c4a58605129a18244a484f906160c1c02b857b0af223f44a0816b1192148c4b480c70196038a063c4fb06160c240328063005e027a02bc0550086057c3038603129618144a684fb09f20c2c1848307018e1e2404f802f00ae2054031849f056a05ac47e8265026602dc05f8396826705446cc4057861601546e186030c0a2534304894909f20c1c02b88c90a4628fc4b48171047a038e079899f01c61f22063c0551b86180c302894d0c12252427a830b06060224063816b119201940308523006228fc11e8128818f18243018949078e083c0aa80550086057c303894b0c0a25342fc84f906160c1c47e82af04ca04b43e480f3016e08d434086830c261854318868f0c8e024417a80c713f22052063c0670c0e1814301830b0246031c6db858f10ba04cc4e5412d8c06015427a830b060604b405b80bf102a04a4018813686a3094c0244137803a000a096c6070c06252c22682650c0a2534157860912920f1c107815500aa010c0af85f909de0c2c17e82350d02184c31886390d1e024407282f500ce04dc0a6885c80ab057c3038603129618144a68609129213ec27c84f506160c0c1a885030a0a24ac442846f0f1216540aa864502d623f41578055025a20541a78265001200943e4844d017e03a411a8d9f0c71015630386031296) (q (ReplayFast.packedGroup 6 0x16c40db86e28e4f34bc0f68d330339167e2cf850902ed1c9618d83e506b51c8e0e083730e3b193c231835a8e3707b40ce47178dce17ba38ac33b0655193e0cf852d0502193a389c3690a4a0c84197850c8e230cf4533470f816a3212384cccf18221c0e1b6846d0c1d0a4614887088ddb108c66787030a021a8436086ec8e170f5404f4709852e0c32381c3731b7e2bda380c46101a51be611c81708def022c02646f3837a1bca37ac0b50af11bce0c381628de302d4377c0af174d1bb618d83dd06b51bae05780b316f510ce22784328dd3168c1d881330b3d1b8e05a86e28dcf1b943a046e3815e2e12370c0af171516061ee86028a4307041b9852c8a17168c2c085210a151b7e1ac832f06d20c8236ec0310246045236dc0af17111b5e09180d48dab15540c486648da7118c32746d1881e0c92309c44b0c251b3e0a88da48d9b05446d142e382a236ea0e2c153038909be13782e28c1b111c306439789320e5a365c79b0f69190622386408c6f180431b40e582a60392104c4950411174e2fe85d28d3309d46ca45a98bfe16a22d3c5ff0b4d16962ff85a4823f054408f411d82a2047208dc151023504860a881208bdb17ec2f645ef8bf617ba04ac155012902460aa80908aa718042a940e982a603a2073c15301cd17462fe85d08bab17f42ea45cd8bfa17322aac6010aa91a2634c86888c9b1a6432646b78dce1b5a345c6e70d6d195e37386568c531a2c31446278db6189a310c6db0c411b1638586c48d871c2c36146b98e3a1b3a359c71d0d951a5e38e86b28d2b1cb436a46938e721b4a347c7030e211a3638a87008c4b1c5431246838e4a1be230fc7250c3d1a06391870e8cef1c8c37b45018de61402273c6e909cd199637184e68c771b8427346398dbe139a31ac6dd09cd0bd634a82f48277053c09d413d829e04f2049c1550125186626a863a8c0b181431a460782ba18e20adc15b0c31173e0aa85ce8553124c154434d88ae0d32254c3d10951055e3028d9081430574050409f82ba027a094c159025102760ae809c824f0564093412b82b204aa0a6c157029905260ab81488c07146c1ad45f78c02348a079c15b01e503be0ad80ee8bd318142f445af8c0e16ba2d6c6070b5916ae30385aa828f055c0a3414b82ae052a2f3c6030bed179630285e68bc718142f244b18c0a178a208c03308210b1616284b08cb701041b3464f8b921712325c2f509ce36a434b4227984202d460f41b7844e06dc65c8c270306140437687250cca05dc322c251175106de0db8caf184a060c2acc1bd09f106de32581b7037a239a0dbc9cf13a2140437787150cee06740d081b7037e156412782450c89192e2bc81bd0a021bb437786eb0e4a1c5439186650cee196c0cf864b02e6058a325c1bd03d607a430a8177140e28240bf8167054e191605982f505161a1c3464579815e2dfa113c24b044e02d42bc8d068b6b0bd434c8696844f089c05a85b48c5f00bc04b8060844f089c05a8c36844f06f428086ef0dd61c5439186770cb6067c11381668c2b060c0bb46098a2e14642888c708b6b092c2bcc5010dda02b4392866502ee060c5c045238a4615e466585731a2d15e62b785711969148e2b5856d0ad232da27dc36d062d13e6340816289df1bac280441183a606ba1a8c6a50e460d42185cdd106510c2619a8318860f288418b416183060582181c33505fb0fd418c41618462058212ac6db0c5d07f6215832c834f168c2cf41a58d8a1c2c36841a3830a05da071c32d0b3e1aac05cc7030e2d01263818728803b0bf4183825509f213bc21880b900ce18143018309003a07f4327864b0606170c02481a70346038c0f68615034a0a1450740e38d9a27f2024c01d0172019c18482fd03fa0c1c12a84f909de10c402486b90822065417e830704aa019c3048607061613bc071814d12262454349850300462402208c2fd060e095407186090c0e1912181c6050c060c0c17e829d053611fc2e041a7943e1a0c52241a38de227b2024c6090c0618542a78a1d13da28ec1cf86f4803b104417e830704aa13e427784310172019c18580e3029a069c02480b900ce00743048605061613ec18488d71226245c424854b121a01ac3bd809d034606bc6e088ff1a6e074c2da85791211068e46b8605122e182448981a30a6e22cc2918a2c8823069c05c806709de0c2c17e814d01c600740f381ad060e095427c84310c12181c27d83090d26244c48a809d039e063c34784108e0f34b46be46f58c12181c47788f1065a14146b746f193be108c4f246cd93ea108c4f846b993ee07b44f346b58d4e19d234dc1bd033d1a4e3bd806910911a461b68d568d1f14144394683884628d2340c5011372196a338cd250d3919be4eb831a8b670dbc18d435f9a621c9a0b4c18302d102e605c8680834f069c3388a1c834f16cc1af40b985fa0c1c12a801d0172069c071866f08211a064c680ad130919c650c8427135d16ce211842b1369038e33889a501c609344ee435f946610944dd41a585fa0c1c12a86090c0a180c47288e311c223542d988df06be14d446e8521034919f637885008cdf1824303866f123a240c28289048ce3038c1258251135919be304860710ea21dc28188708cc3358c0bb4645922621cc28289148c2b181c30186450c2a16642cb88d68c2b180c30386450092) (ReplayFast.packedGroup 6 0x4340a448e79a4a1a9c195859b02ed239622985ae91c709f42d642e789a60b9c2f348e1870a0d8a46fc2c70a66179239fc1850a1e1cfc0bb48dd88c203ba46dc4610b5921461c98320836f00cc0d682dd035d007600e81b685230074148463f803a18fa1bec01d06f91a6600e885089fb007434c430d803a13f2151c01d06190a8615082f7054523661b4839f06c5015e02b831891af0e7c1944839898e0b6432547e38fca035c3cb47938fc603643c947df8fbe20f407f883891ab0a640d748c981460472463c11f118b173c45ac1970c911c7e0c4871e916706140ba45279b0234cc0cf85270b79222614481a0910b10ac128861690f320c4444806b0ecd21de1428d3490eb15a4280487186de0c3a435cda70c75219e350831890c700c409180628cb30cd432c435186a20cb242ec041035d216e02081b090b300d41c38362909f0e8c1ac484d839e05b2424c2d90bdd1e1e09d857709cd1a0634084ee8eb7060c0ba473f9ae61bf20d3c561034d1c8e2b283f507e11c4e0e9803303591c266e686388ddb275c18c46df807a0a640d846c58a360c3a334c9d502c5193e1d886830a1d162601b814886b335d41ac458183121cfa2a4c369061d14ae01a838b06c513e60dd84f88a531e1c0ba4307866a0c1c19442ef82aa199431d8197053e024c17780e8824f049c09582c101a5123e012827b01e511963468d2e86d7373469541bf83da119204cc099032906de15f8211061902060db8081037e1192040c08106d614043508c4d18920db40258c4a810306dc1b581bf0a3a14a40d981c102da05c40bd82751a5e14041d88d330d7e1ab434181a10502312c247801d0b1231344f18ad516461c4c017860308c617142e382c30a9217d40408099061914a60df88e689f7168c28744659a5e0ec46998d25033a06cc6a2816c86d71b8c0df836a88430f4c2af436b86d605ec6b0436b836e05b40d988e68673116c07741fd9a5e140435f86ad091d07a605c8668837f079c0df81e91a5e140469986bf0d1a1ab43508723067211941b581ed03fa0e7c210852909f634f457841fd8eb607f2232ccd108ca1d6c1d18b488673140435081e719ca2bd4666875b073e0ce2294c33506762bc46a38a8088cb14043508cd115fa11943ad839f1a8d1196668852b151d10865a48529167d0dae28086a1189214a46264339989607b45a08d470e522a0a0f4c1e9037e34bc69986bf0d1a1c8c19c8d2f0d7e1404356848f06d634f456580b115c90dae58d80b116610ce66978d330d7e1a343918c4b03da1b7a0f4c1bf03d109161d1835883d334bc69986bf0d1a1c8c0f481ed1b7a36fc55441e99b7e2b520dfc1bf0dc607b40f38d2f0a0234cc35f868d0d5a1c8c0f48339048a02cc1b5832b065a0e7c210833506762b1c6a38a6488432b346048d4706e30cdc534436b8a021a843848ac9180a1d6c1cf8d470e52299a122cd2f0d7e108c20d84210e120914236835b06ba0dc41b6836b1422284c36242458a021a8469786bf159230143ad8245067a0e7c6a38a66867334bc69986bf0d1a1c8c28086ad0672119419580b5015e2e9c19a8b9e88cb34bc35f85010d42212438743398846109c3768bb10a021a8469786bf0eb609141cf833d14ae351c55d424586da160418941e99a5e1afc28086a10d5a06fc37181ed048a07a41958339066a02d45954339816a2cca122c1ed084607a64248b3c837f1b8c0f481ed1a5e34cc35f868d01661c8c0df8dbd016a34f456241bf9a5e34cc35f868d0e460ec469281b70a0202cc356884d06420da41ac860308c6119c232864f036606fc0b6817b109e2c644c48b1d130e108c19583a1067209140bb484f816a36fc551484d865e17a45528dbf163117a6211832a8b130e7c2a3835906ba0da423183250b8e170414082bd0956067c2f481b30b1205c2424c36d102a180a3c4cda10bdd1ca619e84fa8e3b1afc1ad4705822e013a0fec1fd17691b7e5a08d3d15e918b62e385c1057a17a2139c2730b5914ae19b84fa8a530cd427d448f8746123a285cc9704b702b45dd425984b60be412c448f8dbe0ca220ec333083a0caa113c46306d2180a0dbc2270762349428086ad1a5e1a3435f8d33036e1ca4617872315a614a4285848f14d60cec61b448f800a123a294c1b7044e1ca46178d2f1a6618b46df8d3d17d22c840f683a31ad635f408280728a170cac2158b80891f2c843c48b80844f089c0dbc5b1037a06dc1b68d2f0a0213bc35f868d0d4235641ad852d0a560c5c18d816702c6123c157857f0e0910265c380ad188d06de394851d0b6210240db8c4888131ca428e85b1036e06f46978d33033a079c0cf828109de1a046ac83b10d061a3435f8c4d13c62794424871d06d20c84192832f068e0d241f9850b189e102427e85f30b8e170c26585c90a9e15442944849989a1bcc536482b84a2092c5864819989207b459f47259a5e140435f86a10e4920561f2831a901f026402e4803815e2e7a400c0af17411f2605787c88fcf02cc05a8bf48f9302d45d046298c521a8a3dac26b0c951e6e0c081628e3b06f438e478983da09440bc47879a4e067239ecda70e79093e0f68178848b093c122864a8efb02a455946c5874a1b14332477b818e0caa3adc36d061d1ce64eb84fa8e0b17dc2e88dcd0e091cb605a8c428e5702d462247298a3a)))) (q (q (ReplayFast.packedGroup 6 0x28a614e82df0221289e19a8356944b0e1c190499393262722511c23d02dd15560918554835300dc0d446d58c021b52237c51908dd281e28a8a06939715cc4e548898a3222220e4c0330391279e01f89e6939300fc4e44029812e0014014410f8246043a50fc217058e078a14dc2b9053517062eb85c08cd3060c3344a1d83a235fa0acc03302b1286e2eb853a938b245c35686a1138928660e888d4935b353c4d649df866a37444ef4867866a219c48b43898a220e2248bc65f0cd6245a50bcd73122d264e4c986de83d3109c0f4428f851e06ba50ac21d013d284e2c68907141d074e0e9838b0a7128462eb8592941f11642d74a0d986a145c61e4a0b941631bc28b8c7c9417146428d8cfc9413281c3048c80940f146428d8d02850f0a1c64049c1845e27042c84a018366079c33d492b851224aa126c249049a3142381c5130e051a6e118869a8df3073437c4529847a14a46bf49fd847a35fc0d9852d0b92164a294c16f036605ec29449fb839e05c24fcc56d1875122e2c8848b0b1906de63e857118b506a615181ef052606a20acc1b7039e05624fbc27911c927d665a8561196527c62898d4c93db15ac65549eb837a06724b4c47f12d127a60f6875a93cf11fc1b249178306245a4c9c54d08fe264a4f2c56f1941278e28a8c5893c3364c30d48e3852a06c20a3c1471b16238c2e349df866a1f824eec6b3080127660578bc891af235c6aa49d78382273a314c629009d25560c189548cf7060c33d875a939b2734277435f86be0e224e9cdc70e6927461bc804a939f14540cf49cd9a92012a4e5c5670ae234524e4c47f06cd271e65785711a19271619488d9009527062d0850e937b31a460582831925245e0b189170eb523ee12486149087025c02e48418506067a30bc24b0c2d20e62b9856b19211fee2b7857316751fe6212832c8fc31094195470b812214322dec123019d155602e870b00c505764eb855482b305640ae805c872b053c41c43898b9616f20f8c1f1054504961ca812500c50aee08482ba87030b6c151410587020e2207cc0f9020a1f8407f8842820b04143fd40f98ff223ec07c884085770aec09447398a260cdc39c49bb88e2183a4dcc0310229105e27484eb082d051e26781468e7b1cf46c449b7894a12c24dacb2f0a362c924d8c0a9161126be0568b0e935b11b41ad49a9830607a24d2c18309f50d7628d835c83d309440bb81e9034d268e19a832a934300d41d3838106c5267e18c8a210bd1245e0d98916933b2c3c0568b30932b02bc58849938532171a4c7cb13015a2cda1f2c36d131e0f9430743e187c20c624c8c4250ef5263e289898d86da19ba38ec71d0d3d1a6e142869a80af060c19a80568d3706f46b2869a931702bc5864989816a261e0598b16930b02bc05a8b0c87130e2418649819302146428a8b5693032ca42888b26839307240f881ac92f3146c0df47b582a61ed241cc5fb1071149e28a85268dab055436a496582a62592040c5130101184e0a986128423054c108494b876e252a42ec04110b9213616e884c923324641b145218a2614820e2c5ff038902461078090929b09f44c04927889a25e2182c49f124d064e20783228323064c1828190924b0744486427184e203ba219c4c90865174e24f85d285cb0b944a641f585d607d2471c2eb1249237e22e88e291b709fc46d427388a609ca46ac03d11a9237613f88dc8bf312bc46f448f88be123a2f2c8e70a1d155619e831889170b1c25585e481230f1c04885f90aa9122624584e90911260e22485030b4d260622c85ac92fb077c0b6497b840e155a4bcc26b0b4d25c61e385548bab127c2ea41ab83a206aa3fdc0f70ff525b601a8364928b00e44a2496b875e0d9a2aac20f0aa91b5610783c70da91ed622687b492d300d41c583649253035c49448b7801a22da4b3c46b0c1d24f6288893c92cb09ac2268db88b531c842d44849898e2122435c189086d10b631d86b9085908462ff826b089a21ac2d341e5842207924aac1bb02c5254e4a980b5015e26a24a9c9b1015a28023bdc3350ef5032613b80c908b603ca253c4a70255253626a8148929710f425e84e6929308640504947870a0d9234dc5150d3525160fc81b08b8b175c2e242f98c32115417c80ee92871a0c32e494187e603520fac4db0bcd07be0fa81ef05450d5e18b8357065119ee33d8162927b172c2b1846588ca14b2495c6030a363542494c11d027605ac32142d9898e0b6409e4927856a1742167c2cf05e902160ef81708107020c0008084886f083c1e38556848f091c0494435886e13ac21a492589b605320eec1dd03ae0a8a0eac1d503b60a8a302c2c30c0918c6318858e92470ebc1b149218c3a004a48fc4af0bc906de0e781ad035e06dc426485b85d20b8442d491d808224240b8816d035e0adc42e491b808223f448cc32506ca0c8422b84cb09420f2c18648f9899223e2485c36f062d21360e7884d1206242c0b8491783ce06b2486c001035e06b40b6817112120adc486490b856e242a489c2990229244614c85c490bb21740d6890d85ba242e10982a2921305c413a816c920f06340b74905867a0c5a481c1cf109a09d40b848ff82da0afc0b748fd80820d8a47cc4510c7d23de17284d5029923ce29b8539058612bc2f148f1866a143419488ef8d5a1bea086c2df099e) (q (ReplayFast.packedGroup 6 0xb1c15e82c3113e0b4416487f301ee17fc0a882ff054a0c0421f80c502d609bc31a83b9076a22b417ac08d114509be18082a505fe0b0c16382c90fe60af444f80f705a2031432986b9087e0bdc24c8493114e22ac08d84eb08b6115c3d788a101b20c9c2178597116209a62df85e682370b1c16182c90fe6124c455848d04d20c32062c43f0bfe054409e813b00ce01ac06c876b0f5e027404f801f008600240108865114214241db832706861ac40628d870cca046c24c80b70672229a061c1510e761d046c386570dca047c09e83bb0086019c0614269858e0af4161889f05a20b243f980f7054a0c0426484cd115222c42cb85f10e761d046c38657027a04ec033806b01be03643b5889d0f5e02741388043016e046a0a5c5870b5903b607b80ff106e22ac267814a811b14bc2104069913e0b4407b814f05fe0a94180813b027a019c07780ed11ba056c27b843908be22bc45488a10bfe037c44e80690ed6007c04e8865008609a4284811f0c8e15ec3268da705ea252c2d38203114a165c44c854d116101a62ff889f05a203dc0a782a500d20f1444c86391b0e047c046864b04d209bc43247b1877a18e46c3811f0086011c061c09d0ed502fe05f87af0182229a05fc0c3017e1ec2417c069040a024a3d4c14f077601ac262813e8f330f5402c44a18b3a17b206bc4a101ae1eb406f87a881af035c06c8872894320c43cc80db105d0e9625e83a4890b054c22686e4821725ac25083d3090a1204085836288530f1c21441c3917222dc63681c315b122e66188ad10382308a45bc1bd03762be2073c0d901cd226e2c988de832316b40c88195042e35fa434c2b705ba0a8a42ec56f12cd20f62b7846b1aa520ee05a80b317ed20d647089470d3229023efc47f12211dde2db819e8eeb0e1c48c40c78ad6031c2f4477397622ef419e8a568ee3269c191409183da02423b7c0b519b916562ca811c8edb029c08e4613991a0dbc653441988322bbc1418ace88330a241428ac485c7003c04a42cf93ba18ea13bc4b7076a1602131c09f04c601f403f883484c720ec03d889a846b081c16740e1887213ac27b81530832038405f80c11156227c45388a1115a12d407f84590c02139c31d88af0c9a371c6d3869704d6140c08f8983008609dc073842b0685038621c84f7046a098c00480e111a21dc4300809f0142010c36784c1097a20f403e88ca81c3002421c84f702a612d407082e309ce010c32680a1055222dc3b640e1801213dc07086011176234c46080ff08b2004400680d110d21dd44cb89b90439098e21c81530c2612d413184e70c020bc445d80ff0481098e3268dc7055203a4131889e8c2710e42758153117222ac45f88d104c6180412080e901ea03dc31e8dc70fbe065c4a5814b1196019c03e87730853083c04942358872054c2ff826b0ede03a411a829f0e4218ec25a88bf11a2140c4c184290c251dbe2ff85a1083210e427584f7001209dc02186cf05c6130425e883d0ee2232c03e809e84ef054c00480a104ee1dbc3b88493096a1ddc2ff86391b0e217405f88a1001a1daa42ec1c501b2047407a81490fbd1dde461800d0eed1dc645f800d0ee51dbe3b888c1078e1dba3b8c00d07861dd213bc8bd001a1dc213ac27701d906363b081d10df2063442e412b85fe09d40954609940e1824504851318e5268660b828517f111de4d08477061907c64d581f0934f26ac4d3468593561a124b5c9ab145909b64d5826c835326ac0d44105935604120eac9ab03a907764d581dc924b26ac49241ef935607ba47cc9ab11f121764d5885c921b26ac486484d9356213248ec9ab1239246e4d5891a923326ac48c401d93560072148c9ab052118fe4d5863e86fb26ac1be469993561a6226bc9ab09ad13f64d584fc861b26ac18642a393560a8a491c03b12d5016602c894883af075c10f816c861f144c18747e38fc61ffa437c5110a0121b6235835a8713158c1c447a78076248a18ac33706291d860e8816c8d5706040b2466d8cda05e20d3c86d0ec200343d340b98d5602e40d3483390de22340378832948706f423249b3936635f2520c385064124060e0893c90ab215448080d91089215606d80d710a928fe28d819c8e7f168c39f4a038e3626ce693824e935726cc05a80af135526ce4d980ad140519ee0f6867a9473010400380028e9f00443a749ef83da05d20cdc22b0335269e202840b061903ae07580d291e3085c0ca433f800a0cfa34ac36f1a950d2e192834a843b08740504685889e12ac18646378586178a30bc321082511b62368ced08e2303a236c46d08d6304a2c0c355092218e434a8474874b0c9c1d245578aae16042f7457d87ba11ca292c3db1471062e0e3818b02d90c2e4f780ad134d0aae0c18335060e23c4292832906160efc35286af1ab219dc6b981650a1e05dc0ba82ab04c215f411280bd04661a140c486368a4b0c1c29288f08703061419d888484db09b41c0459f8aba23ca099c1331a4a1a9c2b984230496167c2f444ad8c421a8400a831901c20fcc069412b819a034c256812a83ef108c30b41f183ee07c251ec041035928ee26d8148825312b40944a398442027251bc5930b16117451ac2790b5d28ce29c8535058e12ac2f14a2d8942113c264830c8e031c042c84a2b86de0d6a14ec2df053916ee23585170b75) (ReplayFast.packedGroup 6 0x1b9431a86890d2e1d04349828b051a0d042f684750ada146c337406b89d612cc27482d1011e01ac45284d709a222c445485fb01b21e1a047c13d0caa05ac0cb863505e6024a034c2a505920b1c16187f3057a227c0a28021114201e408e80b705fe018c1e284b302a20c04061883700d2023c0a48654818713ac25984cf09b6135413888ab116222a444e85b90bf60b4c21e86e70941023e1e284eb096613a40a8806b00d222940b584d709a222c445485fb087a18d203cc3c5113e1fcc27584b309d20544321864d00f21cdc072883700d6229426b84d1116222a42fd843d09cd018e2758009001a36343d7402185920b1c16187f3057a227c17f82a501aa00843b58063061a051407c811d023e02dc02180471146023c00480f3017e0c7420b85df0739023e15282c3058e0af444f82c90fe6054406a80210ed6018c186814501f2047408f80471146023c25980c31162136c26b8837114a0b4409e83bb0caa065c214882f115a150c44c40c3854a0b0c16382bd113e0b243f9815101aa00843b58063061a051407c811d023e011c451808f096617ec09d84cf099623e441b88a511520b6406183bb02d622bc31a843b0882229c3d7858711b504ee15282c3058e0af444f82c90fe60354010876b00c60c340a280f9023a047c02388a3008612cc45585b9027611cc23a814d06a622a431984a909aa177c2ed88a702260fe460d413b858e0af4161889f05a61adc3a085ee811f010c18684b3011e04ec41b84cf09b6135445588b111520b4c2dc814d0db21a24053828a82770c3425982d100d622941be84d7099622a445888ab0bf616e40a686d90d261adc2bb86350e8204ec20f85ec829b11cc23a83dd06a612a445340f9913e1fcc18681450966190c39b816b0d2601e4072883705a201ac09d88a506fa135c26588a9116222ac2dc85ed084e11ca072c4b3099e136c45588b105a6056a03cc6430d2605ac39b864d113e1fcc0a284b302a203e445480e7106e133c26d84d9115622c445285fb05a616e42f683bb08e6106c273406385860b1c010876b05921fcc15e889f054a0c0417b84eb08721174228845f00f222bc45487af04d603940338063026e03a4023863d114605260cb8429024322b4076c52f0abd039603d811d0c8e0a7c072814d106d01ee07a80ec80c70b0c16382ff0602018a03bc0770239018e22f87af00162194004819480430b2416382c30fe6054415e889f054a0c0417b80210f5e018c275843908ba114403c88af115217fc13581490012028404f80430242191c2bd864d053e039441b807b00fa22644528235097a22b427383b505e90526135824100ef03d407b8149106d018e16182c700421ebc06a82c90fe60af41528301061a018c30380a100ce0024011886504ce094c05b8077017d094e44f87f3028a090408e84410c8622a40b580f8828b03dc07f8837099e22aa03bc2c705860c0403180a10046219401087af04ce035418684b3058e0b0c18084131b5e0c742ba85df0b0e228c2af88af115a17fc282844d077e12142d4406381aa0c3416182c700421ebc02180630012005c011809710ca099c6df82c705860a9416487f30c1a229c15e889f05ee03b408f86430e6e05ac03b8145106d01de25982c7057a0b0c44f82d1027603641a188a880c7035418684b305860b1c01087af05921fcc15e889f05fe0a9418082f7013e00bc69e807700c6094c41b834d113a03dc16880bf125103e6259889f09aa132441b80f901cf0b4409e402185fe008407840d585920b1c16187f3057a227c17f82a5060213c425785dd0956129445188ab01fe039c32386491b0e0a7c0cb83c1088e008406a80f2888f1fcc45387af088e028404f802f00c5111e00480230c8221921e0c7f31146113c45588a702a201943b580470782123c06887af156e25bc223863908d22ad2247c0f10012009404a820b10c9113e05b80bf01e6123c004802110ca1dac02383c104160252073c11f023a011c05b80bf0ed60084079407988ae117c05f4051858e0b0c08d80c3114a0af444f82d105921fcc07b8301091a138c24c849d0926229c45188ab099625ac18688a908b6115c3d788a101b209ac09d8653053e039c004800d0ed6028404f805100f1046e16382bd0586227c16882c90fe603dc27684f70236127424988a3115618fc1ea83d3079222843b588ad114a140c035813d10d6195208dc3b3058e0af4161889f05921fcc07b85ff02a20bfc152811b0ca205ac6c38635023a10fc22680b704df09bc454411b876613cc44f82d101ee17fc0a8813d0236361c31c8449087e2284454837d07b22294035876a8237227c16880f702760a9446440c5913e03dc2ff8151054a229c222863909ce361c2bb811d016e01a405f40c3858e0af4161889f05a20b243f980f70bfe05441528301018a22a408d80c30c86361c39b816b027a019c035876b013e00241a188a7088a0e5c31c87af076e00844504343858e0af4161889f05a225ac34288ab09a622c40adc5b90bdd046e16182c7018a22a416487f30932046c22788a681870b0c16380c511520af444f82c90fe603dc17f82a5023a02dc061815b017d030e16182c7018a22a42ff82ff12d61a1445584d31162030c226826f82b61eba061c2c7057a0b0c44f85b905a20b243f980f7054a0c0406185ee818b))) (q (ReplayFast.packedGroup 6 0x11c08f88c71b0e019c31c82f9089a1eba00dc49302a202dc1548d870c72112421f844d114222a43d7801b0c3216240014051858e0b0c01088ab001213dc17f807909720b1c15e82c3113e16e416982c90fe6124c30080090766054417f82a505ee014405b85ef0e821b94242843f04dd014625c85b905a601a406285ec8043002416482c705861fcc15e889f003e22bc02885b10b7e22c41698063114612740108433115101a624e83b302a21cec3a08d870dca186c224876b07b22282031c3b307aa0f441e4876b1142229410785030986155a028c2c70586007c457800900a20f44450850307aa1dac10784ed07660b243f98151057a227c17f82a505ee179c45882d31b0a09840614051858e0b0c00f82c90fe6228c24e8051001213dc276843080a30b1c16188af001213b417b88a90042179c4584021887e180400483b305920b1c16187f302a20af4076889e803f002427b82ff0295002616182c705921fcc17f80090932229c00f88af08b2052a00fc2c7057a0b0c00f88b105921fcc004849311561264453896b093a228c26f848d0602014441b84cf061a115c22d87af004209ac45088a90b2e227c169873d1305007e00f800880430234456401f85ee0b1c16182c90fe6124c45584cd04d1002616482c705861fcc15e889f05fe0a9401088a100c601ac03488ad00120c3425585e1094a16b445588af0a06039c00f88a480130b1c1618009116200844508069115a0f0c03182c90fe60af4152830105ee01f4229846111521ebc13480e080fb0b1c161807d114e10e400488b10042228403488ad0786018c03582c90fe6054417b807f09ce18d43268693014222a42f382c9058e0b0c3f982bd113e16c42df88ab01fe15f2050c2c9058e0b0c3f982bd113e0bdc22a80bf0552023e2f385bf115501fe16382c30042228403488ad115e140c03e80091162018c03582c9057a0a9418082f700fe22a422a85e70b7e22ac25b80e480ff0b1c16184b5098222ac41b85bf03e901f616382c3001222c403182f704d2023a004c2c7058601a445680630042228403e830d00121164457850301e50026031807d061a10e416382c30042228403488ad078601ac16487f3057a227c15282f700fe22bc28180090a3a176c05084bf115211543d780bf01a22dcc2f589270e3e154a050c51d02a21b94386855280ff10e40a8845308c222a405f84bf00ef139c326807680fb01ac16382c30042228416487f3057a227c1528301095e12ac25288a3114e22ac22180d480130b1c161802111421124031806b05921fcc15e889f054a0c04004830d095e129445180d51155002616382c301e6229c15e889f05a60084450844900d222b41e1806b05921fcc0a882a506020bdc27880f9115211543d780bf0012130c26388a5106e01f444e859912ca249c10782070e321dac44c8d8700fe01ec08e400984d6054431d87b50d9e0a7c107804301d21dac00480a081f312fc2cb86e50e821c842f685a50b6215d425840f3858e0b0c01088a100d222b41e1806309561a1418688a908b612fc2cb82110f5d03b616984bf0b2e36d2073c2c7058600844508069115a0f0c031806b05921fcc15e889f05fe0a94180830d095e12ac45188a70622110c06a88b10a9a22644bd870d0af61a2c1548345016e02fc00480f281cb229c21c889f0fe622ac07f88a1115a0f0c0a887af017e038415488a90c92361c22981890c7222bc21b897b09760e5c3b5800904c5023e16382c30042228403488ad0786018c16487f3057a0a9418082f70d0a22a422d80e10f5d007e45384430786054407f84b70dca139c386864d0bee10dc154811f10ca1dac05f8043003e0872034c2c7058601a416382c30602023c07688a2818b1664061c2571139023e03180c3061a0b1c161808f115e008445082c90fe60a941b480c5098e130c25f8837114a22a43428455114e1ebc05f80d1062201f444e8599063e2dba03ec8f705ca01f407a876b001a0e5a062c2c70586008445083bd00c6030c18682bd113e0b4c04788af089201ac16487f302a20a9427386350c9a1cdc6c485970b3222a444e868508aa031405f8837023a03d417240d5877a054407f85b904ee12e43d888a509ce019c326857701ce047c41b804700fa1daa061c2c7057a0b0c44f82d30042228404788af089201ac16487f302a212bc25288a311560ef42dc84b90e2d023e17f83010abe177c2d5406b85860b1c30085fb115a01a629e88b080c70b1c161802111420b243f982bd113e0a9418084e909d6051403188a3011e01a42fd88b109b6135c26688a51156044c1aa8361138501a61de8145096605443d884e700ce15dc0738837099e136c26c88ab116222942dc858080c70b0c16382bd113e0b243f9814509d612cc27480211142054415280630ed601a441b82d100d61d0c04780c309ce0edc45284d7099622c40ad88aa81870b0c16383010c020482047c4eb058e0b0c17f84430892229c03cc14b115d01ae15283010c9a15dc08f80e70086019c04e4069828a054426784db09b2135445588b1114a22a42dc85fb05a6252c344864d0eda0a2a031c36905860b1c15e889f05921fcc0a284b3004222840a882ff054a0f140318079023a01a43d7844b018201ac41b84cf09b6136426a88ab1162229445485b90bf60b4c193894b0c76) (q (ReplayFast.packedGroup 6 0xe7c1d18bc5007e25fc4e48bd706c62e1c2b8836901c22e540c6890d17a206cc288893d139a13bc5e98bb50dfe103c4fe40e18ae2146414287068033019c05380b5015a2d8c06a8b811776023c00c8329065e0cd45da832103260da406180e1172a1b145e2803f144a20d40748abd03822f42074c067016a02b45c38979178a289441a8abd17a2042c28a822b140503865e98369007a1be4001892517a2055c1878bc5123a06cc49e80e08033029c05a80ad16c603545c0808f0d5e35cc00c81b302da05c40bd8b87047205d40f68b95007a053200cc0b5015a00645ca8b870d5e35cc3548d33049e07b40cd40198d4a352431186ad014e02d40568b6301aa2e045dd808f007a1be40ac8abd029a07445e889d1176a04f4001804f022e0064061886f061e2f5c0748bc4829b24240f881ac81ab02d40568b87016a02b45dd808f030603545eb815b172a0534073822d045235ec30a414d8a2a146c5e88bc513ce03bc1c28bb481ab02d4056808f0ae205340738bd10a32145c5ca8bc5007a245c35686a101aa2ed40e2c83502d70e143d3415b91aa280436f414d8ae21444073413d86d20dcc48d8bc481cf060c1d884ef1a4a356409e8176802b0cd433586630d5a1884350867706520cac00a804b0a1e0ed425e80e706ea07120a5c57110ed05266068035159105160a2833506e105163888c10827b08940b2413b86f219ba093c0b1024302b45bc411f8306092c08dc9d502c9044e125873e821714540e08d7881ff12b428040f987460c1a07bc299128903ce289836d139903be4e489e7073e0da418340ed8d5a1a8419488d9062d03a601f847f1225039e33586630d5a1884350867706520cac0098015062e0c64287850d097a113424a86d481cb0a1429340e18fbe2f5a06ac0e106d20352070c03f06c60e7c6af8bba81ab012c5dd409b8136017a068c0ad016a2ed2062c6810b05030e05a80ad0ace2f4a05fc36910c5028609380ce813f0cd44e88a21065502560368012811f02b4058808d816a2de203fc5711a2101f60568b6280f70dcc49e407985d628ea00bc3d9002e027a03bc3b7074901d62b78573180501ae36386c107e213fc1ad406985de0bc41798063848e03a2028c27d0545011e15c82a3052a078a010c2b50ba9007e26183b70dc9006e0a8849f0e12174a004c2c705860b2417f87f3001213dc00d8021058e0b0c00480470ed6006c45383d507b622b430083cf05ee0a9417f82bd113e0b243f9801f093213b41d984f302a20144273864d023a0aa407a80f700f622ac41b807506c6120a028c2c705860024023876b079e22942768076808f006c00482c3058e0b243f982bd113e0bfc15282f700a2018c270806911420f441e583d71146229445680470c36130c25e84b7041e192445888a91156065c2df88e50b9e0b9c4578067113a098403d82cd0d9901a617b82a505fe0b2416182c7057a227c004801b00a2018c3f9801f114e12641d9806900f6047432386490d661b0c03588ad00f222941e488a3008e0c4410483ff08060dec28f856508ce354a03cc00909da0b0c163807785ee130c25b808f116101ae15282c9058e0b0c3f9801b114e126415e800900a20bdc44f806900f6047432486c30c8e1acc17f8063003e0f341e988a51146130c25b8047062222c44558209080616fc28e8575136d01a617b82a505fe0b2416182c7057a227c004801b00a2018c27084ed076613cc3f9815100ce01a445284c3097a12dc45888a9115616fc47282e7115e227413082cd00d622b41e9854311461e9c44c8047090e081407a86cc80d7083c2818d8480d30f241e688a3115a011c462861a80c71fcc00f88a7093213b41d9815100c622b4300807680c702243f988a709320ecc1eb83d31142228c0328311008e1b3c18f897680a30bfc3f984f7004302dc07780be803f229c27b84450b5e22ba00dc00905920b1c16187f302a20af444f82ff054a006c45683d707b60f4c450876b1146007c2728449087a112c45788a90f5e161c139894d0672227443280b7059a082c12e89e0803f0b2416382c30fe6002400d88ad07a6228c24e83cd114a0f6c3b583d7114213b41d98151054a007c05b861b0c9219340cb802109ce252c26184b7098a22a445888ab106e16fc085402185920b1c16187f30012006c45683d311460f6c3b5804707ae22841d985ff05e622bc04a8587129a003c432401f858e0b0c004801b115a0f4c1eb84f709e6185a00dc2c705860084455800900360f2445284b707a222841ea876b05921fcc24986010766054400f88af0892140c372870d086d007e16382bd0586227c16487f3004222ac00f82a9016e002427b84f30b0e105200fc2c705860084455800900360f2445284b707a2228416487f30926180427b83b302a20bfc6c38639089201e200dc2c7057a0b0c44f82c90fe6008445580ff092600241d982a505ee228c00d84b5096e12ec45488a5106e0f3c1e5876b1142011c107811f118e192403381970c32025400687ae80370b1c16188a3057a227c16487f3004222ac07f84930c02002427b84ed0766054417f82a505ee007c457811b106e006c028876b008e018c08f8dab1151014617b82c3058e0af444f82c90fe600242768601004222ac02888b101fe05441ec83cf1142229422482770b62179a031c60102a2) (ReplayFast.packedGroup 6 0x1264060800b0f0a24dc49d892f11d6215c2fe806385aa03643d4400b8c02002c3bc877f0ebe0ee416a806f0f06054c25e80d9027d002e1068267001620fc1e3806283ff1d5c405880510122034403818f878e062625e8200804308540108763110621fc440887b093e07fa010c18f04260f142fe802100361cc40c48971112612f4445418f8ece1d940c78768842b1fac3f487550fda1fbc3f884bd076e055409b4213912222544468897093207fa108c4bd042107fe25e86d4819f1d443a2874d0e96063c3a9405b9422011415f85d70b1609e419181ff03be016c067823e8407151c0e5ca110bae162c13c80450a6a16bc2e18a37042a080c17d81cb053508461db8200840728442eb858b04f2011429a85af09e213ac2e185c1146e085410182bf05460a540f0823d011b023405680ab04262fe2046c211011a2dd210ac5c10bae170c50880450b1609e423f8291064607640ff42038716120a100c43b026f17f424b813683ff13c427b839882db0afc0ef823e826f18e46e685cc803b0ba400e411f8bae086c14882630545011650885d70b1609e402285ae81bf1b2c3a6874700de1d2206dc7e30f26037c06d8790814302945bb40458bae162c50d82f90b8228442e180a1008904260598b7481430adc29b83d304f2028411f816d043e0a4405780b516ea02945af401f857a007a050c46109d6128c084848307160282084c47d02120c3423080ce808b175c02282f90b8501162eb858b04fe011409b8a11047a0adc2eb858b0a6e286c13c822f0a3a16c40ff82e1052e0b7c29f85c10b5e128c27584830716129c16d8197174a2e045e78bd5023e2e1a0ffca11056e175c2c5853704f20a7a0cbc43908ba065a09bca110bae162c29b804504f215741488136832f065c06f80db0f3e1e743c8818f0f45065e3c981970982036416887b70f721eec2fd83b70035065e42388451096063e25e83b70bfa006a09bc18f026e10ac0568c96831f2d8c0a8c0a516f104de5ea80ab182901162eb858b142209e42d785d70a6e284402282b70a7a170a022ca110bae162c29b818f0406175c2c5845308ba118421c8a1b094614dc50882790a3a15d42d882f90b860aec02282a30a7e082c43482df02a2256c4ae88cd11da24c43e8881d129e243c42f82b50402127c09b4151857a0a3400f8827105220243cb87f50fee205c3ff87e50566080409bc3b704be0e5200fc15101821f0c3ed87d90f9a17ec2e6801f0e6501160ff821f042a088411d82bd032e24e446787d9112a1e3441382670022011415880c1026d065e2fe85cd0e5e1cc439a86b3032e100415c87970fea1fbc3fb81530566099c2da82d710510ae606087c30f661d443d68045078a0b8a11dc95b05722574466888f11da1f4440e85fd0566099c16b836b0ba5080e13c85c10b8a0b8415b829e831f063c21c82f2831f0bd4508823d047602dc50d85d70a6e0f4c2c582790a3a15d42d882f709460c34230845305f2170c1808483071615742a084a7031e0a8c16582df04060a3415ec499092e209a146c2430801080e47682bd12b6217c4ae888f0fa2233410182b3098e099c14642438d92090c39b87330b9a218442489628603042406742f98bae14f429b42f7942208ec2eb85370b1609e42e085c505c20a7a17ac4eb05e7175c2c58a35142104c624b8130804f0d24191845b004d0b061c28db1148104a64288393010a077c4be834706920d2c01180650582032c09442f18822213438942ef83da182c38d42e7824636b2172c24b02ed0b6657282d3815e2ae208bc6231a92013c18d811712810b463de80df0f490b2643e8887111e0c9c3b942c38ffa20742ce8822857b053c0a987a0857305540a8875885530aa415c84970932204a15cc2a91022127c49f42a9892a126c24e8820854b2e9c0558bfa853f1574151418f843e063a015c09d000a00aa132c5fb05ae0992146c5fb0f1109fe230827f0b5d09de13b874f0f0109de007800b0f8109ce5e280ad194509c65d980ad190d09be1bf830c84db060c08d426b8ade13ba134c3f51ba5033609180cc84c717d42e142618a2e20f212bc0350ee9094e28b83a31079091e05a8a7684830cd42f44235805e203a114c2291a2a15a468942298ade15ac690422598ce08760578b90842702bc0548b5a842302cc05280ab16c5083e1d18549064904c62e881310801082e15b826c8413071c15182e105d206c2103c3a306510816288856306bd074e38981d30a8a14aa0fac5610b46193a0d7c1bb147d066e28b89ba812b02540ba418d807a055e0e88761035e06b40b88909042621a2077c24b034503560f886de8033029c05a80ad16c603545c0801901de2ed45dd8a59067604f45e98bd502262e1a09ec23d081e064c192870107a20d3a077c0b5015a2eec06a8b81011e04f40778bc502ae2f5c0c6856d17a9063607989cd17a2146c50c8b9482af15c428b89cc81df04f405a80ad01aa2e045dd808f12fe03bc5eb8571139a14642888b95124a2f4209ec0a7016a02b45b180d517022eec0478369027a35fc0b88863157a0dbc1bc8bc517a203bc29d8637094a00fc1b2413d86d2006405a80ad01aa2e04047813d178a25fc3d38006827b0dbc1b68abd03be2f4200cc0b5015a023c00c8b0f01d300dc69f4019814e02d40568b6301aa2e045dd808f0032))))) (q (q (q (ReplayFast.packedGroup 6 0xce45d34011815e00421b8c9210d4904364f386df021a23521b5c0af171d043608687de86c30cdc07640538116014a048c75b00de32e2009c09100250b260de82c886bf02ac529435b969225545544275816609d21aac39f0ff10d360c182b18a2a0ac21a5c38710b225b434c8320869315ac2b98c9e868f060c1a2c5150ab10d0e6578ae516620ce462d43419a862eea19cc1bb0cf50c9e01c80ea863f03ac27a41878a36140435684ef0cee356430e818706761bcc00984f9040e1c2a187c075061d048605a8120863b0e4c19243138c22273a188c46b0a021a8436382fd1aa60c9c39142ab873e0aaa187cc170ae22fe2182c51307ea15944c643018a2e14043608603037a1ddc23242fb88d61a4217cc517084621d436380c707e20c4403c42f7850a35e217ac22f09590bce1b7804a85d71a4423285b71af1099e13b826685d32c5c5318d4115890b8e0c0824b0cc10b7611e8d7f081e18c216dc4f509de1bb46b4867707e627040b2414b8072055a012c23d032600940a542d788460cec38a88ef09f5054e211815285ab13ec4a1816485a308dc48342cb8a2619f2154c34905510b2628a8726858f13fc163832b07be0fa438e8312858f1a943548d490d7e0c4c1f186028013002448f42c5849609245e54077887a01da0d2cc91015a2eda03bc4bd064e01dc0d2842e858706f40dd8ae8857f2fdc0558ba2857b11ac2388bf885770cec4598d6d06510a1e15d82bd050e2fc215ec2850506306215dcc5f198a0a245fe40c587ea031215cc1d100b10ad65368a8f030629aa08cc361074e0462159c3d7148104de1d48136856306f417742a9868e0c32137c38304dd0a7e0e88170853729fc2888a78852f02bc5cb4291815e2ee2146c0b5100509e60578b7c84ef02d40578b7484eb02c40558ba484cf04845fc426395ca02b455e425f97a202b465842438486344428c8c768487144428a8c7c847f19c4482423b937a08ec144828517e508ee6cd8bec844302b4644421b8c520c5a10cc1270425042605a80af021108565ca80ad18b5084e5d280ab17f1084662a8b2b03da310a106c1850a19082e53a80af14a508265d380af195d080e0598c008403003c05a80b117dd07fe0f688b283f332dc0f2c0ad17ad078660b80ab17ad072e1b6852c835b17642c64051842e014205cc251085602e44d141a78ad2145c27a4197830607b46b0419187ea267a0c7cab901562b120c4c5630a3213ba08dc18304a2046a0b6c1bd0c2a349c0cf41558a2a0ec20a9c33704d1054628c824b050a26ca0a7c33705f90436163853303c9020e02089230f4e0ebc4a281f9021a06b43cc8082821f00c4087414b881e034a0a2cc25027f02b45c04137875a0c3208fc3870f4d04661d5830c81e30e1c4f340eb9ad2285a064c0c904ea08dc078832281bf08c406740db8676061406cc6830bc9035e55481bb1641033e0c381648183101c38040a58ac21ba2050c1cd0411027628c814a810f09f40c840798a2e217202cc05902e1008615a802080df14544f5406d88f211da034c23701d5018e2b785ba80b7249409c402387b2008c50a4059864a181429d40539ae205d2022c0ab161900b605a8ab880570ebc4e44021860a127c2ca401f9756092c5f1401d97aa092c5d2401b84a2331a008c0b5171d003e62d80b317d5003664f84251969002e65a8c5104922f52001c00b0a7e2844022800b0436175c2c58279057e0a8c00f820b05be0b842e08295023e003400183db0b5e09fc27884eb1b8a00740b6802b129100362eb8a36800701140058531063e284415f85d70b1609e410d82a3003e0b842e082950022047c28e85750b62000c04185af04fe27dc6e284f109d610e406b802d003a003c164816d0576085400d81a7001a008443c883300da08443b14021960e0294585400d90f61d9400687aa803f175c131401185d20b742e1400382f601140058531063e284415f85d70b1609e410d82a3023e14742ba85b1010617d42e185c1052a16bc13f89f709e213ac21c801d05760aa400882770042065c0018243003e02bc200402180422d940c28b5c804302841fb8150802305ec2eb858b0016284402282bf04f2086c15185f504fe00b408f85af09e217044fb85c3052a13ac00e8531063e05b415d801114be293c52a8a5900360fdc161401182f6162c13f802d010600440568a4a802305ec01680df01562154008814514c9007615f823d03c214ac241401180222152001c2bf005a036c00384a700a6000a007c14f02aa1d72005c5d70a6a284402282bf0b1609e428e85750b6216bc13f89f7146e13dc21c81cb003a080c02d838b13920b1402c800b001e008200dca51148e0464527400f89fa216c4ed400b858a05ec016800b001e054c0088063003601e403784bd076e04dc034878e80df206c037895680d3054c25e8137105a23d424c80c100da01a203cc82512c201be32089d30ba5006e3c5881f12be25644a883c50bfa006a031c0110a0e091c547400f82f600b406783c5001e1e543e987d50fa21f2c300801b897a006a007c3c502aa003c3ee87d703121f3a007c00f0a0e2a3c0598a6880170b1400580cf0f821f1c3e187c50f7e05540c740598432016404e82a3000a00ec17580868017054c16281ff00f2002c4998781126224b449a88e910a6180424f80628017) (ReplayFast.packedGroup 6 0x146428a8b0480db00d4036836506ce0eac082432b8d461abc19a83e10655115e5d68241174d09d613a8c6f0a2a33da22ac77d15c9114e62d851b19451146654851719910e962288513074911464f18ca6889f32c428a8c5a889b145428c8d1e8897328c2b78cac8873031c21c443f887e31942888c5e8893332c2888cc2888f27b4651444583762b8a221c03f106911060568b14887f146428a8cc4887b15cc2b68b4c88772a6419b8cd8887302bc5d6443787d632da208c3f307ea1042219c801192d10c60578baa885f0da44824429930e2cc2213c109042502462b98090873b0d241ce442586de045a20fc33517bd106e05a82ae882f02cc5314415815e2efa209c3f513bd064619a81908823000c64e44039a822b9209bc479026d10061c986d0862706f4189837a877b108c2128ac284f302cc13c433d867a0ef21ffc0af07fd0ef61de8c5887ff2e3c28c8bae819f2a2c0678cfe87f302bc5e143f7815e2f321f6c5730ade31921f5c0af175d0fa605a8c9e87cf02bc0548b6087c715cc4f243df995e322465889d115c90f7665789cd19110f6e19a833715110f665d2857117ad08861108bb4825f0cdc09743d787ea04ea1eac8fd0cb611ec137420d88d608320a2c6f502890f4e01a81c4826f00ec09b8366879f15cc4fc42d7830a0b5a1e6c57918490f2e0578b82812b0cec0c28095065104be076850080e304bc03843c986de1c921e3c57101cd0f161b78078878706ec0cf4019803201ac61b42758a36144c63b424d83da222200ec24d003a2e1a081c10304e90f0641c8cd50ada322211fc23f03450efe0758ba6877b146c28c8cac87772f342888bc88773094405241c982de23c40b8415b839e07240ad41d98a36145c63440a381462e9a00bc1d9002d0ede289851717c10ebe289851719890be64e582f8874b146c62f433d8a36145c63242f985f2158c2b08cca85f3331c2b48cc8841b15ac17c40a782be029a062c5650189056e0188554825709ec09541038ae6040a012c025144501ae0af806a8027061419e87291166004c106401980d60064612406b82b601ac1d2837c82b7006403540a381462daa035c3a5195e0ee41d7806b02b6316c1db8ae5005e34fc53a838119690ee61d28c96876f06ec33482511969056e0ad80ab04cd0ece06d8a72875f2e941d2c0b507490ea6119899b133236721d2c0af07522e8403583a5174e2e3c08480371a7e294c0c3856b17590eb62b58cbc87532e9c0ad8108874f060c27c43a5805a2e8a1cec56d19d505960b28ba2873302d4543439790063222086c10d06d6316a0a1c03708fa050c088422b876234d4692822b02f10de61bc8b6901462e921cac3b11aa61a9c1f5832c871731641a6c0b518dd0b0e23181158c4e1c1408a4275818627d2113c56b18c508260c18660834302d44d7406b80d604fe05680b500322f3a090c0ad1769043605a8296817f02b45e340918ada31ea035c27504ce0244599806b02b62c92035c02d00d602445978b350a262ccc0c181bd02c63564277806f16610246035802d04ea099c104815b021a024405f834d196102fe0ad8c5a8123060c09081ed0a3619ec048834d1ac206cc16186c101520fbc5b680bf0c0504860ad818318be318c2b581211ae604fa086cca7069a3162035c343021a09d4133806b195e056c6578c5b03da146c33d81970eb606cc33586670d8234cc0d0828113ea17141138a1a80d7043413a82670dde01ac0ad836a80d707b428d867b032e1d6c0d9810307ce0fb41f7866b14360da40354387815e2f72086c02d04ea099c5978ca502b60434651416581462d9a086cca50306043462c866b0cc619ec19c86a11ab206cc57180a902ca2d9c11788630dae0da41c983f30636321a1aec36d102a1a421a8c9b116610d2e0578ba88687262c59842b599460abe0578ba2843b10ac4d4421195c200cc075413f98c6350c5c74131830607d2083c1f111c60a8a081c56b0aca331a080c1ed020e18ac0398101020635da083c51b0cea1af40838d7c8243144c27a410d994a27a462c409183da19ac33c8090820f041c1ae40a783020ad2037c56b0ae62ce2016c0a700de00b461240a780de00b409f406f821a00ac037407d814e01f2086c08f00de00ac10e406f821a09d4016806f135e00b413a810d024225a40378131015a2f440de82108263264c14b4121811e01be598806f0242279c1c38c8882430d2c603406f824207b42d88bf913ce25a41b48cb10a2a06f403786790ce61a846ac86ff06360c5c0b3852d017a110c157857f026104865fc899318b504360168121021a0d0c4d7802d06a20484086838b13ce07b41ca8af1070a2bfc03786751a4a1d6c57e4395805a0d44090810d07160d0c4f381bb015a2ed41c2821117a10e2e14b834286a300b409089c913ce04341cf836906860d44183837d815a2f3a1a8c02d0242043412d8342852f02b45ca412184ea048410ec275005a2fe2108c515140608b4393402d8dea00b408487c90056279c1c3836913920e7c4b48993052e087405a8b9f042232343fc86b500dd0a5e14b80b5131602bc1a88ba8852f0c1c14b43518a2a06f439383ed07ce0d42016c6f5005a00ac084437b8a2a13d21bcc0b501520dd60578b5e84ef02bc5c9402d84ee02bc016427784ea0dd4086827686eb02bc05a8011161a)) (q (ReplayFast.packedGroup 6 0x29e06783c31555002600480a70a460d12004c5230a2a06f41bd8d690f36002420781930da20f441b4834f148611742e4858f045e05a41234105867e0eac1cc85191302346467781ed06721d6c082866b10b21ab41aa845882c3058412182e282c3116c27783b11ab21a9c0e185e9016a330a03ac2c9015e0cfc5868b150d362c4a004c0af14a6297434d8a60800b001430481b709ea35cc0a28421002200160048609028a00140b086d106d2061c1db85010d8205b41d3819700ea0f1c0938ca682db33fc0938d1882c305143048009000a0be40c3860900f60e9c0cb8075078e0d2a03acb571a822c12002c1bd00ea058420781930da20cbc1b48301138e060c158816d0ae2328c59880051b7a0c3c15e892a82db271c65b8b4f000a0f646de8249061e0a0c0b64301837a13bc27a8a431ab219dc30885c9073634341808cf482c306f417c84ef059235640b083a7041205a4189822308062cc20b0cd0d195e1a6c6844075868e064c368832f06d205841f185730ade112c42787fb000a2ebc6de87e1135a01d20b0c6d106d2064c197840f037a13bc5218d590cee17240b0839b830605a4287822f0b42163a1a3c2f9068e05861648313019e00146de86ea819f2d541428b32801305140678161081e064c36883d1069e117400481879a0e32c41e38d10801306f42c58591045e00220b0c2f902c2341c5488ce7030e33da0b0c2f9014e0d12067c0cf081e064c36883d1069e13c422f839b0b7a0422067c609028a0be42778d5902c2105422080cf194e08c468041618c1213bc6ac81bd0f36058418980af050a294a0b0ca7f153e058454c4441875602bc52d818717b110de59281fd18b10b8e6878cb105c62a420e1c1c30f362a12210cb9518ea23ec62d43b78ade15cc662435b99722d440708d1885df0d6c210818305de0eda210cd090ac634321adc4ef0e4e35641ad43b79696158c5a743ab8aca15bc68f4399932a065c03d43898f92142a16ec1bf165d0b2e2078d7f0326288c368823d05ba17e444d42b7887e02b422c429d84be062605a834a826706fc598412788d6180a077c0b501662ff203dc0b5197100de0df8b34801b01ec0a28111006e03bc04a833f02220be4093813f0a220ec435381330a1629d46578ba50e2a036c006413386d61e9c1b4811f015e2eac4808ab8824f04fc21b40ef822200dc093891d0366246c1b480ef127a263a096c12d02dd049e28e8981022200dc17c80ef03422c9459b84f50c22095c55181c1127a11bc1b48b17007e2462088c025027900de01b8111024e07e417c850b027e1444657813300aa29d2099c3b101b632d2096c12b0391049e4ce8111806e2614093841b015e05641c440cd8df211fa05fc0af076d00de01b81f905f202fc28e8609006e0be4697868d042a07e408880ad1966328c2e581890a4208dc572816f00bf09ec06640378a3a182417c829d130a04240748037015e0ec43e4805f178e2e8c0998bca80bf0ec402f8b97171e04cc5cd405f88d634bc35f83b10c3e0e643018123016a0da45d38a5300be061419d812c853b03bc093c27901d212140578be514c22f7c16b8be6817f049c024cca3017e01241654189966232cc07485cb0596062434786ff0a422b940918d8f045e03241d5858482230be428e8609174a2c3c5e28bd3050a00dc2e58189040a34bc37f84631a6614840cf8abd0366048c36e817102220adc14e440b99da2f5c4428d1687570fcc2de4399815e0e2603c80b506e62ae2144c0b5086103be2208b3a817f316c6598ca317f20a2415e8388812b0154041407b8a3a051424b86f900f6062c16882a3012a246c42d848f08420eac0f8854e812b01ec16880250df211d4233809508fe023a04ac523012a120465140958a2207f423d407b88ea147409e807b06a6246c48e83690366025428880bf091a11cc0778469016a044c54b40ef816a345a05fcca114fe112465f8cc905ae32da04ac523017e24f41d886a70c3e34941cc840b012a03bc05a8a92812b2a7404a8cf08733327465d8cc701b629ea05fc52308ee0ec424686a70c3e349405f80ef016a2a5a05fcaa1012a33ca03dc13d0a4611d42338511027a0ec4353861f1a4a01ec1d9876f017e121c06d8398890f025454643b3992a32ac1d98ca488cf121c2334497828a11d4086449598b6318c5378c6105ae315a205c0b51a110aa62478321064a102c154448f87060dfc1548770891b02d468644878a260be40fe848588d23282241c0b51991120641d847f83e200f423ec14d0362071c14982a280f707f423d80b518d633a437c80b1181e00f40ac814d15ea06cc03d447b98ae325c2358d5d02b22b8223bcc65195a29fc48d891d02b234bc1b481b315de189437b44758a2a07b429482f9037d11ce05a8d1488e314540df4469816a33b2233ccad015a2f32232c17102de06cc0bd82ee87db0df465743eb816a0faa188c51706210f5e2b283d6878f14641e341cb8a26072a0dbc3ed036d05b628a816c885702bc5ef43b988560ee2188c56f062111861fa89f0802f36fc4288393024600c402f801710c50e461c8840b06490f5627583ab07a90eee1d18d5282270cec08943b7876e0eea22dc0af08b3116428c851517c111665ce851117310f861d1839486cf133c24043659466156c1a74105820a2b742888ade820b) (q (ReplayFast.packedGroup 6 0x144c6ae837305861402023c00500d605140068111004e063437c8069027e011c0fe851301aa330c65c8cc119620b4416b8a78808f1be46558ca9194603541688a7305ae3292013c005027e00340138b31164a011c01f81c513922cd41cf81550d4e0cb42118b38808f0014035814502222cdc59889b51672108c599882b0149000604081c11aba042c1b985010002118c1408114804f00140358145022204fc0068027007e07144e4839f01ae028423881ed19720aec53c4027800a01ac0a28111027e009c1d1897918ba316c6318c610846168c0718251171d009e002806b028a044409f8ca5195632a465182d70b46108c53982d10b5610d412c8ba304a22452012c027008d0036002806b028a0034007c11102050036002806b028a00340ac8025011e10a40948037037e003a01bc25707490096002806b028a023c09e80a7000a01ac0a2808f027a00340ac80a104ae008c229851b1075008e002806b028a11c412b82dd006e1194107839303be21444be80cb00460192006c00d000a01ac0a28053004a040a029c00d000a01ac0a2813d02050036002806b028a01d4029805b123a01040e380ab05a2003415440ab80ea00140358145019e014a053cb31166e292c0558b3280a7001403a806b028a035c047800500d6051409e80a1054a032415281ed014e29d457281850676014a06bc2a908f213ac27480250be604641c2862c819f24740e380410df2041c045c237025901d6002806b028a022c04782bf0a36033c03a800e819f00140358145011e0afc09e82a500b203265988b37149602ae16b8b3880b3029c53a8ae5030a0cec02c40a7840602cc53182d717fd028624a8c5c80eb0b4437c818b03e20a8c14a85f504b201d2045c08f057e07f42144075828e0bb2023c1fd0699009e05a8274801b028423c80470b8d002e2de80c90dad002600485130a2e33ba002c00b0222002c00280270072055c0af800d04be00e40ab8188804f002c0af800d000a022c013807504bd009e37c87610722063414f892505e2074415c838d0256122447981d70a4a07c415181950356009c16f82e1061a10d429f84dc80eb01d4005408b8016057c006800500b6022c6588069011d022e005800500b601d60af800d031101a648d837f0df20f5423f826f134e01a2005c523000a002c020808b038a051409f8cb7196201d4657408b800a05140058041038a02d405783eb1752144427a80b5077d01fe09c8083000d01d6288831e8017002c139841b001705141c4807f03260cbc2918075020a145c1f6818304120ec4341850f11ce002a03ac6d106d201d203fc005028a01fc045851705f213d41f680eb007a0862045c1f900ff0e24002814505f20fac28b86f1011600e403f408b8a2e0c7a03fc4f5016a02cc1ca80eb074600f458b407580f20faa02cc08b06e2081a004ccdf0a22338a002c005072200241658075070a0b040b5844314820c9402c8a3305420acc1a7830d02320b4426684cf03ba09642a082ec80eb01d410a801100eb01d409f8a0b001200141c482cb05f232bc5d281330a0213d43568d7301562fe40748a750e2a03740d140758012001416582f9016a0cf41658501037e02bc3608ba3161a2ebc09380b306d22dd4190832501d210141b24009800a002403a816b0886080203ac075001206dc0a28a0b18ea039c62d4075802200260a2800500120e140b583d308860c943688a3305f2154406b851901be0782004c145000a01fc50580750012148c05380cf078e0df2067cae5074e32ba053cd0d074e2c0a03ac075014e064c368832f06d2148c08f80cf078e2d240a88d0a819f33f4676884f169d029e17c80ce80eb100417c80a7023e0f1c5a4807519c9047e5988197195d029e17c8ced00ea2d3a03fc07f028a0014004811f0da20da4291814900f2029a08fc00500fe00240a282f9023e04c405a833c823f02d4053846b0a36183c059836906420c9451984050ab60d3c0748bfb074e2b12053c51b016a2bbc1d38cbe8013214418e839308021014519855b001101fe0a2800500fe1004291811f07ee1464053411f8a36029a03fc2f9028a047c03f814987ee1464098c0b5194a0e9c571407f85f2146c05a80af00fe2c3208fc005002e0422082c40b0306343206fc2c1070a0e4408c846306a60c941f98a41065e110c41a842b0306143437d86fd0d8e35a41f8895501660ef40a440d782d6110c1e980cf016602bc4c4819716f5033e17781bb01ae065c57e40a780fe0ec435380cf014e0da4190832f0bd22abc1d38b52814f029c1d38aa700f22ac2053cb4700f22d5203fc1970e4e02bc0dd8abe80f72d2c0988b4c80eb065c0fe8cf4801335041a74005800a057c006829c800b001415b81b7028a13d46b98011084100160048005076e01fc6584005801200140a2818700ea029c2078d6708b60cfc03d83a7032e2ab2053c075028a00240c38105000901d60a28009030e001403a840f0326359c197816080eb0adc03a807b074e02bc08f8ac080eb0d6c0c1899513de065c331844d0a3210fc6ac80df153500260028145001201d429182c9014e0cfc5a440a786f635a41648515037a08240b4831304460cfc5984075828a0014004852300ea103c6b3833f06f618446b482c90a2a06f405383a7041205a418982231545033e5a183a71549) (ReplayFast.packedGroup 6 0x11ac230834a805700ac00181f88057043400e800500560164001848303be146c00183f512f2140435080b3016a2cec601807510c6328453f836906290166086801d0056000c241851b00060fd428086a1016a34ec662402b80060fda013c463004b048c0188a290db9008611c81db02e1007e05a8c8a803b007c00e8001000607640028021004a077c042897d1212009c64480b1013a301c40c80750b3e0652013c909016a06fc03c8b2b06d200bc317809900c1009600080270002000c0ec8d2f037e11ac03c8369005602d40128c8d046e08140b7805f0475014e0008027804e3222023c0b5191d00ae64780e519b5009605a8c8d16560814140823b021e218c0a081d480430004001829119ad007e0008270803b00041124005827e00142188cb2800b007409f8005192e0abc16983f500060cf434a80af08d62eba00ec003027e0cf4002801d196632a41e48aea803b000c19e8001003a328c572836f07b9007619e80af17460c441e48aee800b00040028396800f00041cb4003800e000c00e81590df201040818d7f1446071c4c9812b020d0076001800709fe000400e81031afe288c11e817b042e0f0400f8465004a016419a806900de00ac19f80c100da008a00ec003000e13fc2b68573020635fc511823d036605ec0488465087a00ac60a801d108219d46928176800700840018007004b0d2464b402180060e740034003800e000c0ac80251afe288c0ef817b0042011c223801f00b20cd40298069996a22145d240538ad60b1c1b68cc2804300940018d7f03be08f40ac800709fe15b42b9804719f60244232852903ce343c685843d06da0cd41ac839f1aaa2a54116823e8007001c2d88001016e000c02980250aea28746bf81b30782111c02c802115ca15ac5764021866a13fc1b7804b0d76086c34f83ef01fa1a346588021039501661d68cae80a7001c000856d0ae6030c6bf8a23047a06cc0bd83c119f62c041b781170cc608b40bb4003804a35fc511823d042e000c0f18a1f05fe06b45078592808f001c00083c0804b040c003401f844e316a00dcaa502762d1200ac01f0492006a009c185002a07fa006c0b918f5001e003813f192e00340008007027e004c0ac86f90082016c0a68cb5038e041c1688caf07be29d406d869c802704fc0068007004a001c09f8b31002632d40008c89195e000c65980b91749004e62d844f037d0036003813f000232240068ca302b22b941b78c97002600e40ab8caf01e632c2009cca3192e2cc41d18307195d0036003813f1946316c2298c970002001c09f8c89195e0cd432c8979076214041cf8b310c3e349434186a112162b94006801314e90036168800d1aa9005e0348b34800f011c00b8095008e005c09c890d0082071c37c810705a2001a00bc037008e04fc00b803902ae056404080531afe08f40d9805915c2326c1b78513010f045c27740598696144c1b680f309de045c57340538102014c64d83051939014e02980f701dd014e28980f319760f5c5734017806e011c09f8053031a0abc4c38047031a1f9c09f804702b228740c686eb0ec204ac37c81f10356005c02c405382b200040438053193632e459a8ae90c2603e2029c5130116014c596408b87c20f24570408782b2020664a8ca5194e2b8c04f8423195501a659b8305165d011e01b813f008e01a4040841118ae146c4bc8501165a1a840598bf51932057453880750b662b8203ac1df00e902060238037027e004428d83b10d4e02bc22b4069808e0d4c01b813f074a1404350806906ba326a03ac09705cd01a61a9813f074a00dc1f28cb913222ea2029c0f31665011e0238037027e200400186ef066a10c4057826908462eb2023c047006e04fc1b58065067e014c28a8cb9193629e45d483811985014e01d84ef00a6352464c8a71085e1e9a032cc95074a32944c88ba280a71404057836114a5011e01b813f008e014c28a8cb919362cd419a81ed1986108c322866c80a706fc5998b2d13222c32023cc5918be317462b833518c6108c134809f18c22b5c11e80c100d900de09f80011005009e0008120802f0a5400b40238256065200bc6f903160b441514003944608f42eb80030b1a101c5098086801f338466f83d715e500360f381fb03e63584151817b11fd00160688001827e10cc002806b000200341e78c250ad630a2006c00f00030014000800b80d60512000c13f001a0014000800b084d0006006800102960034000816b022204fc00b8cb3196a114c65783b91749005e0068111027e042407480af08622eb45d382d714a50006002800d000203dc00b4001800a04fc006800115ca32c462d844f0046328c012c02b0425008e27a861113ae0a04697868d06e6183c369852080030014088813f001a000401d891907060dfc011848f134e0284191832f087214546618a7917520e0465c402389d604da000c005027e0e94057836b15722e8c5d48bad016600045ba400b8246050c01180e9134e002a011c02f071e026a00bc0390df205340e3810705a2022a006c00500d605140888103000a01ac0a2800d004e056400b80f1004a00dc21b802306850096002800d004e03c40358145002e05640d0804712f20092023c34d037e14544ec8274804f00140358145001a04fc0138299007a23540c680690366011c5518b35165e)))) (q (q (ReplayFast.packedGroup 6 0x115401b802e801313bc6ac8501002e002404680211a820d7c5314009801e06cc004809705ce0de2004c4ef1ab21404360806b06f2218c010836914ea29cc0048a7e801f13bc6ac8d2f1a661e6c0b1819d02e6003c105401780ce005c04680b7009e06ec0c7404f809e099a00bc01703760b6200bc0f509de35646978d811a661404313816302ce06746bc817f02fa07ac1538017016e08cc4a9867f1b3e365c3438d2b04ca0a2c2fe8a0500c627fa00bc16508aa005c1d4404f9a5e34cc0358d7908de106400d8cac807f009c015c06b0a45001600a8027000a00ac28084ef1ab200fc01a83790042013c1a18023084d013e19f820a807f00fc026c2d903761c9c1a1403f89de356428086a1007634fc01f81bb00931e6c105403f95d62b940a78a48800b0ad41bc8015004e00ac01f804309de3564280806b004201240028d41008a0f840148bf8808b0114174400580d613bc6ac8501004201240188123004600145988b3b06222cda002c4ef1ab234bc699800f000a06cc0b18173147d012653a8a7f062229ea01fc2b5016e01ac01b801b15de2bac1888ae4806f0ec46928d2f1a66140436082550d5a07b439383a30776081c1228d7d049e27bc0d781b9036a01cc24884bb06660cc4166825d12ea25cc325402f802e006a015c02700d60be2014c3a30201009e00183cc804b000c0a24023824634bc699850104aa07b43938d7d03660a0402e810f011201c2010c181066e0bd4355401d832e0cd403d401b89de35646978d330a021b0431381bb09f221c41b7804d009e28ac1e1879b02ce05f41d0809301f6124c15688b50239005e0dd836f009e02ec0b34015872e00060008378801f0ec433086a71a4a05ec0bc802903ce0cbc46b40098a2e21b2003c36f060e27341d185171675001601788428007000c1bc8005000601f2002c0a9016a0dd4001c0010006088401b8003800e08640028003001e0b4423f4003800a000c004815a8007000c2918015000e00140c6800304e6009c28b804902e206cc00384ef084a098a00ac07f0009001e0018523000e0422004c1cf024608d437c89030351001e004800500aa1f240018005001200e40ab80071afe288c11e80510391001e0018005001200e40ab80170df2014c11b816f02f602fc2808661000e00540578311058a2e8a00bc00501060022008c6a708ad003e01e81cd051d0026084805f000a000c004800f02e2074451c87e7002202d41d7883a802302d40128986801f00240028003001e005c00887e6802f08f40e8876105e223cc10f8022802308f400180b5002e0094224829b02a61142007c0090fce001402d8041000602d4010812f082d002600286f900060634024816f02e205ec008800f14720024015400f802201240b7800513f606340018059003a09ec00480d3001e0fcc05a808b00350046024816f02f600140c686f90006000451c847f04f6034c1f980b50022112401f899e8023000400183b10dda00441d98335041a10ea028c27d091500ae245802b00a10126024800480bf0b4402cc0cd0009014e01c81ef08f9012611b823908fd00fe1ed83350a2e10ea015c293007a35840f381b0804b0f8441d402184f21444077401d947200160018523000900366358c79172a003463a40078d5a02bc00385e917cd004e28c83f8800b0074029800500260cfc00e802118b6000c65b8519026500860098005067e008400e8003015a2c3c0708bd68027007400280030026316c65b8c9714ea0094598803b0a3204ba012c003196e14640df4013803a0084009825b000a000c0f28519007602b40978a588027008400e8003002633b40708b408027008400e80050006004c5268b4f0a3214040588361007e2c6a009c01d000602dc056802b0026009428c8d0c8057038454b402583da08aa010c297003b00dc05a801c8023004453e401d80060ffc0578bad1742108c3bd86f080230cdc07f4007883e2f0a002c01d0022000c0028d7f000e077c30481b3000200846518c89196e32c41b682ea804300740088003000a35fc00381df0c1200840d9823d016213d4308819f050200944d04027952e344439c8cec803b0854008c003000a35fc00381df0c1200840d9823d0002004405a84f51a5e184435f801d033e0a04012823b050e0db438181271805009636b8025021e10341b3401d800201946434011800600146bf800703be000405a8c5518b2319417d8c5e800f000c0038a0b003a00040088ae519120dbc1ee8c96802300140018007141635fc0d9801105ee009a008c003000e282c00e80051afe06cc11e800115b6004463340278006001c505801d000a35fc0d9823d0002335c581801186de021a003c01d002200146bf81b3004e00ac00383c505a5001e0028d7f036600740088027000e00ae28d82f6804f0074008851b0006000405a8aef0792324a00ec0051afe06cc001838b0836282c65182f719f90016034801d021a017c02c802b0a320014010800312f22cc401780271962077c09285e3009201845fc404983360da429d40278d22009c0244069800a0434015805f050a1464010800309ea18440cf81b3011e0186012886308c604d202fc27300b30074086802b083600141448059010a25f4117817b08d61464135826112f214040628d490d8e02bc17e87230cc2166c03b4059816a) (q (ReplayFast.packedGroup 5 0x31fc05a8008803702d4631806b003a332a005c00f0016001400d8387003e00e401e883b00d602cc58f82531839007e075832a8037003c005800500320e1a005c3e9000b003c001800b001e000c00d8005003e051405a8c95193215ac6508517034e0f24108401f801a003c00d800507ce000c0a280b51932007c1288ba0803f010407586a304da19a411781b3147a152c47e836906360fcc0098590800b001413b401384fe034a002c01f00d6004c002401f8006308c00f8005816a001200fc0030a361464616802d1865006e0078003001a108c37883350482374c35283f31ab219dc37a8017937e060c4e04015804a003a008c01d18d5003e3718408801b0034204800d001e1cb4370801118a6104c5c6401183221b6a007c72b001b0034007870f001a003c023800d001e007c0018145001a0694006800f043a02d40068b9e801f000c6668c2b19a23354669821d17690036001800d001e33a46898d0918720cd403581830452345400e8c79003233e428b84ef076219dc2f2400f801a003c0578bc0801f000c007814500220cd403581831a4222145f24011800630fc0358d1a801f003c0578bda801f000c19a800f018e144400881830de9004612086a50cee35246ac8335000607dc1e68163062e14340d983690aa214e4660400f8ade000c620801d1906006468282530a2e2d6419384f4801b003c00683f5004a005402b8413060608c4008869c802b060c05a8c9f03d22e82006c003001e00542858017001a30ec5358113079900360358183066a102c00e800d0032006c67d401d878e002200bc003002e33ec61a801b843a2f1200bc003005a0cfc17c8145002e345c00c8c7b0a32007200cc3350082271200bc003028a060c19a821d05aa07d427d82310df61bf40768d691ae601040b1817503322e3a00ac00300320be400a8c2f19d633b40c181a71ae60d0200ac00300320cd400a83fd07f6005c35686a1028a0cd419483a1134612f40c18a2703ea19845178a3101ba10b200bc35300061bec2808517141a269468b4015866a0d4c00183090d3a1a843538501040e145c5058a0d169e00e4433400f8de20fb2004c519000b00143e48c97000b0054013806b000a15d401f8009001e013401a8379002e02bc58680230211005e6978d33196e2cc4126802317f1003e2778d590a02003c6a083790042082a007c575001200ec69f800f037604bc524400f89de356402440098012005c15f8501002e02342778d59001e008402180450052099a00bc00f0062005c0118342802f0d440cb80a2801f003c05b80170e4e00dc2224017965e006c551400f89de3564280862702ca) (ReplayFast.packedGroup 3 0x15d4008866b05ca316a008c3350d5a1a844d1841d0652012c18c84bd076a0ddc05e82ce801701ac0088cec801300340078003002a01ac00c804101d633ac67686a30a22339c004800b06360da41b1853f0a7206cc334824b192d002e11783f3017a16440098b708013046c5dd400580d600146758ced15ea0074635803301d613d40d3851119ba074c6734005830601ac19a82db000a2c0c00e851715b6006457d4005866a060c0358005003200d407682430cbe14ac1558162800b0cd40c1806b141600cc43380eb07e61abc35186fd06ae143c00b8cfb11ce1972001c005001e000c1e58005001e01ac005801b1a3a))) (q (ReplayFast.packedGroup 2 0x1bf43518183066a0bcc18c850f19f60fcc473865d002d001e035808f192e001c651400b830601ac16d84f50a020cd407586c119ba00f42368a2a80130054007800b008203ac00484f4801700340078003002a00140c1806b00160cd4008801d0815004619a818318f600444df80d90cb900464f9830b0306) (q (ReplayFast.packedGroup 1 0xac00a4005802a003c0c1806b000600340028009000e282c16d83a7066a31aa003c00500d6002c009801101d600e401e8006802733b428b8cdc8023) (ReplayFast.packedGroup 0 0x7813f0002000c110828d0007000c1f68005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20878 : (runProg 6 (evenMask 217) (s20878,get4 s20878 0) p20878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h75 h89 h105 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u51 := (R u115 Z2575 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20878 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5137,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1203 32),(R (R Z6505 u89 89) u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2159,(R (R Z7442 u89 89) u123 123),Z2159,Z2159⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z349,Z5378,Z349,Z349⟩,⟨Z1466,(R Z6841 u105 105),Z1466,Z1466⟩,⟨(R Z2342 u105 105),Z7681,(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3564⟩,⟨⟨(R u9 Z630 9),Z5666,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1649 96),(R (R Z7020 u105 105) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7809,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3813⟩,⟨⟨Z992,(R Z6096 u123 123),Z992,Z992⟩,⟨Z1954,(R (R Z7313 u75 75) u105 105),Z1954,Z1954⟩,(R Z2967 u50 50),Z4861⟩⟩,⟨⟨⟨Z185,Z5176,Z185,Z185⟩,⟨(R u96 Z1247 96),(R Z6604 u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2201,(R (R Z7494 u83 83) u105 105),Z2201,Z2201⟩,Z3357⟩,⟨⟨Z405,Z5433,Z405,Z405⟩,⟨(R Z1517 u89 89),(R Z6883 u123 123),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7704 u89 89) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3639⟩,⟨⟨Z697,Z5706,Z697,Z697⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7088 u105 105),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2748,(R Z7852 u123 123),Z2748,Z2748⟩,Z3863⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6224,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1978,(R (R (R Z7344 u75 75) u89 89) u99 99),Z1978,Z1978⟩,Z3052,Z4930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1355 u89 89),(R Z6684 u123 123),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2249 48),(R Z7564 u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3439⟩,⟨⟨Z472,Z5469,Z472,Z472⟩,⟨(R u96 Z1557 96),(R Z6927 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2408 48),(R Z7724 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3668⟩,⟨⟨Z764,Z5801,Z764,Z764⟩,⟨Z1840,(R (R Z7138 u99 99) u105 105),Z1840,Z1840⟩,(R u119 (R u115 Z2820 115) 119),Z3885⟩,⟨⟨Z1105,(R Z6316 u99 99),Z1105,Z1105⟩,⟨(R u48 Z2045 48),(R (R Z7367 u75 75) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3152 u117 117) u121 121),Z5014⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5301,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1420 32),(R Z6778 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R Z7640 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3496⟩,⟨⟨Z565,Z5538,Z565,Z565⟩,⟨(R u96 Z1602 96),(R (R Z6983 u89 89) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2459 48),(R Z7773 u99 99),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3760⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5858,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7179 u75 75) u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u49 Z2895 49),Z4785⟩,⟨⟨Z1142,(R Z6420 u83 83),Z1142,Z1142⟩,⟨(R u9 Z2087 9),(R Z7391 u75 75),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3203,Z5060⟩⟩⟩,⟨⟨⟨⟨Z141,Z5151,Z141,Z141⟩,⟨(R u32 Z1216 32),(R (R Z6511 u89 89) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2179,(R Z7447 u116 116),Z2179,Z2179⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z353,Z5391,Z353,Z353⟩,⟨Z1486,(R Z6857 u116 116),Z1486,Z1486⟩,⟨(R Z2346 u105 105),(R (R Z7690 u89 89) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3596⟩,⟨⟨Z654,Z5674,Z654,Z654⟩,⟨(R u96 Z1656 96),(R Z7042 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2648,(R (R Z7820 u105 105) u116 116),Z2648,Z2648⟩,Z3829⟩,⟨⟨Z1015,Z6111,Z1015,Z1015⟩,⟨Z1959,(R (R (R Z7326 u75 75) u83 83) u116 116),Z1959,Z1959⟩,Z2991,Z4875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5182,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u9 Z1264 9),Z6628,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2206,(R (R Z7520 u89 89) u123 123),Z2206,Z2206⟩,Z3380⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5437,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1522 32),(R Z6894 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),(R Z7709 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3645⟩,⟨⟨Z720,Z5746,Z720,Z720⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7117,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2756 u50 50),Z3870⟩,⟨⟨(R Z1089 u81 81),(R (R Z6249 u75 75) u89 89),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2007,(R (R Z7348 u75 75) u89 89),Z2007,Z2007⟩,Z3078,Z4940⟩⟩,⟨⟨⟨Z263,Z5252,Z263,Z263⟩,⟨Z1374,(R Z6720 u89 89),Z1374,Z1374⟩,⟨(R u48 Z2259 48),(R (R Z7590 u83 83) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3455⟩,⟨⟨Z501,Z5480,Z501,Z501⟩,⟨(R u96 Z1561 96),(R Z6937 u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2428 112),(R Z7731 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3707⟩,⟨⟨(R Z773 u75 75),Z5813,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1859,(R (R Z7152 u105 105) u116 116),Z1859,Z1859⟩,(R u119 (R u115 Z2831 115) 119),Z4737⟩,⟨⟨Z1124,Z6332,Z1124,Z1124⟩,⟨(R u112 Z2058 112),(R Z7372 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3158,Z5028⟩⟩,⟨⟨⟨Z308,Z5323,Z308,Z308⟩,⟨(R u32 Z1431 32),(R Z6787 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2307,Z7651,Z2307,Z2307⟩,Z3503⟩,⟨⟨Z591,Z5544,Z591,Z591⟩,⟨(R u96 Z1607 96),(R Z6987 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),(R (R Z7779 u99 99) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3764⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z6012,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1924,(R (R Z7241 u89 89) u105 105),Z1924,Z1924⟩,(R u49 Z2904 49),Z4797⟩,⟨⟨Z1149,(R Z6432 u83 83),Z1149,Z1149⟩,⟨Z2095,(R Z7404 u105 105),Z2095,Z2095⟩,Z3210,Z5078⟩⟩⟩,⟨⟨⟨⟨Z161,Z5158,Z161,Z161⟩,⟨(R u96 Z1229 96),(R Z6533 u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2183 u105 105),(R (R Z7455 u99 99) u116 116),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3328⟩,⟨⟨Z377,Z5401,Z377,Z377⟩,⟨Z1502,(R Z6864 u105 105),Z1502,Z1502⟩,⟨(R u48 Z2350 48),(R (R Z7695 u89 89) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3616⟩,⟨⟨(R Z666 u73 73),Z5692,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1723,(R Z7063 u75 75),Z1723,Z1723⟩,⟨(R u49 Z2686 49),(R Z7826 u105 105),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3847⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z6152,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1967,(R Z7333 u75 75),Z1967,Z1967⟩,(R (R Z2996 u114 114) u121 121),Z4904⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5202,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1316,(R (R Z6647 u105 105) u123 123),Z1316,Z1316⟩,⟨(R (R (R Z2236 u99 99) u105 105) u123 123),(R Z7534 u99 99),(R (R (R Z2236 u99 99) u105 105) u123 123),(R (R (R Z2236 u99 99) u105 105) u123 123)⟩,Z3393⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5442,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1533 32),Z6900,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),(R (R Z7713 u89 89) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3653⟩,⟨⟨Z735,Z5768,Z735,Z735⟩,⟨Z1819,(R (R Z7121 u89 89) u105 105),Z1819,Z1819⟩,Z2776,Z3877⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z6265 u75 75) u105 105),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z2025 u99 99),(R (R Z7353 u75 75) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3105,Z4959⟩⟩,⟨⟨⟨Z277,Z5269,Z277,Z277⟩,⟨Z1380,(R Z6764 u75 75),Z1380,Z1380⟩,⟨(R u112 Z2273 112),(R (R (R Z7616 u83 83) u105 105) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3462⟩,⟨⟨(R Z508 u73 73),Z5499,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1575 32),(R Z6950 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R (R Z7748 u105 105) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3721⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5819,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1870 u116 116),(R Z7158 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2840,Z4745⟩,⟨⟨Z1128,(R Z6359 u89 89),Z1128,Z1128⟩,⟨(R u112 Z2067 112),(R (R Z7378 u75 75) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3181,Z5036⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5353,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),(R (R Z6830 u89 89) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,Z7662,Z2315,Z2315⟩,Z3515⟩,⟨⟨(R Z616 u75 75),Z5574,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1638 32),(R Z6994 u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2477 112),(R (R Z7794 u99 99) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3771⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6044,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1932,(R (R Z7258 u99 99) u105 105),Z1932,Z1932⟩,(R u49 Z2911 49),Z4807⟩,⟨⟨(R u119 Z1178 119),(R Z6460 u99 99),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z2104 u33 33),Z7429,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3236 u55 55),Z5086⟩⟩⟩,⟨⟨⟨⟨Z175,Z5167,Z175,Z175⟩,⟨(R u96 Z1241 96),(R (R Z6576 u99 99) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,Z7482,Z2189,Z2189⟩,Z3337⟩,⟨⟨Z382,Z5418,Z382,Z382⟩,⟨Z1512,(R Z6873 u116 116),Z1512,Z1512⟩,⟨(R u48 Z2361 48),(R (R (R Z7699 u89 89) u99 99) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3620⟩,⟨⟨Z676,Z5697,Z676,Z676⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7073 u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2699 49),(R Z7836 u116 116),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3859⟩,⟨⟨Z1046,(R Z6189 u89 89),Z1046,Z1046⟩,⟨Z1972,(R Z7338 u75 75),Z1972,Z1972⟩,Z3006,Z4921⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5211,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R Z6664 u116 116),Z1350,Z1350⟩,⟨Z2242,(R Z7549 u105 105),Z2242,Z2242⟩,Z3433⟩,⟨⟨(R u9 Z460 9),Z5459,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1547 96),(R (R Z6921 u75 75) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R (R Z7718 u89 89) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3660⟩,⟨⟨Z743,Z5777,Z743,Z743⟩,⟨Z1826,(R (R Z7126 u89 89) u123 123),Z1826,Z1826⟩,(R (R Z2783 u114 114) u117 117),Z3881⟩,⟨⟨Z1100,(R Z6284 u75 75),Z1100,Z1100⟩,⟨(R u48 Z2038 48),(R Z7361 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3121,Z4994⟩⟩,⟨⟨⟨Z289,Z5277,Z289,Z289⟩,⟨(R (R (R (R Z1410 u75 75) u83 83) u89 89) u123 123),(R (R Z6772 u75 75) u105 105),(R (R (R (R Z1410 u75 75) u83 83) u89 89) u123 123),(R (R (R (R Z1410 u75 75) u83 83) u89 89) u123 123)⟩,⟨(R u112 Z2280 112),(R Z7635 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3467⟩,⟨⟨Z519,Z5529,Z519,Z519⟩,⟨(R u32 Z1582 32),(R Z6973 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),(R Z7758 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3741⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5839,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7170 u123 123),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2866,Z4761⟩,⟨⟨Z1137,Z6398,Z1137,Z1137⟩,⟨(R u112 Z2074 112),(R (R Z7383 u75 75) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3191,Z5045⟩⟩,⟨⟨⟨Z333,Z5362,Z333,Z333⟩,⟨(R u96 Z1452 96),(R Z6834 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2335,(R Z7670 u105 105),Z2335,Z2335⟩,Z3524⟩,⟨⟨Z622,Z5597,Z622,Z622⟩,⟨(R u96 Z1644 96),(R Z7004 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R Z7800 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3794⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6068 u99 99),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R (R Z7300 u75 75) u105 105),Z1943,Z1943⟩,Z2958,Z4816⟩,⟨⟨(R u119 Z1190 119),Z6476,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2146,(R (R Z7437 u89 89) u105 105),Z2146,Z2146⟩,Z3264,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z5147,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1206 32),(R (R Z6506 u89 89) u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2162,(R Z7443 u89 89),Z2162,Z2162⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z350,Z5380,Z350,Z350⟩,⟨Z1483,(R (R Z6849 u99 99) u105 105),Z1483,Z1483⟩,⟨(R Z2343 u105 105),(R Z7685 u123 123),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3566⟩,⟨⟨(R u9 Z631 9),Z5668,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1651 96),(R Z7021 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2645,Z7811,Z2645,Z2645⟩,Z3823⟩,⟨⟨Z993,Z6100,Z993,Z993⟩,⟨Z1955,(R (R Z7318 u75 75) u123 123),Z1955,Z1955⟩,(R Z2970 u50 50),Z4862⟩⟩,⟨⟨⟨Z186,Z5177,Z186,Z186⟩,⟨Z1255,(R Z6608 u116 116),Z1255,Z1255⟩,⟨Z2203,(R Z7503 u99 99),Z2203,Z2203⟩,Z3372⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5434,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1518 u89 89),(R Z6890 u89 89),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7705 u89 89) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3641⟩,⟨⟨Z702,Z5707,Z702,Z702⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7100 u83 83) u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2749,Z3866⟩,⟨⟨Z1070,(R Z6236 u75 75),Z1070,Z1070⟩,⟨Z1990,(R (R Z7345 u75 75) u89 89),Z1990,Z1990⟩,Z3054,Z4935⟩⟩,⟨⟨⟨Z247,Z5242,Z247,Z247⟩,⟨Z1359,Z6688,Z1359,Z1359⟩,⟨(R u48 Z2253 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3451⟩,⟨⟨Z478,Z5470,Z478,Z478⟩,⟨(R u96 Z1558 96),(R (R Z6930 u75 75) u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2409 48),(R (R Z7725 u89 89) u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3675⟩,⟨⟨Z765,Z5807,Z765,Z765⟩,⟨Z1843,(R (R Z7139 u99 99) u116 116),Z1843,Z1843⟩,(R u119 Z2822 119),Z3886⟩,⟨⟨Z1114,Z6319,Z1114,Z1114⟩,⟨(R u48 Z2047 48),(R (R Z7369 u75 75) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3153 u117 117) u121 121),Z5015⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5306,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1425 32),(R Z6782 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R (R Z7641 u89 89) u123 123),Z2295,Z2295⟩,Z3498⟩,⟨⟨Z567,Z5540,Z567,Z567⟩,⟨(R u96 Z1603 96),(R Z6984 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2461 48),(R Z7775 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3761⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5862,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7181 u75 75) u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u49 Z2898 49),Z4789⟩,⟨⟨Z1145,(R (R Z6422 u83 83) u105 105),Z1145,Z1145⟩,⟨Z2089,(R (R Z7395 u75 75) u123 123),Z2089,Z2089⟩,Z3205,Z5061⟩⟩⟩,⟨⟨⟨⟨Z158,Z5153,Z158,Z158⟩,⟨(R u32 Z1218 32),(R (R Z6512 u89 89) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2180,Z7452,Z2180,Z2180⟩,Z3320⟩,⟨⟨Z354,Z5393,Z354,Z354⟩,⟨Z1489,Z6858,Z1489,Z1489⟩,⟨(R Z2347 u105 105),(R (R Z7691 u89 89) u116 116),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3613⟩,⟨⟨Z659,Z5679,Z659,Z659⟩,⟨(R u96 Z1657 96),(R Z7053 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7821 u105 105) u116 116) u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3830⟩,⟨⟨Z1027,Z6112,Z1027,Z1027⟩,⟨Z1960,(R (R Z7329 u75 75) u83 83),Z1960,Z1960⟩,(R (R Z2993 u114 114) u121 121),Z4885⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5186,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u9 Z1266 9),(R (R Z6632 u105 105) u116 116),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2209,(R Z7524 u105 105),Z2209,Z2209⟩,Z3384⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5438,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1530 32),(R Z6895 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2386 112),(R (R Z7710 u89 89) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3647⟩,⟨⟨Z721,Z5760,Z721,Z721⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7118 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2757 u50 50),Z3874⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R Z6250 u75 75) u89 89),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u119 Z2017 119),(R (R Z7350 u75 75) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R (R Z3100 u116 116) u123 123),Z4944⟩⟩,⟨⟨⟨Z267,Z5256,Z267,Z267⟩,⟨Z1375,(R Z6737 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2260 48),(R (R (R Z7598 u83 83) u99 99) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3456⟩,⟨⟨Z504,Z5483,Z504,Z504⟩,⟨Z1572,(R Z6939 u105 105),Z1572,Z1572⟩,⟨(R u112 Z2429 112),(R (R Z7732 u89 89) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3710⟩,⟨⟨Z774,Z5815,Z774,Z774⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z7155 u105 105),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u119 (R u115 Z2832 115) 119),Z4741⟩,⟨⟨Z1125,Z6340,Z1125,Z1125⟩,⟨(R u112 Z2061 112),(R (R Z7375 u75 75) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3163,Z5029⟩⟩,⟨⟨⟨Z309,Z5325,Z309,Z309⟩,⟨(R u32 Z1432 32),(R Z6799 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R (R Z7653 u99 99) u105 105),Z2312,Z2312⟩,Z3505⟩,⟨⟨Z607,Z5547,Z607,Z607⟩,⟨(R u96 Z1608 96),(R Z6989 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7780 u99 99) u105 105) u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3765⟩,⟨⟨Z920,Z6020,Z920,Z920⟩,⟨Z1927,(R (R Z7242 u89 89) u116 116),Z1927,Z1927⟩,(R u49 Z2907 49),Z4800⟩,⟨⟨Z1159,(R Z6440 u83 83),Z1159,Z1159⟩,⟨(R u9 Z2096 9),(R Z7423 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3223,Z5080⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5163,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),(R Z6535 u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2184 u105 105),(R Z7460 u99 99),(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3331⟩,⟨⟨Z378,Z5404,Z378,Z378⟩,⟨Z1506,(R Z6866 u105 105),Z1506,Z1506⟩,⟨(R u48 Z2352 48),(R Z7696 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3617⟩,⟨⟨(R Z667 u73 73),Z5694,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7065 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u49 Z2687 49),(R (R Z7830 u105 105) u123 123),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3852⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z6160,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1969,(R (R Z7334 u75 75) u99 99),Z1969,Z1969⟩,(R (R Z2997 u114 114) u121 121),Z4909⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R (R Z6648 u105 105) u123 123),Z1330,Z1330⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R Z7538 u99 99),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,Z3394⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5448,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1534 32),(R Z6906 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,(R (R Z7715 u89 89) u105 105),Z2401,Z2401⟩,Z3654⟩,⟨⟨Z738,Z5770,Z738,Z738⟩,⟨Z1820,(R (R Z7122 u89 89) u116 116),Z1820,Z1820⟩,Z2780,Z3878⟩,⟨⟨Z1095,(R (R Z6266 u75 75) u105 105),Z1095,Z1095⟩,⟨Z2030,(R Z7354 u75 75),Z2030,Z2030⟩,Z3108,Z4960⟩⟩,⟨⟨⟨Z281,Z5270,Z281,Z281⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z6768 u75 75) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R Z7621 u83 83) u116 116) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3463⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5503,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1576 32),(R Z6952 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R Z7751 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3733⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5828,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R (R Z7161 u116 116) u123 123),Z1871,Z1871⟩,(R Z2861 u55 55),Z4749⟩,⟨⟨Z1131,Z6372,Z1131,Z1131⟩,⟨(R u112 Z2070 112),(R (R Z7380 u75 75) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3182,Z5038⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5357,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),(R Z6831 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,Z7666,Z2318,Z2318⟩,Z3517⟩,⟨⟨Z617,Z5576,Z617,Z617⟩,⟨(R u32 Z1640 32),(R Z7001 u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2478 112),(R (R Z7796 u99 99) u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3773⟩,⟨⟨Z941,(R Z6057 u89 89),Z941,Z941⟩,⟨Z1934,(R Z7282 u116 116),Z1934,Z1934⟩,(R u49 Z2913 49),Z4808⟩,⟨⟨(R u119 Z1184 119),(R Z6467 u105 105),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2136,(R Z7434 u89 89),Z2136,Z2136⟩,(R u119 Z3251 119),Z5089⟩⟩⟩,⟨⟨⟨⟨Z176,Z5168,Z176,Z176⟩,⟨(R u96 Z1242 96),(R Z6584 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2192,Z7487,Z2192,Z2192⟩,Z3339⟩,⟨⟨Z383,Z5423,Z383,Z383⟩,⟨(R Z1513 u89 89),Z6877,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2362 48),(R (R Z7700 u89 89) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3632⟩,⟨⟨Z692,Z5701,Z692,Z692⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7075 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2700 49),(R Z7841 u116 116),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3860⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6191 u89 89),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1974,(R (R Z7341 u75 75) u123 123),Z1974,Z1974⟩,Z3009,Z4923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5214,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1352,(R (R Z6668 u116 116) u123 123),Z1352,Z1352⟩,⟨(R u48 Z2243 48),(R (R Z7550 u105 105) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3434⟩,⟨⟨(R u9 Z465 9),Z5460,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1548 96),(R (R Z6923 u75 75) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),(R (R Z7720 u89 89) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3661⟩,⟨⟨Z747,Z5784,Z747,Z747⟩,⟨Z1828,(R Z7127 u89 89),Z1828,Z1828⟩,(R (R Z2785 u114 114) u117 117),Z3882⟩,⟨⟨Z1101,(R (R Z6288 u75 75) u123 123),Z1101,Z1101⟩,⟨(R u48 Z2039 48),(R (R (R Z7363 u75 75) u99 99) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3126,Z5000⟩⟩,⟨⟨⟨Z293,Z5280,Z293,Z293⟩,⟨(R (R (R (R Z1412 u75 75) u83 83) u89 89) u123 123),(R Z6774 u75 75),(R (R (R (R Z1412 u75 75) u83 83) u89 89) u123 123),(R (R (R (R Z1412 u75 75) u83 83) u89 89) u123 123)⟩,⟨(R u112 Z2281 112),(R (R Z7636 u89 89) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3488⟩,⟨⟨Z522,Z5531,Z522,Z522⟩,⟨(R u96 Z1599 96),(R Z6975 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2437 112),Z7760,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3756⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5841,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7173 u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u119 Z2869 119),Z4763⟩,⟨⟨Z1138,Z6400,Z1138,Z1138⟩,⟨(R u112 Z2076 112),(R (R Z7385 u75 75) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3193,Z5046⟩⟩,⟨⟨⟨Z334,Z5374,Z334,Z334⟩,⟨(R u96 Z1456 96),(R Z6836 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2336,(R (R Z7671 u105 105) u123 123),Z2336,Z2336⟩,Z3525⟩,⟨⟨(R u9 Z624 9),Z5603,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1645 96),(R Z7009 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R (R Z7801 u105 105) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3799⟩,⟨⟨Z989,Z6072,Z989,Z989⟩,⟨Z1946,(R (R Z7301 u75 75) u116 116),Z1946,Z1946⟩,Z2959,Z4843⟩,⟨⟨(R u119 Z1194 119),Z6484,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2150,(R (R Z7438 u89 89) u116 116),Z2150,Z2150⟩,(R u48 (R u32 Z3274 32) 48),Z5122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z5149,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1209 32),(R (R Z6507 u89 89) u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2177,(R Z7444 u99 99),Z2177,Z2177⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z351,Z5389,Z351,Z351⟩,⟨Z1484,(R Z6851 u99 99),Z1484,Z1484⟩,⟨(R Z2344 u105 105),(R (R Z7688 u89 89) u99 99),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3568⟩,⟨⟨Z634,Z5669,Z634,Z634⟩,⟨(R u96 Z1652 96),Z7030,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2646,(R Z7815 u123 123),Z2646,Z2646⟩,Z3827⟩,⟨⟨Z999,(R Z6108 u75 75),Z999,Z999⟩,⟨Z1956,(R (R (R Z7321 u75 75) u83 83) u89 89),Z1956,Z1956⟩,(R Z2971 u50 50),Z4864⟩⟩,⟨⟨⟨Z187,Z5179,Z187,Z187⟩,⟨(R u9 Z1257 9),Z6612,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2204,(R (R Z7515 u89 89) u105 105),Z2204,Z2204⟩,Z3375⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5435,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1519,(R Z6892 u99 99),Z1519,Z1519⟩,⟨(R u112 Z2377 112),(R (R Z7706 u89 89) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3642⟩,⟨⟨Z715,Z5717,Z715,Z715⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7107 u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2750,Z3868⟩,⟨⟨Z1071,(R (R Z6244 u75 75) u83 83),Z1071,Z1071⟩,⟨(R Z2002 u55 55),(R (R (R Z7346 u75 75) u89 89) u105 105),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3073,Z4936⟩⟩,⟨⟨⟨Z261,Z5248,Z261,Z261⟩,⟨Z1369,(R Z6712 u123 123),Z1369,Z1369⟩,⟨(R u48 Z2254 48),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3452⟩,⟨⟨Z497,Z5473,Z497,Z497⟩,⟨(R u96 Z1559 96),(R Z6935 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2410 48),(R Z7726 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3684⟩,⟨⟨(R Z771 u75 75),Z5809,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1844,(R Z7140 u99 99),Z1844,Z1844⟩,(R u119 Z2823 119),Z4733⟩,⟨⟨Z1121,Z6320,Z1121,Z1121⟩,⟨(R u48 Z2048 48),(R (R Z7370 u75 75) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3156 u117 117) u121 121),Z5017⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5314,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1426 32),Z6783,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2300,(R Z7642 u89 89),Z2300,Z2300⟩,Z3500⟩,⟨⟨Z588,Z5541,Z588,Z588⟩,⟨(R u96 Z1604 96),(R (R Z6985 u89 89) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z7776 u99 99) u105 105) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3762⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5930 u116 116),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7182 u75 75) u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u49 Z2901 49),Z4791⟩,⟨⟨Z1147,(R (R Z6424 u83 83) u105 105),Z1147,Z1147⟩,⟨(R u9 Z2090 9),(R Z7396 u75 75),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3207,Z5067⟩⟩⟩,⟨⟨⟨⟨Z159,Z5155,Z159,Z159⟩,⟨(R u32 Z1219 32),(R Z6516 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2181,(R Z7453 u99 99),Z2181,Z2181⟩,Z3322⟩,⟨⟨Z356,Z5395,Z356,Z356⟩,⟨Z1490,(R Z6861 u123 123),Z1490,Z1490⟩,⟨Z2348,(R Z7692 u89 89),Z2348,Z2348⟩,Z3614⟩,⟨⟨Z660,Z5681,Z660,Z660⟩,⟨(R u96 Z1658 96),(R (R Z7057 u75 75) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7822 u105 105) u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3831⟩,⟨⟨Z1029,(R Z6128 u89 89),Z1029,Z1029⟩,⟨Z1962,(R (R (R Z7330 u75 75) u83 83) u123 123),Z1962,Z1962⟩,(R (R Z2994 u114 114) u121 121),Z4892⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5188,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u9 Z1270 9),(R Z6636 u105 105),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2212,(R Z7531 u99 99),Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5439,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1531 32),Z6896,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),(R Z7711 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3649⟩,⟨⟨Z723,Z5761,Z723,Z723⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7119 u89 89) u99 99),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2759 u50 50),Z3875⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R (R Z6252 u75 75) u89 89),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z2018,(R (R (R Z7351 u75 75) u89 89) u123 123),Z2018,Z2018⟩,(R Z3101 u123 123),Z4946⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5257,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1376,(R Z6741 u105 105),Z1376,Z1376⟩,⟨(R u48 Z2261 48),(R (R (R Z7612 u83 83) u105 105) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3458⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5488,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6940 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R (R Z7734 u99 99) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3713⟩,⟨⟨(R Z775 u75 75),Z5816,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1866 u99 99),(R (R Z7156 u105 105) u123 123),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u119 Z2833 119),Z4743⟩,⟨⟨Z1126,Z6348,Z1126,Z1126⟩,⟨(R u112 Z2064 112),(R Z7376 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3179,Z5030⟩⟩,⟨⟨⟨Z310,Z5330,Z310,Z310⟩,⟨(R u96 Z1440 96),(R (R Z6811 u83 83) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,(R Z7655 u99 99),Z2313,Z2313⟩,Z3506⟩,⟨⟨(R Z612 u75 75),Z5566,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1624,(R (R Z6990 u89 89) u123 123),Z1624,Z1624⟩,⟨(R u112 Z2474 112),(R (R Z7781 u99 99) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3767⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6032,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1930,(R Z7243 u89 89),Z1930,Z1930⟩,(R u49 Z2908 49),Z4802⟩,⟨⟨Z1160,(R (R Z6444 u83 83) u123 123),Z1160,Z1160⟩,⟨(R u9 Z2099 9),Z7424,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3234,Z5081⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5164,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z6548 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2185 u105 105),(R (R Z7472 u105 105) u123 123),(R Z2185 u105 105),(R Z2185 u105 105)⟩,Z3333⟩,⟨⟨Z379,Z5406,Z379,Z379⟩,⟨Z1507,(R (R Z6867 u105 105) u123 123),Z1507,Z1507⟩,⟨(R u48 Z2359 48),(R (R Z7697 u89 89) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3618⟩,⟨⟨(R Z669 u73 73),Z5695,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7067 u75 75),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u49 Z2688 49),(R Z7831 u105 105),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z6168,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1970,(R (R Z7336 u75 75) u105 105),Z1970,Z1970⟩,(R Z2998 u114 114),Z4914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5208,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1333,(R Z6652 u105 105),Z1333,Z1333⟩,⟨(R (R (R (R Z2239 u75 75) u99 99) u105 105) u123 123),(R Z7539 u105 105),(R (R (R (R Z2239 u75 75) u99 99) u105 105) u123 123),(R (R (R (R Z2239 u75 75) u99 99) u105 105) u123 123)⟩,Z3395⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5453,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1535 32),(R Z6910 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7716 u89 89) u105 105) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3656⟩,⟨⟨Z739,Z5772,Z739,Z739⟩,⟨Z1821,(R Z7123 u89 89),Z1821,Z1821⟩,(R (R Z2781 u114 114) u117 117),Z3879⟩,⟨⟨Z1096,(R (R Z6268 u75 75) u105 105),Z1096,Z1096⟩,⟨(R u48 Z2032 48),(R (R Z7355 u75 75) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3109,Z4971⟩⟩,⟨⟨⟨Z282,Z5271,Z282,Z282⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z6769 u75 75),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R u112 Z2275 112),(R Z7633 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3464⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5521,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1580 32),(R (R Z6964 u83 83) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2434 112),(R (R Z7752 u105 105) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3735⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5830,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,(R Z7162 u116 116),Z1873,Z1873⟩,(R Z2864 u55 55),Z4752⟩,⟨⟨Z1133,(R Z6380 u116 116),Z1133,Z1133⟩,⟨(R u112 Z2071 112),(R (R (R Z7381 u75 75) u105 105) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3184,Z5040⟩⟩,⟨⟨⟨Z328,Z5359,Z328,Z328⟩,⟨(R u96 Z1450 96),(R (R Z6832 u89 89) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2319,(R (R Z7667 u105 105) u116 116),Z2319,Z2319⟩,Z3519⟩,⟨⟨Z618,Z5582,Z618,Z618⟩,⟨(R u32 Z1642 32),(R (R Z7002 u99 99) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R (R Z7797 u105 105) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3774⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6059 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1941,(R (R Z7296 u75 75) u89 89),Z1941,Z1941⟩,Z2946,Z4809⟩,⟨⟨Z1188,(R Z6468 u105 105),Z1188,Z1188⟩,⟨Z2144,(R (R Z7435 u89 89) u99 99),Z2144,Z2144⟩,(R u119 Z3252 119),Z5096⟩⟩⟩,⟨⟨⟨⟨Z177,Z5172,Z177,Z177⟩,⟨(R u96 Z1244 96),(R (R Z6596 u99 99) u123 123),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2197,(R Z7488 u123 123),Z2197,Z2197⟩,Z3351⟩,⟨⟨Z403,Z5431,Z403,Z403⟩,⟨(R Z1514 u89 89),(R Z6881 u123 123),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z7702 u89 89) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3633⟩,⟨⟨Z694,Z5702,Z694,Z694⟩,⟨Z1749,(R Z7076 u116 116),Z1749,Z1749⟩,⟨Z2734,(R (R Z7842 u116 116) u123 123),Z2734,Z2734⟩,Z3861⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6212 u116 116),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1976,(R Z7342 u75 75),Z1976,Z1976⟩,Z3018,Z4927⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5217,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1353,(R Z6672 u116 116),Z1353,Z1353⟩,⟨(R u48 Z2247 48),(R Z7551 u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3436⟩,⟨⟨(R u9 Z469 9),Z5467,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1549 96),(R (R Z6925 u75 75) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7721 u89 89) u116 116) u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3663⟩,⟨⟨Z748,Z5791,Z748,Z748⟩,⟨Z1834,(R Z7128 u99 99),Z1834,Z1834⟩,(R u119 (R u115 Z2818 115) 119),Z3883⟩,⟨⟨Z1102,Z6296,Z1102,Z1102⟩,⟨(R u48 Z2041 48),(R (R (R Z7364 u75 75) u99 99) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3130,Z5001⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5284,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1418 32),(R Z6776 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2285 112),(R (R Z7637 u89 89) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3489⟩,⟨⟨(R u9 Z528 9),Z5533,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1600 96),Z6977,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2453,(R (R Z7769 u99 99) u105 105),Z2453,Z2453⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5842,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7175 u75 75) u83 83),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u119 Z2870 119),Z4768⟩,⟨⟨Z1139,(R (R Z6408 u83 83) u89 89),Z1139,Z1139⟩,⟨Z2084,(R (R (R Z7386 u75 75) u116 116) u123 123),Z2084,Z2084⟩,Z3194,Z5052⟩⟩,⟨⟨⟨Z335,Z5375,Z335,Z335⟩,⟨(R u96 Z1457 96),(R (R Z6837 u89 89) u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2337,(R Z7672 u105 105),Z2337,Z2337⟩,Z3528⟩,⟨⟨(R u9 Z625 9),Z5624,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1647 96),(R (R Z7016 u105 105) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),(R Z7802 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3800⟩,⟨⟨Z990,Z6084,Z990,Z990⟩,⟨Z1950,(R Z7306 u75 75),Z1950,Z1950⟩,Z2962,Z4848⟩,⟨⟨(R Z1195 u83 83),(R Z6488 u123 123),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2153,(R Z7439 u89 89),Z2153,Z2153⟩,(R u48 (R u32 Z3280 32) 48),Z5131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z139 u75 75) u83 83) u99 99),Z5150,(R (R (R Z139 u75 75) u83 83) u99 99),(R (R (R Z139 u75 75) u83 83) u99 99)⟩,⟨(R u32 Z1210 32),(R (R Z6509 u89 89) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2178,(R Z7446 u105 105),Z2178,Z2178⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z352,Z5390,Z352,Z352⟩,⟨Z1485,(R Z6856 u105 105),Z1485,Z1485⟩,⟨Z2345,(R Z7689 u89 89),Z2345,Z2345⟩,Z3589⟩,⟨⟨(R u9 Z637 9),Z5671,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1654 96),(R Z7037 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,(R (R Z7818 u105 105) u116 116),Z2647,Z2647⟩,Z3828⟩,⟨⟨Z1005,Z6109,Z1005,Z1005⟩,⟨Z1957,(R (R (R Z7325 u75 75) u83 83) u105 105),Z1957,Z1957⟩,Z2984,Z4871⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5181,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u9 Z1260 9),(R Z6624 u123 123),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2205,(R Z7517 u89 89),Z2205,Z2205⟩,Z3378⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5436,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1520 32),Z6893,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R Z7707 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3644⟩,⟨⟨Z719,Z5724,Z719,Z719⟩,⟨Z1770,Z7113,Z1770,Z1770⟩,Z2754,Z3869⟩,⟨⟨Z1082,(R Z6245 u75 75),Z1082,Z1082⟩,⟨(R u119 Z2006 119),(R (R (R Z7347 u75 75) u89 89) u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3077,Z4938⟩⟩,⟨⟨⟨Z262,Z5250,Z262,Z262⟩,⟨Z1371,(R Z6715 u75 75),Z1371,Z1371⟩,⟨(R u48 Z2255 48),(R (R (R Z7581 u83 83) u89 89) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3454⟩,⟨⟨Z498,Z5476,Z498,Z498⟩,⟨(R u96 Z1560 96),Z6936,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R (R Z7730 u89 89) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3704⟩,⟨⟨(R Z772 u75 75),Z5810,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1857,(R Z7146 u116 116),Z1857,Z1857⟩,(R u119 (R u115 Z2830 115) 119),Z4734⟩,⟨⟨Z1122,(R Z6328 u116 116),Z1122,Z1122⟩,⟨(R u48 Z2050 48),(R (R Z7371 u75 75) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3157 u117 117) u121 121),Z5019⟩⟩,⟨⟨⟨Z300,Z5316,Z300,Z300⟩,⟨(R u32 Z1430 32),(R Z6784 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2306,(R Z7645 u105 105),Z2306,Z2306⟩,Z3501⟩,⟨⟨Z590,Z5543,Z590,Z590⟩,⟨(R u96 Z1605 96),(R (R Z6986 u89 89) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2471 48),(R (R Z7777 u99 99) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5934,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7240 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u49 Z2902 49),Z4793⟩,⟨⟨Z1148,(R (R Z6428 u83 83) u116 116),Z1148,Z1148⟩,⟨(R u9 Z2093 9),(R (R Z7397 u75 75) u123 123),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3208,Z5072⟩⟩⟩,⟨⟨⟨⟨Z160,Z5157,Z160,Z160⟩,⟨(R u32 Z1221 32),(R (R Z6528 u89 89) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2182,(R (R Z7454 u99 99) u105 105),Z2182,Z2182⟩,Z3326⟩,⟨⟨Z357,Z5397,Z357,Z357⟩,⟨Z1500,(R (R Z6863 u105 105) u116 116),Z1500,Z1500⟩,⟨(R u48 Z2349 48),(R Z7694 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3615⟩,⟨⟨(R Z665 u73 73),Z5687,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1712,(R (R Z7061 u75 75) u105 105),Z1712,Z1712⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7825 u105 105) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3842⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6140,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1963,(R (R Z7332 u75 75) u89 89),Z1963,Z1963⟩,(R Z2995 u121 121),Z4899⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z6645 u105 105) u123 123),Z1307,Z1307⟩,⟨Z2214,(R (R Z7532 u99 99) u105 105),Z2214,Z2214⟩,Z3388⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5440,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1532 32),(R Z6899 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7712 u89 89) u105 105) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3651⟩,⟨⟨Z724,Z5764,Z724,Z724⟩,⟨Z1818,(R Z7120 u89 89),Z1818,Z1818⟩,Z2774,Z3876⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R Z6260 u75 75) u99 99),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u119 Z2019 119),(R (R Z7352 u75 75) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R (R Z3103 u116 116) u123 123),Z4953⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5267,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1378,(R Z6748 u75 75),Z1378,Z1378⟩,⟨(R u112 Z2269 112),(R (R Z7615 u83 83) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5497,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1574 32),Z6945,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R (R Z7735 u99 99) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3719⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5817,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7157 u105 105),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u119 (R Z2837 u117 117) 119),Z4744⟩,⟨⟨Z1127,(R Z6357 u89 89),Z1127,Z1127⟩,⟨(R u112 Z2065 112),(R (R (R Z7377 u75 75) u105 105) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3180,Z5032⟩⟩,⟨⟨⟨Z320,Z5338,Z320,Z320⟩,⟨(R u96 Z1444 96),(R Z6818 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,(R Z7660 u105 105),Z2314,Z2314⟩,Z3512⟩,⟨⟨(R Z614 u75 75),Z5573,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1636 32),(R Z6991 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2475 112),(R Z7790 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3769⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6035,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1931,(R Z7255 u123 123),Z1931,Z1931⟩,(R u49 Z2910 49),Z4803⟩,⟨⟨Z1177,(R Z6449 u89 89),Z1177,Z1177⟩,⟨(R u9 Z2102 9),(R Z7427 u105 105),(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R Z3235 u55 55),Z5082⟩⟩⟩,⟨⟨⟨⟨Z174,Z5166,Z174,Z174⟩,⟨(R u96 Z1238 96),Z6552,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2188,(R Z7473 u105 105),Z2188,Z2188⟩,Z3335⟩,⟨⟨Z380,Z5413,Z380,Z380⟩,⟨Z1508,(R Z6868 u105 105),Z1508,Z1508⟩,⟨(R u48 Z2360 48),(R (R (R Z7698 u89 89) u99 99) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3619⟩,⟨⟨Z671,Z5696,Z671,Z671⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7071 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2698 49),(R (R Z7832 u105 105) u123 123),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3855⟩,⟨⟨(R Z1041 u116 116),Z6175,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1971,(R (R Z7337 u75 75) u116 116),Z1971,Z1971⟩,Z3005,Z4915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5209,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1347,(R Z6656 u116 116),Z1347,Z1347⟩,⟨(R (R (R (R Z2241 u75 75) u99 99) u105 105) u123 123),(R (R Z7546 u105 105) u116 116),(R (R (R (R Z2241 u75 75) u99 99) u105 105) u123 123),(R (R (R (R Z2241 u75 75) u99 99) u105 105) u123 123)⟩,Z3397⟩,⟨⟨Z459,Z5454,Z459,Z459⟩,⟨(R u96 Z1546 96),Z6916,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R (R Z7717 u89 89) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3658⟩,⟨⟨Z741,Z5775,Z741,Z741⟩,⟨Z1822,(R Z7125 u89 89),Z1822,Z1822⟩,(R (R Z2782 u114 114) u117 117),Z3880⟩,⟨⟨Z1099,(R Z6276 u75 75),Z1099,Z1099⟩,⟨(R u48 Z2035 48),(R (R Z7360 u75 75) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3115,Z4992⟩⟩,⟨⟨⟨Z287,Z5273,Z287,Z287⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R Z6770 u75 75) u99 99),(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨(R u112 Z2279 112),(R (R Z7634 u89 89) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3465⟩,⟨⟨Z518,Z5526,Z518,Z518⟩,⟨(R u32 Z1581 32),(R Z6971 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2435 112),(R Z7753 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3739⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5833,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1874,Z7166,Z1874,Z1874⟩,(R Z2865 u55 55),Z4758⟩,⟨⟨Z1134,Z6384,Z1134,Z1134⟩,⟨(R u112 Z2073 112),(R (R Z7382 u75 75) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3189,Z5043⟩⟩,⟨⟨⟨Z331,Z5360,Z331,Z331⟩,⟨(R u96 Z1451 96),(R (R Z6833 u89 89) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2329,(R Z7668 u105 105),Z2329,Z2329⟩,Z3521⟩,⟨⟨Z621,Z5585,Z621,Z621⟩,⟨(R u96 Z1643 96),(R (R Z7003 u99 99) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R Z7798 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3793⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6063,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1942,(R Z7297 u75 75),Z1942,Z1942⟩,Z2947,Z4810⟩,⟨⟨(R u119 Z1189 119),(R Z6472 u116 116),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2145,(R Z7436 u89 89),Z2145,Z2145⟩,(R Z3260 u123 123),Z5109⟩⟩⟩,⟨⟨⟨⟨Z184,Z5174,Z184,Z184⟩,⟨(R u96 Z1245 96),(R Z6600 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2199,(R (R Z7490 u83 83) u89 89),Z2199,Z2199⟩,Z3352⟩,⟨⟨Z404,Z5432,Z404,Z404⟩,⟨Z1516,Z6882,Z1516,Z1516⟩,⟨(R u48 Z2364 48),(R (R (R Z7703 u89 89) u99 99) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3635⟩,⟨⟨Z695,Z5704,Z695,Z695⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7080 u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2737,Z7847,Z2737,Z2737⟩,Z3862⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6216,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1977,(R (R Z7343 u75 75) u89 89),Z1977,Z1977⟩,(R Z3023 u51 51),Z4929⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5225,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1354 u89 89),Z6680,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2248 48),(R Z7554 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3437⟩,⟨⟨Z471,Z5468,Z471,Z471⟩,⟨(R u96 Z1556 96),(R (R Z6926 u75 75) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2407 48),(R (R Z7722 u89 89) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3665⟩,⟨⟨Z749,Z5800,Z749,Z749⟩,⟨Z1839,(R Z7130 u105 105),Z1839,Z1839⟩,(R u119 (R u115 Z2819 115) 119),Z3884⟩,⟨⟨Z1104,(R Z6308 u89 89),Z1104,Z1104⟩,⟨(R u48 Z2044 48),(R (R Z7365 u75 75) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3134,Z5013⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5292,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1419 32),(R (R Z6777 u75 75) u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),(R Z7638 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3495⟩,⟨⟨Z531,Z5537,Z531,Z531⟩,⟨(R u96 Z1601 96),Z6981,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2456 48),(R Z7771 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3759⟩,⟨⟨Z883,Z5848,Z883,Z883⟩,⟨Z1899,(R (R Z7177 u75 75) u89 89),Z1899,Z1899⟩,(R Z2892 u116 116),Z4774⟩,⟨⟨Z1140,(R (R Z6416 u83 83) u99 99),Z1140,Z1140⟩,⟨Z2086,(R (R Z7387 u75 75) u116 116),Z2086,Z2086⟩,Z3202,Z5058⟩⟩,⟨⟨⟨Z336,Z5376,Z336,Z336⟩,⟨(R u96 Z1458 96),(R Z6838 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,(R (R Z7676 u116 116) u123 123),Z2341,Z2341⟩,Z3563⟩,⟨⟨Z628,Z5657,Z628,Z628⟩,⟨(R u96 Z1648 96),(R Z7017 u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2499 49),(R Z7803 u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3810⟩,⟨⟨Z991,Z6092,Z991,Z991⟩,⟨Z1951,(R (R Z7309 u75 75) u89 89),Z1951,Z1951⟩,Z2965,Z4860⟩,⟨⟨Z1201,(R Z6503 u89 89),Z1201,Z1201⟩,⟨Z2158,(R Z7441 u89 89),Z2158,Z2158⟩,(R u48 (R u32 Z3283 32) 48),Z5132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20878 ok20878)
