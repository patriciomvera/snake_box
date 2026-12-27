import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33198 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 97865930522636) (lf 90117)) (node (lf 95119232770189) (lf 6641611576436974796824) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175256455500821782538) (lf 6715425585324827770924) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16846250155) (lf 1157560353292206088) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828892453732493) (lf 3211639) (lf 9224110709665224228886) (lf 918828892453732493)) (node (lf 133602945179827) (lf 7895963154052764991516) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948557) (lf 7527172397661583638574) (lf 16174948557) (lf 16174948557)) (node (lf 2056435) (lf 90166933094433) (lf 2056435) (lf 2056435))) (node (node (lf 14429659287) (lf 7600770206279531741200) (lf 8707773020082839044132) (lf 14429659287)) (node (lf 8120639541) (lf 7379472335485979164702) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 7896107283534492270646) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134042) (lf 14094180434) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3020234789) (lf 7896134284241535614992) (lf 129755660517446) (lf 3020234789)) (node (lf 12819325111) (lf 9150395800859894513704) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 9150566955237920948296) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 6051198663690790535176) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541129293829) (lf 3457353) (lf 9076473705580984451092) (lf 22541129293829)) (node (lf 8707709974640019669132) (lf 7600869289869380583448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285802504204) (lf 7600896322462261133356) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 130307900154029) (lf 141296640262156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288473609) (lf 3391869) (lf 137449020801046) (lf 3288473609)) (node (lf 11363464596172608667668) (lf 7600842270470639566876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 133055538446547) (lf 9371873826633658515502) (lf 133055538446547) (lf 133055538446547)) (node (lf 138555110080724) (lf 141300532297766) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 119307280490633) (lf 9371702673355143708688) (lf 97863514603558) (lf 119307280490633)) (node (lf 67624059232307) (lf 9150404802561591132190) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398278219) (lf 9150548930943806783542) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 17248993398) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1384489) (lf 7895909108658213191704) (lf 15972810856) (lf 1384489)) (node (lf 96718788214909369626001440) (lf 8043618178033072422952) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 9150548944137946316878) (lf 1056857) (lf 1056857)) (node (lf 3424537) (lf 738665112659066888) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 7748398204264028389396) (lf 92919001391241)) (node (lf 1071961176731410602) (lf 7896107267041817853976) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 5302214727) (lf 8043708252224643252268) (lf 5302214727) (lf 5302214727)) (node (lf 1648379043718479918) (lf 88520618999828) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 29139004497941) (lf 6641512492847125954576) (lf 945846087204519972) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 7822257242551085383708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641470535) (lf 7600896326860307644468) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775440055) (lf 17248370730) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1286173) (lf 7600842263873569800208) (lf 97867943788586) (lf 1286173)) (node (lf 16845856947) (lf 9371909846634584522782) (lf 16845856947) (lf 16845856947)) (node (lf 138003407855819) (lf 7600977394952135344186) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881518900173848766) (lf 1157554860163170378) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 828759099802157192) (lf 7895918115857467949080) (lf 1071967769371410506) (lf 828759099802157192)) (node (lf 9445588753034933305504) (lf 9371864816135868874792) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 9150666042126304673878) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 8707754990291166740488) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217707533) (lf 3506533) (lf 7748524305053594992660) (lf 42334217707533)) (node (lf 16174686383) (lf 6715326497336932417564) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770998051014) (lf 6863008546213539004462) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9372026984762365821102) (lf 1107974029086474262) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087519273109) (lf 6862891436130552741904) (lf 801730900605157412) (lf 954862087519273109)) (node (lf 135802102669463) (lf 8855401011470265925660) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 8043708256622689763380) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 17248436274) (lf 16712130777) (lf 16712130777))) (node (node (lf 10551960982613844549654) (lf 7896026197850478526480) (lf 108863597101106) (lf 10551960982613844549654)) (node (lf 12685107357) (lf 7527055300772736909352) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 9372026955618059157562) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 141304022384744) (lf 3293443) (lf 3293443))) (node (node (lf 1417261) (lf 8043537104443686584344) (lf 1417261) (lf 1417261)) (node (lf 1035945575865450695) (lf 9150566937645734903848) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584161865) (lf 738665108095639560) (lf 7584161865) (lf 7584161865)) (node (lf 3506477) (lf 82472767504396) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 872488965) (lf 3440961) (lf 9396092940) (lf 872488965)) (node (lf 130303739125901) (lf 7527055291976643887128) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416455883) (lf 7600869300864496861228) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194637) (lf 738667307118895116) (lf 7584194637) (lf 7584194637))) (node (node (lf 3154370571) (lf 3342711) (lf 7453250300183650320406) (lf 3154370571)) (node (lf 133053390684339) (lf 6420241642551826022428) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948497) (lf 8043681231726390607918) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 1157555957124677668) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 8855148803294062952464) (lf 1062939679261524004) (lf 118209782210711)) (node (lf 12416639157) (lf 7379481342685233922078) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 9371846809433940754486) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 1056872) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3557072901) (lf 9371927853336512643088) (lf 115462277578826) (lf 3557072901)) (node (lf 12819292335) (lf 7600878305864728363048) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 9372062992111659581512) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 7305577260705321746440) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3260747) (lf 6567779561946705330196) (lf 40134926016521)) (node (lf 3288719399) (lf 7527091320773662916632) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 7527172396562072010796) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 1107974028415385612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316510998665) (lf 3506557) (lf 9076743922658138800150) (lf 97316510998665)) (node (lf 103915996995749) (lf 9371729701549977747484) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544200349672429731860) (lf 9150548926545760272430) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 138555109834932) (lf 141301337702438) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 7969822190145161576596) (lf 6862963493724590800912) (lf 852006) (lf 7969822190145161576596)) (node (lf 11584834534455804051498) (lf 7822320294045380313118) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765696389844770185290) (lf 9371927874227233570870) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 115457138711704186634616894) (lf 1157536168196784198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241161) (lf 9297861658262689251352) (lf 135255768875116) (lf 57727112241161)) (node (lf 1564833) (lf 7527172394363048755240) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 9298140911126400680014) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 74773770321928) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652559497) (lf 3359067) (lf 7305712375291212873748) (lf 900812294652559497)) (node (lf 3288719405) (lf 9371864807339775852568) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 9371900847131911159852) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 801729254424723478) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 7526956208386795044880) (lf 6567806592340562624548) (lf 46732801155093)) (node (lf 34638307680295) (lf 9371846795140289593372) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 7600959377255090946100) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 945849391041364010) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958036) (lf 9371729694952907980816) (lf 111062083518506) (lf 10478164998020239958036)) (node (lf 4094124085) (lf 6641602578033813061672) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 8043708259921224646714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 1126010965704917025) (lf 1056889) (lf 1056889))) (node (node (lf 1342097980676988938) (lf 9297870665461944008728) (lf 1108015258624950376) (lf 1342097980676988938)) (node (lf 179226167279687) (lf 8855364989270316662824) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990887) (lf 9150666044325327929434) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 1071931485487693832) (lf 3326247) (lf 3326247)))) (node (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 1062930883168501780) (lf 80999653353768227677749252)) (node (lf 11879653521) (lf 7895918118056491204636) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 7822239238048180518958) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 90162503909409) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836387863) (lf 7822122127965194256400) (lf 108862657576996) (lf 47830836387863)) (node (lf 1107989974287311026) (lf 6346436652957855711262) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9076798002144061571270) (lf 9371900851529957670964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 141299190399026) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 7527109330774125920272) (lf 129754318340146) (lf 1318945)) (node (lf 12684992669) (lf 8043564134837543878696) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 8855365006862502707272) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 1157562559026380908) (lf 3416479) (lf 3416479))) (node (node (lf 33538124898317) (lf 9371702677753190219800) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259986953) (lf 9298275998224501112872) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 765700456466169864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 90169349013516) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 2483134469) (lf 3547567) (lf 137448349712396) (lf 2483134469)) (node (lf 103915460010125) (lf 8043564126041450856472) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491853515) (lf 9371756731943835041836) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129722466349) (lf 141296639721484) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1215997190170869770) (lf 3449251) (lf 7748434234160559046678) (lf 1215997190170869770)) (node (lf 33538661834773) (lf 7527046286976412385308) (lf 33538661834773) (lf 33538661834773)) (node (lf 1522263958689046546) (lf 7822338317239982850094) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 16309182643) (lf 141298653020198) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 6420223621556246741008) (lf 9224434976534976888868) (lf 13745439023113)) (node (lf 12416622761) (lf 9297942726354516951070) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 7896134305132256542774) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227553884) (lf 15838748780) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11544101029) (lf 5829873772398985314328) (lf 135253487173706) (lf 11544101029)) (node (lf 17114325167) (lf 8855256902879259574312) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 9371900864724097204300) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 675614717875765256) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205152083120300036) (lf 3457357) (lf 738671709728833556) (lf 9740205152083120300036)) (node (lf 4228243499) (lf 9371765728147973521432) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472298815690) (lf 9371846803936382615596) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413930401964) (lf 88520618459156) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1543675923) (lf 3441023) (lf 1125982378402840598) (lf 1543675923)) (node (lf 12148170917) (lf 7822230220953321111580) (lf 12148170917) (lf 12148170917)) (node (lf 14832804051) (lf 9372062977818008420398) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 130852689133606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14698143901) (lf 7822194185559232315408) (lf 16778215462) (lf 14698143901)) (node (lf 12685107371) (lf 9298059819944828796958) (lf 12685107371) (lf 12685107371)) (node (lf 14832853195) (lf 9298276005921082507318) (lf 14832853195) (lf 14832853195)) (node (lf 140204578889951) (lf 1157554859894734918) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 89464347826477860678565896) (lf 6420178589958019465240) (lf 137455463252086) (lf 89464347826477860678565896)) (node (lf 1548449) (lf 8043681228427855724584) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 9372026966613175435342) (lf 1826977) (lf 1826977)) (node (lf 3490077) (lf 97865662087176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 352267) (lf 3318163) (lf 108861583835156) (lf 352267)) (node (lf 3288702993) (lf 9150548914451132366872) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 9372062976718496792620) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 909815645481811990) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516339658901) (lf 8043465042451602014224) (lf 7748398213060121411620) (lf 99516339658901)) (node (lf 65424633258007) (lf 8043699236229295472668) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 9371846808334429126708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957968232630) (lf 1062942981353209898) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684861589) (lf 7600869285471334072336) (lf 130853293113386) (lf 12684861589)) (node (lf 4094074925) (lf 7600833269868454576168) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 9371873833230728282170) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 1157554860700041298) (lf 2105593) (lf 2105593))) (node (node (lf 129204361732267) (lf 6641584554839210524696) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893181639) (lf 7896161319033439420456) (lf 13893181639) (lf 13893181639)) (node (lf 860197) (lf 9372063014101892137072) (lf 860197) (lf 860197)) (node (lf 3195179) (lf 9076861008551869251592) (lf 3195179) (lf 3195179)))) (node (node (node (lf 95118293082253) (lf 3342703) (lf 6272631657866327261206) (lf 95118293082253)) (node (lf 32439284441139) (lf 6346436651858344083484) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 9371765740242601426990) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 11006148641) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447049751) (lf 9371648630159615164432) (lf 129753378816036) (lf 47832447049751)) (node (lf 1107989974220161174) (lf 6862945487022662680606) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061472918) (lf 9372026952319524274228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936701104186) (lf 1157560356110778418) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 270353) (lf 7600959357463881646096) (lf 7748524321546269409330) (lf 270353)) (node (lf 4228341815) (lf 9371729708147047514152) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 7896161336625625464904) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1157562559697469558) (lf 3547567) (lf 3547567))) (node (node (lf 90671650296583557193433100) (lf 6862963498122637312024) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118761216090310) (lf 6715398563727063498796) (lf 118761216090310) (lf 118761216090310)) (node (lf 16040960235) (lf 17248092168) (lf 16040960235) (lf 16040960235)) (node (lf 3506485) (lf 9224110704167666089996) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1630359) (lf 3260743) (lf 6272568606372032331796) (lf 1630359)) (node (lf 6936768500368374268044) (lf 6715425574329711493144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458688525) (lf 7822239236948668891180) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792233005) (lf 9396297740) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 3219847) (lf 10067181590) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 8043555121041219354652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089990970954121427) (lf 8043708253324154880046) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16980582613) (lf 1056806) (lf 16980582613) (lf 16980582613))) (node (node (lf 84122774184073) (lf 7600815242275805528080) (lf 909820588183601190) (lf 84122774184073)) (node (lf 16711622825) (lf 7822230222052832739358) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 9371873831031705026614) (lf 16711885001) (lf 16711885001)) (node (lf 16980599021) (lf 15972966510) (lf 16980599021) (lf 16980599021))) (node (node (lf 1324087980348211239) (lf 6641530511643681980440) (lf 130855977467986) (lf 1324087980348211239)) (node (lf 499745) (lf 7527109343968265453608) (lf 499745) (lf 499745)) (node (lf 778273) (lf 8043735292514105196622) (lf 778273) (lf 778273)) (node (lf 3293463) (lf 6567779555349635563528) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13490069641) (lf 3227987) (lf 9224110708565712601108) (lf 13490069641)) (node (lf 131404458746027) (lf 8855274908481676066840) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 8855355984270085161004) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 17248190484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570224147) (lf 5829855753602429288464) (lf 801730896981180452) (lf 5570224147)) (node (lf 12416622741) (lf 7822239228152575868956) (lf 12416622741) (lf 12416622741)) (node (lf 990910679573217428) (lf 7896026217641687826484) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1684415537855774774) (lf 141304022384678) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14631026844) (lf 6641611572038928285712) (lf 1071967769371164710) (lf 14631026844)) (node (lf 12819325099) (lf 7896161313535881281566) (lf 12819325099) (lf 12819325099)) (node (lf 14967070931) (lf 7896107285733515526202) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099734106334) (lf 1157562556476244038) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101166882300068) (lf 7379409281792660979736) (lf 9224317901636362715206) (lf 101166882300068)) (node (lf 2105529) (lf 7600977385056530694184) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 9371909876321398472788) (lf 1810593) (lf 1810593)) (node (lf 3490079) (lf 129751499767816) (lf 3490079) (lf 3490079)))) (node (node (node (lf 15944059559941) (lf 3473761) (lf 129752305074196) (lf 15944059559941)) (node (lf 7583703057) (lf 9372080980121890029592) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728646) (lf 7600869301964008489006) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140203773255855) (lf 141297311350806) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 98966516727957) (lf 6198808649475800924176) (lf 97867541135396) (lf 98966516727957)) (node (lf 93696104730989123407855638) (lf 9298086840443081441308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 8043699249423435006004) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 1157562554597195818) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615890572) (lf 9371756716550672252944) (lf 7748542331546732412970) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 9371720700947792756776) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9298122885732774887482) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 141303082745960) (lf 3219847) (lf 3219847))) (node (node (lf 1053944579064430763) (lf 7527028270378879615000) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 127008023109831) (lf 8855401018067335692328) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 141303753916449) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 6567707499954620760076) (lf 3326251) (lf 3326251)))) (node (node (node (lf 94568470151309) (lf 3457393) (lf 7748371183765775745046) (lf 94568470151309)) (node (lf 1378131176279400466) (lf 7379454319987958022172) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14027448521) (lf 8043618181331607306286) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 891802890870751265) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671562903) (lf 6641539514444890226704) (lf 7453376408669798318116) (lf 10671562903)) (node (lf 3825655833) (lf 7822176178857304195102) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 9297996782744185028662) (lf 5973401673) (lf 5973401673)) (node (lf 139105067032763) (lf 13288611910) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319057) (lf 7600977371862391160848) (lf 1125997771565629490) (lf 1319057)) (node (lf 4228309023) (lf 7600869298665473605672) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 9150548940839411433544) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 76974940848136) (lf 3293449) (lf 3293449))) (node (node (lf 97318390292645) (lf 7822194189957278826520) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211819656) (lf 7600842279266732589100) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846282987) (lf 74773770280968) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 909804095509151756) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 108861046964236) (lf 155653)) (node (lf 130303739125925) (lf 6715398552731947221016) (lf 130303739125925) (lf 130303739125925)) (node (lf 1486230763086635018) (lf 6862999537914772619308) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15772246187) (lf 725160913262510092) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154370577) (lf 3252619) (lf 10066640918) (lf 3154370577)) (node (lf 102266796671155) (lf 8043537106642709839900) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432081) (lf 7600959373956556062766) (lf 14027432081) (lf 14027432081)) (node (lf 1990867) (lf 141298250874916) (lf 1990867) (lf 1990867))) (node (node (lf 118209782161559) (lf 7822131135164449013776) (lf 8781559996377811468324) (lf 118209782161559)) (node (lf 3825541145) (lf 7527046288075924013086) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 8043681236124437119030) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134010) (lf 17248698450) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3557105701) (lf 8043708236831480463376) (lf 130855172161606) (lf 3557105701)) (node (lf 12819325103) (lf 9371756729744811786280) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 9298239987019668127816) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 666607514191822856) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133315338245) (lf 3490121) (lf 9224047658170929299476) (lf 40133315338245)) (node (lf 8707709976289488437388) (lf 7822230218754297856024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 7822257251347178405932) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 1062926485121409036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435957257) (lf 3416479) (lf 9076707893861119770646) (lf 5435957257)) (node (lf 101716973740197) (lf 7822203199355556839452) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 8043735274921919152174) (lf 1744981) (lf 1744981)) (node (lf 138555110080692) (lf 111061479538726) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 119309428007061) (lf 6420241635954756255760) (lf 13288128550) (lf 119309428007061)) (node (lf 34638576115755) (lf 9297978755151535980574) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626341195859) (lf 9298122883533751631926) (lf 67626341195859) (lf 67626341195859)) (node (lf 2089087) (lf 17249026170) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 8043483061248158040088) (lf 16509747304) (lf 22542605918217)) (node (lf 1564861) (lf 8855274917277769089064) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 9298122896727891165262) (lf 729121) (lf 729121)) (node (lf 3473689) (lf 8707601867903835865096) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 765693307493105684) (lf 110511187435657)) (node (lf 130854635831471) (lf 9150485864056349065240) (lf 130854635831471) (lf 130854635831471)) (node (lf 7449731147) (lf 9371873825534146887724) (lf 7449731147) (lf 7449731147)) (node (lf 1648386740299874350) (lf 88520752676886) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46731190542357) (lf 6715299469142098378768) (lf 1071946878649942052) (lf 46731190542357)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 7822257255745224917044) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775308983) (lf 891806195512819754) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537050976269) (lf 7822203192758487072784) (lf 7453286339975785627690) (lf 33537050976269)) (node (lf 16845856939) (lf 9372026940224896368670) (lf 16845856939) (lf 16845856939)) (node (lf 14698569931) (lf 7822338323837052616762) (lf 14698569931) (lf 14698569931)) (node (lf 2105473) (lf 1157555959674814538) (lf 2105473) (lf 2105473))) (node (node (lf 1400875) (lf 8043492068447412797464) (lf 1062964968028962898) (lf 1400875)) (node (lf 1630279) (lf 7822347321140702724136) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 9372026971011221946454) (lf 1712289) (lf 1712289)) (node (lf 3227943) (lf 945830695518486536) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42333143932933) (lf 3539301) (lf 891794097059708948) (lf 42333143932933)) (node (lf 11879686313) (lf 7379409283991684235292) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 7379517380278345973806) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 1157560354231730198) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 7379400270195359711248) (lf 8781451909986754379812) (lf 1237015)) (node (lf 135802505322675) (lf 9298122869240100470812) (lf 135802505322675) (lf 135802505322675)) (node (lf 118211661586583) (lf 9371873829932193398836) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 1157533967831318578) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819095703) (lf 9150404794865009737744) (lf 111062620389426) (lf 12819095703)) (node (lf 16980091067) (lf 7600842277067709333544) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 7822338331533634011208) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 1157555961956515948) (lf 3318163) (lf 3318163))) (node (node (lf 26941055131661) (lf 8855193843688383250456) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 9150666016837537234984) (lf 1646665) (lf 1646665)) (node (lf 7584161833) (lf 738665114336788488) (lf 7584161833) (lf 7584161833)) (node (lf 3195187) (lf 675616916899020812) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1409359877) (lf 3473729) (lf 129751768203276) (lf 1409359877)) (node (lf 97318390243469) (lf 7600842268271616311320) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 7822230229749414133804) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 738678858970333196) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301854219) (lf 3375481) (lf 765694407004733462) (lf 5301854219)) (node (lf 133053390700723) (lf 6641602571436743295004) (lf 133053390700723) (lf 133053390700723)) (node (lf 1728595) (lf 8855337970971087274030) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1125990077601628196) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 9150296708473952649232) (lf 1071946878650482724) (lf 14429905047)) (node (lf 12416639145) (lf 7600842271570151194654) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 7822338321638029361206) (lf 14564384981) (lf 14564384981)) (node (lf 9372076526007534436538) (lf 2105448) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10773132750418941878276) (lf 9372026932528314974224) (lf 13556842570) (lf 10773132750418941878276)) (node (lf 12819292319) (lf 7822239234749645635624) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 9372081006510169096264) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 666607518621007880) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 90169885884436) (lf 40134926082057)) (node (lf 34637770743847) (lf 7600878297068635340824) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 7600959372857044434988) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 725162013311025172) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 936845490254913676) (lf 3359103) (lf 1062931982680129558) (lf 936845490254913676)) (node (lf 103915996995733) (lf 7379508363183486566428) (lf 103915996995733) (lf 103915996995733)) (node (lf 1531274456747122708) (lf 9371909855430677545006) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2023543) (lf 6979633185) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576584) (lf 7379472327789397770256) (lf 15838576678) (lf 7969822190145161576584)) (node (lf 11585104751533025091634) (lf 7896107270340352737310) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510733439179) (lf 9150666024534118629430) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186097745982) (lf 1157540566243360838) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727112224777) (lf 9371648634557661675544) (lf 137454792163436) (lf 57727112224777)) (node (lf 2105535) (lf 7600959370658021179432) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 9371927887421373104206) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 93467615510536) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106507) (lf 3391835) (lf 7453286327881157722132) (lf 106507)) (node (lf 3288719401) (lf 7896134288639582126104) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 9371909854331165917228) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 1157522970835828758) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 7600743184681767469072) (lf 93469494558756) (lf 46732801187861)) (node (lf 34638307680279) (lf 7600977378459460927516) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003799) (lf 7822320306140008218676) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805189939383) (lf 1157540564364312618) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020239958028) (lf 6715425569931664982032) (lf 115460130095146) (lf 10478164998020239958028)) (node (lf 4094124077) (lf 6715389554328785485864) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 8855364999165921312826) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 1157562556744679498) (lf 1056881) (lf 1056881))) (node (node (lf 1342104577746755594) (lf 9371657641756916432920) (lf 1126035154961088616) (lf 1342104577746755594)) (node (lf 179226167328839) (lf 9150512894450206359592) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990891) (lf 9298239996915272777818) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 1107960283043528712) (lf 3424553) (lf 3424553)))) (node (node (node (lf 81000833945388945089052676) (lf 3260783) (lf 1107966880113295380) (lf 81000833945388945089052676)) (node (lf 16174686377) (lf 8855148809891132719132) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 7896026214343152943150) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 90168610832420) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47832447000599) (lf 7895909104260166680592) (lf 111061680865316) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 6420223629252828135454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 8043744285419708792884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979451) (lf 1157554858552557618) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 7600896307069098344464) (lf 130853829984306) (lf 270367)) (node (lf 16980091053) (lf 8855220874082240544808) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 9150512912042392404040) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 1157560360137310318) (lf 3449251) (lf 3449251))) (node (node (lf 59926403964941) (lf 6420241640352802766872) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101460473106039095304) (lf 9372062974519473537064) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528037642281) (lf 9127075848) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 7453223273088327909388) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 2483200005) (lf 3162439) (lf 7748542315054057996300) (lf 2483200005)) (node (lf 130304812884133) (lf 8855220865286147522584) (lf 130304812884133) (lf 130304812884133)) (node (lf 128657491869899) (lf 7379517379178834346028) (lf 128657491869899) (lf 128657491869899)) (node (lf 8389501005) (lf 765700456734605324) (lf 8389501005) (lf 8389501005))) (node (node (lf 1216014782356914186) (lf 3473785) (lf 108861718052886) (lf 1216014782356914186)) (node (lf 29140480991253) (lf 7600833263271384809500) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157712302098) (lf 9371864819434403758126) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 16980582643) (lf 141299189956646) (lf 16980582643) (lf 16980582643))) (node (node (lf 84628054252200188107210772) (lf 6641584550441164013584) (lf 9076870031144286797860) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 9371729702649489375262) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 8855364996966898057270) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227422780) (lf 17248911468) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12080971941) (lf 6198808653873847435288) (lf 137452510462026) (lf 12080971941)) (node (lf 17114325151) (lf 9150404808059149271080) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 9372026965513663807564) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 8707538817509052563464) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152083657170948) (lf 3490125) (lf 8707601874500905631764) (lf 9740205152083657170948)) (node (lf 7449468971) (lf 7379535382582227583000) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769868) (lf 7600977387255553949740) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135039063399170220) (lf 141297176592404) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 3422724115) (lf 3506559) (lf 9076861016248450646038) (lf 3422724115)) (node (lf 12148170901) (lf 8043591149838238384156) (lf 12148170901) (lf 12148170901)) (node (lf 121510330785941) (lf 7379517383576880857140) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826975031351) (lf 141303216980006) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14698373277) (lf 7895981161854204739600) (lf 909835981346619430) (lf 14698373277)) (node (lf 138001394393259) (lf 7600977379558972555294) (lf 138001394393259) (lf 138001394393259)) (node (lf 16846135515) (lf 9372062982216054931510) (lf 16846135515) (lf 16846135515)) (node (lf 140204578889919) (lf 1157555959406379078) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121808009) (lf 6641539518842936737816) (lf 909835983359918150) (lf 97318121808009)) (node (lf 2105533) (lf 9150485872852442087464) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 9372062995410194464846) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 111059801817096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 614411) (lf 3375457) (lf 111060607123476) (lf 614411)) (node (lf 7583703085) (lf 9371909843336049639448) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 9372080991117006307372) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773485263) (lf 945844442500841494) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108525703317) (lf 9150269686876188377104) (lf 8781415881189735350308) (lf 117108525703317)) (node (lf 65425170161687) (lf 9371864809538799108124) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311441748167) (lf 7600977391653600460852) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 1071950180607967274) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12684861581) (lf 7822230214356251344912) (lf 135251339690026) (lf 12684861581)) (node (lf 4094074909) (lf 7822194198753371848744) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 8043735281518988918842) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 1157555960211685458) (lf 2105585) (lf 2105585))) (node (node (lf 129205167038635) (lf 6715371531134182948888) (lf 129205167038635) (lf 129205167038635)) (node (lf 127008023060679) (lf 8043735271623384268840) (lf 127008023060679) (lf 127008023060679)) (node (lf 892965) (lf 9372081028500401651824) (lf 892965) (lf 892965)) (node (lf 3244331) (lf 9224434961141814099976) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112710479126669) (lf 3375473) (lf 6567779563046216957974) (lf 112710479126669)) (node (lf 32439284424723) (lf 6420223628153316507676) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436416017) (lf 7527109347266800336942) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107217) (lf 11007172644) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256632915856673923090) (lf 6198817656675055681552) (lf 130852890460196) (lf 10256632915856673923090)) (node (lf 1515577) (lf 7379454321087469649950) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7379535399074901999670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702428837122097210) (lf 1157562555134066738) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319071) (lf 7822320286348798918672) (lf 7748542335944778924082) (lf 1319071)) (node (lf 4228341791) (lf 6715425583125804515368) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 9150539933640156676168) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 5534653800828964536328) (lf 3383707) (lf 3383707))) (node (node (lf 90673421238059478307651620) (lf 7379472332187444281368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 972891882211819656) (lf 6862972516317008347180) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846266603) (lf 891801246032773128) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 765688905285812236) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 13288784008) (lf 3293511) (lf 6567716511551922028564) (lf 13288784008)) (node (lf 8707709976289488486564) (lf 6862999526919656341528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710733) (lf 7896026213243641315372) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314162220) (lf 17248124940) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1140957193) (lf 3244411) (lf 129752439291926) (lf 1140957193)) (node (lf 11363464596172608782372) (lf 9371720694350722990108) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119861130461395) (lf 8855364992568851546158) (lf 119861130461395) (lf 119861130461395)) (node (lf 16980582581) (lf 2105382) (lf 16980582581) (lf 16980582581))) (node (node (lf 101715094462613) (lf 7822176171160722800656) (lf 945849385739436070) (lf 101715094462613)) (node (lf 16711622809) (lf 7379517371482252951582) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 9298113876334496874550) (lf 14564270233) (lf 14564270233)) (node (lf 16980598973) (lf 17248927854) (lf 16980598973) (lf 16980598973))) (node (node (lf 161631296618535) (lf 7379400274593406222360) (lf 135254024044626) (lf 161631296618535)) (node (lf 1056829) (lf 7600896320263237877800) (lf 1056829) (lf 1056829)) (node (lf 1056861) (lf 9371900865823608832078) (lf 1056861) (lf 1056861)) (node (lf 3326231) (lf 90169080578056) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11342651529) (lf 3277139) (lf 9932423188) (lf 11342651529)) (node (lf 104465417232554) (lf 7527172385566955733016) (lf 104465417232554) (lf 104465417232554)) (node (lf 44535523139655) (lf 9371864818334892130348) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856700463) (lf 1157533965818052628) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5570453523) (lf 6198790635077291409424) (lf 11006165028) (lf 5570453523)) (node (lf 103915996881045) (lf 7896026204447548293148) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9371765743541136310324) (lf 1761367) (lf 1761367)) (node (lf 140204444672231) (lf 11408850977) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 119859250970780) (lf 6715398548333900709904) (lf 1108000964973576230) (lf 119859250970780)) (node (lf 16845889723) (lf 9298113863140357341214) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356811) (lf 8043681238323460374586) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099734106302) (lf 945866981079924810) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 96768365985928) (lf 7526983234382605828120) (lf 1062958370959196230) (lf 96768365985928)) (node (lf 1450145) (lf 7822338313941447966760) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 9372026969911710318676) (lf 1777873) (lf 1777873)) (node (lf 3522847) (lf 130851011411976) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42332338626565) (lf 3490145) (lf 130851816718356) (lf 42332338626565)) (node (lf 11879702701) (lf 6198817663272125448220) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074416656582) (lf 7822230230848925761582) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9372026984762366017742) (lf 1157554856673509398) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558702772373) (lf 6420169578360718196752) (lf 7305712384087305895972) (lf 116558702772373)) (node (lf 93696104730989123407757334) (lf 9371873816738053865500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 9371864822732938641460) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872528070710259286072) (lf 11945787425) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1302559) (lf 7379517363785671557136) (lf 9076707904856236048426) (lf 1302559)) (node (lf 8389107741) (lf 6641611585233067819048) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9371909862027747311674) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 130852689133672) (lf 3227907) (lf 3227907))) (node (node (lf 128654538801323) (lf 7600815246673852039192) (lf 128654538801323) (lf 128654538801323)) (node (lf 14430101703) (lf 9150548923247225389096) (lf 14430101703) (lf 14430101703)) (node (lf 16577781959) (lf 725156514947497992) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 81373255860236) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112160656195725) (lf 3482023) (lf 738672809240461334) (lf 112160656195725)) (node (lf 1378133375302656018) (lf 7527028272577902870556) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 16174948559) (lf 8855274920576303972398) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 1157533966891794468) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 100615985504407) (lf 6862900443329807499280) (lf 891802893152731172) (lf 100615985504407)) (node (lf 8120639543) (lf 7895963155152276619294) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 9371783759039157452854) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 17248600134) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1351717) (lf 7896125277042280857616) (lf 111063962566726) (lf 1351717)) (node (lf 8523341879) (lf 7822230227550390878248) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 9298122893429356281928) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 630578721601978376) (lf 3178765) (lf 3178765))) (node (node (lf 97318390292621) (lf 7895981166252251250712) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761216090248) (lf 7822203208151649861676) (lf 118761216090248) (lf 118761216090248)) (node (lf 16040943819) (lf 141296371826696) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 6567806579146423091212) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 111060070252556) (lf 155659)) (node (lf 103915460059277) (lf 6862972505321892069400) (lf 103915460059277) (lf 103915460059277)) (node (lf 1486237360156401674) (lf 7379508371979579588652) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1941613) (lf 1157506477490077708) (lf 1941613) (lf 1941613))) (node (node (lf 5301854225) (lf 3277175) (lf 945838390623125526) (lf 5301854225)) (node (lf 1089973376620331187) (lf 9150341751067296202780) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948553) (lf 7822320302841473335342) (lf 16174948553) (lf 16174948553)) (node (lf 1990835) (lf 1062939679260966945) (lf 1990835) (lf 1990835))) (node (node (lf 12282224791) (lf 7895918111459421437968) (lf 9076707901557701165092) (lf 12282224791)) (node (lf 8120639529) (lf 7822194193255813709854) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 8855337975369133785142) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501002938) (lf 852001) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 2751766533) (lf 7896161305839299887120) (lf 135253218738246) (lf 2751766533)) (node (lf 12819325087) (lf 7379517376979811090472) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 9372026963314640552008) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 6567707497755597504520) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 738671705299648532) (lf 22541666230281)) (node (lf 1433647) (lf 9371756720948718764056) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 7896044227642150830124) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 1157554856002420748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398537) (lf 3441021) (lf 9224281846451064619030) (lf 44533509398537)) (node (lf 101716973740181) (lf 7895990175650529263644) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 9371900848231422787630) (lf 48933972369429) (lf 48933972369429)) (node (lf 136355683926196) (lf 141300800765990) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 6789122479188201341064) (lf 6641602564839673528336) (lf 13556596774) (lf 6789122479188201341064)) (node (lf 67624193450027) (lf 7379535385880762466334) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626072694859) (lf 9150566945342316298294) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243729007) (lf 909835981346619425) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727112241189) (lf 8855139800492854706200) (lf 16778215528) (lf 57727112241189)) (node (lf 1564857) (lf 9150422822457658785832) (lf 1564857) (lf 1564857)) (node (lf 663585) (lf 9371909873022863589454) (lf 663585) (lf 663585)) (node (lf 3490073) (lf 9224110701968642834440) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3359063) (lf 8707628896098669903892) (lf 110512261177481)) (node (lf 130854635823274) (lf 9298059816646293913624) (lf 130854635823274) (lf 130854635823274)) (node (lf 7449731143) (lf 7896161321232462676012) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 141297310810134) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29138736029701) (lf 6862873421732043227152) (lf 1107975676205776932) (lf 29138736029701)) (node (lf 31339772796967) (lf 7822320292945868685340) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641470487) (lf 8043618184630142189620) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310421719) (lf 1157533967294447658) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478020867438799912972) (lf 7895990169053459496976) (lf 7748434245155675324458) (lf 10478020867438799912972)) (node (lf 9224227824150620029098) (lf 9372080983420424912926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846119123) (lf 9371864826031473524794) (lf 16846119123) (lf 16846119123)) (node (lf 1056895) (lf 1107996569813041226) (lf 1056895) (lf 1056895))) (node (node (lf 32438747504683) (lf 8855148807692109463576) (lf 1126015363751673938) (lf 32438747504683)) (node (lf 47834058006599) (lf 7896134297435675148328) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 9372062999808240975958) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260711) (lf 8707809033486695284744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217674757) (lf 3342701) (lf 945837292588253204) (lf 42334217674757)) (node (lf 11879686289) (lf 7600770212876601507868) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 7527091332868290822190) (lf 5436465229) (lf 5436465229)) (node (lf 9372022478413690945710) (lf 1125988427595989014) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 17044108140563) (lf 7526974222785304559632) (lf 9076599815166644076580) (lf 17044108140563)) (node (lf 135801968418967) (lf 9371909845535072895004) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 7896161325630509187124) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315055288) (lf 1157536166854606898) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966579351) (lf 9297978747454954586128) (lf 115460666966066) (lf 14966579351)) (node (lf 12685058221) (lf 7822203205952626606120) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 9371864833728054919240) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 1157560360003092588) (lf 3326211) (lf 3326211))) (node (node (lf 24741897609229) (lf 9150341748868272947224) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 9298239969427482083368) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032777) (lf 74769341095944) (lf 8121032777) (lf 8121032777)) (node (lf 3227955) (lf 738667307253137420) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 2483101701) (lf 3506497) (lf 130851279847436) (lf 2483101701)) (node (lf 130304007577765) (lf 7822203197156533583896) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860593524939) (lf 7896017206044386557996) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930637) (lf 1157515273583230988) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301985291) (lf 3408249) (lf 8707628897198181531670) (lf 5301985291)) (node (lf 1482805) (lf 6862963500321660567580) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 9150485876150976970798) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1157562554194542628) (lf 16846315731) (lf 16846315731))) (node (node (lf 963870386419859607) (lf 9297870661063897497616) (lf 1107975676206317604) (lf 963870386419859607)) (node (lf 12416639129) (lf 7895990176750040891422) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 7896125297933001785398) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 15838576673) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 9372062961325334003728) (lf 129755928952906) (lf 99517413531813)) (node (lf 17114325175) (lf 7896026211044618059816) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 9371873843126332932172) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 6051207670890045292552) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740061028098951421956) (lf 3342667) (lf 7453223277486374420500) (lf 9740061028098951421956)) (node (lf 3154468903) (lf 7822239225953552613400) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 7822320301741961707564) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399415980) (lf 738678859507204116) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 936845490254913672) (lf 3383707) (lf 1071939182069088278) (lf 936845490254913672)) (node (lf 12685058227) (lf 7527082315773431414812) (lf 12685058227) (lf 12685058227)) (node (lf 14564368595) (lf 9150666020136072118318) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511255) (lf 17247830054) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161560200) (lf 7527046280379342618640) (lf 15972810790) (lf 7969822190145161560200)) (node (lf 11585104751533025091626) (lf 8043681222930297585694) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 138003542139091) (lf 9298239977124063477814) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 108858631045153) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 89462576903014139050622984) (lf 6198817661073102192664) (lf 135255903092846) (lf 89462576903014139050622984)) (node (lf 1548473) (lf 7822320299542938452008) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 9150666037728258162766) (lf 1827025) (lf 1827025)) (node (lf 3440925) (lf 765686710423339016) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 7748434233061047418900) (lf 2885787659)) (node (lf 7583703087) (lf 9371873814539030609944) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 9371927868729675431980) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058031) (lf 10805755926) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122309) (lf 7822104113566684741648) (lf 7305676355290286866468) (lf 46732801122309)) (node (lf 30239992635415) (lf 7822338307344378200092) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 7896107282434980642868) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957968363734) (lf 93469293740074) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127663781805736230924) (lf 7379508356586416799760) (lf 11409358890) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 7379472340983537303592) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 9150512904345811009594) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 115455700910113) (lf 2105599) (lf 2105599))) (node (node (lf 1342104577880973322) (lf 6346436649659320827928) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 118211393167559) (lf 9298086847040151207976) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242262246) (lf 9372026973210245202010) (lf 16242262246) (lf 16242262246)) (node (lf 3457321) (lf 1125974681821446152) (lf 3457321) (lf 3457321)))) (node (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 9224434967738883866644) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 9297870667660967264284) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 9150404811357684154414) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991998988336) (lf 141298250334244) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 30238650327059) (lf 8043483056850111528976) (lf 115459727441956) (lf 30238650327059)) (node (lf 1107986675685277846) (lf 6641584558137745408030) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798002144061571222) (lf 9371909858729212428340) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727731871803) (lf 1071954578654478386) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 7822257235954015617040) (lf 135251876560946) (lf 270365)) (node (lf 16980091037) (lf 9150368779262130241576) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 9298086864632337252424) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 1126030756914511905) (lf 3482023) (lf 3482023))) (node (node (lf 33538124849165) (lf 6641602569237720039448) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877768) (lf 9372080988917983051816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 10805641224) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391797) (lf 7748371178268217606156) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1237129) (lf 3211591) (lf 8707773006888699510796) (lf 1237129)) (node (lf 130303739076749) (lf 9150368770466037219352) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 7527091331768779194412) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 9395511308) (lf 8389500973) (lf 8389500973))) (node (node (lf 1216014783430656010) (lf 3506553) (lf 111060741341206) (lf 1216014783430656010)) (node (lf 31339638464533) (lf 7822194192156302082076) (lf 31339638464533) (lf 31339638464533)) (node (lf 1522266157846519826) (lf 7822347324439237607470) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712097973) (lf 311329) (lf 16712097973) (lf 16712097973))) (node (node (lf 84628054252200188107210760) (lf 7379454313390888255504) (lf 801734195516096550) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 7379508364282998194206) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 9150512902146787754038) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 15972810785) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12081004709) (lf 6346382606463792283672) (lf 14093713490) (lf 12081004709)) (node (lf 516153) (lf 9371765736944066543656) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 9372062994310682837068) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 738665108229881864) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10268844169) (lf 3539279) (lf 8781388850795878055956) (lf 10268844169)) (node (lf 7449468967) (lf 7600896311467144855576) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 7822338316140471222316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 765700457271476244) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3539327) (lf 9224434968838395494422) (lf 5570207763)) (node (lf 101716973625493) (lf 9371756723147742019612) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 7527091336166825705524) (lf 14295916693) (lf 14295916693)) (node (lf 1684415537923153974) (lf 135250735710246) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14698373279) (lf 8043555114444149587984) (lf 108858631045158) (lf 14698373279)) (node (lf 16845873339) (lf 7896134291938117009438) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066955) (lf 9372080996614564446262) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824383) (lf 1157560357452955718) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168319113) (lf 6715326495137909162008) (lf 9224281872839343685702) (lf 101716168319113)) (node (lf 1515697) (lf 9298059825442386935848) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 9372081009808703979598) (lf 1810641) (lf 1810641)) (node (lf 3408159) (lf 115457848393736) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033517067) (lf 3408225) (lf 115458653700116) (lf 5033517067)) (node (lf 3288670225) (lf 9372026936926361485336) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491847) (lf 7379508373079091216430) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773452495) (lf 1157540563022135318) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136316053) (lf 9371630615761105649680) (lf 9076563786369625047076) (lf 117110136316053)) (node (lf 65424633159703) (lf 7896134290838605381660) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 7822338320538517733428) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957162926262) (lf 1157555957527330858) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14832345229) (lf 7896017190651223769104) (lf 137450362978346) (lf 14832345229)) (node (lf 8389107765) (lf 7895981175048344272936) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 9371900854828492554298) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 1157560358258262098) (lf 3162371) (lf 3162371))) (node (node (lf 129205167055019) (lf 6862945483724127797272) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430052551) (lf 9371900844932887904296) (lf 14430052551) (lf 14430052551)) (node (lf 195720318353444) (lf 9372081032898448162936) (lf 195720318353444) (lf 195720318353444)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 90170020102166) (lf 112711552868493)) (node (lf 11289668611578937106450) (lf 6641584557038233780252) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 7583965201) (lf 7600896323561772761134) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107185) (lf 11006910500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10256777044238889312274) (lf 6346391609265000529936) (lf 135250937036836) (lf 10256777044238889312274)) (node (lf 3825655861) (lf 7527028273677414498334) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 7896044233139708969014) (lf 1777753) (lf 1777753)) (node (lf 1702429936633724986) (lf 13288128545) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319069) (lf 7896107262643771342864) (lf 945853785262669874) (lf 1319069)) (node (lf 8523341883) (lf 7379508369780556333096) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 9371900862525073948744) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 6051162634893771505672) (lf 3178761) (lf 3178761))) (node (node (lf 90673421238059478307651596) (lf 7527046284777389129752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114362699792520) (lf 7379481350381815316524) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726091) (lf 1157533965012746248) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 801717702841647116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1122313) (lf 3342663) (lf 82473304375316) (lf 1122313)) (node (lf 8707655931444491223180) (lf 7379508360984463310872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285802504266) (lf 9371765739143089799212) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091627) (lf 891801246301208588) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3288473613) (lf 3277179) (lf 130851950936086) (lf 3288473613)) (node (lf 11363464596172608782356) (lf 6641611578635998052380) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 133055269994707) (lf 9150512897748741242926) (lf 133055269994707) (lf 133055269994707)) (node (lf 16711852213) (lf 108856349081633) (lf 16711852213) (lf 16711852213))) (node (node (lf 119307280507029) (lf 7895963147455695224848) (lf 1062942977795899430) (lf 119307280507029)) (node (lf 1531963) (lf 7600878300367170224158) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 9371900852629469298742) (lf 16711884953) (lf 16711884953)) (node (lf 16980484317) (lf 16509747233) (lf 16980484317) (lf 16980484317))) (node (node (lf 161631833489447) (lf 7526974227183351070744) (lf 137453047332946) (lf 161631833489447)) (node (lf 466977) (lf 7822257249148155150376) (lf 466977) (lf 466977)) (node (lf 761889) (lf 8043744299713359953998) (lf 761889) (lf 761889)) (node (lf 3375385) (lf 7305649318299359805448) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490135177) (lf 3293523) (lf 6567806583544469602324) (lf 13490135177)) (node (lf 1071961176731410602) (lf 7600959361861928157208) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 52232104534087) (lf 7822347323339725979692) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826438094895) (lf 909815645347594260) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 6346364587667236257808) (lf 891802890870767652) (lf 1220629)) (node (lf 12685058213) (lf 7527109337371195686940) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587207) (lf 7379535397975390371892) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672183) (lf 11409825834) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14631256220) (lf 7379481334988652527632) (lf 129749620686886) (lf 14631256220)) (node (lf 12550824107) (lf 8855401012569777553438) (lf 12550824107) (lf 12550824107)) (node (lf 14967070923) (lf 8855337977568157040698) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099733975230) (lf 111061479784522) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101166412497032) (lf 7600770210677578252312) (lf 1071965570348154950) (lf 101166412497032)) (node (lf 2105521) (lf 7896125290236420390952) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 9298140915524447191126) (lf 2105561) (lf 2105561)) (node (lf 3309861) (lf 135249057988616) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 135249863294996) (lf 24740957921293)) (node (lf 11879702697) (lf 6346391615862070296604) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200842) (lf 8043591159733843034158) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9372026984762366017710) (lf 1071945232067444758) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116560313385109) (lf 6641530507245635469328) (lf 7453286336677250744356) (lf 116560313385109)) (node (lf 101717107957911) (lf 7896161312436369653788) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 7822347327737772490804) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 11946696754) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 4228112407) (lf 7527091316375616405520) (lf 945849387216158762) (lf 4228112407)) (node (lf 12685107381) (lf 6715398561528040243240) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 8855419042361449857082) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 141303216980072) (lf 3252619) (lf 3252619))) (node (node (lf 128655344107691) (lf 7822176175558769311768) (lf 128655344107691) (lf 128655344107691)) (node (lf 15503843527) (lf 9371909852132142661672) (lf 15503843527) (lf 15503843527)) (node (lf 135255904018630) (lf 1157502079175065608) (lf 135255904018630) (lf 135255904018630)) (node (lf 3440941) (lf 9076464693983683182604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112161729937549) (lf 3506545) (lf 8781388851895389683734) (lf 112161729937549)) (node (lf 1378133375436873746) (lf 7600815248872875294748) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14027448465) (lf 9297996778346138517550) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011597390000) (lf 945846087204503585) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 118208171548823) (lf 7379409277394614468624) (lf 7748542328248197529636) (lf 118208171548823)) (node (lf 3825639465) (lf 8043537107742221467678) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 7600959378354602573878) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 13557309514) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 29140078370853) (lf 8043699229632225706000) (lf 115462009143366) (lf 29140078370853)) (node (lf 8523341871) (lf 7896017203845363302440) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 9371909869724328706120) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 8707493781512778776584) (lf 3195149) (lf 3195149))) (node (node (lf 130304007577771) (lf 8043555118842196099096) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 7895990184446622285868) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1071945231127920648) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 93467883945996) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 141838208024580) (lf 3408193) (lf 115458116829196) (lf 141838208024580)) (node (lf 130304812884139) (lf 7379481339386699038744) (lf 130304812884139) (lf 130304812884139)) (node (lf 1486237360290619402) (lf 7527082324569524437036) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8389533805) (lf 1157507577001721868) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985297) (lf 3309943) (lf 93468555034646) (lf 5301985297)) (node (lf 133053122248883) (lf 9371702679952213475356) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027399313) (lf 7896107279136445759534) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 1071946878649925665) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429708439) (lf 8043492064049366286352) (lf 9224281854147646013476) (lf 14429708439)) (node (lf 8120639513) (lf 6715398556030482104350) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 9150485880549023481910) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034554964132026) (lf 1319016) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3020201989) (lf 9371900831738748370960) (lf 137452242026566) (lf 3020201989)) (node (lf 17114325179) (lf 7527091329569755938856) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 9298276015816687157320) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 81372987424776) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 6272631656766815633428) (lf 40133852274697)) (node (lf 26941189349415) (lf 7379517368183718068248) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629963) (lf 8043618180232095678508) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 1071933684510367756) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 945838392099880982) (lf 82209907429036952849055752)) (node (lf 12416622771) (lf 9297942725255005323292) (lf 12416622771) (lf 12416622771)) (node (lf 51132995624981) (lf 8855401021365870575662) (lf 51132995624981) (lf 51132995624981)) (node (lf 138554707181748) (lf 115459526115366) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 7969714099905612644488) (lf 6715389541134645952528) (lf 14093533222) (lf 7969714099905612644488)) (node (lf 67623924949035) (lf 7600959365160463040542) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696389844770185298) (lf 9298140897932261146678) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827243663423) (lf 909835987185123398) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 31338833174537) (lf 9150287705672744402968) (lf 130857722298476) (lf 31338833174537)) (node (lf 1564849) (lf 9371783751342576058408) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 8855419053356566134862) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 9127116808) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3424599) (lf 97866467393556) (lf 110512261243017)) (node (lf 1450033) (lf 9371846792941266337816) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 8043735273822407524396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090831) (lf 1157518572789252118) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46730922074117) (lf 7379382255796850196496) (lf 1125990074983694372) (lf 46730922074117)) (node (lf 31339772796951) (lf 7896107269240841109532) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003847) (lf 7527172400960118521908) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323383) (lf 909820594022334506) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164982626875768844) (lf 8855220860888101011472) (lf 108863060230186) (lf 10478164982626875768844)) (node (lf 1548349) (lf 6420241649148895789096) (lf 1548349) (lf 1548349)) (node (lf 16846119115) (lf 7822347331036307374138) (lf 16846119115) (lf 16846119115)) (node (lf 1056893) (lf 1157560357721391178) (lf 1056893) (lf 1056893))) (node (node (lf 1342104577880981547) (lf 9150296712871999160344) (lf 1071986461069115496) (lf 1342104577880981547)) (node (lf 179225630408775) (lf 8043708250025619996712) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925351) (lf 9372081014206750490710) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 1062924286098735112) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217805837) (lf 3211631) (lf 9224317874148572020756) (lf 42334217805837)) (node (lf 16174686381) (lf 7822131141761518780444) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 7600878309163263246382) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 1157562553255018518) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 7600761199080276983824) (lf 9224173767756588924964) (lf 30238650343447)) (node (lf 855785096552530070) (lf 9372026939125384740892) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 135804116066455) (lf 8043735278220454035508) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1157540564901183538) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609750) (lf 9371765723749927010320) (lf 11946229810) (lf 999903581619609750)) (node (lf 12685058205) (lf 7895990182247599030312) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 7896134315027861192776) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1126029657402867745) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964965) (lf 9297915701458217795608) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745223) (lf 9372026945722454507560) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 88519813152776) (lf 7047028777) (lf 7047028777)) (node (lf 3277107) (lf 6272631652368769122316) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1409392645) (lf 3522881) (lf 135249326424076) (lf 1409392645)) (node (lf 130304007577741) (lf 7895990173451506008088) (lf 130304007577741) (lf 130304007577741)) (node (lf 128656686547147) (lf 8043591158634331406380) (lf 128656686547147) (lf 128656686547147)) (node (lf 68727060930605) (lf 88520081588236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301985311) (lf 3424633) (lf 97866601611286) (lf 5301985311)) (node (lf 33538661834789) (lf 7379472334386467536924) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846528083) (lf 9371846805035894243374) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846315699) (lf 93469293232166) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 6346436645261274316816) (lf 1125990074984235044) (lf 1253401)) (node (lf 16711622839) (lf 8855220868584682405918) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 9371864823832450269238) (lf 16711885015) (lf 16711885015)) (node (lf 68727731888189) (lf 15839010924) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 98967590600869) (lf 9372080975723843518480) (lf 130855440597066) (lf 98967590600869)) (node (lf 12819226783) (lf 8043600163634562908200) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 8043735291414593568844) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 82472499068936) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205143287027277828) (lf 3391821) (lf 7748371182666264117268) (lf 9740205143287027277828)) (node (lf 61026049810471) (lf 7896026202248525037592) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 7896107278036934131756) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 1157515274120101908) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 1107967979624923158) (lf 7674638256168252833928)) (node (lf 99517816152213) (lf 7600869292068403839004) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 9372026949020989390894) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827109511223) (lf 141303082745894) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12550660253) (lf 7600833256674315042832) (lf 16509747238) (lf 12550660253)) (node (lf 12685107379) (lf 9150485867354883948574) (lf 12685107379) (lf 12685107379)) (node (lf 14832853203) (lf 9372026953419035902006) (lf 14832853203) (lf 14832853203)) (node (lf 140204578889967) (lf 141300532576326) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 89464347826477860678582280) (lf 6346391613663047041048) (lf 137454926381166) (lf 89464347826477860678582280)) (node (lf 1548465) (lf 7896107275837910876200) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9298239990318203011150) (lf 2105567) (lf 2105567)) (node (lf 3473693) (lf 8707628889501600137224) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033271307) (lf 3539291) (lf 8707664924895688933396) (lf 5033271307)) (node (lf 3288703017) (lf 9371900836136794882072) (lf 3288703017) (lf 3288703017)) (node (lf 122609439695047) (lf 9372026947921477763116) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 1157533965952270358) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980732527781374738436) (lf 7895891089861657165840) (lf 7453250307880231714852) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 7896125283639350624284) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 8043681235024925491252) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968363702) (lf 141298653528106) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10537312397) (lf 7527082309176361648144) (lf 129753781469226) (lf 10537312397)) (node (lf 8389107771) (lf 7527046293573482151976) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 9298086856935755857978) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 141301337882706) (lf 2105597) (lf 2105597))) (node (node (lf 102816082665643) (lf 6420223625954293252120) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486189767) (lf 9371873823335123632168) (lf 127007486189767) (lf 127007486189767)) (node (lf 893033) (lf 9298276037806919712880) (lf 893033) (lf 893033)) (node (lf 3522857) (lf 8781713103371979554824) (lf 3522857) (lf 3522857)))) (node (node (node (lf 81000834017453136196747268) (lf 3309935) (lf 738672804811276310) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 9371657643955939688476) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 9297978763947629002798) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 765702099425329185) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47830836371475) (lf 8855139796094808195088) (lf 11006705700) (lf 47830836371475)) (node (lf 1107989974287310998) (lf 6715371534432717832222) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076770979996205891734) (lf 9371927873127721943092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243499579) (lf 1157555958064201778) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 8043618164838932889616) (lf 137450899849266) (lf 270361)) (node (lf 1564735) (lf 9297942731852075089960) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 9371873840927309676616) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 1157562559160598638) (lf 3514795) (lf 3514795))) (node (node (lf 59926403915789) (lf 6715389545532692463640) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098593320968) (lf 6641611587432091074604) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 9127862280) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 9076536751577721241612) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1630345) (lf 3227975) (lf 6051207677487115059220) (lf 1630345)) (node (lf 130304812884109) (lf 9371729699350954491928) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921869) (lf 7600878308063751618604) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 10805673996) (lf 7315497005) (lf 7315497005))) (node (node (lf 1216014783430770698) (lf 3187075) (lf 115458787917846) (lf 1216014783430770698)) (node (lf 33538661720085) (lf 7895981168451274506268) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410953392339) (lf 7896134300734210031662) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309199029) (lf 1318950) (lf 16309199029) (lf 16309199029))) (node (node (lf 84628054252200188107194376) (lf 7527028265980833103888) (lf 11408850982) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 7527082316872943042590) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 9298086854736732602422) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498287898684) (lf 15973228654) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 30239724216359) (lf 6420169582758764707864) (lf 129756465823826) (lf 30239724216359)) (node (lf 516129) (lf 7379535391378320605224) (lf 516129) (lf 516129)) (node (lf 17114587295) (lf 9372081008709192351820) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 6272631650169745866760) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11342585993) (lf 3195219) (lf 9076536755975767752724) (lf 11342585993)) (node (lf 131403519221931) (lf 7896044216647034552344) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062970472298815628) (lf 8043699245025388494892) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826572574799) (lf 10805739540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422740499) (lf 5756068777307456864272) (lf 765702099425345572) (lf 3422740499)) (node (lf 12416622757) (lf 7527091322972686172188) (lf 12416622757) (lf 12416622757)) (node (lf 14564368533) (lf 7822239241346715402292) (lf 14564368533) (lf 14564368533)) (node (lf 1684412239320891446) (lf 141303753916454) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12483543196) (lf 9371720687753653223440) (lf 1071965570347876390) (lf 12483543196)) (node (lf 12819325107) (lf 9298086841542593069086) (lf 12819325107) (lf 12819325107)) (node (lf 138003676356819) (lf 7822320309438543102010) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204310388927) (lf 1126008766681628705) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828759099802157192) (lf 6862900447727854010392) (lf 945864780378947654) (lf 828759099802157192)) (node (lf 1515681) (lf 9371846801737359360040) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 9298122900026426048596) (lf 2105565) (lf 2105565)) (node (lf 3440927) (lf 9127657480) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155085) (lf 3440993) (lf 9932963860) (lf 1155085)) (node (lf 7583703081) (lf 9372062965723380514840) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 7527082325669036064814) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407143362735) (lf 82470351675414) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 117110136348821) (lf 5829873768000938803216) (lf 9224137738959569895460) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 8043708243428550230044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 7896125296833490157620) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372058511608756486326) (lf 1157560355573907498) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572181645) (lf 8043591143241168617488) (lf 7453376411968333201450) (lf 121506572181645)) (node (lf 4094009373) (lf 8043555127638289121320) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 8043744288718243676218) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 1157562557281550418) (lf 3195139) (lf 3195139))) (node (node (lf 102266259734699) (lf 7379454317788934766616) (lf 102266259734699) (lf 102266259734699)) (node (lf 15503794375) (lf 8043744278822639026216) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 17247830049) (lf 16577847527) (lf 16577847527)) (node (lf 3309867) (lf 6272559594774731063308) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112711552966797) (lf 3441009) (lf 7453223278585886048278) (lf 112711552966797)) (node (lf 1378133375436881971) (lf 6715371533333206204444) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448525) (lf 7822257252446690033710) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731837136) (lf 17248321572) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10256777044239291965458) (lf 6420178585559972954128) (lf 137449960325156) (lf 10256777044239291965458)) (node (lf 3825655849) (lf 7600815249972386922526) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 8043618185729653817398) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140411) (lf 13288874054) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1319065) (lf 9371846788543219826704) (lf 1062947375842918450) (lf 1319065)) (node (lf 4228309039) (lf 7527082322370501181480) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 8855401035659521736776) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 6567671468958578475016) (lf 3211529) (lf 3211529))) (node (node (lf 90673421238059478307602444) (lf 7600833261072361553944) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118760746303624) (lf 7527055302971760164908) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726059) (lf 909815644542287880) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 9395552268) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 13745036271621) (lf 3424585) (lf 7748308132271480815636) (lf 13745036271621)) (node (lf 8707709976289488486540) (lf 7527082313574408159256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 7527109346167288709164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 909815644810723340) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435957261) (lf 3342715) (lf 135249997512726) (lf 5435957261)) (node (lf 11363464594523139899412) (lf 7527055294175667142684) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 133055538430163) (lf 9298086850338686091310) (lf 133055538430163) (lf 133055538430163)) (node (lf 16980287669) (lf 108862456250406) (lf 16980287669) (lf 16980287669))) (node (node (lf 101715094446217) (lf 8043537100045640073232) (lf 11945787430) (lf 101715094446217)) (node (lf 33539064487979) (lf 7896026205547059920926) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 8855401025763917086774) (lf 1794139) (lf 1794139)) (node (lf 16980484285) (lf 16510099574) (lf 16980484285) (lf 16980484285))) (node (node (lf 161631833538599) (lf 7600761203478323494936) (lf 15838576744) (lf 161631833538599)) (node (lf 401441) (lf 7896044225443127574568) (lf 401441) (lf 401441)) (node (lf 729169) (lf 8855401038958056620110) (lf 729169) (lf 729169)) (node (lf 3408153) (lf 7453223270889304653832) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490266249) (lf 3342675) (lf 93468420816916) (lf 13490266249)) (node (lf 130853696299178) (lf 7822320290746845429784) (lf 130853696299178) (lf 130853696299178)) (node (lf 61028197556295) (lf 7896134299634698403884) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253550) (lf 945844442366623764) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 46732801122323) (lf 6420151563962208682000) (lf 909817289648685092) (lf 46732801122323)) (node (lf 12148056213) (lf 7600896313666168111132) (lf 12148056213) (lf 12148056213)) (node (lf 48934106587159) (lf 7527109350565335220276) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775440087) (lf 11409563690) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14631256222) (lf 7527055287578597376016) (lf 1126029657402867750) (lf 14631256222)) (node (lf 138001260109995) (lf 9298122870339612098590) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846151899) (lf 9150485882748046737466) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099197104318) (lf 141300801011786) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101166882300040) (lf 7822131139562495524888) (lf 1062960569982451786) (lf 101166882300040)) (node (lf 2105505) (lf 8043699242826365239336) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 9371927891819419615318) (lf 1777825) (lf 1777825)) (node (lf 3162407) (lf 137448081276936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 137448886583316) (lf 42333143965709)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200838) (lf 9371756733043346669614) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 8855513644349823500462) (lf 1157555956185153558) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313417877) (lf 6715317483540607893520) (lf 7748434241857140441124) (lf 116560313417877)) (node (lf 135802102669491) (lf 8043735265026314502172) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976631447) (lf 7896134304032744914996) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070709319761976) (lf 11946434610) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6375596055) (lf 7822239221555506102288) (lf 1071950177185366058) (lf 6375596055)) (node (lf 12685107373) (lf 7379481348182792060968) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 9150666026733141884986) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 141303753916520) (lf 3260675) (lf 3260675))) (node (node (lf 128655344124075) (lf 7895963151853741735960) (lf 128655344124075) (lf 128655344124075)) (node (lf 15503909063) (lf 8855419032465845207080) (lf 15503909063) (lf 15503909063)) (node (lf 8121098345) (lf 725160912994074632) (lf 8121098345) (lf 8121098345)) (node (lf 3457325) (lf 6051207673089068548108) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112161730035853) (lf 3539313) (lf 9076536757075279380502) (lf 112161730035853)) (node (lf 102816619602099) (lf 7822176177757792567324) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 9371783754641110941742) (lf 14027432137) (lf 14027432137)) (node (lf 2023667) (lf 1157540563961659428) (lf 2023667) (lf 2023667))) (node (node (lf 12282175639) (lf 7526983229984559317008) (lf 909817291662245924) (lf 12282175639)) (node (lf 3825639449) (lf 9150341752166807830558) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 7822320307239519846454) (lf 5973385289) (lf 5973385289)) (node (lf 138004481663163) (lf 17248632906) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 24741763391493) (lf 9371864802941729341456) (lf 13288407110) (lf 24741763391493)) (node (lf 8523341855) (lf 8043591156435308150824) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 8855419050058031251528) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 9076428662987640897544) (lf 3244301) (lf 3244301))) (node (node (lf 103915460059301) (lf 9371720692151699734552) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 9371729710346070769708) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 1157555955245629448) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 7453250294686092181516) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p33198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c04c80f301c605cc0b385af14ee2e762c5813c9703038c0b981670b2e16442c5857102e22e044e8899313d227844ef8353028a1d142a787a90f564b7c3b9876913ba212442a84bf0a4e279e374869913cd2e060b981670b1616bc04c8a7702792dfe3a28a85944e28741b88a3294ef05cc538826306be0f02538c0791c1903ce0b9815b01c6008c01080a1014605c40058009001a007468182f3074a0ed41898317061a0c6c0b385710b56162c2c885950b2e049c53880f3025e034c53b8a8506e22e3c5c692df17152a165cf8ba125be2e7253bcb7f16f64b7c5be40f3804229c4079813c94e31d143a48bea81e70c7400f80210142028c0b8800b0012003469b8a7101e605145408a7514ee2a1427d82d281e7002c00680030f561eb43b4876b100e1fbc1d08b8105320b2c079827d0f2b486c3ca4b8197060dec5b94a71970229d41a892d514e14ace3b5888e97030d4c5bf8b8116fa153c27d8d73828e34ee2d387ab1146215269bc1711a6e34ec1a981450f561eb43b4876b100e1fbc1d0829905962e565ca837d16b934ee53e808714e534de5ad808716f1340e0b980e3024a4a342d585170a361474288816706de0e141c5839325ae04c40688d371a76340c3a287491b11340e681854b095233349598d009a07333c9598d029a7735cc6658cff0e924aca69bcd3f0e9234dc69c8d3b25bf152c25452d786de4b5c5cb8bb3170a29e41a6874905f64b7694c8144a5af4b5c06f52db900e4b6645187daa5af0e9c15f81c0895315cc254437186e24aca968c3b5074a144c96a92d113614b560e7823a85a71d2415087ed0ed2201c44683a105a61b6a254c4f7091a169c25492d390aa2106451884090b71dbc42d85a6a5a3021c4de92cf88f24b361e883f88aaf0d642ab52cb87a2006a2abc5570c3207dc21087e11067217441952c985ea1acc1d0926f258f2014962c8ad11554b0e1aa830125694b0650380871479294635786b314a14ace1a482f504e20e849598298a57f228c3f652bd942e021c52652bb9406021c51552b99402021c51052b7932e021c4cf52b585420e84959c7ed1146201a266c749095621043b48855111a169c26686da8463098c12e8b01252e0d4415087ed0fde1da43b588070fba0e8411881f0a56314643724e779cee39cc1e052af8b660fea956c5f30c61383606c81951fa9382e1318365031a383470583c09d1b098c1b2818d04313a2e7458e8d07814aae0bb928d0b7a0f02954c18d03814a9e0a682a10f5a4a9644887eea5471a1c2e652a18c02173292ad25505314a7e1b2826307814a762f985cca53728d40438a0495e32bc418b89b6a5331ec41d0876f101938ce7188e3307813a3e7478e9107814a4e06c929301bd4a5e584928f136148ee91d8794a52b21b43ea52938a2e4a32948c2af01b147d620191f503954a3e0bb851b02554a360bb812a8f071e0c44c8824a517176c00d5289a4761f02943c82710714a168ec8824a50717642e64fdd8c061732714c68b1c523f747f782af01be03640c98517062e04aa936c35b24d94a062fe927aa4ff025c3e1927d91061e12262c603082512fe26284bf0b4d49ee2eb85cc8eb320543ac8825080549e639785d70dad49de300833f03bd49d62ec910a8ebb1e143ae87c3033549ce2fc865aa4e31d142bf872ca4df1d14396526d8e8e156c1d0814d100e49ae45187aaa4d31d2c3379267874221e443d880a90eb228c43a489b9106226a932c20100f1498e15882b31fa9498634585cc908b22b4422525f8d161b4a92ed1f523f9496e90081c8a4b33704900d2010fa1495e15f8194a4ab1fb43f787690ed6201c3d683a10b360532929c7c50f2f21b43cb52518ea61d3c3a68db50c7236ba5d2c5c1077e0ef403a80aa97471d4c3a88ba5172e17a45d152198d124862920d241078d206e428881aa49f101c926d1f503993706028822d03991f663a987511b811d9e3b387d8a4971f5c3b1c0070ec31d8c3b052498ece1f22923c7c907961d9c40e524591321e0a90ad215033d490e0cd9241903621443e34d2b8ea61d442f685ef1a5548fe24a923da47a0f2a6e0c5ed0bde370291ec8152477226441b48279106209a91cc2cf04f948963a9874f244948de31e86391a2548c62e487510e9e48c4249923589461a82919c7590f824872697c5df1a5d48c62e487510e9e20f43b187e904f648be14686a2a45b00541fc522b84f6487c249522990a220f2913c86d10754896101862ca44708bc0e45221892a09f490fc83d10a21fa290ec235033d486e44c87e2a4331d443a683b907561b3436784e505cd485e0ce92158f82484e3ac87e304f909d616682750fc622643e0819ca423067c8ec87e2a41f0b34731477b912e1dea906c7510e9e12d4350520b90da1f9a904c405240f001c413920591061d6a901c039015948068ec819aa3ff1acc65851fd80aa10128fdc6b11b65474e02a91d2a3f31d443a782b10d4547de4158406a3eb1f5c415c851105547ce21f91f1880e47be1e591eda3ca20928f5c7510e9a138436651e983c207228f3c7d70399479644c88148fa7220c3e94da79b5618e46d351e38d9a0b9427551e18b96477e27184a0a3bb067c8edc7d123b322643e051d7887e0f2a8eac22f033d474e21f8406a3a31d443a7874d0da2473e13f86a2a39b11c412b85ed0cdd) (ReplayFast.packedGroup 6 0x35cc932902a9ae70ed41d2823a942b05c425f8a1501060ddc4c889b316fe271a50ac9b1132e280450a8d3782ba2dfe1a9874925b9194e043808513610a7e13a83170622036213ac0f301c6008c00f8021014605c40058009003a09d414f89d715e629e4946815f09ea145c28e8bad176615543a48d72853f09d407980e3003e008404c800b0012007494789ad010602144e789db053e3f6c00e80e3251e26b44ed847900f6194c1d483ab07060e2409d89d30b0e157c07885c50a1a277a3d7c6810b99194e03c825b16fe04da163c25b043d0a7e071928f1c1a036a13ac0f30046007c05081710132002c004800d04ea0a7c4dc899b0106057450382c71a6e38147ea8e030f5e097432983c113e607fc11d42c79336036469b8e0b07220e0c1c482c69c17194c70589f29a6f097403c8137164f0e0c96a429f81e602640058009053e2c9c69b921b1fb5495640a83c8a4370e8c03c818d05820cdc09b4d37964e09d407980e30046007c00e8d369c5f161c2e24d3781b604dc1c1921a94e329c44f04b279a6e0a7c04c800b0012003459382631c5d2c9e5938e2f80f23f6a593c18d06ca2c9a69bc29f04ea03cc011801f01320024006801d1a6e495412e81c104ba38ba92ac0db01c6486e5388e779c1a2782717c2bb1c2e386c1e04e2d8b5e16c41e04e298aca10ca706c4790a264b3269bc07904c606341b28e768cfb1d4c33e4b81842a10c25bfc00b16fd29c60438085252d0a7e00e8e0d04ea03cc00f809900160024006829f04ba036409b8a7116ff0d7c71c8e3707810a7e06c8099027204dc538835f04c62c9c14f8e051c060f02593ce2f1c5a0f0214fc09900f62c9c1af9265042a0a7a593c47f07a2161c584c40908b10a7e2af847f02e24adc95c8353028a1eb43b587ef053e09bc1a28547086127961c8838307122dfa4f0c9bd0106282a424c80707411ebe1c8838307120b1c5bf46958cd21902329c25d06ae05143d7876d0fbe07c40e1823a897f26d40418a0284eb03cc07180230132002c004800d003a05dc092928d0a2e146c28e8511097e09d41d380df026e0cdc1c086530da2400480782d11a0e34043568d088ca74aa403c4275803a038c94685170b7a05dc09280f30042026406f929f00f204dc18e8009001a3fa4146800900060abc80082751fed12fe0718099097e194c1c381368ca74a3428b85bd0b5605dc09280df253e01e409c81370ca61bec32c873e8ca705dc092928d0a2e037c288851d0b7a16ac09c81370df60d7439e873f0d56175c32988490da609fc34a48499c521a560ed8344897f038c946851b0a2e16f40bb81250132051c12e83912556037c94f82bb00f23fa20a3c147010e02145844147964e020c64140f381c6008c00f80210142028c0b8800b0012003400e817301e61a5417983a502ce15c42c585910b2a165c0a3812f097e27a44f089df13aa1d141ba86ef10920c3c18489e513a21ab41a4872913cf4b1c1d0484993d21d144ef92df13ba274c359837113a20c5406b86d120b912fe2d683b9076a0e940b8831106160c645bf8d37097e006c121823b07ae17f40ee865b0cfa080c0dd44bf82e24ae495d83712535051e0718173074a059c2cb85910b1615c40b88b81132627a44f089df0e8a153c96f814713ba1ea43d587730ed2212442a85a7097e13ec29389e713c92e060718173074a059c2cb85950b160bcc04c831106160c6469b8b8106220ed41d2813d25aa29c25c0c171257a4adc95c92bb06a60dec5c092548d2b03cc0718023003e008400e8695071e486c4eb89cf010e4b2c4ed521b8d2a0074706c3a7037d2e86368928b0d9e1a241ea84ea858f266c5238a33144e1d141a681450f521eac3b987690ff2201c1d082fb058e290c19586eb0d3629125bfcb7f148d294622c845f0bf6197234ac0f302e6038c011801f00420284051817100160024006801d02ce16ac2d685af0b1616442ca85970d2a04bc528836707822e844eb89e913c2277c4ed89d50e8a1bbc96f808713ba273c06b826113c618dc82d83f320be17649394ba186ce0f0412e83fb25811b5694586cc8da31b442e486d494a305c452889d113d227543a28371173a274a53bc68b0511294653b87451a6e29445234a7782e229dc12e92b925360dc495d8b9d85ce0a2434582ee94ef0f040a981511fb529461fc86e50cfe176c36b828905cd1a56071817302ce165c2c8858b0ae203cc00f8021014605c4005800914ee1a544c989e913c2277c3a2854f25be051c4ee87ab0ed221542d384fb0d3a279234aca7701c605cc0b385970b2216bc2d685ab01e6008c00f809900160024006801d253e01e452887451a6e1a545234a51803a0034004800b0142007c01180e301e629dc5288173173a059a5c0c171257a4adc95d814506f60b1c94c4a5182e6059c2cb85950b2216bc2d685ab0ae205c404c835d0782098c12e807925824af495b869517020d5c0a287a90f561ebc3b987690eda22ac40387df03e2294495d827f05cd29461bd8a5124de0e8411982fb14292e064f5808713ed1a561fc86e50d2a176c93182e70dad29de071817302ce165c2c8858b0ae203cc00f8021014605c40058009001a2e0469b8a7713a2264c4f289e113be0d4c5d04d378e8a1d2452b4d03864e09f25d0c54f028a13ec69d4b9f8ee2217a53bc00d0012)) (q (ReplayFast.packedGroup 6 0xd142f586631a892cbe3a78753165e18ca447c7530ea21d3c35185cb0c55167e02b874f0ea618cc2cf801d041218143a68d930e8617042d783bd075618ac44b85f5111e2b4c038897f02e2096423a80a70f1e090422e876f1926363443e863b0cd92dfe3d588a30f3d167e3a787530c6608543a8874d077a0ee40e08bc10c56172c2cf86a2911f1d343a78d970e8605b42ad835b0e2e22a43b787b10295167e3a787530c6618143a8874d1b2a365c6c98743060a095c2f5888f00e22b4c2ad835b15e61c5c2cf88a70ce221e63b68878911f1d443a68d950ea6364c2f58257060a18143a185bd077e0ee44bf807b08ea19c443b876b111e1b7c28085091b22292406b812c96bb14245794b2f877a0ecc0af8218965b1d4c3a8874f0e9a37546e88c510c1a01d46ca4b298dbe0fbc449882190f62082593c81f112221da57fc5c10b6e10da3e7c7710f9d2bf62f48f0a95f318347894af786aa1c5a579c35b0ab61b7c38b8af1911a2bb645188a095d32ba478547a78ee21e9a574c74d0ea234cc3a98d2e8cc73ba476783271ec1198633185c70cc12a16348828a94a316f41df83b9025200540964a458d1a0b4a521c68f06820a2a50ac0530805279679c843f1edd278e34291f8937f0c9c4dac0bb2441225e3a9874f0be218aa41dc4950f7f001c41d886d0ebd1dd62eb865a8dab1d4c3a7874d0bf2196c2e487028a1b0d0409b44cd8b8216f41fd44bf800e00cc1b8875487ab00c43df8371912e1dd2169c74f0e9a1514380429f859a485213ac3bd075608ea118c5250925057e3a9874f0bee18aa0a2c37705ea0e82093c47f07e5049669d814c81e70a7c0df40238b5e1d3452840219ffa08b47fb401f8046007c01080a10146002c006801d01e6051409281270daa049c071830b02be08c40428275144e291451e427581c60b4c965827514950b4e18580e301e24b2c515423186320c2c18883b505e605c44dc89b3136a271c3a4837115e208c44df850105a60d4459389ae84630c644e380e3046213ec4e0827587aa006a118c319138e0c2c4da831113660bcc0b892d1135e0d44169415f8616049c32984bf13c2057c04180f1140e283c286827482bf049c32989e1061612fc18c8311077205c44dc89b3138e1d241b88af102be26fc118850d13824b7c09989c2846311e413a8a1513824b7c4e1415f8ca639da093c3b9076a0eb4179817501c605c41898317061a0c6c11889e502be02142668b75170a2ecc0788749175e0dc42888b97024e034c5d6850105a60d444f18b4c899b0c6c186831706260ee4179817501c6146c09380d3148611e450a84cd04ea2f6c5e88bd70e9214042a58b24899b03c45c78b8b1726152c28084cc94870ed41d682f317962de45c48bc30e9214041b882d317360d444f18b5093cb0c6c186831706260ed41d682f302ea038c5798aed15de2bfc28d8749024e0dc40698af115f21404169835115d2278e0e7814f03260862118c23115e6020c5af4231846205d407181710a36049c06989e301062d74078827516cd278e23c8a1515fe2be457e82750e924b7c57d42318462020c0428b6284632bac0438af6824b05140798023003e0084051800b003a08c409286d5935a275c04289db01c64b2a092c17501c605c4092928d251e034406984f50b5616ec28e851115e62dd45d68bb3175e020c0428749060203c496f8b5f175613345c28bb10aa20e245d4840908ba196417782e70d0a1b52118c14502ea03cc0718023003e0284051817100160024006801d0462278c4dc808302ba057c0428a07147a09744f2836714860f041c48a27148b03c452083db0035290e3a1874f0ea229145218e3901ae2ca451f4a718d160a2a4f2c25d02ea28744f28a7107821d0c3a78751148a4b0c5214a7186c20db4522874705962a124f1c01d001a002400580a30142007c01180f3028a08c44f18a70965314045944a7181c629c2594c553164b169c96984aa94f3169c53c8728962b169c9378a79a58a214a538d2cb14e128560ba85631c5d278e12e81be879b279c938429f84c606540de429982ea0d841c083c084eb11e41e683f2846305d40718171024a4a3494780d101a613d42d985bb0a3a1444118808302ba0a6412e89e305960a7c13a82f50602341a165c389173909d614f82cb04ea1d246bc80f11a0d278e1b0838325550b2e67980f11a710a7e65980f119990a660b88147190a321c62a8c8d06021d2426692df0aa232246408409029e10ca118c0e3251a144428e8175024a034c068928f16562ca458a8b2f02a20c043a4823125be4aac596836f02662c9413ac349256905160798023003e008405081710016002413a82f3028a0a644eb8af314f20c4c18d815d16ea2dfc5d9429985e60c4418b8319143a26e44cd8d371485051613a83b5074a0bcc07980e3003e0084050817100160024006801d053e05144d689930106057404289cf13b60a6496e834d06a60d5c4ea89d1139a0c2418a81cf13a60904078865913be14342c683cd174213c214cc47907720ed43a2874b13d2278c32c867a828b0bcc0b8851b06260c3418d814502ba02149678b7917962dfc53e414594b62bb457f8aef06a61d240a287ab0f5a1da43b588070fde0e841658298853f09d417980f3003e02840058009001a0c44185831706320a7c50a8fdb0132) (ReplayFast.packedGroup 6 0x20c657435982f61d343a980a514aa05bc02b874f1ba6070c1008c4f06b209440f880a70fb6228c3c44db181fe0f461de83b9037d03fe3a687531316029452a816f00ae2f9c01282551e06364c907876b0f16029c2358db107a203fa907c0250e9a1d443a98dd1060e14240b785c10b7a1e8408a80e307f247e63a9874d0b5e0efc1d583d11b62059c0428b429e07029400b8d2f00913a360b78117014e1e84448878a9c031d4c3a685bd0b5e0ee41d584f105de370c0758ae89baf053c06d40ff8e9a1d4c2e083bd077e02b44c585bd08e60fcc6c240a580ae1d3c3a687531ba61d446e887430b820efc1de8dd714a238e400a80ff02023a3405e8b4315d21b446e180ad15ce05ac17d837909f615f4358898b0ab60d6c9368125014a38023f9c8ad0fe53a366798a509baf0ef41dc83b307564aac02b87530e9a1d3c6e987511ba216f41df83b9025202f401d803d1c7200d45f381b71686262c1828dd71cb209540ae926d029e2b9a69dcd3b0295225618386db022e22543d2c85d0f4939de79084c71e05396e7608f1b1be308bc74d4c538bda314a6c6cf2f1e7e10fc7ae4a578ea21d342e085bd07e62bf452b8d8895fb37c477d83e91e15295e1de83b9037e16f42e083f31e1606de3a9874d14ae17a40db4a578ea61d346c68d848f1b16f42e083f30e9a295c3c68d9315fa25dc3318bb68f1b0ef41dc92a88cc717ac331476d8eda1e3271cc5af077e0eac07c8166909f1dc44274e2f8e2e22a43b787b102911ece45687b29c1b3bec78d843f1dfd382e1f88d6e9c07045c5bf814c910322644404dfb85a22ba26cbc7510e9a0ee41d582e705d219fc2ed84e70d9936563e2920b04f12bce7988f51098e3d92319c7530e9e1d3457986331ba52e3e3a8874f0d0a0acc35149bf8a4a26fa57cc5cb0d411e467758f6507720eac5c741b78bde2f9a079c2530b8216f41de83b901e61e4462883fb19e606dc0df8af91b2506de3a9874f0c56172c0db4d8d8bd62eda679c7510e9e034c06886a894af17042de83fb0ea61d443a68a5514ae2bf45234c53805237ea628c74f0e9a17042de83bf077a0ee45968019015a4a344c78a5916bb1d3c3a687511baa1d4c6e985c10b7a0fec6c585e9004e37ea596c74f0e9a1d446ea87531ba617042de83f315fa362a3c8c015002e03cc12987530ea21d3c3a685bd0b5e0ee41d581b70b9619fc34186850c5613a4177879115d234dc543860d1ba22b263588dc2950f1d443a7874d1baa1ac46e341b78ea21d3c35180d70d4103ce3a987510e9e1d340798dd31baa06dc5f685eb1e1518ce3088c52836f06dc319898d857e0364447c03b032506de07983bd077206dc15f81bf032506de129888f00f62cbc0db488f8b820efc1de80ac836f1d3c3a687531ba617041df83bd076602bc111898f18a601843088e2481e7094c3a987510e9a17041df83bd07720ecc1d580f301b6037c15f82b3111e4aac0db8019020203fc0568ae900f62b245978af91ba1223e12983bd076600d403d8b2f0f22088c57940f384a62a1c44780d901e600ec01a807b13192bce3a9874d18a126363a987510e9e1d341de83b30d46064c3428cf281e717041df83bd07720ecc1d592ab0032040407f80ad15d216f42e083f30ea21d341dc80f3159236245f5898d005237c2564c5bd0b820fcc3a9874d05f62b246f88afd17ce00a44c54ac98ea61d343a18d85176e2b246be860d0bd613ec5794a87896a094c15f82b301aa2cb42e085bd07f60ee41de81b70ea21d346c9860d150e362452b8beb0bda3632543c3b9077a06dc6c9874d0e862a1c5db8ac9148e0c142f58b5c950f0ee41de81b70e9a1d0c28285e91d063ab46fd81a3150e27a41838af29b271d4c3a8874d1ba229545f38d850bde36360158dfa965b0ef41dc8d33037200541dc83ab05ce2ba400b85bd0b5e13ac1df816704a61d4c3a785c1077a0ecc02480ab00fe078459687910c56057c2f98d73868a04da69bcef1241e3ada596c7530e9a18345968dc316862f9c6c280f10bde3962699c0171a5f17042de83f099e71e441118c518c1a186462747919dd60ee41d580151d5e0b9c72d82cd15d1167e3b8879084a71d443a68d950ea6364c129859e8fdb00541734663804a37ea129c2530c670ef41dc81b884a71d443a68d950ea6364c129859f978217ac2cf863284a7198c02b817b0e9a1d446ca874f1b2e1d4c6c9874317ae359428284710bd2094c61d818d19b60d5418086df111a1da43f682a1017a2e863a8874f0b7a16dc35186a90d0612e2129c2530c1e0d640fb867110eb21d43ed4b9782da4a9a331c17b0ea21d346ca874f1b2e1d4c6c985b7077e0ef41dc83b30cc617a42f58d6517822e5c4bf81711742063466d835518a2056456981bf060200740238a490a12030408b8c8985424afc3cf4c518ea21d346ca83010e9e365c1aa87531b2617ac5e085e91aca02f415087ed0ed21e7c266801d008e2924284811697af0ef41dc803f037d2e863a687511b2a1d4c6c986630bd235942f58bc1172e25fc2cf874f1b2e16dc1df83b31876183c712805d15a6495c0ac4b978b820efc1de8045015d2e3e75782e917130b3c57446638b3e1d343a98d930c671d3c6cb86071eb1167e3a8874d1b2a1d4c6c9874f077a0ecc1d586330b3e223c315815f0be6086474689e31782))) (q (q (ReplayFast.packedGroup 6 0x1d3454384fb1b8d1da62ad835b1c5d1b7642e87b08c6719fc2e64501950e371c52c84fb81d6398a266caed100d0f463068f6885f717d421b42538ee21eea0f8d2670ce105262ec865a81ff065c75640fd81fa23c4033893681fb017c0308a9a814b3ab47af82cf1dd1011e07e80170e9a1d443a98dd1076602942db83bf008e2b9c0ac80bd19e629540b780fd003a1d0c28488950d5616f42d783b90756005417784f1111503f6052874d0ea6011c57383b30b6e0efc0ac8cf314ae1d343a985c1077a0efc05280af13160f4400c91f91b25011e052874d0ea617041df83bd07720ecc1d5804701c603fc05792ab1316295407e825300be377408880f31c0903f62e080a501fa16dc21940ff81fa02942e085b701fe10cc12940ff82da1d3c3a687531ba6156c1ad80ff029602942e083bf077a017c56440ff8f621dbc45487ab0ed222343a68753003a07c46dd80ff14aa1d3c6e9855b06b61d446e88509060e1d0c36f85cf0e2d03fe07e804701c61d3c3a687531ba60d6c2ad816d014a1d446e887430b8216f42db83bf077a0ee41d9812901aa02f467881490f5a1ec43b5876f0fde22a417d871702f6181411180fe83e31d343a887531ba214043a78dd3008e038c1ad855b02da16f41df83b9099a295409480bd02921eb4093c76b108612aa07ec04701c61d3c3a687531ba60d6c2ad87511ba216f41df83b9024e007407e8dbb099a29540f88128899b14040b683070186045c5bf814883e31d343a887531ba203f46dd85010e9e374c093835b0ab605b40a08743017a052406d87ab007600f43b48be7036e223418286de81fb1d4c3a680fd1b9a150c3a78dd306b6156c0b680a50e8617042de85b7097202f40798149086e1ec4302876f11521c5a093c04703e2049c3a9874d077a0eac1d983b9008e038c9558a550b820efc05280af131600945eb8be6824f1d343a985c1077a0efc05280af1316011c07185bd1bba47e402f812704a507c61de83ab07660ee407192ab07a2364a07ec51f008e038c0a085af077e0eac0b38138813b0ee41d582e6808f1d3c3a687531ba60d6c2ad8743008e1da445080fd013a029457f409d813a02943a9874d077a0ecc12981f10446313c31980671c4907c604e80a5165d02763a9874d0e9e374c1ad80470ed222842ad8743013a03f63028716813b02942e085b7086e027407e8253014a07c400a8e0683e31d4c3a6805f0072262a07fc4350c66094a07ec74d0ea603f405e81f101fe33c40608a5114a907c604e87530e9a1d446e881b7002a396207fc17b008e1da43ed874d0ea60634627874f0e9a1d4c6e9835b014a17041df83bd0156262c02e82511c2207c40e180fe81fb011c3b487ab01f90bee18082a0813b011c3b485c10f5616f407e83fb0e9a1d4c1df83b90b7a02f40968a55018233c42e083bd014a02bc4c58d851b2602740c6805d189d03f63a687530e9e374c1ad855b013f05b40a4409d8e9a1d4c2e083bd077e0294057898b0e9e374c1ad855b02da16f41dc814d1bba02f4013812d14a9011e3a6875302da02943a88dd10b8216f41df83bd0f3e011c52a8509060e045400e80af1316009c1fd8d84808f1d343a9804719e222343a88dd10e9e16f41df83b90756027409480d51b760acc280809f05f62ba4175867f0d41027e1df83b90b7a04a41d5874d0ea21d4c6e887430db61aac1758ae90f421a0c906409d911a02943a687510ea637443a185c1077e0ef40808dc309f602744c580af195e01045f383051c422e8436e409d8e9a1d443a98dd10202370c27d88550e9e374c2ad816d014a1d0c04e82fb15d2294407d8119168615f42d380a3013e377204ec88d0e9a1d4c3a88dd10202370c27d88550e9e374c2ad816d014a1d0c52881190db61ac457480fb168615f42d38ba101463772023c8070f3e1d3c3a687531ba60d6c0b680a50ea237443a185c1077e0ef4180880914aa133427d85051b8636146b080fd02062d0c5748379074202ac4c5809d008d35861de83b907660eac01e92aa808f1d343a987511ba213342828d8509f6370c3cf880914aa0c04403874f1ba60d6c0b680a50e86381c07e810316862ba41bc83a104aa02845f380471bb913363a687530ea237443cf880914aa133405e8a50995f010402181b6974321543a7874d0ea6374c2ad816d014a1d446e887430b820efc1de86b115d203ec5a1857d0b4e027c564c0ab131513363a687510ea637441808743111a1b6c35586df0f3e202452a828d099a2e82445cdc30d622ba2266c74f0ea20a341dc83ab099a1aa425a87a115d22e3c17344cd8e9a1d443a98dd106021d3c6e9835b0ab605b41de83b9023213340db81c102f60a843f7876b0f5a0522404c30102da142406081128f9b21ec3e647f982de380a3d0c74d0ea21d4c6e885bd0b5e398c2768ac88ee70e8408a880906b322443d0432990120e820aed2db074103fe3a9874d077a0eac116823b195d02963a6875301fe029452a874d0ea21d4c6e883070a121d0c2e085af077e0ef41dc83ab015a005400b8039006e059c0db8b431cb23ab470080e702ba1aac57486dd05ce222c3b987f9065208ec767822d195d0ca6137874f0e9a1d4c6e981c3067a35841a7832881ff1d343a9898b01fe36c401f8d8508e616bc1d583bf002a059c5a1801d077a0ee40dc83590476) (ReplayFast.packedGroup 6 0x3b8a6eec8171bab1c946e2c88310d2190a6dfcd071b8a3cd2683cdbf1a0d374e3a98dd290131d4c3a68809192d374e90a923715d1374611292149b9f34443578da097b71f645ed4dcd9b7e371679584cb1c9d36fe26384cf1ca92f663a98bd89b7b13246304d898d623d7a69bcdbd1c8a34dc1688e929abf3ba47978f5f014a36fc7a74d3d836e34ca5f2c1b70ea61d445f286eb1746357c2f78d3c97cb1d4c3a8874f17c9341e7aa84c91cc52fae40d83ca97b32f643ec8d76836f1d443a68047036e2fac2f68d889963011c2ef8cb0995b39142648ea8991b1d4c3a88d06991717ac2f68c8c971f171c3a9874f1e5e0f2c40a88990fa2071c0f0862d171d2dbe3a7874d16e22dbc3748b6896d732b45b585ef19153586374923e9aa317242a184a09a571c945c44c7f9ac23d7a63ec7510e9a011c6e285eb17b914163a7874d1dd214141938c7f18fa1ba463c85431e9e02ec9184d0799522d9c2f58ca698f729543a9874d1a9618e46a84c738b920a2a630c3cb17db001c40a88990ead18361d583b905d2171c3a9874f0e9a31fc63e8c7b18c21ba463c84090c5631cc3068bec9a0b226492a4b918ea61d445c88d2b1a0a17ac6834dc38f8e1f044288899107a1f4424a8005039936fe26389b49b7b34dc16782d51c952e4e2f08bb297231d4c3a88b91172617a45c24dbb8bb236d62e085bd245936c61de83b9002a06fa679c43f0e4a011c6798db29b53347c5c685eb1a41365e3758d229b2701543a7874d1942327c6c6c6eb0dd2493a6c5c5c10b5e115c6c68ee9064e31d25e4cbc9179617a45d54beb8ea21d340db8bea9b0b1c9432146b18ea21d343584d838ea61d4464e8c9b0bd2320a6b0cf5d1cb23ba43928dfa9a9f173c7b248099b4a18e46cf46b190121ac435786ad18d51ac63a6875110122ba43588caa9a9307843164d35904a190c433c89910cd34ce1dc83ab05d202945744cf98872101a67bd247033d33ce2f48e0a99e317a45ed4caf859e3b9a636cdbd0dd636fa629c6b30de9314625d83ca97cb373c5f285ef1b05313e05285cf17db3abc7b282cf1dd52f9e3a78ae919ee1ba467c4bd78dde1bb40794ba18ea21d3c2f285e717d12e3e0f08f5903ce06447414b818b9e3c4a5bfcf591dd2174c4f18e8296bb2c246d58b438dd636a2597c10909e12cb67b08b298b9e3da2587ca550e9a49443758daa96131d3c3a68d491aa21ba46a74aff80aa47d2573cf630b9e3d724a3c637128e02145874ac9883607ac52b4a878b8216bc528845c94b30b0c0cf4a57a4ba072a52ac63d0c76011a4bcc93f12f2023c47f4a518b8216bc4c585d908b1263e6418d6f0c7235a24b8c14712e11e1604b8007240a1e124c5c7530e9a0ef41d5823b0cc123c60b680c30606045a128c02704a2017474648a98e96095c2f68670914316fc2d9836702b1225613280aa91171904201882b10dd213e2c48740901331b48ff8ca8900f0b3c193819f0ff3476c0e347ef827e12842c88166825700ec09543f7891209b405643f587ea16ec1fb47db86da1c823ddc47716111ec623f855f0b8919be3a5866e8f57121c055466d849a19b23d0c17502b11e3e132821e85470f0415182188f1b043400a831302591dc634584a08e2b0d6c38a462182060c34310476b876a0e942ec8242899b11b4210414586aa1d1c1248619028a13343b543eb89fe0faa3b7c1610a4e213c3dd411389fa03a4089414d82da0d5c02e814c8ed71d1c2a987168cc71a0c25a849e8c43144409445098d0e1c0a282cf5d045e3ab227dc5db0d1247aa183c0c30aaa1fe2175c85d0f1d07061df85c1077a480a079c0f30e9e1d343a88dd5008e1d0c5288a59060e314400e82eb0382362a175cd3318a1070623885e90a0a2ca2079c0f30e9e1d341df85c1077a495c0e08017015a198c4c741c1838203cc3a6925709f61d442de85af171e4834175850189d6027436841c181e61d3c3a69257077e17041de80150032070227dc74f0e9a0efc2e083bd0d061a1433f84fb05d600540e0c0ad03810bae2d785bd09f613a43a7874d07720eac17544fb8e9e1d341df85af07561dc2079c7510e9e1d341df85af075614245c780f30d521a8415f86830cfe1dc43a7874d0b7a16bc1dc83ab09d213ec175c76b05d62d1469a8e390a0113ee3a7874d077e17041de8015015607060e0898e81e714245c780f30e9e1d343a88dd5077e17042db83bd096a10dc310876f0d46173406a8a590f4213ec00a80ab0f1913ee3a8874f0e9a16f42d784eb013a34d436884fa8f431d3c3a680190bb6365c1ef84fb1a691dbe25a8b8f0e9e1d341df85af075619fc3b7877180321dac0b38b448edf19fc25a8b8f0e9e1d342e085bd0ede2d143b5801507e62bf46c5476f877e16bc1d58b2d002a059a284c76f0e9a1d3c0798075131e01dc2848e39168a04e404284091b69142607980470e9a1d3c03a898f08ea096402b80bd0ea2375452c83070a123a3400e8b5c8edf1d343a780f300ea263c3b7874f0e9a0efc2e085af0756198c0e0801508b2059c6da808516891dbe2e085b717010706023874f0e9a17042de83bd077207041fc8bed18a6362a331c74f0e9a1d446ea8047077e16f41de83b90032005c0dc812b17da198c52c476b8e9e1d343a88dd50b7a16bc1dc83ab09da0bac6e38ae90d6203c473144fb8e9e)) (q (ReplayFast.packedGroup 6 0x348c58f86571a2202144b080ab192e077436a8cf5174a082437583d11a19325e635874f1a461d4c68f85c7063a073c3168c1b0c1e3bac7578f5117c302ec90a415981fe0eac1dc82e90b8e1d4c3a685c10b5e089433081df08b205641a18b6d1b6a36c469e8be118e73cbc7af84c71e9d2f865c886b31e410d3e3a8834e96db0c7407f8db51b621f661d583b905d216f42d784e90e9e34f46ce8f61014a357c3748d2282b336fc2d783bf0756059c07f8d370b8e08940ef831d03b60ee417485bd09d21d4c3a885c1077a2f2c68f8d21174a02ac20882010a3e06e43ec8d5e81ff16f42d780ff0bae056472d8b6d09761b2c2758c731b620c745ec8be1190f3a842228eb297c3171c2d785c108be3834209851f17c23b147978f2b1b86066c0d480151be92f862228ed51ea63d746e1819b17bf06a400a8dfe97b3396c1d583bd048616bc2e0845f0ea61d4464d8c9d16c617ac5c78ece96db03fc2eb81591cb60eac1de82430b5e170422f85c90b8e1d4c3a8874f0e9a0efc2db86d105860b940b38b6d17b22f84381813f026e15242078e4f190e2f7c7998f2f128e32c2643c7530ea21d3c3a68c9b1942327464f8c750dd63ce47b085e91ab12f862e491d097bf11147124bd9995a3a825b6c7530ea21d341df85c1077a325c6538cab19522c3431b80851eba251464685e9015a0114643415987560ef407f85d70486355a07fc5bd0b5e13a407f8f3502b22db42ee4bb186821c0a5b6ceb71dae08b41de83ab04761d444c58f5f087220f46838dbb1b622d0e5b58c8b16da17a45af483d8ea61d446538ca9079617ac92141598b8e0ef41d58e2101fe382c7b88f350ea23d7c0ac8d071b7636c419e85e2869f2f7c182cbe10bd22ec20acc0ff1ebe16f42d784e91c7236ec6d88d9c81ff16f42d784e90b820ef41d58159047603fc22f8e5b0d620b0c1a78bd91cc6399c90e87c90f82200c44c88710fa2370418e89e31cc601440e485c70ea61d3c0f0862d15e6079c3a685c90e0616dc2d783bd07720ecc1d58d771d1615241828b42869f1ac416185af0b82117c2e485c70ea61d443a7874d192e329c65586371d663ccc7a9819f08821f1c7a18851082620f428f834e81ff05642de85af09d229444c584391a7236ec07f82c31b62391c7318e67045a067c3e088990fa235dc0c88e7f845a01448f44e6d83522d7a6bbce6300a2171c3a9874f1aee18b457981c903ce39fc2638e7a9ccf3a842638ea89cc73b2c2638ec49c8f36745edcf2f1d5a373467b40ff9b760ef41d5823b0d6236c46e68b9117b603fa6e6cecf045a3ab269cc1590b7a16bc27483b907560bbc2e4828b1b9a0c744f183bd075608ec35885c7131610e452887530ea21d3c1dc81b91aee18b469c8c1b1a3e348c6908b8d0c1e17ac7ac4d399a72391c72ac3cb23ca1f42727c3bf0b820ef403980aa9c8f391c7488e6d1d5e01440f381ca9c8f08b416a8e469aef171c3a9874f077a0ecc10d8219085618aa182c443088a3ca20acc3050b8e17241df85b70766355c71c8d771c9e07741448201055e056408281369c9f073c13f81949c970cf41454e3987720eac1778d769c1717242e3874f0e9a35e619f87029aef0cf46394d399d420b547274bcb92c2020c58f43058b8e0c1419e81dc9767110467b47d98bd62e32182c3bd07720eac6ab82430372195c31a82250b7a16bc27485c70ea21d3c2db81cf0daa31cc16182ef1b76372c28f8549081e2e9418287d917663a847978f391cf606dc0d286ad17461bac5f44bb3877a0ee40dc8751078a131c7ab8f4f1d5239fc5f281a50bd22f2a3ecc3bd077206e42e487510e9e1f647568f4f033e1f1c428883d069f48d42474305877a0ee40dc8751060a2ecc2638ea11e5e0d3c73d4bb3877a0ee40dc87511e9e3aa473f834f836e06945d943058ea61d443a7874d1ace35f46bb8d7b1af22ebc69c897508d217ac182825706ea0d3c0b892689b97041409f4cf1898e3d5a5eccf33098e3d4a3ecc75117b21f646784bdb8ea206dc35786b317b503fe3a8874d1b9606dc07f8bb69b971abc3598d7898ff176c1d583b905d217641e984e31a6e382c5c88c7e9a4b1c947598eef1ea63d0c1678d249adb1c9457481b71d5a0b5472c4d2793c617447444be797ce2f5c3a78ae917ce1bac6934d2595d21d443a785251a4e349437586ad136935763a9874f008e372c3758d5c979b2f342f68d6c96df1d445b74e2f8796190443488168bc7178c5f24d9d8ea2178c5ec4b6f96de322c5b5498f8ea61d344c74d5b8e9e1d346d18da50dd236726acd241033d31b63a7874d18da2f5c6ad86e91ab12d0e3a7864316122f5c5a14e259ea6132472f4ddd9bba0f2a6e2cdc5102d21a644188689aaf171c6e44b938ea61d347b58f471eaa10fc2928d568c0f481c20340f39e663ce479a8f310e4a03cc30380468bc7177c2f18b929b4f17bc6d64d579b4e3262636c74f0e9a31b46ab4bb38d5a2eca710c2431b930cf40ef4d7f8b9e3d8a5efc7530ea235fc6e485ef17bd14063a8874d0b7a16bc2804b6b8ea61d445b54e119d663bbc1668e5e9c173ae47b08e031721381e0cf8761800e1d843e34e058bd634fa701cef3059a399a700c3ab07720ba43a78f6f1d663dac7778f53059e131c5748d230dd637ee37489b49a570eac1dc82e91e663ce479a8ea11a56) (q (ReplayFast.packedGroup 6 0x1142e085af046a355c1a785dd08be3d7436a809d0d9636d46a88e0d16dd1b5611a8eef1e66177418e87510e9a1b5436883e31b6a12ec1e48e111cbe205405b9212869f01142e38a450ea61d3c3a685c10b7a16bc1dc83ab0bae19847af8f7105d2116444e854309e236d469e8b91032e0d3c3748ba117692d0e0d4819c860b01142e3830516862f2452283d297931aac1dc83ab17910f4e2ec80450d620f4c27188ab1eba35b47b04ba59c1a2e8e2a1841296870c1435583b9075617745a182ef1b7622ac78547bb8f7618aa5a1c6ab0b7a16bc3588f0b09e236ec45543d78d5a3452182c6ab0b8e077c18285d91aae0f5c7598b4306862e925a1c5d91d660f3c5d18b4287af1aac1d583b905d2176411a8f5d1dde0b3c1eb8b90860b1aac2e381df0ea61d342e085af0bba198421c84591aae0c1474d4b6d808a17242e3874f0e9a1504380489d9aa20112182c6ab07560ee4174831d008a17242e387510e9e16f42d78a450a86354425d84f11b6a34f41828f2f1dd202941e5881511321f8c9178276860b1d4c3a8874f1722065c16786af17d22f8c18286e91de5221643688848e5b21b444e40458b8e1d4c3a783bd075601142ec85db04861cb425d8b6d1cb62f2c0d08bd90d623adc7af8ed700a2066c3e088990fa207240f0862d1a9d2f665e580450bb60ee41d58db105dd2f2e02285d916da396c1d583bd0486176c5e58bb11ebd2f363a9875116c632742f58c9a979701142ec8b6d1cb61cb425d83ab077a090c2ed83b90d622f2600c82ee97630f5c4554b6d808a0ef41dc898f16d92e963a8874d14aa08d47568eb71d721c940238db30bd62f3a5b6c04507ae171c02283ab077a176412181df0e5a12ec2ed85c90ea21d3c1dc8b6d174608d44558f5f0d62473c1744ba387720eac7568eb7036e1acc3928b911d7249dc1744b6d8b8e01141d583bd0bb2090c0ef872d0bb60ee47b58f5d036e1acc5c8833d05d11cb602283bd0772263c02285d90e5a396c1ef83ab077a176412185db0b92171c3a7874d077232ac6468f5d1ebe1c943588f6117620ba2396c045077a0ee44c7872d07be0112396c72d008a0eac1de85d904861d4c3a68b6d14aa329c31b8caa96db01141d585d90bb60ee47b58eb31eba2db41748eef059e0f425b6c0450bb2171c1d583bd1c411cb602283bd07721cb44c7c017037d1cb62e3804507560ef42ec824303be176c3a685bd0b5e2d0c5b683d309da2e8c3968ead1ebe08d4650872506863d82396c98f0ea61d4439681b6974717647598f5d16df2f7c0ac4b6d8ea61d445e28d9f1b4220242f58f5c96870eac1de85d90486176c3a683b9079e0f646ce8ead1eba3d7c11a86b119560ba43928e0b1ec12c4e4a4808516251cb60ac872d1b0522b66e78da4907b1d443a68da51b42344463586af1ec91416043808f120903fe3a8874f0e9a36946d08da310123dac7778f531ede1abc6fd40458b92171c3a8874f0e9a17042d783bd075603fc02285d70a02117c121883d1cb61414381831d04ae38346da8db117b2360c25d8ead1dd23d3c36880bb05864852282c0450bae20f472d83ab077a090c07f850107660d146da8db111563d8476785051b1520f63a68751008a20f425d86d10586171c1d583bd0bae090c0ef831d01fe14046da8db1115a22ac7568ee917c23d3a456c04501fe14046d88db50e9a1d4441e84bb0da20b0c2e383ab077a175c12181df063a1d0c11a8eef1ea63d7405d827d0fc622643e08bdf033920f62e383ab077a01142eb824303be0d0c1d583bd008a175c12185af0b82117c07f85010e9e1d346da8db1107a22ac7978f5d1ec23ba47a78445017632846b08c9e91571d445a1483d8b8e0eac1de85d70486077c0ed8743046a1b547ae86cb1b391d0e1d583bd048616bc2e0845f0ea61d447598ead190e263c0db81590e5b18e46d346d58b5e17042eb845f0b8e08d47ae8b91032e05647068087011e103c2098ba5026a23ca0acc7530ea22f22022c5dd01fe0eac1dc82e90b7a16bc27485c90b8e1d3c3a683bd02b208ec528898b04ae1c0c0228b6b0fb21b5411686b10c1a0c9c77846d59cc63b5a022c0ff02b20ef41d5823b07720ba42de85af09d220f46e686d5037e36c41d583b905d21d4c3a883bf0b5e34dc0b38d1f1a422f2c2f480451a011b561d583b905d236741e88db51a6d0f463a987511b51095e2e485c70e9e1d341d983ab068a151c38041598c6a03fc1d583b905d217242e3874f0e9a1d0c1e886d518e61f640ac81df0e06195c5b58db51b6234f45c88be50d6615ec1bd8dd91e6a3bc439682c5115622b44028b6d078a2dbc19086eb0742095c5da4b6f8ea238145d14b6d97ca1d443a78bcd0dd62e6c2f58d4c96d73ce46788f7082b30d0c0ac47d99cce3ada0acc6d518e60f4407181590c6a03fc1d583b905d2171c3a9874f0e8636d46d88d3d17221acc2bd837b1bb23dc439688b310ba1ee40b087d9039e18b4575c5cf15e51f663a88b6b16de322c09a8aea8dab16f42d784e901fe0eac1dc82e902b220f432b83d116da1b543a78db51b6234f46ce87d91ec202946cb4b6d86862db2635c7530e9e367c6d1860f187d20f63a9874d0d62198479a8eb71ebe10e441e43d182b203fc1d583b905d216f42d784e9077e34dc0b38dbf15d2171c3a9874f077e17041de8c6b1a3e) (ReplayFast.packedGroup 6 0x3d5c7798f71059e02ec6e946b18b6e16bc2a48e0107560ee41748b931a4a1ac45748a550e8603fa3c3c09b01291d6e73d92251e611abe8f287e287a700fc31943bf877e00fc2fe8632877f00fc3a687530bfa0f4c32d8439077e3a4c35786cb807e1b52357cea10e9e1d3475487d901760f2c40a88990fc620dc24a84910a3e1abc13d831d17ae1c1c75c46af89461d443a7828d0d510efe01f874d0ea617f41e985c10cb616bc22c8439077e0eac022833d1d721abc3488543051612843f78109027d1abe7568ea10b8216f42d783bd077213a475487d9079631b440a851f113220dc24a80b91c8a00540df83f91b390f4e2fe85c10e9a00fc3a9865b0b5e197422c86cb07560ee435782e9044a0f4c79a8f2f1e723b8c167819f0f8222643f1875b0a862f9c18e92150166198c71d475b859e2ba43a987510e9e3cac05d92390dd634b42ef8d3087a717043a6803f0ea617f432d85af08b21b2c1e986d58d061732365c74f0e9a0d0c2a3870687a700fc3a687530bfa19742de85af09d20f4c36a81cf1cee1b2a3a1c4c7195d1b2e357803f0e9a1d4c2fe865b0b5e1d3c63687bb0d950f4e3578f7116d60f4a36ac5fd0ea61d3c31686af0d962bac63946cb807e1d343a985fd0cba089432d8439189e33da357c5fd0d0a133a32bc1a1033517a601f87510e9a1b3c36682c3097633da267c03f0b990f4e01f874d0ea617f432e82250cb610e467b82cf1dc10b4e93f819e84af21443c340a5899e0f2a04ec68b23c61b3a022c74f0e9a1a3c6bc403f877a0ee4052898f05a601142e385c10b5e0ef41d983ab07a608ec12b83450bd200fc04e845f1cb62e943a7874d18ea328464f8c670dd6380c75c45e99b6202922f1c7c9080e200c41643d38b8e0eac1de803f0486076c05285c90ea21d3c1dc81b9031a1a8a01fc2d3014a01142e387510b7a16bc1de83b90756175c0df82e907a6178c01f8ba31b6234dc278803715d21d0c2f486ad0d963cd22f4cb1f010a25822f1c0a5077e16bc1d58db102cd00fe1de80a5077206fc1d582d305d21d4c3a883bf0b7a16bc6d88d3709e204ac01f8d151a262c745158d1119fa03a42f48e5887a7175c05280450b8216f42d784591aa236c427842d3814a0ef41dc81c193c606e20dbc7510e9a06dc8fd8ae8836f1ab43598d14814b070402283bd07720eac11d81b707a6095c05285d90bb631fc72d82e91b11095e02285c90b8e0b4a052c0a51cb616bc2e0845f077a0eac11d80450b8e1d3c3a68ba31c1a195c65040a5877a0eac11d87530e9a0ee42eb866104ae3ab46e68f2f014a0ba421c8cf709761ac21e9c1b703820ef41d5823b008a171c3a9874f04de178c2ec85db1cb63ab47678f5f148a01441e982c3033e1f0444c87d116fe35240e445e3836e070402285c70b8216bc2f1845f174616bc2e0845f0e9a0ef41d5823b1cb63834650874f0caf327c36a8eac8c1b3d1c7b88d931dad178e02281b703820ef41d5823b0b921d4c3a6866114a23b3c6e684391aa212ec5ed8b8f07af0b0c18e828a84af0ef41d5823b0ea61d342eb866114a23b5c75b8ef104ae2db41168f71064e18320dbc3bd0756070411d81b70bb2396c5d841b7808a0ef41d581c10476171c2e085af036e117c72d8ba5179906de0db83bd0756070411d80450b7a16bc2eb8a511dae3adc6a8822d09e236d445543cf820e04fa0dbc6ab077a0eac0e0823b036e262c72d8bb10bb906de1de83ab038208ec54381b70bb20f3c72d88aa836f2db402286ab077a0eac0e0823b0b7a16bc6a884f11b6a22ac1eb810b008a16bc35585bd1aa213c46da81b70a862e4435785e3002a2bf22f1c7510e9e361c3748d8087af3b641168eb8869f1d6c00343059e6619a479841c1808a171c1de83ab060a090c32b85d903823a84756834f07560ef418282430bb234ba1a7c15908822e8c75241c187560ef418282430bb2175c32b8225008a171c0e08f5f1e6a178c1eb80450b8e3cd41f18db51a6e0d3c6ac46cb88823d1a2f1c0450b8e0eac1de83050486175c0e085d91e6a3d7c32b85e307af05641a7c4410d95070602285c707560ef418282430bb2175c32b82250ea20ee41a782e903823cbc69980a507a211045d18f3e87a30f5c67b41c187560ef418282430bae0ee41a782e9008a171c2ec8657038205645c882cf1dc611045d18ee483830eac1de83050486175c1dc82e90bb2195c3a883bf0b7a16bc6da84f11a6e059c0e083d115d21ab468a8743964202144b1434f869e3c2a2f1c5d70b920ee41d58dbb05de392a1a7c04507560ef418282430bb2175c32b85c90b8e0ee419e8ba305160bbc6da8159069e042c6ce434f836e01142e38a450ea21ab41a785e31e710d3e3a8874f08820f147a58d3f0dd6361a0acc75302b20d3c2f785eb1ad10d3e3a987511b5a17b46b54305808a171c182834f0bb2176c75b8f5f1ed608d445583cf179a110c365cba31e8d0d3e18285c10b5e0d3c3658eb70bae117c6438bcd1d591b2e1a783050b8e01143a7874d0b8216bc365845f174638346508bcd193e1b5670680450b8e29143a8874d0bba3cbc7ae8f611e7e1ba40298407104a226440a87c10796487425d82c30da11b2e3a9874d0b8216f42d785d70cc23d7c22c88ab113a36d4278434f860a17042de834f1d6e175c1f88742869f0c142e381df03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c760480f8a0623c2336c74b0cd904ae18b812a87d711b41f5411382de044a266c55109991c563a387148e931d2457b46df8e921b7a0a5c16d02951ca63a287288e571d1439546db8e921b6a053c171014d19ae3a5866a8ce31d2c338411782de045a08ac16f02291c4e3a387128e2f1d1c38b47118e8e1c42400c8111001203642e884c9007217441147b990ba1ee23b2c8030ec91fae40187ea8f37200c3cd479990a21e623c0c8510f011de64288778901721ec41847df90f61f7a404c891108d201644888428ff7224440f47f591221fd23f7c8a310951f9e451882e8fb7228c3fd479390da1e4a3bfc8830efd1dde44c87768bab218c2ea47d990c217522d3c85f0b4d1f2e42c85a68f93215c2d347c190aa169a3d5c8530b4d0e8640683a08eab202c1d040078eaa001a3b2c765000d1d5e3ab80068f231d4c01f874d0cb505860b581608ebf11c4454475b8e9a213a3a8c75125611d063a787da8e7f05e444a473d82f21eaa057c179015d02b60bc80ac815705e4055416782e6059a33dc7530cf519e63a986788cef1d4c33b473b8e964732096c177025904a60bb81288e731d343a046e58ea21b92390c74d0e7d1b3e3a6873c8d631d3439d46698e9a1ce2310c74f0e410fde0bc83f68bd305dc31045e191221f2a284c27d077e072a280c3a10b4e2e7c4074245848a13ae2e884618ba646fa122c24521fd116e40283a087a70e84408880e87a309f40e683bfa52a1f9a182c4a30a3e124a122c5d10b9e440211fc40703ab4a1c24a4105898e14940828005247d06de2e885cf21e10416263852523e103ce23085ad08b5011e11f83a70489011605d84908047008c79780450bee2e02022c0231e5e17442e7875a8047008c1df803f0ea21d342e085af008a011c34486cf0d9a0b0c25d84e501e618042fb860308ae041470683cb102a22643f1882517023d847748e591e7e014c05b840717ae09f2082ceb31d5a3ae47578ea50cd210fc19e84ea81e700fc0228047013b1a242e64047808a008c01f87510e9e1d34023809d0c021a1c28487010d9e1b3418e851f058612ec74989b51d5102762d785c1077e117c022804700463acc75c8e931d5202ec222809d097648fc28f8525098a3a9204ec03f0ea21d3433f86cc808f00fc3a8874d0b7a16bc04e4045808e008c75c80450c0600fc3d740458046011c2e083bf0b5e115c01f85bd07720eac7598eb71d4a3ae421f8601008a0ba407984e901ff1a342e640f3836e1d443a688ac808f011c07f802301e617041df85af08ae04120afc5f704120772082c7510e9a17042de8ead1d6e33cc75240f3808e0efc7ae80f301ff180c1df85c10b5e1f02079c3bf1e8617042d784571c1a03cc50a84150b9e057c7b140f38ea61d444128899102a0f1c2f285e11b59011e37383bf0b8216f42db85af09d20c1407f85f70c06115c2a483d118e62bcc079866903aa011c3928b9281ff03fc18285bd0b5e13a401183bd07723ab475b87d90e4a041463e922503710f462e083bf0b5e115c7068d5a860b008c1df8eb283831d7c00340ff81fe16f42d784e900460ef41dc8ead1d6e1f6439281c118f903fe1df8d271eb9008e01180ff0c060f4a07fc023007e0f4490c85010ea21d3407f85cb0d9e042c36640ff877e0c1407f45098e9e1d342844305860a0d0c7b0874316510c16011803f07a248641df87510e9a16dc2d786e70a9217a47978f2b1dc63ca429287910b9617dc36786cd060a0b0c25d8d5d063a26d22f4c3bf00461ac43c885cb1c1a08d42f4479187a6008a079c5b70b5e1b9c2a485c1077e115c7068b0917ae03ca3a1c5c10ea61d3c2db862b0c5a1b2e10484328d63008c1df8f5d07a617dc6bf43d1804600fc34585cd0c0217dc596803f00461a2c2d785cd0c0617041df84570bee0cf41e88f2f060a3834275c0470ea61d3c40443d18ea2008c01f874d0d161b3c17286cd0b7a16bc27585cd067a1ac430185c1077e115c70687510e9a00fc366874f0bd231ec41e874281e71d3c3a68b5c80470efc3a987510b8216bc1dc83ab0d9618042fb860301e6115c01182e90f223d2c7b78ef31ee2279408282cf246e0f423c8c023077e1b2c2fb8ae7020a1c947af85f71a9d04160238d330cd21e42011c5c1077e16bc365860308ae18042fb80f30b96008c3a987510e9e0cf408287ef1e963dbc7b88f611ed227943e486691b5a1ab46cf883d892e1a823f7c5c1077e16bc22b87530e9e2b9c3f78f5f1e8e3d9421f8669008e20266a586eb1b5d1fbe13785c10b5e115c3928b7f0f93011c3a8874d077a0ee43348f41087e36cc2f581c1179d1f0622f8ba28d971b2c011474397ae2c3a358c3bf0bee2b9a011c3bf0b8216f42db85af09d2008c2e586010bee180c2a4845701e6041470087bb0d621d0c5b58f4b13ca20223a1c3ab07720ba46368b930e862f9a358c3ab07720ba42e083bf0b5e180c22b85f70c0216f4274831d03a61ac45b58f4b13ca20f2082c3b907560cf4145813f020a0bba3ddc3ab077a090a011c023077e03fe1de83ab0486077a011c3bf077a0eac19e8243077e0d0c2de85af09d234ac700831d0f76008c262851f1abe111469585bd0b5e13a4700802307720ef407f8dbf002a08d40df8bcc804700fc3a985c100451eee2de85af09d234ac70083ab07720ba42e084570d62) (ReplayFast.packedGroup 6 0x4da695c4c9247d27060bc817302ee292c46780851381349e348849c8ca311ec32882610cf534962e386310c5a120433d479b81ee0f2c3cd881c9a47142c690c58d0b89347e2eb872f0d9934562a084109a270b3405b8d118ec20672686c25f03b5341e28786e489db142c24b84ec9a0b1394344849c8db703ec094430186021b6a680c36b0c52188267ec51d063604b267cc26d015d33d628e812890bf07ac036885f195929d64e88b7b018629d2679c68724f533c60ed838303b932c62af8565093d12ce03f807b04ca02b20abc5b302ae12cc5f3c0df01b60c4c946402380462f9a4c5c023131523c601188f09613008c584452d804614b2454c02311511ec601187b08547008c151429980460a622e2c0230b890f0601183c0995f07f40ed4cab8a3e10e42094ca78f721fda64ec51f0989071e4c781c6993306840c94bcd83d632b253cc58306fe29e25c4c58306fe14025c0c6ff026d2c4e2a2813894ab18041a181dc912f21e4449402380463c2a448c60111211eee0a7807e8f23014404a4753829e037a3a7c5430821184612b80968757009c7464275840206420acc05f1a75008e0118b80807f0b3c67b40238756008c76082750be200fc21c8159044a1d4c3a788970c2218b23a6c055249a21ca3a1c1a5033500fe0ac803f0f7518460f084150779008e2fb80230e85183602a924e8b8302ec91543bd80aa0ef201fc03f0ea61d3464e45b78686057a267c1a11799100e2f885cc877b184420143ab9dfe008e2fa80230f2209d63dd8158804705641de83ab04ea008c228824284eb09d40acc1590bea133a1dcc235033505661dc803f02b216be2fb85cc89f717dc10481da899f0ee4267415982b20ee401f85cd0be63c8a0accca702b23c6a1d9c0551b1905660ac8ca70ea617042d783ab14aa1c9400c845d1626059c1d988230dce1d3c2db85af0c1a327c27d86e90a923262589c5c1077a005c0564a5587560564653874d0b8216bc1de8019002e11740b380ad07662c4c65048ab95da1f0235ad1f70fad177e2ef86b490e7015420143b9915619fc342887307723c821dfc3bf107121ce340867f10e63c8a1dcce9b07720eac1748b891dc122461a181de90e71c9479048618096224242ec04b10b90ece1de83b907660eac11a8df11d1d1c3e962926e8cdb0934336887310fa21fc96283d310b61c3c39548118a4a218222bc7e70841056677d815911563bfc21f84571e1516f62f987ae88af16f42e083f1194e16bc0ac84571b0622ac11988109157329c78d481f8bea10ac2074159995616f42e083f10bea329c3a9874f0c5a18ac215881f1e363c2c4558a5502b1207e0f081a1103d32b602681c8995716bc2e08ca708bd32a602683270a11207e408881f1c363a6c026925a994f00fc3a9874d0be219723c4c7e70f1132762f8865a8cb3196439c4c9b861e1b9264bc68f101932361b4821e9917098433c4c878a26142c1f04c7f8d1a151424f4bed97da0f1a36cc6d90d6d31f621f840298f708bc21f8608973f1a045cf4c75888631ce119860897c302ec5f04c6d95da2122305c869104e1f4c02a84430466182c0e44c6ba496072a406c2af05111ffe1958527101a1ffa627c54516d52fa616880b704f9263e0f0898e97cf0d9412d83c097cb1a0434f870897c7492c0e44be1859e09e25efc5cf22fd2f6e240867c97b3106c7fb4bd7816641525e6c28d03252f2e44287c49793046406e4bb58b9e46525d8c4c707912e961be89e793ce1caa5d0c311037d2e7e15882868e0f0adc0c9461789061cfa036c1eb00d91846383882c8c17100c30886408c13015430586090c2e19040e4876710e12e5e21f80a49727482c0e04b919f36002c8154b8f8e121c0c1c6875a877f1f4c0e542f183960efc13d42ed85e20e94176476f8aee1dba5bfc4b3093d225605888948a6f147c25d8b6a8a5b14b429b85c496df004c81d4b6d845a449a5b5c68d0941218643084948eb310fc3ac91d696bb11ec33c4b2d880e4a1c2494b298e461ae2590c0b9211d2c7e0068fba961f0c743ca4b09827205d40aa85c484af095c3eb4afd8f7e1242305c0550c152bde2e790ee95e70b540cf460b8806222c416860b0e0f1d9c0e447058e0e172c3824aeb84660722418c88510612ba6116819e95cf47740e44a87863a04da528c00d1f4d291635b85ef0339279618e8dc093c71a3c2fc928293c308b40e4448f8946123a4dac3e90791263e0d08190931722a44784963888247bc201496181ea1e5c0e049478ec61fa413c48a9866a22a2478c6810bf21c2c38487350e360f02456c483015922a619d83c09147147406e42bb8576065244ec56f06da1e82446c88d15da1c4a44cc38b02cd225600587629123026c03648638b9e218a441c2b310ad21ee05d90d890db39c428048638ba643ba430d28723f9217e3c087d690bb026c004834f0efe01b242cc5f90bb21eba42bc68f06820a2242ac1cb04f6214e0f08851851a0652427c00b109b34143ab4795829e04f2063c0cd018e09e43ca80f49097106c20148478cca147c67c48438ba6174489e483d88820f2a418c6b9092a1c8c28f870a905f0dec964476f82d61dba151c365054504960b6812484a311cc12848238c7a251a40fc0231cb520561a98b9685970c2c16543078a060c1a3b4c16d0ed1194e32989e09023)) (q (ReplayFast.packedGroup 6 0x12427b2d0e1035242e27b1c33f03b93d8612f83c09ebf00340098f8697c708bc5f14f5d899248f40fa4f59898e0f2a7abc50b09713d560fd81dc885f10bc2e24f539dc61714224840e9ea316d42b284b29e9f113c77148ad80f222b403f4f4b86ca086a7a3c3130a224a32797c36706ca3cbc1d7836706ca02b403c4f43817234aa7a0c36506ba34ea5c4c16b17113cfe24184309e73487c2484f358712008a799c43109653cc6012894c9e5f01fc24180789e570e041e04ee3884a3b8a690c4131c8a3482794c72f0e013c8e18681289633288c0748b189e430e3c0b34f1b82ee05d406c4f1384be02b2785c4590b0e16340de4217842e083c1e04f03816609ea77fc1e1063a34ea6d2d23b01e907d605c8da482bb05740fa4efd8aba1594208444b8896109420744d789ae127277dc3cb19561252779c33f1d9534562a08d151962104a778c51f03793bbe19e82889dd70d0c3854ee980aa072a773c4bb1dad3b9618e822503bd327621c8c9c866708141994ee388521712770d28d251e3b6628883e09d5707ec11b81da97131d145c44e2181763882417c745105d07c60b881f084ab05c412a4db380a636ca308c0510c21217e026885e94f305ac53c40c78166031a37fc2f70dfd36c60b88db09abb0e0c6ae406d809a01b24b1c05312c523c609d88f084a3141c128424d849a3aaa0e9c35f03a513ce18584f294af015452b486180122182679c5f919e51da63a387689d4317dc750435b8ab60d6a0dec691094106ee0de83b5037534e61018d388db70c3436d44ed8b0a13b268ac5ff1a293b5e34392789a3f1a1c68f4ed5867a04fa406c691101904ae0bb812a8e2b156c38a4ed18c061042731c3691cc536be1c98dae99f3122467c4cf5863633d26c4c3871b1134062b58d009d9f180c0ef4ecb8d220a223a0c56f0e813b1e28f84bb0941159e1b585670c410cce30083329d8b0e9c1da82e69d8308d490e86431d7321a43e14eb78d160b941434eb384b608ea757c16f05fe2122756c21503213aae31d866e9d530ed41d78dbe8dff0df427e80eb0d66065c08a82db0fe61e720e9c6ff03a60d1223ac3b7077606fa12cc117095621043cf41f184b211d40f84ea58cfe3a4a750c20303b1196638487050d0e196249ac93500be2a6209dc17302ea04ea74dc5d70c653a4e2eb84029d231a2427084a09d171c9435c4e898bea10ac2084255860609520eac1d5080900fe263803e911b110c11983bc8d8b1b142e64713911a1b7a12ac02504aa1c4c08b4e8381c60bba3b8c68b05161b243b84e7b86120bba531c25b04450cbe197828893c301444f0404382da05c40b588d70086298a034c16d02e201340344df98626035428b812c9bcb39ec6fc81a51bc939ee0d181ab1d5539de11986409ccf180c2074e6380ee35a272fc0bb1075396e41f8494803f014c22184071c4a209400f92450129396622182350f05393e39f847d09121982723c6870be61c2a308c611039939162088477082538ee2f986810e321c22564c04d159138e6325847b0cf5389622186069a6f0cf415782830512172c6e481dd0326096c1c481ff1a6d38863f2883904f6124c14684a301bd387e19e8d3a9c372e8c2a18e118b961282705c6a1062a1a9a6b6c28906120a2a69cc5f71ad9348e1c081951a72064a658c4770d1a32c43468b6b1a46127a6fdc4af09ae126a6edc5fb082537662dc817502e616c46ec848b1bf615247058ddb068604da705c5b90b8605d40bc8e0b1be138362e185b9086237fa705ca55041210c403d4dfb9bf610246ff8e0a9bf73c1c6fd8e0b8096385a702c31d04f537ee6fd817902ea207c93281b69bf7381440f80511bf5381602580511c2513a6086801909d1380640d83c69bb337647004e0382f205d403c4e0180a63bf26ffc17902ea01ea6f8cebd00aa3bf26edcdf11bb537ee76885cf1d9937d62eb809c9be301540268e1e9bb7384c0278ec69bb3150c7804dd3813e05843d987a88e270d64194435b86b61c4a6e7c685050d37365c9827c9b8705e40bb81a1004a01246ed4dbf84fe0b026c6c47d1b1936ee10a81949b6b04dc2b1c5630f41088675182d51ca1087610e83af044136ce2208c6089e70c240c944ef89e616ac2774db188de15443e44daf8b2e059a6d6c213041a0f026d4c20b04220f026d3c7190e05369626484909b47121c0564da18b0e117a6cfc42b042a01f26cec20103b915862b086209b2f11fc95784369b2708040ed81dd19e235726bfc56b1afd363612f80aa9b1716a421b4d898b121bec3674d878c060e441c381de9b07180c1c4838103bd36061c886589aff3404310836303b9196e32d86651ad7098433e4d5d840209d46ae8d6b03292cb62928b2c9adb07740ed8191032a357c1ae8d6c9ad70d746b54d798bfa076a6bbc343027935b61c18d6b84ba0f026b4c56d0f4135862b487a09abf06541888190836b06d40c94d5d840209d418881949ab70dec2804d598a4a125232cc5930cb1355e08880329aa3149411f4d4f83be0d7c0ed4d4d9a7607742fe80f29a97110c203486b910a21aa199c33303b935262af84329a7f082403e4d39861634e2084c38b021234f62c881668f07101c3c180969a77180c0ee4d3984c60d7c1e04d3786160f02699c17302ea0cf409b4d3182ea05dc9484d2f80a21d92696c17302ea) (ReplayFast.packedGroup 6 0x1f3600a8128866705b40b8816b1c9e0c343e6890105320cca480c1fb015201f2199c333061a4d3c48085cb0cfe077c1c482e892034d54352433382d20c346df868504fe4d4c480815f06661d043509355802a33d29a9c16d02e205ac727c03511ad36fe0b4830d02da05c40b582c111260f047958389071a353448088d714be01040c88e4f1d2a08d478a4d4d8402075a480c563027d224e0fc8821836606423e6c03d0bd20c342d285a3073e0e740b6817102d6007400b8015007600d467a88f3120a235c47e890b1cc617bc0c888f50dbe224c3e6882103620fb40be83c511f224041b38dbf1a994a5e8ee9296991b098c646535189ca313a9a5c27f2692035c09e49a986ce1e824d1c3671ac112c625893328dd305bc0b689a313521ba44d55277809a003c3ab4f2b86123caa79ac22f033511a618484691e6a49da199c601067e0ccc7aa934b24ed291644091d923ca131c1678a4517614d3e3428288846f08e411b534d84d606429a5c38907814d26348849ea6573bf49954eb78c06076a6fccd0509ca0b9475b80151bf2043273dca851cf63b2a9a3c825268b219c6c247fd90f21ff28f7d1ef026d088e132807104454d0e09b934187160a2a99dc34926754cfe3488286a67b088c2fb81dea6770bf422d53398d164a0299bc26d01554cd634282b1050e348c14453338d06127a998c38904c20f02997c07b08fa12ca996c5c90b8e104424f84a10aca4cae2858d209e5317e47944bed87d22fb2994c55d0a1616142e2532791461a92992c4b50a911216242862aa647174c88e532186120c3c351431b8a3a0c6c372531f868a0e1409c531da2a208d488b531b80964b1a7a9c25b1ea51e1e93e87869b03360489e5319857e064a98bc28d193332646894199833207840d0818ea62b39142b68436a627053c456528b8f8e1fa4945819ea21b176c8864fe780963f9a8f8c81d107e3bea24cc68d093120be2bd882e9b0318046c04f6380a647c20f8c74b03e139660298e5894f31d1453c4d578016355a68ac5ff1a2911a63008f62849b11a4126444b8bf6112a336c7470cd938c60bb817501b638c27a9c13f1e9f0e3c1214ed99ea614f47a7451b8a363b62988c45122794c3e0a78136a6170c74985530d845a014491d4f539e9e14c47a9530b82b604fa984c5470f294c1e10192cd832a4b340c8429f845a0a7a11bc23707811c0638c8700a60b080c92b52cf859a4b3a943c761059a3734943819ea55b1c649565303859e2ba2980c60124a14bfe38c862ca5fb0adc0da52fb821e0432961c68125853bae2ff8eeaa27b17fc89e52f98406295297bc2d515d1124626387f9092220dc41f91d90fd62c9c5f052f59912045a979c2cd04f22c9c13e4f39845e071a593c28d04e2064c0d0819c8ff3131c79c9238838f1fe4146827b0fc61f948ec87d3038e066a3fcc193032a06840f087f9033519ae23883ed164e19aa978c7450e8e1bc2695c525087e34aa64ecc9d09294bbe2fd8e9aa5db19fc7ee52eb8cfe4a0291ed20b0e5a09ec91e86f2a5d317c43184d819b022242973c7c707714b9638c862aa59317dc96442078bee081c19881dca5c7085492b52e1846a0b5496fc4cb15e62f2c74552dd84d202b296dc58f0cd14aa62fa92a8a5af1a142e652d58b921c6471d87031a4a0e9c3ad52d3890e0fea968c1e118d54aee35181b525754b3e6dd8ead259b0a340d091d0a5970e4c39c52c9841210ac31752c78ec2487292ec71924ba38ea961c7190d4d4b060258d12a57b0b3c90e52bb8a2a1b9295cc11101e94ade28f8e3aa56317dc31952af840606426e6c2cd1b994aae11981cca553112422785c5084e14c42085213859a484a953c055064e3732909c32724254a8e29283270c19211642284d0a53f01542035237864e014491b529b8a4a38960298e24a533326c35252978f8e067294ac5f901fd44ee16682d122753dc60288f70a5231e9c45a42bb899e2f820ffc1ff0575094e12988b4a51f17fc951528b84fa4a1e112831d1d9d496e15f925b24ad493e10092569b27493c6c9525b832607840d0925aa4ff08bc0e4898f033549ee1008194a4f318040ef52738fae1fa442a526d8d4a159e2b386a2a4cf0b540ce52638c021eba6c9c5fd1b2549763809255870e1ce2928cd93249f0804701524d857a065291ec70d24791b6636c86a4a48717fc07f523d851a1a9a32bc657032148ee1668e06a46306949185237a496370291ac2cd128d374627d8dd102bd10be216842e8933171429684b1093148c63b083b8a45f151c744522d844a197a915c3a704353bae2a384109b0336042a38eea9ee31d8c7b8522584b60e8c1214dd1863a37427a7c4131e9e1042910c23b0cbd486e1c4823aa4330b3490e50e18f8e1fa4870819ea42708bc90a4ee59dca067a907c1a903354836053859f0b4d47c622091f0a40b16ac0b35203864e07328ffc82d18f947ee8fa8fe8a3f307ac0e54c51887231428fbc72f0e1547d6008800f20553dae7b586d6a3df0da40ee51eb801e40fa8f4d00b001e41628f1d011001e417a43fc2670cf91f3e3e7887ea3bb012c3b151d19b2a0672049d2450125473e0099046a39b491404851bf844a066a89ec547082544062568498a1c33b9413e4f718fae2782717c233088a38ba7b7d27d012d1b4e18486d29ed71c8c3214f69a47a))) (q (q (ReplayFast.packedGroup 6 0x2712199c36904310b2e1e28e7882a305c40b5816f01a622e40e883a7076a099412f826904da26bc4d889ad138a10d40e289b702e205ac0b780d31172007400a803905ce26e413f864f02fa26ca069c0350bd2034444785e901a205ac0b888f901a624340a8814f017a00ec0e8859d073a0e640b8816b11e60b2c47a843502fa0ccc38b42cb82d605c447981d1038616741cc8219043a099c30289090e2e229c43c875f0cf1034e01e817102d600d406988f50bd203440a8814f03a2070c2d285a3003a23f44478219043a099c1318605121223cc3af85ed023321f440183ee81a705c42f480d302d600d448180d111f204640a7830d03a200740f082cb070204cc4838017007a00ec17382ef11fa23cc0c78857269205f421a87411cfa39e43278ea5091a38bc74342cb83c205c42f4816b01a223e408c8151029e0c340e88169003a23ec0e288f726620b2c48488f3031e05f421a864f0cf300f447e464f873e0e742f6875f0f9e06c2307c3891ec117be34186a68bd317a4186817102d6005c00a803d007600d467a812911fa23cc482890b0a2e17bc6df8900886b079c0f58e088667229495282a0840f05f41168e6883a30ccc21a820703a20e2c75d830102de05b42d4858b0b2e165409e899f098a0d0c19886210dd23d2422080171e6d10d621a81d107163aec0b4812f16ba097c307807103ba18662fe82428c1f0e2c5ae825f0c1e02aa21acebb066607441c5843502de05c400b801502ce36bc52a812f0262165446a81dd118a34ec46888cb0dde17f479b8f49087e3db221ac1d107160ccc75d816f02d205c41b4843503f60f0400a830f11a604c430c88d0886b081c0e883331d7604c400a816f02e223441c5816902ce36bc30c812f0b5216b42ca88d511a6231446584c50dde0c3c21a87cd119218041ff8f488c330e641cb859902de05c40848daf119e04bc46a88c50dde1ab419682238c721ca2103c1d107160ccc75d8399072e16640b781710bee081c0af81df03ba096c30c8131044623144688015048636bc31a88d50dde0cb43958639900222d230cc38b02de05b40b88223116d183e2d68301802a059a103c1d1066605bc0b68171025e22dc0e8838b1d76081c1048223802a1cfc2d68166840f3aec2fb860503a20e2c199839f073a0e640b7816d02d200740ed8301044604bc4ca82071e560f044cc830f0616269c4c9817d03e61f742f081b10bde00e44cd4223866605bc0b6817104450c060b7816d02e2097c111c12f116d07461998ebb02de05c40b588b903a2088c2fb8d0d0c0a05bc199816d02d626441b08171117205a414c8f2b061e0c2c4d989c7135a0c044d7864f02de05ac4e389b30c0a168c2ce839d0c1e27243a48af10dbd183e302816f02d616942d1839f073a189439e89c4860305bc0b5817111720e7c1ce8399003a05f40f987dd0bc2193c0d8422382de0ccc0b6816b1322074475d822306861d02111c16f066605ac0e8817111723aec4e4860f044626ec2418015067a3b140554223866607440b5816f02da26441b08171117205a418089af04ca088c14c8f2b03690c06199816b02de0c044e4460f82de05b40b5899106c205c445c8169015201cc03882991e5626ec4d7830b1366063c30c89ad02fa3a12180c6191e19074675d83330c7205c40b5816f117205b44c88169136e2d7433c83010d621d044e486eb0bfa074439089af0b5a162464589c3138a1bb43078f668dd70ccc0b5816f060205b44c88ebb0c7205c445c816924f11ac61808ebb066618e40b8816b02de22e40b6899102d2180493c43018cf205c4199816b02de22e40b48ebb02da264431c8b5d136e168c2ce839d073218142fb815f03ba4d4c18783090616271c4d683010dce1ff44e487130c9f17bc2f5c03913710c060b5816f1366271c0b888b91b1a05b44c885a30b3a0e7437589c90e92229495986df060217ac35589c50c9e1ac2375c3690ade34043d0813f1cce03742c493248cf305c4199816b02de22e40b48ebb02da264431c8b5d04be26dc2d285a3073e0e744e586790c0a17dc0af81dd26a60c3c18589c7135a1bac31289c50bd61cf633888970dbd1bae0b5816f061626b418789c702e222e42d1859d073a0e644e486eb0e2617bc39e89b88ffb05bc0b586050b4a0e7c1cc83970c4a27142f586710ffa0cb233cc16f02d60ccc4e581691d7605b44c88171117218e45ae89b70cf249e60ee935306d229dc111467982e205ac0b788b904be05b44c886010bfa07443a089af13921bac7b386190c1e26ec4e284830cf12d760ef81d70bee09941b48223078229de18481b48c7305bc0b6816b13220e9c1c48381071a26c40ef9279136e272c2fb85fd0e8227243758f6d0c7a18e44de8b5d13890cce75d816d02e205ac199933714ee0e241c081df24f2172c2fb803511ae034406987410d4d34361328d0ca6a7077c0ee825f06d20f0253bcebb06664cdc08c830d02da05c40b5803505ce0bbc46b833d01a229da99bc1190716059c2c5830d05ce0bbc19e8a7701a204f2199c33307161b6c07d92048f9b0b9c177833d1b9229dc01181dc86670c3419985170f993d3624493369e5b0f147964dbf9a4e127400a868905d924067968e5709923d32199c16d02e205ac727833306ce0db435386a90cfe147464d4333861a0ccc9a987a10b66) (ReplayFast.packedGroup 6 0x3c5c2ec82cb06171a1420142cb87620eec2d24221827616c41db817902e6170c1d48eb304423b4c7588eed08ba08b400c82e71cba0b34633893b010a2c1a110c2210bb216c40b981750b7204e42a4830b059508f60d48f3c844305cc0ba839c827718d42d885c308ba08842f484750b3208f41a0813a847b05cc0ba823d026d16662ed85bf0b8613841f0801707f511d611085e90d16176c2d886350b3205cc0ba83a90e4217ac27086d7002e04dc13f8475032517ae2d8817302ea16e42a481388bd30e6411085db0d0e0ec41dd85cd0be61696706821e859717340b9817507620eec2f9821f17020b2a110c5c30c6a0eec00c867b044108f62d885b906821522110c3a90b6218d439c85a50b8611741dd823d0b320edc0b9817705de08845058b0b1942319c0738e611c861c941678e65173e39222d2c3b707620eec1d485a484430edc1d482ef02f205cc22188231e8a088463845a5846608d474745a38d6a07222ccce730ba23c1a21ac44507950fbe2e185b90d9610c21f6c6871e510f762d885c307ba175c22f439f805623320a3c17902e6051a1cecb13073305cc0ba83b1075235ca1cbc22d03350da605b923486670da41998e2a86d30ccc05a8e52866702e40588e3e828f051c199893d011e23f2199c17902e625c2185c5b102e605d42dc85490dfa04da165c5bf0b6205cc2e18b08849b047425b80da8483000457342238ade1e820e8c319035f098c0df4169a45207d20a8c515114504a63488385268101c603881288233147c33141098b1206f2081c6e51a0e145424e40fb8ac212c431040d38e721d6c2c781bc81a30c4c99f40718a22145c24e40438cf63a9433e40418dee1b3a01ec0d100e207440b6817102d600740a8803d11ae010c0208f4d14b629ac2f680d314ca363452f80fb0bc221dc119873a81f70e7c1ce822d035d034e2f6817102d605b446b81c30b4a168c0698a6f071a03ec126873b14be18d412f824081f70e34186887d10060fb41e28a6902061b2417740d38bda16942d1839f0c6e0464337403d81a201c40b6817101a600d401e88e281a7034401a80d301a203ec1c581670212165400b807102da05c44758f2d11cd034e068803b01a203ec1c581670b56005c2d6807102da05c4069803507e2238a069c10901a203ec1c581670b2a005c2d6815100e207440b6817102d223645408a7d01560f1412f80d314e505a606880fb0716059c2d586db0212165400b858b061a0544038816d02d205c42f682231e9a23ac47383c50fda04f474e82b31a46069473c4223806a23ba103c25f0cc105460688151040e0e2c07d859502cd081e0b6807102d603440b88e4e82a305440b6816b00e203440b8803511ae0424475415181a201c40e881c302da05c40b58017007a00d446b88e311ce01e41c583c51d66034c46d40d182de01c40b6816b13220e2c00a81d1021226846d781670b5a16540688171116e02a44cf81c302a208ec4cb415182de05b40b888b7002e00e44cd83c501a708b474e40d182da05bc4cf89ab02e222dc7a680ab0e7e2694134825f132a18dc3308e2703ca0644743407181a201c4069838b03a2168c0b78169003a05441848367078204c4097820704d20994307826d0212088c13780150072059c6d785a90b2a26a406b82af059610d418581c51466275451a8a37147217b431d83c50cd50c2e2d1816f139e281c5058a0f1426285c2f683c50c6e19aa165c59d07320e5c2cc816f13fa27c44fd89f913fe123437787fe8447034c1c5815106121fb2103c0d307160c243f680d101a601c41b3813102de05c446881d1038604bc1c5816906120e641cb859904de081c0119331117a005402381671b5e0bbc2d485950eea26a42f882af00e5081e46288bf002a059c6d7859511aa232c377863d0e5618e4195415182a2034403880d3071607440e1816f02e200540b385ad025e2e741da921b015622fc45e81c51189054603880d3071607440e1836902a200540978b9c82a7171c3154151876a29dc10c40d180e2034c1c5830d01f604bc5ce80d111421b6a039c4351d0a0794711407181a60e2c1cc83970b3205bc0b8801502ce36bc2d5858b025e053c7918071076a02a476282ef11a2231446a826f0d561bbc111832a80e3034c00a838b029e059c2d58f2302a604bc2ca858b021236bc0e881c30b3a0e5c2cc816f02e2486c7168309061601c446888cb118a235445f86ef0c7a071439588bd115e01dc3f788c907fe14a2038c01702de01c40398039031e103416581511412282c5078a11040e281a165c16f13fa27dc4fd89f513e6081e1ff83c51e4905460b781c51466275450d8a37146a05f416540d383a2070c0b7816902e205ac06988b902a2054c03880a9135e486c4d881c5136e3cac01b816b02de26cc4d789ad031e081a0a8c17102d605bc06988b903a2070c0a8817b066626bc1b4878f0c0a0fbc0b7816b01a605c401b88b8866705c40b5816f01a622e401b81e1032205460b8816b02de034c45c81d10386054419989af086a17ac1b389b3006e17a22f5c1d101a605ac0b781c302a20ccc4d7843502e222e40b4864f05323cac2f5464f83a2034c0b5816f0386054419989af086a05c445c8169136e07144d8860f061217ae18589b30bd326b40be83ef8bd605ac0b789ad02e222e400e864f1e9a)) (q (ReplayFast.packedGroup 6 0x3932286c1e5039114163418fdc8667042c364833289d310e45d144e7818228fa247c5db254110d62ed92b08817013c4254401867e2a121fcc5eb00610f761ea819c87931d14280410b8d6a34cc08542cb9bb20b2a1ccc7610335051e5af8911004e273a085c2cb0802150c35a817302ee042c25d810d05ca00640a38ea71d6a131c74f414782ee05cc35a810b0976006408682e50586051c78f84c71ded051e7648ae90f861f4c0b9817513ca04da085c3bb07521ad411d84011bb2147c2df85b102e605dc08582c3021a13a400a84e7028e0e647538e0f1bce00241e48819103a489c3b280b5091e38c21e4ce9f07e610d475843998d6a10040bb85bf0b6205cc08582c309d2005408684e70d160a2c18e83991bd237cc1e483cb07e61ac21e4c8170fa637021ccc40102ee16fc2d8817302160b0c2748015021a139c1dd83a90476051c0bc85c307323b0c70e822d01360f241fc893c879305e41dd83a9047605dc45f83b7005606fc48843998d6a10040bb85bf0b6205cc08582c309d20e641e583c9088a0fa41f98f5a87331ad416181770b7e16c40b984e90d160a2c18e840107760ea411d810d09ce00540a386ab1bb205e440e924907ba026c1cc83e91d9a08b40cd802b117d0f7640b87d31b82384a1ccc81724fa204c1b8839901c6002404d802f00620c0c0cb8091012a16041bc8161194e0b62085c6b50802042c00c801507b90fce2fd85d724c10f762df85c307f20eec1d4823b0d16193c1ee840b0b99051e2df81750b8612cc1f984090c9d042e1dd83a9047610042df85b102f205cc0ba85c302ee13a4282807b002a102400c810b1d7a3a5c6f683f3138208b40a38027128914161dd83a90476141420083b10776087c10c86b51a6214342fa81e1002a103c20a8f011c2e38dc6f680b510b914360bb85bf0b6205cc274851f0872005400c810b0a1a1b7c67b822d0ca63b2236fc1790dbe3b0a329ccf7247e08b405a8e348a1b0edc1d883bb07523a9c7198e9f016a48fa282c1770b7e16c40b984e907760ea411d840102f205d42868e0f0a0a102400a810b1bce026c475893300ce25ea282c17902e600540858de70ca6026c28289808a1b05dc2df85b102e61434274447582f205cc0ba847512f219e45fb805d153d19e60418087166514361dd83a9047610040bc817302ea006400a810b0a1a384c6f486530136141447589331302019c204897a8ca705e40ba8aa5128a01745fe450d82f205cc0ba822d154a2c344a28bfd010a017467b8e1c88031ad42d8817302ea16e4200850d0a9117b6007883a8803006420083bb075208ec00a85ec8803006409d86b51bb2147c1db817902e60ec42e183bb075205dc3298ec31d1e3c2c11d84410dd2100433c8825097647948ec810d078e0b0c00a819d1bd200a401588ca8dd305e40ba841508ea020470946db85860c7454246538d6a04ec1dd83a9047605cc2e180191e16147c0bc81750b7205dc09b831d0db6043403c801505861ba4220860d045a379c70784330ca51ba674f82218442370236fce1d1be608b404d89448db700640ba85c309763d8c74f8dc10fae20ac8fe8015082a11d42598e1c8d6b0e6476e45a5951626540648a948733006477b8399003216fc2d8817302ea170c0bb82cb07e200542d286db08b21ad405986df0dd2036c24b810c8dd3170c2df839900320fc400a85a50db616c422c86b501661b7c1db826f07520ba425a8d048dbf0edc1dd81bf07620ea47198ddf1c7a39040d4844117551ad600a82cb1bb205cc0bb86df0976043416186b50ec61f1c37446b5876e0eec0df86eb0fc609e41468f1b03261ad2375d1d90dd33a5c7838b431bd91b7e2e185bf073200641f880150db616c422c85a502f205cc36f84e512ea359c0428b2a8dbf0e6400c80150b4a0b2c6ec826f076e05cc0ba83a902ee0ba4086849701b637b471b80b3109d1b6e1cc86c98a860b2a35acb91001a37b233cc441107a47b4200466f8eba02521ccc26f0b7e16c40b981770cf219bc1e185bf0b6205cc0ba85c3002a04e41cc854708b20fe467986b4873305cc0ba8139002a19bc13785b10b720e6436485488d97068c0cd46c98c0616fc1e185c307f219fc2e68e9b07ba1ad62d283bb0752090c0a346b1888a37f233cc67909d11ab678785cf1e0d19e61db83a905d119be00c8ef68cd72e4c13d465382f205cc23a809b12f111d60bc817308ea194c335806711ea023c491466b82f205cc0ba88db011e235a329c17302ea0184042805f14b911d6329805f08e9194e0bc8175125e019c473464f8b4a051a2f6cdf70bda3c9a31cc687253918de22182331b0916962d28ef68bdb3cf42df85b10b860f0c1f4845907f2051a2f5c7770ead17a620a8a568b4b3c1c1f48dec847b2784110d1db15d104ee1108ebd1d4608b46f881e10392088475e8ea3045a04ec79383a91d661f448f291d915d2066c0d085a5047a37da2d2c17902e605dc02483e3002a0f2472880eb01e226c2110cebd027616c42e1845907523acc1104599863a34b2110c22108823bda22ec51f059705cc0ba8138844307840b9817508ba0b2c23a817702e6194c0f084151bfe017c7078e1d13c208b43e891e523b2088223ac17302ea2a840418a6488bb05e44a0839d845a3a5a165ca8715fd08860cd8dc307c60f1a09dc2210276) (q (ReplayFast.packedGroup 6 0x187e2b5861f0c4121f637c85608b4b21f42d249e5a29e174c86547018d0217cc38049d5888a3d724e5c0b91a550bee29a85ad0b522e8c17d840c83a30afc92b931903a21a92216c215085a4ab24e4cea90d6916963528cfd0b49271e2e486a484b3140c12c47298b221ca222ac8db081d113622a844c938b1ddc01649c388fa3c4a4e0c2b31b9d26ee15989b9a69e0a1c18e82c3044126de7d785cf1f5926ce15789b1851216c414349af8a3e3d8a4d5c381071604da409c813071e04da4d4c14f01b1269e2208c72934b000c000832705e12686241862e933f17c421582151b3e0fdc317499d933a3e1c0048fda933b003c0058f7893333ed40059054932b45342e7914e932334d44c5c0531a95024e025809b01261d5a16ec2dd054a0a0a195c7db065526061278351074125ee2dd85b3086525e62fb8cae8d6b0d7435a415988de05624b8c58708ee0eea068c0b90ead01c603885171e4603424a2c3a3075e08ea32ec5d70cb9250602892aa878f11041e346af8512008c145465189f64b24328881e814b02943578be889ab1a2424f849d0a5613541dd490b8b22165470d4361827e04e41b08d689213097411d83a5037d0a061178cac80470c247678d3b1b06008a13fc27f05022e3a483c2cf1685241605d80b7212d24066af82371af123fe11681a924b1217e04d841b10bd23f604d885e91f704e4394813c91f3053c3ca8729027123de24383e091eb151c6bb48ef8a5e2dfa471c4b518fd237e7a380da8a23144406d48db829e4cba46bc1bd0dd64d22469c0b91b7923461448d6d0045232e3478a4308d23bba45cc25f1b4503a62bd80e8869b15d43a2816d069a22e2462c26b0085197639785f90cb900e6243803901590b6e17b819705b511c62398471125a09b461c48b98dde279a45bc02705f2141c08a48ab87221b3a3c6c1a3059e1e32454c381076d229e2398507004e0bfc0608e8c914b0c641db48a390e60154903421d94c6224410e48a18d0612d424e47158afe119c42d455b82da156c4558714912f13fc592420784da081a447d187064e451a055c057015521f643e89ed0186302a43ec0cb018227e22a7c54f10fa2b342a58ad090fb15342a88ade8a9f15542ac854f1b1d1ca61c2816681d31acc39440e790fa039c4ef80f113a5039e07380e9171921f657d89ad01d62bba43cc57d01e2374a020c3870081049e09388a48eeb0bfc3ba43ab81920eaa43bc0e902290eae23982ff0755213e0be884b90924b640fb4823837606fc131925690270d741c183b68cb3180c89e88910a8e0d0c32c4803887e08bc306477380aa2b9a30cc3af0746077430c81d689fb111411a866e86ff1d1427e816f06fe03a43b948019eca068c0d591208fff06947d347fd834a3e0a3f6c53f0e111f768b383e922c11f3e89487cd8ba242ea3d8c34d06ae0d4c601478f82fa20522c1cbd10aa22ef2129c3230b060c9c0b082530e511e36059829323a1113622683ba8f0f068c00683988eeb032408b475f836e4422196c14b065a07ac0f291108ebb37e427282e5026a06f23adc055009a3fe23a4c19f24a603da39fc6010bfa1c8239ec33123dd1cee2219347080d1c4e34385f923ed1bf611686108def02ec02984411aa11bb6923819a80b3016499a460f80b2183a11bc059046d1bae02c932a8dd3016469046df80b24cb2234c05908d11b2602c93288d6b016479546b180b23b62217c059085d1ab602c92a88933016424c465380b23452327c0591dc5085e02c82168bd7016469b45c580b236a22e1c0591b5916e602c8d388b630164691459980b232c2296c0591ab9008e02c802288eb01644c5445d80b214b222bc05911510fbe02c87b0878301643c642a380b20a8a1ddc0590b890ede02c83c083ab14940ea43a994861a3c1a082c316521c2a172c2e514e10e763a2837b06510866344928082f30d441e941758bb61b320b9c4e1189d04ee2208a14821720ac63e408588ae1f0202cc45d0216385c0428f0100b205e40ba86c9027601e2085c0851e0201642e185b900ae1b242194085810a05cc0ba8137063a0864007810b1c6d0866042804b0b6202e42dc85c300b2015c21984370bea20ec26584c91e3e3bdc0bbc5db0c65021602c8e17010a380c09dc3ef0275042e0ba81771e36036c14684a30b820acc76e40859c2e016421586ac80c72964145405980c601646998ebc80c7018c6ff8e1680c716c40e182190276016423a804d0b32018c04281e51ce634c471b80b1073a0b2a042c17902e605d45818a5d00be23d2031c063073a042a031c5b1009a05e40ba8177011e0214165806301ca0ea445e421980b216641db8475009a0b2c112823304323c5c21c845107763bda23ac00f002238dc6988e72877716c4026834f1a5e1f4c40e81cb014a07ac78f8f0f0d163a4a1dbc5b101721b24780410b8b6201340ba8177039a0b2c30887d101ca49143c883b700c2042a1dbc17502ee265402f89f4876317d42e643338bf6103a10cc04d00ae11d40e183b10776078410c81cb1a621f5c19987628753019c45b42cb8ec6479a085c05d1339018e2d8817902e605dc47f80e51191016e2f8928280b316c408583b702f205d41d48edd016e0b9c74b82cd059634b418e8dcd00f6385c02d895d00b22ada02dc17902ea018c02d88de8b7f1e1c1a745b18216) (ReplayFast.packedGroup 6 0x1d140b8837d1b621f2c58a88970a0217843b680bf019a0a5c0d6931b014d0a6e17e835102fa0b643a2829b18ca318c49d855108da13fc0b8850121e61c9c87b42d992ce34246878473005201842668789014d0a6e3a2837d0536256c4ae84ff0aa211b4436429b86fa1d140b8845b10924b1496c926f03e608bc85d4245848a347460c8d0b18d2257c65b874506a205f4030837d02e20bf44254245831e09146058c5b032e060485d4245848a0bdc2b8829b188a312461a8bfb126213e43a2837b08da065c0b890bb05b20a3c1a482d718461fdc42d80830a9a2c1409a8c4685b30dec3a285710a0220bc2a6863d188e161c61e429b86a205f485d8197194a250c1bd874505ee05c4014839d1092178496c81ad03ee065c0308c90848b0bdc6168d751ac625cc66583510e8a0dec0308171109d04960248125048a027c14d8c19196e0a760be8f9a85373e6c3ff8fa9032e2fec0be8c5a848b091414e829b060605bc16c892b127a25344bb897506a20ddc075839d0fea0b6a16cc02b02950a7614d89271296256c0be802b1f350a6e012814a848b09145018a191452230c4f78a2f144e28c41be82fd0aa211b40b8835109ee0f22122c245117a230445f828582fa065c85d424585ee05c41228a1d140e290452389f314760ddc27b874506a21544138c46f0a010916014814b9f361ffc7db4125809204940a589cd13d2274c4e889df13b2275c45d83510e8a0dec17a84f70aa211b40b885008297140c0a6814b16962e1c5b98b8502db01841d5414d8a0605bc489891712422454064855108da1d14592414b85f2140c0b7814d08e6052c0758bdd16aa160c5be874506f605661a88500829b0be4281816f169a2dd45d48bb706a2154423787451ab5052e2398027116e3e6c3ce87a306b21fcc3b680a702962d640308bc082970be4281816f0e8a0dec1ce8db105b20a3c5bb412596a62f445c58bd513ba2eb448d8b7b01d605bc17c88b706a20d641ce40fd8bae1c6433b409f813e0e7c4b9409f8052009451f407397aa065c68e404380861a4c38c8cf30ced010e349867f0d361a4c3558699008623142e683a7048e0ebc133826104da187430f818f0cee1d042b086350c8a4a049778647010203f43a2812500e62fdc6038a91169e30cc1be816d06a60bf41e640738e8a153c355814b0aea01cc1a2826f050e1b0c04f8a9f159a23945658acf06fa05c40a6409f82da0d5c0ac809f122e2eec02e828482b31d1462b8cd719aa253c669837d029b13dc2358b14813f0d5c0b6874505fa05f414d87f1257e1b74424809f06fa032c648407380e605320a5c54f15a233645df8d8f102a25f2039c0730295053665f8b991a862af440a896880e71d141ba86ef24e222bc962926b0fb609c453d80731559052e5dc8acb19a6350417e837506990496040854f031e1aac0a58125029a05641ff829d12d633046a38abf048a2e6a14ec3ff0aea1d141ba86ef24de22bc962926b0fb609c414e8073155d09c61a5832c82b315cc033806111c2237446c86ef02fa441a0a6c271029a0dd41be8c78829b1d1493888af02b249ac5618cc51aa625bc065814c84e3260c56b8ce1178e3664122c0610f1d0566962815900e6247c0438b6882b3255c0438c5c80e705f499d80731cdd04963a286ab024a2a646138c0f16ae31040b683750afe1c3c99d41258d5604943618159125230840438bf282b315d41ba86ef24de22bc45887ef0fea14a41ff8c0916a22fe460b82fd032e09c416b41258aea1d1409283750dde49bc45787ef0a52149c1ff8c3f091a30f2092cc251252300c5468c2309ee11bc3d8805f019604920a5c0810a9e063c355834504de4d2414386c302b209141ca857502962a5454b8a93091a0ffc809414b8e8a05b40a58bef18123034605837d08ca13dc58a414b86a6052c14287a917f64b141be926e872b2a646238c0f06a60a12122c395126a0ffc12243959526017c497415982b2019c03088e911d623b446e88d911ce12340be83ff21f905663a285731fd20e543d68ab319ce33ac4ab816d06ae13dc2bd81588f5b1d142ba83ff155e337c66e895102da0d5c27b8158872b0d440be829d050a2f4c1ff8bc2853b2a0c1ff8a7c850b032c0a587a90f5a4b14952829d072a0bf493792710af62f1207ec2850d86126c07e457393e23ffa07ec54f01fa304466d8cef19d233b44ac8ab519c613dc246857302e20d5c1ff8f3b02b103f6040854f01fa2f04569897f1876364440ac2fd02fa032c254c05d102903f607e89e5095226245b882fd142512a649b8a9b189a312c6248c4302e211bc065848d07fe3cec2544989931227c41ff8adb1b362f3c3c7c0cb05fa1e3a4f8d01503ce3faa4c4cdab010e2622142c285050e0d12142c9f101020a145088cfb1a1e34a460e8d1918e2071407e83ff1ffd28460408a1117822d645d38b7101fa09c40e28ffa942302042a78a111a8a30ec6498271038a05f48644a1185ea03f450981971fea3f94508827102fa309a509cbff155232940be80cb102928467fc8fe507fe05f462149f181022e0c66d8cef1976317c67180fd032e0ffc7fc469394221b942d986930b9a187433e8677075e17e44f84a11876a19f430e86930b9927f64fe854d0aa22f4a4fecbbf0a962eea359c57b0e8a0dec3598f1d162927c631086930805)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc39c862311aa23243a2857b06fa11b42a88500820705c40b788c1117a05f47408de1035239a2013c1b9036202fc34c869b063604b408183b504da341c37285b30b56009c0b8816f1175009e136826104ce0ebc12383a7052e044c013841508da05b40a386050cea1ce40a681ef17062d243a2857b00c203320f7c1ef0489053645d814d0af624820f7c06103dd09162a8846d16b227343a2857b0192225a0f7c55108da0eac26689e90fce1d142bd87c082db2d544ef8b7d02da2472013c247075e099c130826d02260a5c01389df177a2df448e86230756015c21b402784da098413383af048e0e9c14b81470c4619d45bb8b6113b22d3c48b873905fe03241a88473004e2f0412880fd06fe29ec4fe813115e9051e0c786770c4218d4324864b0bb2051c5ad8b79010e244a0a3c6e703de0a5414b814716b22d1c487837d004e1cac948877483df276c4e780871175051e1a88049052e0bfc0648147179e24841e2802707563f040f78f9c828f0a54373804902860df40a38b63078a03747c441438e8a279a089c29713ba2d945bd8b5317a20bfc1a881131776188c33b86210c6a192432586e717aa0a543a28ba48227246c013847316f60bfc5a9841500c23a3445380bd14fe01f41114103817e0c6c34c81b1037204b414b869b0b9219f433d8e390c46189431a86490c9a17640c782450b6616ac287827102262eec5ea89dd16ca2dec5e18b5317a211b43a2837d0af6092417f83c506a20f4c41780fd116a20d45c589fd0e56111c18786e707fa040c2a4411386361a6413882970d36050c5bb8b6113b22ee45a78bc1177a0bfc064824908ce0d443a2837d01fa20bc1948555170e0d6453d830f02260db457a828587160eda0a1c46d0aa20a1416b8bdd16aa2d9c5be8bc50e8a0df42bf814285af1544236829b078a2d445e78b6316f20d4412482ff01f90a6e8bf85d121d10a562bc857b179d0a162a8846d13a2276c4e689e9139e277c2bf824906a21d141be83c50f9214048748805052a12aa138c16f13b6277c1e28ef4848b181418d8699052e1a6c3728c9b075a0bcc38e83bb04e211b4142824502d605bc2ce89ad13a627a42c886b313bd0a163a2859b17aa2e0c4f480c904b23be41f48f08848b11b42b88297048a154444b80cd017a015c3d08a750192032c4c942458ae209145ea8b6516f62d4c1a88249050a140214bc4ff0a0e2772142c55113fa2e2c2c2882f0b0509c62b8824517762ddc5b089d917722d3c5c38bc109fe05bc233824906a220bc3a28501177a16144fe41b9817e14643a883b50cf617641f841b18d3609ac33e8625036104b605f869b0636275c5ba816f05fe04b45d4862317b635ac33b8247075e099c5af86350c92192c5a68bb717560d443a2837d08b64b142b586210afe0566373872a825b02fc18d89d70d322eb4281816f0d361544096867d0cf638e431286490c9a05620d8c319032a06e20accb4d17562edc5af8b7513ae15fc232874506fa050e12482ff02b104b61d38247076a099c130826d04d6341c372875116be2d345d785ab09ea14745ba891513ae0bfc1a8817108de03f45db81258c921ce207ec74506fa15ec28040bf8d561aec35f85d70bb61b0433d8677048e0ed4133826104da09ac302862301fa1a6c0c786e10d321c741f883bb0ae2049405f8143048a04b45a68b75175a2edc5c28baf122a0bd41a885510e8a13dc0b88270825b09140a1857108da04b45a98bd117162f545b2891b16f613e43a2817105ea0d44280882f13fa18f42c38bc2825b06c4142812c848b09145ca42858e8a3a6478c823516e109161bd837716e106c60b581711e2a23cc48889210c7a165448c412d8aa211b42b88897017a33d400a812c828715c45d48bbb122e2ddc5b08bc1170e2ef45a784ff02e211cc17a835106ee1d14280882f13fa18f42c38bb8817f15c40c783af048e091405f82f703620a143a2837b028630a4603892d08e22fdc27f8171032e42ec14b854b186e162c2c38678852f216c28087f7051e0b5a0a1c37b0e8a15c42a88143125630bc5fa817108de13dc58a885b0c7a1fdc61582db0b2a03c458041438aa20bdc27f846d052e225c42d80cd0a0202f40a187f700ae33d43d080e305b62a2214bc1711d2a065c49141ed88da13fc2a881ed112d0a1617b8c4b17fe30c461d8937182213dc1bb819708da15440b890bb1d322c940f6c2970a0106c62b881b103da324c1428cda83db0bdc0f682d902fa317c4ac8377032e3a6414d42d988da42ec73a8e71032e0334030894883db154417b897719a235f4647817108de0d440be84f706ee065c7358500836315c43a2837b03620b640f6893d050a25320f6c55105ee13fc23682f91272065c85d8e95019a07b428042f986a205f443642d9929e0a1449f41b186f61d1417b857105360b640d88c5705f20d5c1a58aad197e020c0978b1685f311cc27f81710ae214042a5808319b2162c58b41b1805205c417b835102fa0e742f085e703610b66663828519010a6e0b8855108de0184066829b09ee33341a8884e8537018423781710f96216c4058981083e315404383fd01e63322066c55109fe033205fc0bf129632ec6008cb5197232cc0b887450aa211b403084f7019b1f2c40584cc817f0bf414d8c1b182a304c60e892717e213dc2a8846d0052) (ReplayFast.packedGroup 6 0x280450b8a0913d6282c27f82fd0e8a11b42a8857f05f20104066837b06ea019c5018a05132e0c3c14c40298d321a6c18d80290102379402f817d13ea00f44fc405f9446287c2368081008200f40be8a2514421d142bf80cd00ae018405788c0807b27b44ff89f705fa1d141be857f03d900a634c831b009200a44fa89f913fe27dc23687450afe010405580cc80531a6434d831b0052288c5128a1f14421d14236857f007a0334020ce711d2a0694782403d81560122014c31b05fa0d440be90bb032e01040148a4f007a28b2020c19702fa0d4417e831b149228a401ec74506fa00f442492d9045a07ca014c4ff063611b42a88e7121d239d40148a31149a0c3c1e28d0714a500a61be8b8901fa14042b8857f149628ac4de850f165d00760d880bf0d36009433e8625031e06e434c86230cf6193432486051c72009c18d8029003a027c17e805f0082281c4f98a3f148e28f451d835102fa15442bf8465020639a401e80a682070df43a2831b028614042f084f5035a326c053c197144d017e127824b17e901060b7831b0d361a6400e809f05fa01046b18c291aca3204061835106b2050a020c16f06361a6c34c801d013e0bf402080c306b2017c6418d6f18560d440a1405f81861e9c2a8850302de119402f80cb191d017e281816f05fa029c065805f1861032e3a2857f0b4d01060248c2d01560102053c16f0f4e029c0618d75185a0df40bc40c38a061dd2053c7450b421dd46ba409f9996287462a8cd1180a3324663850302de0c0c125837d0e8a11942bf85510f82169c28087e70f4e0d1c1ab834b022e2aac65e80bd044604cc02b8ccf00bb0ffc20f40298c0a00a46658a1d18aa33446648cc70a0605bc3a284650afe15443e087e7010e253467c8057084100a6014805d013e24ac5fa80871855027e0be80819f3643bc0d490ba80bb181467c805700ba093c020405d82de30b46188c2b1852140c3a284650afe1544042404185fa0d440be81f70fc21f7c41980411aea35bc6b284650aa21082020c16f0e8a1d541be8c851902320c281855108ca15fc42d4029940e28f404383f7118d009601381b9036202fc34c869b063617242e383a7048e0ebc1da826704c209b468386e5031e01242d985ab09ea040c09280290082009417e805d140e27cc51f8a41118e291c1be83510af61d141e9816d147611bc2a885a680bb020402e809e8103029c02f80811255029e17e8d75190a30b46b8874506fa1bfc4c08cff0f4a3a0c08a40818eea1e741ac92c500be30bc6188bf50af61d141be8db1029a30a202fc2fd06a205f40964025824a040c6658a1d18aa33344a68cd1180a0df42bd80250e8a017c05e822300ae05b4663846f0aa2483202fc0250606171c08b825506b20d2c6d88cbd198e188c33b843110fa192c20940418082027c02f8f311439017e17e805d13e6231c4cd817d01961554254405d85fa00940648977127a24ac3a2837d06a205f495a404180ba231c4a6804112550176070805f0102332c50e8aab06060d5c02e8306810305f47c08081158a03244cd40818196139a02fc0e113e630146188bf50b4a2a3c3a2837d06a60952014c0bf076a1b942d584f50b6606e40d8831b04da012434d8267031e341c0138699018600a402f808101c21724053829d0b49029e7c587fd1f01020605f83b50dca16cc1d7816d00be009c05f831b0d361a640dc83b51a0e06c4133818f04da012437285b30b5613d4061802908e60e9c092810304c20ebc12380810226051c053859f053a27ec4fc89ff0aa21d142bd85a6828f11cc02b80610f4227ec4fc89ff017a15443a2857b1649044e17e80290226015c03087a1017a045c1ac814702a3154412c414798922fec0a1808306922c140978c22822700a403e8f7881030bf40148473076a1b9427a826104ce091c18d80810226015c05382eb02a20eac61a8c91028e36420a8c2fd149227d4504814786fa2602089c3b50dca16cc1d7814681031d146f1817d1875017e01380bf06361a6c34c81b9076a341c0d88267031e09b402486e50b6616ac27a80c3005211cc1d3812502060ebc12385c900be02040b68cd5143e335c66d83030e8a15ec0898057028f05443d04113814e1e2c3b683590f9621dc2a58b1702623362040c0e1005209b413385c90b8e044c7bc80810c4619dc7558f9b0ffe3f1c7c58fad03ce1692089c0570226188c21b4113980e0174556405f8052099c136818f0092040c20a811301023de4030805f1515044e014847304ce0ebc12381130f4202f424e81471446302c18180611d19051e23985511f7a3de46f78fb5164a01842618c0c822709b4133841500f9030e1d3812504ce09b40818261075e091c2e38113060600ac0ac804112b2254c49c89550e8a15ec1be8147017a030c46e822300ae076c0b6894f08da03347cd81e71f5505b631186770c42192c89e8430828f1d1408b81470f3a253c962814c82b324c44928923126624dc06487750e8a15ec1be879d258a051c496814d8c4619dc310863502b1051e2368551112d050e3a2837d06510106181835102fa04b44a192f5018223a40ed8f97038a25b4020812f130e240c1bf8984825b03246448774822709b41308267075e091c1d388cf1182233445e88bf05fa0d4408986350c9219d446a86210af60df437381428227)) (q (ReplayFast.packedGroup 6 0xd9418a86050dce1aec2ed86c10d7e1c040928533026625c41a084330582118c05e81151b6e35ec6e3811709fe29e208ac16b0ed22a045638ad515762b745708aa515ca0bdc27f858106f218ec33640e98106044c10786810e321a8437085f30c56181437385bd0d76176c35f8701024a14cc09a813312e210cc59e8b3514d22d045958b3f1672118c3a5857f09fe156a041c6810e321a842f9812d2586044c1b286810e321a8418a820d06820b0405e826504c6096c37085f30d5618ac30286e70e020564299853f02660eec4b883ef08c6020c36085cc810705c427b8115010605e40a6837b01d222bc576817d16222cdc043890c810713dc0b5857d01e205bc637808312c9045627b8115029a05ac2be816f1a2e023c637414d829a298208ac11502f20dec074857b09ee22bc4588aed101213440be8b31078a2cda0bec5530e2105e65a2876914dd045627b816b0afa0de40b78161022a1ecc2aa887907361eaa0b8c1710afa05e4078837902c21edc3dc87f5116603a45ea82db194905e655c87691a3505c65338769167505be3a3855302dd0496092847f090905be3e08aed0e2105b610b843282bb17cc38c868104ce115c1db87030e6a1ccc33d85bb0dc905662f987190d021c0c09a870082a3157c2c283ba828f1cd40a1c4570e05049628c83f0822b2b64536808f154d044e2f986810b9a17cc38c86810d42045438487030d76044a08ac6810e321a842f9862d255a120408a851d06361aec0928700822b051c19d92c306ba1a0438c86a10be618b418a83b70cea04540a18700828f0d0495692c30d021c6435085f30c5a0d7418a82c1028e19d422b414d963a2c6c591857908ce1d1c2ad414789024d3433d41438d761b942d5925c825b1aec2e641258abe14fc1dd41178aaa154c57141158266036a089c5f30e3218b46c4864925a9040e2ed84e107c103f620084691de5038619e8dc911a20772069c8df0939033615382ad076d032e2a28c7f10ae0d04521869f17ca1c141c685f90ee2034a04ec5db0c060272061c94104664d143e840c18d12128205fc60324a100de75680371b3d02be0af852d09f502ae1a18712814f2dbc85d409f8d160cf43574073845a48044f040678b9618042fb87410d450186004876280bf053c03c405d8a861d3c20685cb089e112424f84a111f6142c2b483ba80873cd48ed828080830b3c0ce403d8d123a4a015c4c7247d00a60068762804f0d0c448813f071e34f2012c57b0e8a2c5200ec0430b8e02fc34d8699036206e401380250cfa19ec71c86050c461894324864d0bb2063c00e802902de0c0c283802b007a017c0208c071822302c604846d0aa2029c06580570f4e203c08b809f1515010634d8699008200ac283830302de181403080670e8a0df40398c35187a11b42bf80ab0a021f2c1a9834910162a54611889d0266015c02e8c46815715342ac8c47152a04c40478b0480e71d14283816f01861e943d383a106a60d240558c331522307c2338073019502ae064815080cf312406490572076069481540618a0e05bc34c869b063602f407081170f3e0d643d3884100c230ec0338c4880c3050c1a480610156307c610846d0aa2032a055c745015630cc23685510f9215d40998c408157119c065855100e7152c0998c3680c330d461e8c2308da032c2a68133188d017e302803d0d361a64020802b0a0e0c0c0b7806102fa0d4485d8f9b032e017c039814301560d6405e811680e71a640398d9b061e341c6dc871f078a0edc1c081d91aaa071486640ab86a205bc3a2837d02863abc1ac92d9022e07dc0f980c100ae071444e8ac115720d8c18788a880c300ac283830302de181434c869b0636018466a8ce919ba11b43a2837d0afe02ac06680cb0a021e9c1ab834b022a2ac466180e3015e04bc58c8ce4819b15342ac8ce7156204cc44e8cc300ae0d2c0e2815c81571d140b780bd01c2045c3d2835907421f241a5854d198604cc67340618056141c181816f0c0a1a6434d831b01561e7c1ac87a70fce210403080bd01c203f40a1834b0206033466941038e8a11b42a880cb0f9233042ba813319c103f666d80678aa212aa030c0fd19b61334033806081fb050c1ab834b00c213346698aad019b32fc23380cb0266152c66c40ab8056141c181816f0d321a6c4078117022a02f407180610156338c669874508da0334057857b19bd02ae283811501c605bc34c869b01560db405780fd014e335c0758877196a2c5c187828481fb119c66d8ced0af20f1477c80cc815f143c27884ef0b0a4cca053c467014d02ae2338aad156a029e3a2857f0199018602b889d155e2ad455687450aa211b42bf87c90f961fec40583eb0882107201ec69b0d3201040158507060605bc01e806118be316c62b8c590e8a11b42a8857f0f9203341ac805700ce045c54e809f817a2272030c02b0a0e0c0c0b7869902fa0d447cd805f1922329464a846d0e8a15fc0308117017a0304551836d0ade1e8402b81f70fc24b6438a88490a9a0dd4651813318ed01863a287a506b226043e483750a9a156463b8ca302662a8a02fc31b00920d440be80c30f3e4b6405581f6807b141c0b7803c808300ac283816f049e092c01ecbfb17ee2fe45f78bff018611b42a887a7019500a618d8029049e092c4f540298d321a6c18d8029141a) (ReplayFast.packedGroup 6 0x321c28d8dd70896207c988806b01b6376c29e840f002e196c14f8daf09b20f841f18519103e112c2fd865b0e6e103c04481ab222d022640f844b0bf6196c39b840f02620224176808d8b9e3ee2044c0b90016044417681a91aae12fc3bc80890f8e483a044c089011a26f2176d14d035735fc111873d0cfe1aa436983b681b711442ec85fb01b6207c6ed840f0a7a18cc14f408181020f240d591288477002c7dc85cf1f6d04c682b80e78b9e416206dc4511bb6070c035931108a217642fd8333082a157c00b83dd07c211fc29e8363086e0eec1f584031d4a146434283a105da19d4313862304761aa41d183a51742064416080db028204c41f880e706fe0ffa1eec4bb002e147c035805107ba267441d80b5017240721eec06b08a20ccc2fd81c30abe005c2c283eb262217641ee80510976157c28f85fb07f6108c36480dd057e0f3441d8e5f16410fee20a843707f6120491643ff9fee3de40d4900886ff02e4073804d03420dfc0c8800701021dec0f2806e86ff0f3400482af1f7e0dfc7d843fb80a20fec05c883b092a20e43e983ff2022400413e8ff687ff00245e68fb887f73f847c7909b001223f21f8d0990ba241d21f5c5d90a364a341dd83a5076a120491043ab81be0eac06d43dd8bf6176496b429fa62211442ec85fb0742120414f43a1a62211442ec85fb0cbe05241d088aa84771b3c11d866480d70fac035429d8a6a0a7211ccbb5232d01ae0358019212d01ae22885d90472207c1f583330846401c8ca806b07c2449c00b83e31f6a0fec004809b035214641ee82c305aa0b348cd925f22c901ae11c833308a2108c03581511bb501ae11c83eb0666114440f90070096465420a84d92336449c00b82d51f6a2d0c004809b03521f1c3bc8781005a01ac088814102de41521f7c42708460eea11cc3eb04710a7e14f865a87d717ec2288ba28473114411c8dda853f22ac367865f074e2f6a11cd197262217ec8ce91270472452c13e9165053e466c16a823d03ce0164876429fa24e452c13e91650bb2498213ec327016e0a7a11cc333002e3ed489384150472056c1f59165016e09f418e8d3b026e0784731814f10ba401a1f5c53d0abe4c4422885fb1c3e4ce46e4833d115604dc0a48e63029e120421b4239802e3ed4893853d01c608e418e833d22ca09f605b82cd04fa1f8c8ec8b43232908e620a8d3b1d9e0784112823902ce04dc731814f200e012c430809b239a1df2199c45106650f5616a83d515e50f5e16a926707ab2f2c35c43cd879a00440048f9a879b3fa40068f788793068c04043ada28208b488f43ab86263b821d0c4510b12376a1cfc22d241d0e761c48381074e0e8c99e81d68737012c04d84fc872b0acc9a7438b8ba6470a131c26311490dfe0c8819303c20a344d2437d859e4a2a1bdc5cf20150de62e7900886ef131c41e436da23e483c7d8436ba262149489343639dfa144c1dd40d781ae35821acc0530ec50d5e6e083d715d10d4e155832e86a34d245428ecb027a4d2c4d1434d888a39544a04349888204121a3c2cf064e0882196c0bb06350ca62a6876e8637131c8f84315897626ba163c945058d0c3e2418150860f081430c407580ea185a181c36b0c52298a17fc051045a0e6207bc07900f607842f4408f888608cc306408b81161d2407b879b0f2e02340e0408b85fe20741e5808f0116381a17fd2490eca02240cf42fd9c8a104421383ba85f306a479a42f7859a0b44862425784ae1e4217ac01324610bce1618f6a831f0b340c742eb8a3e1c4a174cd870e410b6e02a920285b3445c8929127102244c216bc1a907710ab698e822d046644b2069c0d301bd0a7629583ba8533176434084028493011490f8248852f0e9c4094295896e4c9a138c0b72475009e2a280268127002404940718d2201c2130c4431321096618c882284ab014c39d41b98be606e2128c04f0a19093e19b9342849702dc9094249817609e20b8c0bd02e1091e0288aea848b165c96542238bfa3aaa107c0b725e507ce05d849083df17cc96a41ed816e4b3a0ecc0bb0ff1071605b8dcc83731a0492e41b180aa181a0d6c22d0882066c9428872834b0f540cd418f85a244ba0bec41b009e14949044179808e097c678824282e3004c8fd416f8a1614420b6c47b0cc905ae24489a082bb01542d14159896e020a0a6d0a9059e4242096c51f23e5044e42287aa81074b0c08980830d021c64350831506ca0572092c39107061c0a08bc44117d904562c7925481d309fc5c7838105d1020e38c85f30c564b0c34086a1062a020c372831b022a03a489e811681d30d0438c85f30c56044c96186810d42020c18a80e90dca16ec2d987090a8e290c1c6816c822b03a438c808325861a04350831b062a1b942f9862b022a1c2420481170b9a19545c78a42822f4b0c08983650d021c64350831512f6085403b80db0581045607486810e321a84961831501061b942d583870e72195420140e98d021c6435092c3062a020c37285f30c561c0438c85f30d021c0c96181130d420c542a38457041e25ea041c7190be618ac961811306ca1a0435083150dc203a404183b70e660cec38140e98846109c1dd853b0e621c02041c6810e321a842f98083025a1c0a041c6810be6173407480830226098c12d820d041e1a0438c86a10dc21aac2f9862b2586))) (q (q (ReplayFast.packedGroup 6 0xc563318315114111ae2ec929487730ee423587c7097620ac250851f131505b62fc872f0bae05b432e4619a4921fac2d844918eae476416784910081185e14983688bd34a24933415d888208b40ae417f830e0614039415d82ba4a7c0bf882523b20e5a281c50306ad179e00b8fb088b345ec00b8fb2803b3b5c68f82c3033e089432e866508f6007422c858707d903362f980cc8bc3278c8e345b1859e3b9491c459985864872010c653004106960d481a48043166401090ec8b4300245f643f98012026c1f481a907f10f661ec92428b3f02dc98645998042151c89e8eeb0b32144a2c9c0b70a4d00860108593245e1642294d09b0a52469a2c9c021245e152a03bceeb11ea01dc52a4535817602e483941c583d60a02010c0211fd2008429a81c5227a10e4035804d0b260f3486c822d002a0e4483a45938042071489e843900d6151c43d85928a6b00847f480210a6a44f4035859f0b4202ec026913d0872151c2c945a1801243a400b8f9a8b3f013421c90db045a005c7cc809b100219ba2c9c22d05964c2c2d24535804207160e290ca8a5308bc1c84303817602d405c901a805311145f583568043008405d806b0af5008689e843900d6071418180291ffa4004010805118c213243b187c7045a1e1c3a18f7b002a3f8a010c3cd004200547f08391859a132467b4303838a0044296839880d7151c89e85ff00d507162a38eeb0686224452a83030cb20e44382406b8b3e164a014c0290b4202ec89e8547038a01ac22785350b4614a42d3c017079914a6028930d0ec63f8484e87d70a51168e286908722a23ff4293c2cd2635071613790032126004402591dd059a0714986931b063a451c8c187130a4d168601485ff227a151c2d0859322c24004847805100d600440f280b917c645aa2d0c547227a17fc2d0844f0b2614d48a045a1a2c2232c8a345938d1e0d042d085930e1516865218341113204fa29ac34311223c8409f40298b4602ec2d080290032400a014c5351ffa451c025809f002a00a22d2c051045a1e122d1c59f003245822d0c5471dd60d0c4488a55027e0c0c0b186588b3f151c52183411b9516763b18356879301441e4459b863a1c4a2c8caf721e10df62c1837c8b1f443487d4583a452206c2638efa80c708bc03182ca819b033433a92fe86af1f1c3eb83568b03174c84d457f8b9e426a2bed1690b9e459a2bdc5d122cd15de2e991688aeb174484c45738ba645da2b8c15b021915be2e991a88ad7174482b45618ba2468a2adc5d120110e662e8914c830306041cc45598ba6453a0c0c1811ee113362eb84cc8aab05e40ed45538bb64a3a2a7c5d10a6d152e2e885d3233d15062e891a08a7741142e7904280533eac01491508a6f00448044535802214b60f28f708a572f7c8c0452983ca0a02293d16106fa461228ecf7103020bfa28dc5d3230114662e891748a2717448ca44998ec60df21ecc5c90a82144c2ff84131c8a0f6422784988a27134c88045118ba245fa287c2cf263500a60d1802925cd14360088ffc8a0f08d412a450390564a7a27fc5c90b8e489c41844fd846a3612096c663025a228227cc22f04e113d66939349025b12ec09644ef89963562273c5250c0d1366217862e89ab10fc8eb8537253d13462fe85cc899b47648f2872f0bf206740cd82c3044a3b5c6288664898711cc41e44bf80aa1efc1184063863a018a255c76523fd12a605d84c7148a20dc6ac4497887e0412248c183128d08fe392823e891b1a142d744859baa1f0a239c51f097606f214fc29f1d1511c6004876488df02d426582d52572494c933446b888a08d43764469859e251c3b1828d0f8e064c0d0804088cf0abc99f85b11d9506d615a81b488c7475c21f8dc486e712b41b9445b867a0b92228cd3b026a1312224c4971ead111e2e8918a886710cc8e08441237910ce22284432365107e220860c883b0b3c16690a2881b02cc91b4409874e0ebc1a2440186ba0d121b5c36b22490fee166924703390fc60c3823c804b12f401243eb8d12127c37580c087bb0fa4920920e879308cc16541b98e02164c0dc43a1834643da1bfd0d120e2477c86643738d12135429a849e86c738443a7405d8a861d3c8f0805c8697157c2b2849a8667120c789421f86ca087a195c68309410bb60ad8610853f221c3cc92b8847f08bc1ea415182a217d4356840e82a317d4213842302a21ba20d5d16f0e4a45aa0b0c27d22910526029822d0ee62ba411082d306961f1c1b9882b0ec64a7c43985770a9a05843b787b501760caa075c0bb047d036e924876706ad03462a186de813f00640354089829e0eaa035c4510bb217ec6ed840f0a6202240358437090211fc0a483a10d8a0f82035c06b035602e404480db08a2376c28f8017013e445c7d5914d1ffa00240d4809b00964a5c068883b01d6271204fc1ab011216e404f87cf002e02041e6829f1fd24b0486c429f80d602e422885fb081e105400b814b0ba240248b3885d00963bfc0e2414b8ba23eda040c0810295027e22885fb081e027c70f8627074106ae04484511bb614c42fd840f01b6421c0d584370b720fc20d5c4511bb617ec20780891fc2005c7c780090096036c843851f00d61764240847f07420f8404f84bb1cbe423a044c0db08a2207c044909b210e364c2e990748113176422885fb0d62) (ReplayFast.packedGroup 6 0xb4c27088a10032021c02983d507e20e7483a43f180a617441f843d585a6176c34184030703218c2a5875e85a70e04067c0cf22cd06ae029916d211e45ac0d582d5088608d41ea92c701de0b4a1c4c4b50ea50e060438381071217642e880530d060e7483a91df0a3e43cc87b850721e90e7605b82cd258e43ca1c4c6830ba2044487b90f5068e432a1c0c08707860e242ec839d24ea0e042c7439d80a61a0c2a7909923be147c8d091a50a0e468a1c4c053010e00641c4839d22160f8c83d439d8032021c1ce91a287c708d4138439d80a6124405b80b3213a428480e81190a0d0e2687786830806006402980870ba617342fe91c9092202dc846834721690e068878351888608d424292bc81db262c72c882501da48ca1a5c053258e45aa0a0c34b086211fc23b83e0810f021c0658019028218ec043912908ce1f320dbc4b51142134c0db42a98bfa03820dbc69113820acc94c41418032021c0a086910b8e0384029876310de176c2ec8637222d050604381b702823a4400b851f00a6001c30383710872040c1f1908320763e9c6ab805901010506043814100a61d8c43791290b9e1a448959117080618da0a0c0870d2206dc19e8e4b05520502171c0e11dde392c34e82e30e7e05d2154ce7b07123534088912882831a4419e8eef028239ec1a882a90ac6093a0dbd129010e06dc177c4e1114106de34881b70f99076e19e81db1cf604a498741db8bd605020dbc2af101a0a1c1c084f305dd0506348833d1c960e7473d4115a08e02c484740cf8ba24362043d11f0032033c05b908280db102c20d8bcd010e01b2088c5af036d033e08a8173022a176c344805303821e4c3b2882d06b2006427087cf1142447c841903b1d22127400b851f094612b47d38e250c0e1014088912d0872105406781db020605045ec92d300f5076e3f487d708064a0489f8621223904560ed912900a61d944168859022a192e2e7912a822b44b44c5851f022a313a0edd11f0f9e0d6443791290c96171c2ec85cf225644bc898912d0c6e110c6c29117044a080c0ed464b8d060064841861f0b9e445c2d7912a8c8f1fa43eb86208c8b1744894463ba10602c481d40c3818608cc25d8ef104a918de898912f0c6e44b2310c32710a9187e898818f254d185e2e59250853f02c414f460d8d0a26ea062c0b90189011605c804487f3012c1fc4297874a0a5a286c50d21950bf62fa82fc8893157422443638a860d8a2f0c60311ad16de2f992fe86cf00dc4cf40d786ce035a0aec17b02b903a618480e88b4b02dc943457b8ba646aa268c5d909a1038672580e107123722061c4430af61b6c061457b9d1621ac31b4573a1e643d411982548ad3110c8d0452fa1e6030c87a449b877614bc24d856911f512c629784b0849316b4799414991964362063c443029103162658045818e092402280c51b49156e0058f988193132c166836912c2032457e4245848a1c0a2a7cd1303060da21fdc4c9087e0fea296c43f045e33da271c5650971118605a904a80c71d8403143f1a132185c82b43cf80a6012c802415d82ba05fc1e7854f02b90ca611682cf030e0902182c00d002e3eaa180c6870c8909461a18301112105760ae80210dce09441f884610652138c29687c706b202cc2e89195060a415a296c22d26061d0c8d1919502e645fa271c0bb0ba245fc00b84e31f6d0ca61168051088206041388149059214b4139874d0c1a0ca437e452d8362169419488a289c7068c17f446188c202ec0599189060a414a230c22d00a21d8c3e3874323150c160a7830487e309441e7c3990b6e152a182c545189e2c4c3ca81070e5109460ae825101661744182852d20110c160ae82510c76014c2e880b30eca20fc8a68343004e46542a58e3b060a020a128c15d00420f3c223855b045a17442968251017602dc3e891d92606468c8ca9351213106061168051017606021e7c55b0ad605741e780bb07e217448ca8027868615140138c4e87e3238c8a543cf809615ac3b2883f0ba60e641a185d1233e238c0418e3b060a4652045c2cd01150e2e2718c4e83df36d409f415d804207bc1e7815c86031e541c5930e85db0d0c4488795261e14fc1c7830082bb003400980110002458c7d89001208e053c00b916108820fc48a083ad02ba147c09e8139063a0bb21f8c34311221e5498782250a3e056c3c143cf8ba2290c16181ef07e2232c8a6438b8a7e3c82172c5f90bae1cbc423871283df17440f78573019617441c5802114860b0c2e884610d1e1b9c17286210ba60f3c2f091ba85cb232c4f2427f8be64ab497f84150cce222a0f7c57b0c76290c16180cb11961a3c2f986e70ba209fc8ae822d0c4246dc32288cb22ba290c16183410d1e17cc3b981e113c607bc2e6427f94860b0c2e888cb0d1e1b9c13f8621229909fe13f85d10682232c347914d06ae0d6405a89e3072a418a13fca4305861744029834111961a3c2f986e704fe0b9430f83cf237a19162ed85cc8c3f457c30f908a84ff290c42b85f30e3209fa31dc021088d18961a188911ea62952092c7190d0217cc1a188910fda1c0c0928738822b38ec08a87008c47199c73b41258be61a0438c81248c431104029822d06ae052467b82d301de0d6230fc0b9258d0f3e0298443258e02e40a44027879e009a045c0b90992022a30ec4431429)) (q (ReplayFast.packedGroup 6 0x1c41d58141089a440c86e8feb217e012c11a827107bd11360388446875701c41d590ea87bf006483b43ab80e2458c1d5807107b3006484a43ab820601c41e183ab016e464c8929237059a45246e884ea8757003422c4173864e0f220a0d005002243aa081c07107b244940ae90ea80e301c40a0810302e6119c00b899c82e705042d3807082af002c80b414180e2005c0a0810300b218da0a0c10302ae119c0a04157802e121a0a0c17302061a4426880710206005c0b985d90032055c34883e3029e050412780d3037a39ec257851f0a720c74226849b11ee03da0b9c17308ce040a0b9c017090e01c4081801700321a4406581db029e093c73d831d028206f428f83e3093a023c58f8572828300641ef83aa8207040c0b981408ccb416c0058fba8cb7196c005800f1eed196e7c280091fb1156e2ad8f85001a40a22adc0130ab5050600b81408cb3402400790568cab403c007905c8c4340ec0078ff687e343d4009905c85e708b40e3423d859e08f2177d0bb00223fda0a0c10300e20bbc32680190282063c31d8141133a18dc013823d07e23eaa177c8e3020508f600181338b1e08f2081c0170c420bcc03882ef09c2193403880190282040c099827d0c7519367d8800b208d13867df800b20bd05067c7800b203904ce7d5800b207d040e7488071133a13842ed83fd015e08040a0807f00fa04cc0eb88b91386040a31dcfa7001640ea177c2ef05e5188603886210c6f3d7c5c8462180e20f3424382f2893b43dc0068fbe890f1a24270849d095e3a4400c83fd029e14e424d862111b601ec24381028c431a24270849d095e176c21781408b3314242c7c1e1259915a62e791e88ac708b419381c68a9f3eac0048ffc860b0c147d34171a3ea05c47ed42f380320bca1f1cfab001a432a1a5d0d9001a3ec2179c34b211e005c1a582f300e20f8c2a7909f00060b3c04392cd03c208f4843454f8696420a283cfe100123e3a1a5c0170a0e0d2c17980711f62002c82391670b9e4b8c8b44507869601c4279cfb1001240021a5c017069510368d485cf23450d2e1a582f300e2103423f8fbf0002002c82f83f1090b08b492d447f9f7e0024808440d86960bcc038827d07c60fc4166800303da021c4db43f180160b340018087073a40fa1f1c2f300e226741cec683096a07421bfcfbd0012403a1a5d131002e0bcc89782d11f4e01c4004800b06963fdc81d8071000600041fe837f03860c9c15683d086ff053c88b820124ca0e742e38554869701c4005834b20761764038800300020ff41bf83270a1207841cec3ab0f76017c0a0848325ba3ab21bfd117029e088c10088ac869701c4182c0091fed0bce03882f3060a41d20c2c003059e06140c48d9500810c1600680171f1d0bce038837f05e60c141a590e321ce43942218235090a2bca1a5c39d060b0c1487b830521ea0c1416690f308861c94760430586960c121bfc07105e60dfc86c839d801a179a1bfc2d3060b0c141a8d0f7065309f48654305860a09f419491b086970b34001800d0b4e37442e980171f710bce03890bb04c3005c52840df859e4b32063c7c70fae49fa043c201259901c6063817301be01c40438019213d021e130808705e602dc8b642f386b21f1c8d6921922d901c613080c7010e01c41c582f3211e02cc471901c85e70d643e3908f257a4272038c0e304c2031c038808705e602dc471811485e70b540298469069506be0c981af0329098623580c6833302c482b40c7818e037e02c8070818f037c06381990bb61a242708087035608d4748851f13160984412872323b2166436b41ab803242720ccc019018e423c06f80c7010e427484f83512141037e0638019211e037c344801909c2031c04388a12502428480e840d210d037e06380df01db006484740df8bb2031c04380710d06100c00c84d101be0d643e3909f2606421a06fc019016603b400c88a1057e12d41d582e301bd03b680c9023068e4082063c199018e021c0d582f31d22147c076916a85e71a2427085db00a60d64437916b088608d417992c68357031c0cc80e30356021a0ccc08700a60da41468c9900e1031e0718071010e17640cc84e1018e1b5445085fd2282045410ccf71131e0bfa063c0710332014c04380b706b21f1c10c82cd016e0da414680c7002e3eac5a1914c85c7064c64681948333021c038819905a6038c029916d22820eb497b925b0f8e04541ac42d38bb206de2fe86d48333014c072d31706d1031e11681991ee101c603880cb00e205cc072808700e2057417181b7018e0b4a0dbc38b20e5031e043807101ca0b8c0ae868d0dce122c1e182cf036e15148ef837f018e41f2171c15d00a60e7486c42d3871641fa0dbc02700e103be87283e322250396235807185a606dc748851f09c2349c3ae8691010e14e417184f31142011c03880ef008e174415690990ad20392077c47f088608d4072850320e1039602984070c0e2094922809701de039450741b785a61a440438053036e13cc2a790f50a0e147c8ef90f320ea0fc48154507a1e6141c87b454f8ba2014c8d191a520ae468428383f10a3e477c84c44f38bb20c2c1c044ed8ade43d223fd0d3206a11fc83e43f185aa0fc223fc35701620d621f8c0b1258d0f6e2fb80e087ab1d9c6e043ab89ba23e40a7801707b613b41d542d3819e) (q (ReplayFast.packedGroup 6 0x16ac2a4424b849641d2122c60307460ebc1218d4e847f3e947f890c7046a05ce02585be82a310fc273410980963fba079c0bb0c060df2078c04b1fc9036e06d8503103a130a061c3c307fa0542014c02921e5023e95e8eb907e500a601490ca808f1a0c25684d6805308fc0b9802904661a342a28b6b09760d3441e8463063a205c391870b0c160912014c173047e011c85d86910d2611cc0144047808e05cc02a843f046641d486c90f707ba0c9c0784047847e05cc07180470dce015421f848b046615145b584bb069a47cc3ac91d708c60dd42a688170ede3dba023c3c302e60ff40798055087e08fc023808f0d221d7427a8109093e08cc0618ca10766431224fc691218e14b42398692811f10fc86c90f7064e14bc272808e87bb41d405b90d887a304b481542fb8a86127c250850b09e2163417d43638dd612820dec543029e37ec09c890b020e193c1b14173847e092c875907502e61a4485d8543037a12ec0144173a1b202dc32990f7064e05cc0008233088a03c61a6861101e20f420b9d0d9016e05ca125c01507b908fe87990ed0d42092c11f90ca8a5b00a4863423fa0ea132411f90eb1396475c87b881d2492290c16191d5217508fe83a84c92176008411f90f50d1600a2125d0cb0d4241d486c90bb09920b34125852d21ee1ab601090ea8d57111463046a98bea18ca350c01507ba43ca34fc31d072913f627e90df016a40a234dc87b21d90f7685d8f9b07ba43ba34cc021217505ce86c817321ed1a5626390f489cb147c060c4e501811a4e21f929f104a476440186db23a90ece4dc83b30d3e327a33ec0b50172405a33cc4450466377233bd107068e44122dfc0090b7d19be20d800f114519b600590388cb3013432c8009249519a6004863e8ccf0c9c32cc04d23f113f605980bb205d1166026800f24962f321fac445046a37721f9c44509f90dce2228f5884b743a412d90eb019e42ec1b983f30c1a0e5419e90ca87e70fcc87a84c70bf640ac34280b50552432c06d91f085bf003c8ee428785be0a1a1b9c3f5019d0a761f5837305390e5e6e091db072d0fd62fd845921d9096e0a890ea837721c434a4151a176199c06790ef02a243a40dd86031c3e372412d8243071e3b5428f83f5002a11147a1907487eb19647cd41bb808e432c11781bb0d0a00a426483e9802a41d20ddc1bb07ea3e6c1f48e6c8ccf43ac87680cf0a86235c2fa83808cb305441eec445046a0f7231fc3e91099044e6898112853f0b44265829e8c73158432285e10176014c2484145828a1bca30ec83f1ab112460c284908bc3016c87685df80b6144a2d8c52522dd169e2dc857c8b47039402681ed825207b4802459f8ec24c0a2ccd2bd250a18722c7c5db0c7115fe19384e08ae70b3c4df456d801e03222b4c29317c115663b187c70fd216c2282c2cf0996011406442d3859a0b4a11ed303047a1d82122c5f321e104961a1889114aa18040928a630e7a1c6c12244eb842a3ab40d98d2489d3063c84144cfa52e133c4a344e1859a166226ed1a10b9e469a269c31d23b246fc75042bb8fd6492415d8040895f4c044ca414da27605348424487a32a1744876446b8b9e44a2227c00f208d113602a804f1fe50a9e3ad9118850f0a9c143423fa1e643dc11f907486f70dec80443db8ad219621ecc64b22510b4e05b82d285c7422c2e7908c85a7163c3b9416184d634920a8c5d121e5035e2bf909880e3158487a405d8732432a02dc01901ae01c4301805b0a8601745d18e4524a2113c47d856d0b7210da0a0d1a50267173c8d540d7803201c42a1832b00e201742a1805b09a613740a8864f11f615b437485cb093e035c17140fd809601447f9409d859e04ca038c07107b20274038919100e203f434485db0b5e04a207ec05b00b201c407e8161089903f604e807101fa176c8c840fd80e21a340a0409d80e203f42ec848701fa0b4c04e41b7856a0eda04ec07122c601c422683db036e03f400c809d068e42220dbc0fd0bb206dc038844d07b605868b1816123250f6e23580fd889a03f434880712316173c8c684af07b64522257c691095e016a07ec071089a03f48b1918b231e464c1678235257a1c943e187c510d222142ef863e871708b4028823d04e103f6226805b00e20e2c34684af01fa4522257c2b11371127698381288717113402d807122c612741c59094893b463c24d80272291126e028823d09f1121e348840302511136038912482834a74094d18b0b9e463202dc141090e113402d81290d22150c02e93490bc206f409c84d309ba193c06b89b9219504a634881291216150c8ef8166890f113485d4109a5b6042433444598a86235a226c14100b60986348854b0bea03442e6414180e21134875409d813e0064852405b813a01c402d8103813e43aa02dc071013a027c275868300b5027606781410206098487990f7217602741efc01920e9027611a921904fa1f0c86588690c06027487a84e91b0909860a0810304c246bc896854301a23a448d683470a0a45421d5c5430cc509861ef81410a860344748801904c2420c84f83470a0a0eaa130c3df0282150c74882610032034405b81730a0a02dc88b85a31d121562130c017001a09840c28fbc87bf0504081913107be006485043df8d06150c06886631fba005c8aa84e10b3d0eae00c90868283) (ReplayFast.packedGroup 6 0x1f5c41f882d09ce08c46ac84050872128c25d841507c20cbc8658685050e3dc46e081e1063a01f403f828b07ee00e430787410cbe081c35e8af8811302240ad8017061b006483a83510695056e2ec830b072a2704159831d061a43dc28690f10a4a2b247f44089813e00bc061837101120dcc0b9815a86e7027c0178ea50d3601b61ac8765069e1f5c416877f00da432a044c37102e6176404490f686e31764185839513820c74161822113c90c3600c814f1352005c1869292860f0b3c9088be084b743642ac90f4843b00641284173803214d20add0f52196167c86c414994aa2244912821c8113014c3b284e7107e10e400b80190462128c0444111904e388201fc0c3007e43b2070c22d05b500fe85d815b01c2044401f814902e602d412d83771032221426380270bf23d8c28f83a9019d096e87290d50c1a40da0b9c03f004e17e422090f5098e0ddc01588190a3e22141d490d8807f110405d8173007e020c25186951ed100fe22090f5007e08b44f2417388822244112803f21e904460ad80e1004e1cbc00e851f0e02164200ec72f0bae17e4029844107fa0f0c2038f63104a12ec8ec801c81c30444070825b0b1a1a140b9425b8b1a1a14154802681c3044433f80e102e743dc220852521b2140c86541698a4a140a070c111004e17f407080ce8223110408890f5069200fc0b4822d21ad05a601385fd0176152c1bb41118222110487b90cb045a4a8a088c0270bae19fc08890ee82b71ab41e1815b02d2096c1b9817301760c1c744881f0a3e10e401590f4860f14bc18390f50b3e432a183d0f721ea0d1c286417389da27920b4c3c304b643ac07990f482b743ac977802681270cc41834091a452206c64e83ca806305a43e3402f80a2014c867402d89760b0c0038371069e49f404d802d078a00c40178197021e15c4048402d8586012c004800706e2026c0b98093032e056c97d802c81c31a2c070458da1ce0d2487243738cee433a061c05b21d2009c1b9868901864a0486543738d060dca2a5c61910390dce06190bb0a96432c86c90f50b2218142c6837321d5163601385fd00a60c54167902b016637448fd85588a9b02cc1f9454b81861a4401382a92195030e02d80c30b2200f402d90e90a961642276c4ed068e43da2a5c54b0a9a033c87a90bb059e088418e85451c7515362a580cf21ee43d41a390ba8a9709bc02d825b2176036e220869101b514be0288fe6865f3cbc197451b814616bc02d851a8a5b02a402f45278d0a0acc77744ef817213ba28bc58b02cd1456185854a84af147c12b41899f42002c81841878312061c4d283988a17459405a904689eb0144029914889e311042054303860605c4848446188c245ca1f9c44100a60fca1b9c0d11fba17342fa914e84af38ec956831d25a1094e05d9194848f014c22084e6846711141198257048d025e05d80510eae49146978871103a111411983c906e6234c3218253012d0cb68d1832d23290d8e2a1836281a71a0c25a80d286c71a0c1b1933289af04e448588fa83cf0c9c0f38c6a898700542ba427f8be6110c119805104fe0784123888d0fa21054433862325c9127e3a98517135101b67f4806d21e1125e2ff85471dd64c5409e448d80c640d2245c0b3017641821d9c547227a04e42ca88fa80230044808437d80b61442006c00d1f650cae03190f285ef1aa42a5423f8b9e413a0b8c0b701624132050c0b52091018e31a802701e218d40508063070203be24680a38b8e17240704063a1da432c85d80c32056018c00b863680c702d402880a10d0a018a050c1710186005c86c84fd01de028405186371c4a07de28f8624814708fc07740a189fa0bdc31b90cb21763e6c14f80550ec61d5c3eb886f248a110c11983c9048e1e440b9831f014602842218c751cee07dc43a867085ef13f407780270d323e7c85f90cf06fa43fc14fc1a905fd08fe34c90ea82e3009c078410980b60caa077c02701de03c602d90e881df03bc00b80c281df18dc86c80ef018613f42f0929b0032431c1d98053258d03be31b80c321d6033c0b880ef02f21642077c4fd003203c40778fed2182149c83c40f19f2a3dd42c98f8c81df05c400c84fd01e210e411f80ef0bb64bb2078c171003213f473384c50a3e43dc07785db01e212ec1f084351b2d03c624a8e5f106e03c402591d924323f7a077c29f218a41fc08480ee853f122c14f82f7204a4c6c7ea448ba0de3f7c239c04b0931118e16b82df0f8d0fa6813800b1f2d05c601381710c6e005c874437da1f240b400b800b1f3d05c627e90d9219643dc91b90ba8187009c87440298cda3e92013c0270052030c34880e10bee1642096c5150d99009e87980c30052009c1be80c30052118c87590d9000600041c0812d217605c431b8dd1059a0fa2231c3dd21ee436487a808f21750f46104838082af055c7c6437d86fa030c86c805308b602cc1e8445b80a61a0c1f5c43f07d61aaa1f9cdb307d73b1c30343dd8c060eba1d9d0c7059a42021d7c54307d50df687580c300520f0c195c6030a862e8c722845f0b1a0caa0bcc603041210ac27d81791a7d092e76884c51c8a362c22f40c3a1e6092c01490ed21b2030c875837d1396232c87b437da1d641d446590f7092e116c87a40c38186092e12590ed088a13241e5881d2492486485d43758b66))))) (q (q (q (ReplayFast.packedGroup 6 0x45040398015210e005c01d914701ba128c0184073a28202ec98c81a1057e01cc0e48dbb132907267fe83950a9e07cc8ee92ef0f8e0ab40cd40bd8ac64282039c059017a495c0398215047106be0d781d10632159a05ed25700e608540e4857d003e495c10a812924ae08540f080bd024e05020e4d25700e608544ca407380e6052692b81e102924c62039c0732295049e2928055064e02ec0e582f114ae1f5c3ea92290e5a0d646ac86f30aa213dc3098355024e1c5a039d3190342072492b81e100e507268a080bb07c210dc292914d132a014c0e48017228e12a48a9867f04c63a948a84263939610fc8438b2d0946098a0e4cffd01763eac0e484710cfe20fc1ef81d0886f007c8aa43e9a4520f7a1f0d1892292495c0f0801f200a458c8c983e1009a0c9c05d84e1002a42521f0d00522c6464c7d9804d064e02ec0048c6a87bf128c1ac43cf829e4c7c3ca43cd8a4a015405d832704f60bc43f487e510561f4c44d820f253e0b6c3798465044e155a1b9c5e909dd0d2e02a80c7087e3802085c10b018d0cfe167822d1765007e471801e84e30154063881b1056135200fc271003e0cfc64b401f803e09c4982857c84ff458c04f916a84e3007c13f9141075a010e028925a803f007c0218213976a16e48cb4043803e010c8a5801f00aa2db492d40438086007c109914b2312466c04f91990032126c84b4213803e010c2a99188803f010c00f8017057e498c0d7876b112107b61fe83ce82ef163c4ca401f808605dc05d837303da005c42c805306960ab47d59151210e007c166851f161e48520f6c053002e02ec10981ed039203941e64213802e33cc15680530426153c13890868427014c1a541ed80a6153c11e837e839307cc7fe417786e607242dc80bb01ae0b340438177039216e410941c982ee010c1b981c9013e02ec156855303da0b3405d9215063a4c220f6c3e107bd07260bb804306e6005c04f85ff01760c040e4417780860dcc0f680bb02ee107424e41778c0205da0f6c043002e0dcc84a91491f66168c00481ec87c3014484343dfa10e0f3611e909e8753169424c909e839307241cac05100963ff20e4c2ad072a0b3c966819f03c21f1c3e187630fa607242a74395a13e0dfc8a984f9235903d61e780f486e7006402140f5a00a3ecc8c8800901e907ce2a7915301eb0b3c267404381ea07cc0214329817645fc84982cd260e0dc20f9d17f260a0dc207ac043260a08e4021930526320afc0d081f301ea035a109c343092d00c61668031033907ce98c9305249e07cc0d080bb0426173c80583f9002a3ee2109d19f2012106c448822503361f1c415813a83e71a0415f81f3042636048c84213a60a084c0944263857e2f240e84213a5de0ca2103c2cd010d07d605d8206828702ec84c82072315043e0ff8893036a0eda021c04304b21a1c02185f324ae4c6415f8719041a084c35186e304c61ccc0a140f5859a06743e38799245202ec26480f503ea043c25180dc84b31a0498c82bf0e32020c35192bb04b105b667991a0808714ac15f8681132a010c20681f30471010e98c81a124ae07840b692ef09ba08bc021800524b5010e79c8043063a4c241bd416d86e6495c2e7812900aa496c112822f02da469a1b9d2572316015492d8225045e46840b6c65d02da21fa0e2d1812306071480143718b9e4602163d14d1ffa0fe47d5421f8326064410f82c704ce19721acc0bb09250d5e8bd9181230a460c801841b0b310d4680791ad07363ef20f9c2cf03e6131c15d84a311121b621a5c2ad24b50cbe05d82bb06350ca62ff85471dd644f4722845f0b2a16a409c814f086d0c36924876724fd0c2e00c890485a31d9c924804d24fd081e1668206854f082c2e284570533058c987428b8b9e3f12135c26b037d09e61679239164e09e2143d2490ece39fc32b427f8d1e26ca12dc435007d092619c89a9023e0eda10ec52523a5083e29291fc840f4a2c264809083130c9c79c41738f8e1fa41074171846e17f448081df03f2056e19c83b682af00240be414d832a064c0f08149834201ca092c00910bd040e137814c81c314dc8774011802243da062c5f325c9030e22682a681130b44062406d817205c201fc17b0c7100e605d84c70c321872014c0c3005243b2017c5a9049100a685d803f21d200a4195802f005200e4340821d029210d40924039804243cc11a90eb2196110c13f860921e100be0178029007243cc11a90f7011200640364089805e01fe21a838080db436483a90f5059a4b7a01cc527065500be014802f21ee00e400b834b06520f7a01cc029005e00e487b90cb246e033a01cc0c300521a6c017c32b0c1a432a014c1030052005c0178637079a088c98982090b2100be01780530072164475285fd04b500e60b9802f8d0a1342014c02905321642014c029013e433c883802f0072437400b80bb061a48da01cc09f0d0a183481680b5002e3e7c005859c80530224061803909fa005c036855b00520fa400c827d02ad01b61ac87d721ee436407090ca8073022404f802f0bb20c2c01c91fb00da02d481540398bb20c2c3428089013e00bc00b803907d200640ab81890b9e0d5c81988951f4500e6044809f005e43dc2928039205602d441d801921ea132c83a4039813e00bc04485d9061643dc29280170d0a006433e83590eca) (ReplayFast.packedGroup 6 0x1e00f800700b600240188019060500c600f805b00da02ec0598019203d002600480070062216400f9047200245048b59277045e47641b691668013001c0188033072a007c00487630f8e05dc034403390b2007c4ce83950ec6031c07281aa8063001c019801f00b600c4285801f00b602ec0599067064e23fc8324033800e00cc8a080070066007c32d817b22de411c76f8edb200201343b187d700c209fc1178bcd008101860268765105a20fc93b91d91db63b7c02d916502ae12fc2738d59041e12942538579082e216c1cf87d8806700cc00f800902f640fc4ca805b22960f0c302806100de1f1c1ca876280df027c8a882d7229901a68a6890722a5018675f91551ffa3aec8a480530a4a139c3b287631cbe15e441f882d0f8e08c420284a5094e105c42d87d90352241c0894033803e267410c4009801600247eb40078066007c060800700c245a42858653024a458a030c01f0289001e06080330afa007c4ce899500c2194c02887630eae1f1c295814906f61d8c3e380d10b9e1f5c003877b0eca219441686e703d619645e6922300d20c8c18f822700de04a2068c2c5034e0672030c0d1025605c41bd804d08e201840f587d72446173c26e85ff25de0cb20b8c01f20164164026806124ee1f1c0a4d19f0352241c17c840d099a1372095d1810292400a068c0d102560dec0a4c1eb1ee101be20d840b00de10ec934861b0e8e31b41ad412b80a21d8c3ab8469018e46a48d384cd0342087a068c0510ec61f5c3b2882d003e4604801905122f6071432c8459063a089417284692309030600f8033025605248b49161228245bc28581150d0604948b180d10a861b5425080c10bf612ec8b6867922d504968009141075a04920a4c01f017602cc05b81c920b2417c7ed9051203a415433387d7105613c482981418a8603041a3905c825700cc2be8033132a0e5400f899d02560502050c3270eca1d8c1658c6b113e1fa4115822f0c2a065c91c86f30de222d4291926e813702848b840338066400400f865b075a026c8b387dd0349010602687630fae1f1c117828105f23cd416581e903c617540d3832507a500ce00f8033008205160e480b7016602ec828901d20aa15143298c4f0182414c25d833f20b901061ca81452006007c7fe899d0ec61f1c1ff9009033a3cd4020863f05864034773900e828b051400f899d0106128c38c85f30d0201342388763107e039423480c702e2074409681492332460c8d08359195616820e8cdf526a242720b8c04d0ec61f1c1cf91a28293020c25187190d02043c0b8812d029246620b8c0830946466c0a4c25706b104b62eb83ed0e5e1574224812d097100ce00f8033029202cc7ed41499ffa007c4ce9237202100ce00f80330392051616391468067007c01980b320ae417c0d48327072d00ce026800900661d8c3e38605028a241c17c812b235e00f48d8412b864e019e033866a80671814004804d0ec61f1c019812b07f2051600f817b028a415a095d17f120e0be48c292ef230500ce004804d02f604ac01983f9028b1d9444f91a50baa3c140cb412b8ec61f1c3b2889f105a45fc095814902e2223c8c38ef5241e2d0c10785250cd6051463541c9816640fa0cbc7630fd20c9c68182cb25e2065a019c009009a1d9444f883f003e05ec82a905320be356427383c50065065e33582c9058a089c14883d282e3007c24587630256052425f91868293191c8da412b8c8e46e2087c97b09c503ee05987630fd20c9c781806790a631aa019c04d0eae1ddc3b187e9064e340c978866b059631ac16482c5044e065c0f482a100664afc7574031806240f405a9144806302ec0599040803f00c423380670062016c0959161003e00c402d918701f6043c8a3827d002a424a07dc01f006203ec018805b2006007c8a3888f009a02e40219092825704ac00f80fb006104ae09584f5090a00c418a914882570eac01840dd80860372087c10f029249ea07dc1ff260a03ec0b840dd896a0afc98c8683052a04ac06e4171896a0afc2f740f58bea0eba06cc0550afd02e605b84e080cf0e740184043896a0afc450810101b900c601885eb0062493c0189305047200c4982857d006216e40188067036a07fc00a801702e2010c98c81a101ae04a426e83fb0651010e0ff81b502e2005405d86030496147c15f93190076035c06e83e90085019e01885eb006207cc03340738eae134c335406780ce084c0184067806216e400f80670032036480084f3211e4c6403980b9034245b416a929681b300642dc801f0176036498c8073034203d40f681c908fe141c1b9837e83934c640d08d1303a2427a06cc0bb003216e400f809f0c064c6403981a101b20ea423f850706fe010c0e484cb07ae48a4377849481b3012c80690111fc24b848074067803600c42dc801f0b4e02ec12e82bf24ae4c6403981f903420bc408d831906f604a420680dd01b2019c02782bb0946156441f823108fd0bc605d85b903fe05c41db83570672058c1a8813f0576131c28f8e5a84c71104221918284bb00c42dc801f00e61034079852a83e708040ebc05f262609a40c841d1817611a20e4c2cd242d06be0fc819104ba075a0a4c339029e0a5c6a64043859a4382018c0590062452c5b68042806305240184073857e4c6492b867f035d00c698c81a1057e)) (q (ReplayFast.packedGroup 6 0xf6059803d1ef63f1c7e18fcd001e05f201ec03d01ca00ca01ec00f00d100060398087042a02ac05980df000246440398087000202bc8a480730002021c05580b3017a3a948c98189007902f600e8084815701640009162810f0004094403d8002463a018d2fd0b8a4934092400180e600f40008031010a14aa018c00100e600f4295801d8bf21a0438c8dbb1d5a02f415e82b70366051c0924001810e01cc01e9301000200740188995010b17cc38c8dbb1d5a0854055862d056e09aa018c0b30d024c0400f84af0e32020c10a812d01be454a00ec00100e600f400e930101a2265200ec00100e600f49808995252a17e438c8083042a10b431684ad0c9211743804001810e00f403980010062007405580852342269c8cf40858b9e0212055c5f30e323ab410a842d0c5a06cc33d408580aa015c8cb91a71e1a3c44042401d81560154059823d05e6468c18e82eb003902ae05985f925fa015434085cf029a08f417982bd063a04941d3873511e21c0c28f8719003a46a2018c001010e00f403980ab006209c48d04031815603fc02a80b30b9e08f4138803081ff1c6427580fe81574bf40a682bd024a0e9c0e8400180aa021c0598073007a4c0400080ab022e1d8c0638fbb234201543b187c7055a483a08bc05500ae007c0058665133237ac7db8def010902f62fc80bc800302ac00080d18be61c6407f8ead042a05843164001815602cc10c801f001619940b980011f6e10fc11781ba815717e405580bd8e3236ec75682150c5a0adc33a81be815702cc11d8218810f01648b08073007a4c0402c914100e600f402b805900aa021c8b380ab1db63b7c8b5808522c902ae2fc930100b215f438c8215075a18c420a80aa810f01cc01e930101a100f6039803d010e02bc2954087807a06748c380b30ac6451a01ec073033a00f405780b3003e021c16182cd017a49ec14682751b2608040578ba104d206bc932807d063a04bc0aa827b003610c43f185bb23ca0f0425d812a817b005406b403d833a01cc01e80bd1d7645548a580b3035a14948a68ebf00a6454c2e784410dee19fc8a78b2d080e130425e8ead042a128c25388251052068496691e523b248f416482c5078e066c19083e50452140201ec19d00e602f434180b3132a3ab410a81a101be0ee48a9803d22a102f608b819d016608b41698015017906b626382bb0c39045e0ce80b300a606b40058219022e45320d6cfbf0ac63eaa06ccfbf1f1e03647d5419d835a01cc0ce8059015e15f20cec05900e645bc8a0805501a24594292857d1d5a06841d6819b0882178a068c68300b245041d682870183110440e882d107a3b1c94f40ab88820672039c0ab22f6078c05980ab003e034402c900322fe013c060807306e1078e05581ad80b24582089c5c3249a0502055c1130156016402285b90251044e02c9163015702ac08980590b7201120cec1ad131e0ef2089c0ab0b72016400f8113000e45040ce821883a3151423a40ab83a201640e48045016602ac0f4837b009e078c8d3843f02a2181c0fb91aa83c702cc0278765105a13c2055c059008a02cc00f80ab23d2402c02787630f8e1fa40f140ab80b2011405981e906f6013c0be841b0eca1d8c2e7882d0f8e1fa420282790a3e468c05591a483d3003c1bd41d1839207448cb801f23d2402c02c80450d0602cc02787630fd21f1c0f183eb234d078e9758279235107461bc81c9009e106c00780b30956016402284dd001e02cc02785fd25d6156420641c980b215f20e2c059008906ae8d3919f08c63ee2039c20310a201ca0d3c5e722c101ce95781a100e506961979196833b005408a41979f9633cc7e440ff8be603fa0bbc059021505160598460806300c48d44037806e05120b8c1711f6505ce0058fb882e3002c829416b867a392c6b6828482930cf409e402da58e00b43554001803e000433241459b3e3ab410a85f502d64b720a0c3b70b862082095c3cb086626d41318fb2824b0edc2e288208217011400f810b0227113c800410b808a007c285821881a3400c0079050808b011400f80c123d63ff2060c007002a011400f8395207e3ff484380b3059a133a000c001061902e600192cd03c20902036c017000d011600380170226007c0368145008a02e480690090432000406080d1200d030680680c71e720c7470c8e15010a40142ff8eeb227a151c23b85830b9e403c8058e470e62117a042c0c71056206c63d810b087e0d2c8eb846d080e0f9c2608521010902e610c801f001e416c0608f3905a2415418e883f07b638ec041851f07bd011600f806d028a17e405c8219000201140959006808b01b400f8145022608647ed81251fc20b3426480448173013403685f9003e051410c800f01724154095cdf5047a195205cc01f022601b40a28125203a05cc05c84c924520c741ed92b70929049600a80068227007c0368145003e4144801800f0431034632982712009030600f905b0ca609c4829406f8166158a036c06d003e01bc05980b70012414482f901d20a60c9c1168347083e139482e406f803e158c8f1821880db007c03680030ac6478a036c01f0432018605d8bd6800f001c7d880071f56001c03040698b9e3df2030c01f133a007c7c3804181660862019c5cf1f2500c667991a6801302dc05980bb207e415482f81412039) (q (ReplayFast.packedGroup 6 0x40ec12c82bf24ae44c46dd81e10a4a3fdc093883b00061a7c88f40bfa2563a5474c84a3094a129c04187c122620b643f385250bda108200ec5d701061c643808259003a192408781528173176489140878bb2448c05491270bae171c043912f222e0c6c05c91290b9e1f3c982912a817302e43b2804b018d02e681d80a7001e02fc7fb40878b92021c88f82a9222d021e05491270bae171c8979129222e449426380b91fee013c3348087031e0d241bb913110320d0c27f40c79fee02e692887ce8153449c05d911f224e02d481d91290f9a0abc05440ab868e002a054c5c9136102862088da1081d02762fb82090aaa017a046c5d12269021e84180151f4d01ce00090ca80170024037807302fe1744306800b0a3901ce01685df00df0004014403d829e06f42a184d6803f00f40a787bb00f602a400f406585660e2201ec03d054a047c4d4402d801200b400080290ba200cc1309195016a183482b402d805a01160008041888e00a201ec353029e093c1db82170a5900b600080290a22057406d817f0a3a00b48ce80b50c1a417a016c5d10d0a036c0169194806705fc28e402d888205a200fc21b1e960d7c144400b816a415a001c04d000635640ea8065077d002600080ce800f0e04000c001000e02fc01b8995001200b4005801f00b60c2c04e91a2803f0024016800b000200cc00f85ff0081007e0198009005a0534116828d003e0d1c18391c4803f0024016800b003e41ac03791ca80670024016800b0066468c1a391a4801300240058001000e00b401b801901ae0e2c2064009800200242ff802d007a00ce3298000801300b40008007017e00dc00f8033001202840464033806600b400085fb007900ce0008007005a02fc00f8009006602ac046403380660002020d17f232a0cbc8d1403d8016000400380370a5610342e781a4806717ec1b1400b8016005c0008007017e00dc00f80450a76007c0229057006602e402280868067007c0008007006e01140198001000e02fc329801f008a00f40398327008208bc00481c680e700040038037003e173c8364045818e0114000800b0192194c039816d045e45fc8ca84450722005484c40c9808a032405980d1064e3ce400092ef2341034602291a4819301cc022c045018f000400380bf006e2652022c02d0002011432980b980820004977800b000e00dc29585cf232e111400a85288157000400380370143173c79c8327235502362b191ae808b00b4020822f016600040038037038e0c9c099404180024bbc0008007006e1372005c001000e02fc00f800b008200dc019c03320d101060008007017e002c0008007006e007c073403d8002001c01b8059003e08fa005c001000e00dc016803d1f6e002c0208994807b0004003802d006e2654059803d00160a7a01ec001000e00dc046402d800e000401b81c8800f00b42dc803d00b201140034087803e0282034c701070e38ea02bd2fd0225001e003817700b24502003c06900b2001c000868300ad01a602c806902164502034c02d01ea0002016c02d003e04c2016c37b001e0004034802d039202cc043850f0819021e04f84dc80d3000401681c900b219fc2ed8fdd008900b6295808700020724034802d081a03cc11c4087800201a4036c60306c500b6295808700da0dec007800100d24bbc0e480b307fa46848ca8143002a3edc025802c810f01b41bd800100d24bbc0e480b30b9e465c0fa909b002a06aa036c00107ba01a60e281c880af005417d40018002015c00f905280af021c02d806d017202bc02b8001017a01a4055408780da02e40578057000202f4055808700d3007c81f905f00d24152043c01f000202ac05c806d017a02bc828801f010e40fa05cc0b90b7201b205cc1c50157007c00080a180b2411a044c33b0281021e341801f20be0c9c1ea80c080db000400f9059003e0004019406982f60f3442981268067173c82b4001800216e403640018066452400f80590002016c019814500d201b475681a1002e05c417f406d806604a2034c001007b0164036403380a600cc000801700d200f40578dbb1d5a02f414681a100e602cc7db800b0ec6344c3f4827b003242c4193908a80e701648b3406980020064019800100b605ec01e8057015e36ec75680bd051a068403480730016344c84b9087079a4282039c0b30002005c06c406980b2000400b805b003e0c0c3268fb10ec61f1c1d6920e807b00cc02c8001002e16e4003403380a600f40e48001002e00cc00c80690166002c3b187e900e649ec13a828d174238140d7407381661d8c02d80e505c6429c72b90ab0142031c8588859215901a602d8fc300d200647c8406981660b3410380e51f5a022405c857f045e065c7e64033807a072400080170066002c00c8068806700640598073040e00ca039c0b30b9e3e4c7d7857f05a63f4c11788591f9d00f6000801900a600f400080170392016c0398087001602cc23480e5215d021e0598fcb1ef63e442b68fc280e700f40e480b300e6002c0d485cf1a22344c16790b280e700f40008017039202cc02d828b00e6003c2e78f9301923f42039c0b31efe14147b9403d8002005c0e480530cfe0714247805b007a002c33f848f00b601a4039808701ca42aa043c00b016603947f18157216101ce07290a680d306a42e78d132135) (ReplayFast.packedGroup 6 0x27400585c1231100f601e80c901a745042e0914a8193002c77485c10faa040c9058276815f449404e800b083a088204ed14322b2455c0ec915a8133053c04c4077829e01dc2da855d0abe02666eb807b006a053c2594093802e12ca03bc05d005e006c02883a3074e086c03b833b0be64c3c1c986811b4d0176017801b00a20e8c1d3821b029e3a24215881f0a6214f403d88db08fa00d408083ba80a3006c00f814f00ba037c1af8345076601740a7801f0076006c0f080df063a0d7c1a280c701321054892805100f2147c47d85a90272165c049870108610266049814f00ba037c1af807b021612cc1db803501c9024e01d802f003e053c02e80df06be006c1a280c7063a07842d688fb0a3e074c37c8547224a014403c841500f6042c24480da80f3101452b8827222a388488d405d802a017403c8f2f01f226a203cc079057201740a78217076e093408581650c9e00bc014801b003e024c1dd855f00ea0f3a049c02f005216d403a8077803600ec00f807680f300bc4d4811b042e0e0203bc549079d017600c8015003600bc759802903c2007c0a7930f02720c741af83450a3e151c37d85330a7e031c892805300ee26a424f811b0776085c02e932280ef0ae4017801f261e0d7c00d8345018e053c09c8547224a147c18e8217076e099407b89e480eb0574421402f803600ec00f814f00ee01d403c807b04220f3c049898d005d024e2af85ad084a1522017c14f00ea01ec00d801f00ee01e410883cf0abe082c10a84310a7a193c0b7802f023a03644d4930f0d6a043203ac09300ea495a049c09900ee000400d803b003e1eec08581e104220f3c04980ad0b6a16b42a4802f0032112c8919117046644b203bc0770127053c4c64077805e01dc15381d680ef046c15a89a8805f053c15f931913520c5c949401b80ee094404980af1bae01dc00d803b029e3d4404e8209005e044a04ec0af1352053c0498dd71ea2006c15c87bb00ca039c04e8430812702bc4d4801b0076024c082833905720edc0fd852c815f006c01d80af01ea047c176809301a60412057c0af07a201dc00d814f00be1eec03280c901fd02be03b801b029e080405787bb00ca03d421880c98b6615945f34077819201dc4d4811703f6081415c83b6822f375c00a801b00be1eec032856501ff10c419984fa819301dc00d814f0236032419883b7021607ec1118065013a10c42af80f90271032607c930e80ef0ce414c401b829e180c00d879502723b442628e45070a10a42ca83bb049a059a00dc0770c0614f400d813502be34ec0ef8f551b3a0814790838f076e0324072c2b91351006e29e8603029e006c00a8455049a193a00dd30f0672180c39e80ff1d6e07ec1db80e500361ac40918101896e375a072d30f0672180c39e80ff1d6e07ec07240ffa61e0ce4301873d039e017c3dd825f066603961db82b90491035e06b917c807b449c2e0911e807700f401d40d981f2058c0db89a88193007c08d80f9261e0d7c06480d383f6056a064c35f24560d1201dc4b50075019602f84830f7500ee032814f1bae228408080d300760f4407a40658076053c10092650c2e02bc3dd88ef1e7d00ee3a98dd7062631fc00f814f007603d4092930f08020e9c456403b8076375c02d801b0202228202ec0f703960fdc23e87d70cc220ac06c8406807731fc00f875306ca0f3c29c8dd7029e005401a803b024201ec217805d074e4c6410d405d868a037a00fc065029e007c19e814901fe4c3c2c58e1f1d9e07ec1028f21071e0b741db401f80ba09bc00f91250016452200fc0c901ca053c2fa881f085601ec22a847d002e007c01480a10b921452064c0e504de045c064412581f2053c07a88ad251a0e9c902411780162792064c0e50191017602e80e50f9d044e2a488fa80bb01941fe80ff00b9042e0a7807b04ca1eea082c14f0f2a4c3c2c585490b6615742af8dd700f603e401a8be681ff053c465833d02924c3c2c585490aba157c6eb87530f760c4c15581fb02d60edc2e582971b910176137800b01ca017207ac03500bd039e2fe8d7903ba0cc411b40e5829e0abc0c989a9032a0c5c2e2833713560a0a06fc13d0a2e04da06dc62b0435036606c9133088644da06cc445088244e2030c0610a15035e2e0916081a302ec123406980d2015a064c8430051031e000815d005102fe025900080a30144029911881733d0416040a980964032010c0010041018e03190c2810f09bc005403986420a3c13d401d800243a40ae91868007000c00085d700e2176400e815d0ba2469401c914d068e00b201cc01d0006144c01c84470ba21764000829b0bae01c42e480f3015100e60ae85d1234a1764000829b0bae01c426385c90b8e021c1cc803901530aa48b340878ae600b200ec06f000744a42e7912b0f9e449c05c85d7225e131c04380a90b92171c00183671fee013405f851f003a10e42298c61001e40ec15f829505f902fe02691290b9e44ac3e7912f098e125441d88371072003c8f288810fa640ec5d8825924ae179489881e10d6e072c16183271382447a00ec51f0825000e05c9125003a10ec21e8002803b449489485cf22561f3c2eb912f017202a4893802b020a147c00e91308007175c89380a9010e02e489784c70f9e44a42e7912b224a000c02a81c3017e11047b4400380aa)))) (q (q (ReplayFast.packedGroup 6 0x47646898d1124ce0b0c99f916c80d300e40348315008901a603285d10026415a032c06f0059014634882a8808b01b4022403986fa00b400080f0804300e42a08020807300b400e80010082008401c802d02ba17448d2805f016a004c94d403980720022024c23504aa3b1c1fa4039803a008402285130042174401c917f0042017c059801308b50116022802c807300b400085e1003a017c010803922d60074031825b231d00e600b802d0072018c12d8fb3086a1e348c84039805a02d4009815d22c64a6c8b74021805a0004195401d805a000400e832a80130024016401d80be018c0bc8069003a008402d802d07fa09fc030900100960bd48b3402180c6007421a805f016600b4031801d00b6004c0bc80212336401c287919880430a4c05980210fc61fa48ec803901664af416f900c80730b7c807402180022f84038401d80d2018c02f801d004201448b0801302f200b48c2847320050086034805f004200e405a81090a3100e6034801d0042018c02f81790c0600e42ee86d48073004c301851922da0c6c05f87648043017c059801d0026018c01681790c0a008401c91ad0152124201cc0392022143c8d84039888a08d42e8808f201e4774025931b0fd221bc3ab82c9058a00e4320924503e2025200ec24500c605e400e8d3b00ca3b3a00ec06300d200b412286030042017c03585b50b5a16ec21182e91cce11f423c847b0c5e07840fe810906720edc371867f002600b400084b90d4a0a3400e831106261b4402484bb010201842e8818b232a45fc04887bc80d7180c14e80630c060284213867f0b5e01a40168245004201ac2d586e105d2117c19c84c50a3e01dc03d83b504863adc3148e0b264201e203dc02d000202e417389c700f33d5c368407786721b8418e867f005a000426d86d10586272417086a3076e1c344bc8225033e1f0c44d80610ba24854379917880d7018c213802d00020fbc25c806b0c52382c05c86a680d7018c0bc806b0a7a0d82035c59508a101a6122806302f2180c70f833d1b9201960fe8f4f03dd0146084805080c7001c016405fa0ae00b400085d109190176403800a80a3122c04d403da46e002a017c001224900b63e791290b72192a013c2691741008e02d9122803f0bbc00680a6803b1ad4011401b800200b48644019818e006c1e180190079006e00d801d0ca6031c00f911e803b1b9c013801d2245009e013802f25f200f400f8547227a48bc21c912722523fdc88b80bb009a16840348fa6807b006c88f402f8f9e009e000815d004e000c2de401f803e02f43e7401f8f9e4be40618ff7003e00ec017903b222e02cc0418e3b063a31ac0f085b7255a1204714403b801e40ea00fd1250f9e4be4061802f00760c140da801f1c7500ee00c92f911c6449c05d8765103a0ddc88b912f012e019c2cd912c805f449400c84410f9e4be4061851f0a8a00bc182912701d600d62648015210500be00c84410a3e101c4138545069e02ec893401f866a022200cc5f322460c042de91230032007c892803f04b242ea00fd1230bb200d200cc7cf22461764017805b010600d400f810f041a031400c867a806b44f42a381b8805f448c006922f224a00bc01f85bd0bb20214031402f8b1e448a00fc083255a495c087401b910617cc06588571486232c035868f0682007c38c8703071a006c01782a304ce03140878082805f18c431684811a91006e52185f306821a3c42b87190e060e3400d80e910ae290c18482170199006e42b8a430612085c066834110ae290c34785f30e32006c319401f868238ea00dc0e90d8e1c0a00cc5b50b7612e2006c01f0036003402f8065003200bc4d4803501ea4c3c20480ac805f00bc00c800d00ca1eec02f801b003e00f42af83bb0b164c3c20083a7007603d4056403b803e006401d800d00be00bc3dd803d061e01942af83bb0b12053c00d858b261e10044d58dd70d3a1b4429e84310d2e128c08683a7063a147c1469313002e02bc02e800300a10176201805181ae034c156841e805f127c017803d8032006c00f879506ba0f3a017c03b005e003400c87bb06ea10ac1c04019801a01943dd80190abe14fc1dd854702b210c200cc14f0272006401ac00d00ca1eec02f87531352127c2b280f50776059405683b525190066063802f00520064041884280331e5419d8335029e04e400680650f76017c2b282b9076e09b425b85b7077610c42ca913c801b006c00f8051074600343ca833b079d003602e802f0036053c0f0803b003e147c03b858b261e0c7401a8415001a010452b91472282452c088813a801b0034146814f003e00ec00d81e100ba147c03b858b261e0c7401a841500f2161429f85890b56005c00c8be709461a5c34e8175013a034a006c14f003e00ec00d802f03c2017428f80770b164c3c18e8035082a01441c1858700f216241d183a70436189c330853f0b560e943a989a90946003400b801925190036014803d002a01ec0069163229206048c4407b94ae0f8c8a0914b22aa03448a34079a24a014c03c403d807a295c8a5908722aa451c4e59150807b46248bd918f13aa425201ac05100ee162c987831d0b0a16242d6851f00ba006c0a789ab0076007c03d8093013200f44d480350965027600585c1233a02ac8cd403d8946078414680d50d3a0434368803d224a) (ReplayFast.packedGroup 6 0xec00e912d00060ec433f92570036078400a913109d232a200ec0050012000402c911f224e001c00e8011006a0d3200ec01700120014000912700b2447c05d8007013e44b418283c8800f002418e8327000e44c2009c02900020f62006c2b1269d00260178039002200f40118027001a008401885d1000a008c001800d005a002405d803102ba00748d2905700260bdc01f400d803e0014001800d001202ec011802d0062057400e80010ba20bdc8d280e1007f091c223401f801a008c0168009017600c40ae80010ba215048d2900901c2007c02081f5098500f601c8011007a008c0168001010200c401385d102961504010800d0736402201ec02325d6007201cc023005a0074000807e80630194011401d804600b40008029003a00260138009004500762b0801d001a00142e88253004600b42e8849100964022015cd590a4a314a00ec02b003a00be0028023005a0004243402b804e008c016800107e200a40c291ce803b008c0168001005200ac2b08023005a031c0008029004e00bc008801d002e00e401f85b0805f0014011802d000200a40138061005e00c4002802700c2008c01684910116014c84a8015007100c6011802d018e009c8b7824722c500be0028023005a0004014802700c2180c079831b0aee1d9432880be8057008c01680010052009c015801d002217448d180f3019d00ae0028023005a031c0138061005e00440159191048e46c2015c005004600b40008029004e0184263802b092a20fc3f5844122c615a4829402f804600b40008029002e00bc0188039804e008c016916320a61e347d940318786008c01680010052009c01f81a7208e068c23780ec805f009c8b6803f2321009e01180ef00c6008a00ec09f0039008e1cc90cb0002445a00fc04f02a1004600f8011011a42f200fc0010535006e2fc87ae800f006424b4005800a001c1ec4005800a016400f8039222e006c000800500721744022401b80724532002c00500b600c4008c0012245001600d8027002200a401b8001007203f400c9131000a445c7fb8327004649ca008c01b003200c4000802f2262004401c8001222e0ab416d86830ece0302018c0270051006e013805b0072006c88f402780721914013800b2281009e32285d10072453400c91a5000a05fc01e4023800a01343b180dd0075001601180b70166407406e8004804700140218005000202cc81d4005800a0df4078400580921f3c11680b3000a00c47c38047004600c400280b7001a3e6c7c7815d004e3de40f284b500ba34147de40478062001401c8faa806300c401480b30ad500c601886631142005428f854309763d8c0284031816e00e433188a1002a147c2a184bb1ec64222011c0390052445c059903b004600c41d59124806344c41938119083d001600287ce804700644214005800a00a4365815d0f861f4c03680230399009e0138005004607343e891d92262066c1d08fbe804f00048984023864e44c419382730166008c1d5905e8047000419380b320be017c87b800d0ee607948084011802201a406e8001004600bc01c805b223e445c891903b1fee44ac22080b30cdd00462588683002200c402383bb01ba00040118039002a00bc31d805300e644c462785450bf2041c09f8071063a120401381e100d501ce02980010c7600e488f911701f640ea038c05b00220054017800109621a0c0188047077600e46fa80711abe06440138909037e105423b83a70cc21b3c62784bb12c6448a038c011005e000406e8053002a18ec011803903c2082c038870703a244c488f9117064e01aa038c20b03c20044017800101ba014c00a863b00d21a0c0118039031a06fc18c926d189e1514083813f063a01ae88f9117207602cc635402780fa0654013819080d312c434180110062011c1dd85f10ce601a410a84d880d300bc06e80010046016c88f9123207618840598069097636ca034c02f00021a0c250851f00b6448c01c9117088206c2018c4df0a721282011c0590045004600880590022008e035801f810e1f3a008c0110002447c008806900d6007c06e800100e2420c011863b0c424bf401883a708820744898832700e602948958ea5225d01ce000846a804700041ec8ea50032187a00fc00100450046034806b007200a40398013003e01bc0ae81870022003482f4073805201c402a806f00e63a943e784910ac101ce03a80550382482c03985d3213646ac1668d0280e744c40f3912a80e301c403980dd00ee02dc83a4077801642e2039c073016e0452039d01d0166423a038c575016e01be005911e80d701ac024c04900db00e41cc406b800200e488b4069805e010202fd0eb02ba464a028d125001602dc84a4049807201cc85b4045a176021c865403980be1a4405185af055200e4016806502ba01142e980510eba469c2b780490af5017e0228039062a01942b586830012011401c806500261532028c0510b020192028c03900ca011418a80510ba20662028c0510d1201a4036405180a2014c022405180d200b4022805b00d60da4028805f00de1d9440e916d22c22e5c8b5406f80de017e02880e300e202c40ed805e80e30194348851b00d21a44036c3f300890146028802d00d201ac1b4800880d70a34035806d00df02dc004406d8d223bba035c28d00d200b403287570306)) (q (ReplayFast.packedGroup 3 0x2400091271fee01340019125002a003402c911f002e02ec008805706de003c81d925703c23ba428487d70faa20ac914872d0032001400491251d2a449c898836b041e08746ac802b0dea106420b8024801f001400480011fee013489380bb001e019a006c0090002003200ac00900020054006c31d00360034037401b80120c9c00c9130802b00140048001060a3fdc026912700b2447c05d8066800f001400491270fa6209c44d81cb039a083c20386f50de6078420a863d0e1a4ba48964003800a00240008ff7009a449c02c911f0176001c001830500cd000e00280090002016488f8007224e02ec7fb804d00ce) (q (ReplayFast.packedGroup 1 0x22001c645000300240148013000201640374001800a000400180371b760a3489380bb003609ec3f2801900120014892805522620dac0034003800a) (ReplayFast.packedGroup 0 0x200142e891950012001c0008003017600ca003c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33198 : (runProg 6 (evenMask 217) (s33198,get4 s33198 0) p33198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h7 h34 h50 h66 h67 h71 h77 h83 h98 h116 h122
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u114 := (R u50 Z2522 50)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s33198 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R (R Z6982 u34 34) u98 98),(R u1 Z4 1)⟩,⟨Z1127,Z4966,Z1127,Z1127⟩,⟨(R Z1893 u33 33),Z5431,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2725 113),Z6024,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3852,Z7319,(R Z299 u66 66)⟩,⟨Z1284,Z5082,Z1284,Z1284⟩,⟨(R u112 Z2070 112),Z5542,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z6377 u116 116),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R u67 Z547 67),Z4776,Z7541,(R u67 Z547 67)⟩,⟨(R u32 Z1426 32),Z5212,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z5666,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3152,(R (R Z6542 u34 34) u98 98),Z3152,Z3152⟩⟩,⟨⟨(R u50 Z896 50),Z4877,(R (R Z7736 u34 34) u98 98),(R u50 Z896 50)⟩,⟨(R u96 Z1599 96),Z5349,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z5780,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3378,Z6750,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z153,Z3656,Z7186,Z153⟩,⟨Z1146,Z4983,Z1146,Z1146⟩,⟨(R Z1950 u34 34),Z5456,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2770,(R Z6080 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z359 7),Z3874,(R (R Z7361 u34 34) u98 98),(R u7 Z359 7)⟩,⟨(R Z1333 u58 58),Z5107,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5565,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z6416 u83 83),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z606,Z4798,(R (R Z7582 u83 83) u116 116),Z606⟩,⟨Z1473,Z5255,Z1473,Z1473⟩,⟨Z2300,Z5695,Z2300,Z2300⟩,⟨Z3208,(R (R Z6564 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z989,Z4915,(R (R (R Z7755 u34 34) u98 98) u116 116),Z989⟩,⟨(R u32 Z1642 32),Z5368,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),Z5825,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3434,(R Z6800 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3708,Z7231,Z184⟩,⟨(R Z1198 u71 71),Z5015,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u7 Z1990 7),Z5483,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6210 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4738,(R Z7494 u83 83),Z471⟩,⟨Z1354,Z5141,Z1354,Z1354⟩,⟨Z2200,Z5600,Z2200,Z2200⟩,⟨Z3034,(R (R Z6456 u34 34) u98 98),Z3034,Z3034⟩⟩,⟨⟨Z671,Z4818,(R (R Z7633 u34 34) u98 98),Z671⟩,⟨(R u77 Z1511 77),Z5302,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2338,Z5717,Z2338,Z2338⟩,⟨Z3262,Z6612,Z3262,Z3262⟩⟩,⟨⟨(R Z1041 u116 116),Z4931,(R Z7804 u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1658 96),Z5389,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z5857,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,Z6851,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z263,Z3782,Z7258,Z263⟩,⟨(R u96 Z1236 96),Z5061,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2029 u71 71),Z5521,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z2837,Z6286,Z2837,Z2837⟩⟩,⟨⟨(R Z511 u66 66),Z4757,(R Z7516 u116 116),(R Z511 u66 66)⟩,⟨Z1396,Z5179,Z1396,Z1396⟩,⟨Z2229,Z5627,Z2229,Z2229⟩,⟨(R u122 Z3081 122),(R (R Z6496 u34 34) u98 98),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R Z747 u13 13),Z4843,(R (R Z7688 u34 34) u98 98),(R Z747 u13 13)⟩,⟨(R u96 Z1548 96),Z5331,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),Z5749,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,(R Z6672 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z1095,Z4947,Z1095,Z1095⟩,⟨(R Z1812 u97 97),Z5409,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 Z2640 50),Z5973,(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3533,(R (R Z6922 u34 34) u98 98),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R (R (R Z6995 u34 34) u98 98) u116 116),(R u1 Z36 1)⟩,⟨Z1131,Z4970,Z1131,Z1131⟩,⟨Z1899,Z5435,Z1899,Z1899⟩,⟨(R u50 Z2746 50),Z6045,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u7 Z314 7),Z3857,Z7335,(R u7 Z314 7)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5088,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),Z5546,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),Z6388,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4780,(R Z7552 u116 116),Z557⟩,⟨(R u96 Z1440 96),Z5225,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z5671,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,(R (R (R Z6547 u34 34) u98 98) u116 116),Z3156,Z3156⟩⟩,⟨⟨(R u50 Z903 50),Z4897,(R (R Z7741 u34 34) u98 98),(R u50 Z903 50)⟩,⟨(R u96 Z1603 96),Z5355,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z5787,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z6755,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3666,Z7204,Z160⟩,⟨(R u7 Z1154 7),Z4993,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨Z1959,Z5464,Z1959,Z1959⟩,⟨Z2780,Z6094,Z2780,Z2780⟩⟩,⟨⟨Z391,Z3878,Z7381,Z391⟩,⟨Z1338,Z5114,Z1338,Z1338⟩,⟨(R Z2158 u34 34),Z5574,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6424 u83 83),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z614,Z4802,(R (R (R (R Z7591 u34 34) u83 83) u98 98) u116 116),Z614⟩,⟨(R Z1487 u13 13),Z5270,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨(R Z2319 u13 13),Z5701,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3234,Z6572,Z3234,Z3234⟩⟩,⟨⟨Z999,Z4919,(R (R Z7761 u34 34) u98 98),Z999⟩,⟨(R u96 Z1646 96),Z5373,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z5830,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,(R (R Z6812 u83 83) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3733,Z7239,(R Z193 u66 66)⟩,⟨(R u32 Z1203 32),Z5028,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z5493,Z2004,Z2004⟩,⟨Z2818,Z6250,Z2818,Z2818⟩⟩,⟨⟨Z475,Z4742,Z7501,Z475⟩,⟨Z1371,Z5156,Z1371,Z1371⟩,⟨Z2204,Z5609,Z2204,Z2204⟩,⟨Z3044,Z6466,Z3044,Z3044⟩⟩,⟨⟨(R Z694 u13 13),Z4825,(R (R Z7644 u34 34) u98 98),(R Z694 u13 13)⟩,⟨(R u32 Z1520 32),Z5314,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,Z5727,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6625,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4935,(R Z7835 u116 116),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5393,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),Z5863,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,(R Z6870 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z268,Z3821,(R Z7278 u116 116),Z268⟩,⟨(R u96 Z1244 96),Z5067,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z5525,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,(R Z6349 u83 83),Z2841,Z2841⟩⟩,⟨⟨Z519,Z4761,(R (R Z7522 u34 34) u98 98),Z519⟩,⟨(R Z1408 u83 83),Z5193,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2236,Z5637,Z2236,Z2236⟩,⟨Z3108,(R Z6512 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z777,Z4850,(R (R Z7692 u34 34) u98 98),Z777⟩,⟨(R u96 Z1559 96),Z5335,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),Z5764,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,Z6688,Z3331,Z3331⟩⟩,⟨⟨Z1103,Z4951,Z1103,Z1103⟩,⟨Z1828,Z5415,Z1828,Z1828⟩,⟨Z2645,Z5982,Z2645,Z2645⟩,⟨Z3560,(R (R Z6949 u34 34) u98 98),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3620,(R (R Z7000 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1138,Z4974,Z1138,Z1138⟩,⟨(R (R Z1922 u69 69) u97 97),Z5442,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2750,(R Z6052 u83 83),Z2750,Z2750⟩⟩,⟨⟨(R u7 (R Z321 u3 3) 7),Z3861,Z7346,(R u7 (R Z321 u3 3) 7)⟩,⟨Z1313,Z5093,Z1313,Z1313⟩,⟨(R (R Z2107 u33 33) u57 57),Z5552,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u113 Z2939 113),(R Z6404 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z567,Z4785,Z7560,Z567⟩,⟨(R u96 Z1450 96),Z5233,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z5681,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u58 58),(R (R Z6551 u34 34) u98 98),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4904,(R (R Z7746 u34 34) u98 98),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1607 96),Z5359,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),Z5801,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,(R Z6773 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3675,(R Z7209 u116 116),(R Z164 u3 3)⟩,⟨(R u7 Z1162 7),Z5001,(R u7 Z1162 7),(R u7 Z1162 7)⟩,⟨(R Z1971 u98 98),Z5472,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2785 u114 114),(R Z6182 u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R Z7387 u116 116),(R u1 Z408 1)⟩,⟨(R u122 Z1342 122),Z5120,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u122 Z2168 122),Z5585,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3009,(R Z6434 u83 83),Z3009,Z3009⟩⟩,⟨⟨(R u77 Z648 77),Z4806,(R (R (R Z7596 u34 34) u83 83) u98 98),(R u77 Z648 77)⟩,⟨(R u77 Z1500 77),Z5275,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u77 Z2330 77),Z5705,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3249,Z6584,Z3249,Z3249⟩⟩,⟨⟨Z1015,Z4923,(R (R Z7768 u34 34) u98 98),Z1015⟩,⟨(R u96 Z1650 96),Z5377,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z5834,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3456,(R (R Z6829 u34 34) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R (R Z7248 u34 34) u98 98),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u32 Z1215 32),Z5044,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2015,Z5507,Z2015,Z2015⟩,⟨Z2823,Z6262,Z2823,Z2823⟩⟩,⟨⟨Z497,Z4746,Z7505,Z497⟩,⟨Z1376,Z5160,Z1376,Z1376⟩,⟨Z2214,Z5616,Z2214,Z2214⟩,⟨Z3048,Z6474,Z3048,Z3048⟩⟩,⟨⟨(R u77 Z703 77),Z4830,(R (R Z7648 u34 34) u98 98),(R u77 Z703 77)⟩,⟨(R u32 Z1530 32),Z5319,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),Z5731,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6636,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1072,Z4939,Z1072,Z1072⟩,⟨(R u67 Z1798 67),Z5397,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z5870,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3519,Z6876,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z287,Z3825,Z7308,Z287⟩,⟨Z1255,Z5073,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z5531,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,(R (R Z6361 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z531,Z4767,(R (R Z7526 u34 34) u98 98),Z531⟩,⟨(R Z1412 u83 83),Z5197,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2240,Z5649,Z2240,Z2240⟩,⟨(R (R Z3127 u53 53) u57 57),Z6528,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4860,Z7698,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z5339,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨Z3339,Z6712,Z3339,Z3339⟩⟩,⟨⟨Z1116,Z4955,Z1116,Z1116⟩,⟨(R (R Z1865 u98 98) u116 116),Z5419,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u113 Z2708 113),(R (R Z5992 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3569,Z6958,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3647,Z7176,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1142,Z4979,Z1142,Z1142⟩,⟨Z1933,Z5447,Z1933,Z1933⟩,⟨Z2754,(R (R Z6063 u34 34) u98 98),Z2754,Z2754⟩⟩,⟨⟨Z353,Z3868,(R (R (R Z7356 u34 34) u98 98) u116 116),Z353⟩,⟨Z1328,Z5097,Z1328,Z1328⟩,⟨(R Z2130 u97 97),Z5561,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u122 Z2984 122),(R (R (R Z6411 u34 34) u83 83) u98 98),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z593,Z4791,(R Z7570 u83 83),Z593⟩,⟨(R u96 Z1457 96),Z5240,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z5686,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u122 Z3189 122),(R (R Z6555 u34 34) u98 98),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4908,(R (R Z7750 u34 34) u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1634 32),Z5364,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2460 48),Z5818,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3428,Z6795,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3701,Z7214,(R u67 Z174 67)⟩,⟨Z1189,Z5008,Z1189,Z1189⟩,⟨Z1977,Z5477,Z1977,Z1977⟩,⟨Z2796,(R (R Z6196 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z421 1),Z4734,(R Z7490 u83 83),(R u1 Z421 1)⟩,⟨(R u122 Z1349 122),Z5131,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R Z2184 u98 98),Z5592,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6448 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4813,(R Z7608 u83 83),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u77 Z1506 77),Z5292,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u77 Z2334 77),Z5711,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3258,Z6600,Z3258,Z3258⟩⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z4927,Z7781,(R (R Z1037 u83 83) u116 116)⟩,⟨(R u96 Z1654 96),Z5382,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),Z5842,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3465,(R (R Z6843 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z258,Z3761,(R (R Z7252 u34 34) u98 98),Z258⟩,⟨(R u32 Z1221 32),Z5056,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2025 u71 71),Z5513,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2833,(R Z6272 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4752,(R (R Z7512 u34 34) u98 98),(R (R Z506 u66 66) u73 73)⟩,⟨Z1383,Z5170,Z1383,Z1383⟩,⟨Z2223,Z5620,Z2223,Z2223⟩,⟨Z3052,Z6492,Z3052,Z3052⟩⟩,⟨⟨Z723,Z4837,Z7660,Z723⟩,⟨(R u32 Z1534 32),Z5326,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),Z5741,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R Z6656 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z1090 u81 81),Z4943,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1808,Z5404,Z1808,Z1808⟩,⟨(R u113 Z2613 113),Z5946,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3525,Z6906,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3829,Z7313,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5078,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z5537,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2890,Z6365,Z2890,Z2890⟩⟩,⟨⟨(R u67 Z543 67),Z4771,Z7531,(R u67 Z543 67)⟩,⟨(R u32 Z1419 32),Z5201,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z5661,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3141,(R (R Z6535 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4868,(R Z7722 u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5344,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),Z5776,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3357,(R (R Z6721 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z1122,Z4959,Z1122,Z1122⟩,⟨(R Z1869 u116 116),Z5423,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2718 113),(R Z6005 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3589,(R Z6963 u83 83),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R (R Z6992 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z1128,Z4967,Z1128,Z1128⟩,⟨(R (R Z1894 u33 33) u53 53),Z5432,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2726 113),Z6034,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u7 Z308 7),Z3854,(R (R (R Z7322 u34 34) u83 83) u98 98),(R u7 Z308 7)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5083,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z5543,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z6380 u116 116),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z548,Z4777,Z7542,Z548⟩,⟨(R u32 Z1430 32),Z5213,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z5667,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3153,(R (R Z6544 u34 34) u98 98),Z3153,Z3153⟩⟩,⟨⟨(R u50 Z898 50),Z4878,(R (R Z7737 u34 34) u98 98),(R u50 Z898 50)⟩,⟨(R u96 Z1600 96),Z5351,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),Z5784,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R Z6751 u83 83),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z154,Z3658,Z7187,Z154⟩,⟨Z1147,Z4984,Z1147,Z1147⟩,⟨Z1953,Z5457,Z1953,Z1953⟩,⟨Z2774,Z6081,Z2774,Z2774⟩⟩,⟨⟨(R u7 Z360 7),Z3875,Z7375,(R u7 Z360 7)⟩,⟨Z1335,Z5108,Z1335,Z1335⟩,⟨Z2136,Z5567,Z2136,Z2136⟩,⟨(R u122 (R Z2994 u114 114) 122),(R Z6418 u83 83),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z607,Z4799,(R (R (R Z7588 u34 34) u83 83) u98 98),Z607⟩,⟨Z1477,Z5256,Z1477,Z1477⟩,⟨Z2307,Z5696,Z2307,Z2307⟩,⟨Z3211,(R (R Z6568 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z992,Z4916,(R (R (R Z7757 u34 34) u98 98) u116 116),Z992⟩,⟨(R u96 Z1643 96),Z5369,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z5826,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3436,Z6801,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3710,(R Z7232 u116 116),Z185⟩,⟨(R (R Z1199 u71 71) u83 83),Z5018,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u7 Z1993 7),Z5487,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6242 u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z4739,(R Z7497 u83 83),Z472⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨Z2201,Z5601,Z2201,Z2201⟩,⟨Z3035,Z6458,Z3035,Z3035⟩⟩,⟨⟨Z688,Z4819,Z7635,Z688⟩,⟨(R u77 Z1512 77),Z5309,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2339 77),Z5718,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3264,Z6616,Z3264,Z3264⟩⟩,⟨⟨Z1042,Z4932,(R Z7818 u116 116),Z1042⟩,⟨Z1765,Z5390,Z1765,Z1765⟩,⟨(R u112 Z2485 112),Z5859,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,(R Z6863 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z265,Z3783,(R Z7259 u116 116),Z265⟩,⟨(R u96 Z1238 96),Z5063,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,Z5522,Z2030,Z2030⟩,⟨Z2838,Z6288,Z2838,Z2838⟩⟩,⟨⟨Z512,Z4758,Z7518,Z512⟩,⟨Z1399,Z5181,Z1399,Z1399⟩,⟨Z2230,Z5631,Z2230,Z2230⟩,⟨(R u122 Z3082 122),Z6500,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R u77 Z762 77),Z4846,(R (R Z7689 u34 34) u98 98),(R u77 Z762 77)⟩,⟨(R u96 Z1549 96),Z5332,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),Z5754,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,Z6676,Z3326,Z3326⟩⟩,⟨⟨Z1098,Z4948,Z1098,Z1098⟩,⟨Z1818,Z5412,Z1818,Z1818⟩,⟨(R u50 Z2641 50),Z5975,(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3555,(R Z6926 u116 116),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3617,(R (R Z6996 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z1133,Z4971,Z1133,Z1133⟩,⟨Z1911,Z5436,Z1911,Z1911⟩,⟨(R u50 Z2747 50),Z6046,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R Z7337 u116 116),(R u7 Z315 7)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5089,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2083,Z5547,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z6398,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u67 Z558 67),Z4781,(R Z7553 u116 116),(R u67 Z558 67)⟩,⟨(R u96 Z1444 96),Z5227,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z5673,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3157,(R (R (R Z6548 u34 34) u98 98) u116 116),Z3157,Z3157⟩⟩,⟨⟨(R Z904 u17 17),Z4900,(R (R (R Z7742 u34 34) u98 98) u116 116),(R Z904 u17 17)⟩,⟨(R u96 Z1604 96),Z5356,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),Z5788,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,(R Z6758 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z161,Z3668,(R (R Z7205 u34 34) u98 98),Z161⟩,⟨Z1159,Z4994,Z1159,Z1159⟩,⟨Z1960,Z5465,Z1960,Z1960⟩,⟨(R Z2781 u114 114),Z6170,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z403 u71 71),Z3880,(R Z7383 u116 116),(R Z403 u71 71)⟩,⟨Z1339,Z5117,Z1339,Z1339⟩,⟨(R (R Z2162 u34 34) u58 58),Z5576,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z2999,(R (R Z6425 u83 83) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z616,Z4803,(R (R (R Z7592 u34 34) u83 83) u98 98),Z616⟩,⟨(R Z1489 u13 13),Z5271,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2326,Z5702,Z2326,Z2326⟩,⟨Z3235,Z6576,Z3235,Z3235⟩⟩,⟨⟨Z1005,Z4920,(R (R Z7762 u34 34) u98 98),Z1005⟩,⟨(R u96 Z1647 96),Z5374,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z5831,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,(R (R Z6819 u34 34) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,Z7240,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u32 Z1206 32),Z5030,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2006,Z5498,Z2006,Z2006⟩,⟨Z2819,Z6252,Z2819,Z2819⟩⟩,⟨⟨Z478,Z4743,(R (R Z7502 u34 34) u98 98),Z478⟩,⟨Z1372,Z5157,Z1372,Z1372⟩,⟨Z2205,Z5610,Z2205,Z2205⟩,⟨Z3045,Z6468,Z3045,Z3045⟩⟩,⟨⟨(R Z695 u13 13),Z4826,(R (R Z7645 u34 34) u98 98),(R Z695 u13 13)⟩,⟨(R u32 Z1521 32),Z5315,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),Z5728,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6628,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4936,(R Z7842 u116 116),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5394,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2515 113),Z5864,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3510,(R Z6872 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z269,Z3822,(R Z7281 u116 116),Z269⟩,⟨(R u96 Z1245 96),Z5069,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z5526,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2861,(R Z6351 u83 83),Z2861,Z2861⟩⟩,⟨⟨Z522,Z4762,(R (R Z7523 u34 34) u98 98),Z522⟩,⟨Z1409,Z5194,Z1409,Z1409⟩,⟨Z2237,Z5638,Z2237,Z2237⟩,⟨Z3109,Z6516,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4851,(R (R Z7693 u34 34) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5336,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),Z5765,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z6696,Z3333,Z3333⟩⟩,⟨⟨Z1105,Z4952,Z1105,Z1105⟩,⟨(R Z1840 u34 34),Z5416,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2646,(R (R Z5989 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3561,Z6951,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3642,Z7009,(R u1 Z43 1)⟩,⟨Z1139,Z4975,Z1139,Z1139⟩,⟨(R (R Z1923 u69 69) u97 97),Z5444,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u50 Z2751 50),Z6054,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R u7 (R Z322 u3 3) 7),Z3862,(R (R Z7353 u34 34) u98 98),(R u7 (R Z322 u3 3) 7)⟩,⟨Z1315,Z5094,Z1315,Z1315⟩,⟨(R (R Z2108 u33 33) u57 57),Z5558,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u122 Z2973 122),(R Z6408 u83 83),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z588,Z4786,Z7562,Z588⟩,⟨(R u96 Z1451 96),Z5234,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z5683,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3181 u58 58),(R (R Z6552 u34 34) u98 98),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4905,(R (R Z7747 u34 34) u98 98),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1608 96),Z5360,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z5813,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,Z6774,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3677,Z7210,(R Z165 u3 3)⟩,⟨(R u7 Z1164 7),Z5002,(R u7 Z1164 7),(R u7 Z1164 7)⟩,⟨(R Z1972 u98 98),Z5473,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2786 u114 114),(R Z6184 u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7390,(R u1 Z414 1)⟩,⟨(R u122 Z1343 122),Z5122,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨Z2169,Z5588,Z2169,Z2169⟩,⟨Z3018,(R Z6436 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u77 Z654 77),Z4807,(R Z7597 u83 83),(R u77 Z654 77)⟩,⟨Z1501,Z5277,Z1501,Z1501⟩,⟨(R u77 Z2331 77),Z5706,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3250,Z6588,Z3250,Z3250⟩⟩,⟨⟨Z1027,Z4924,(R Z7770 u116 116),Z1027⟩,⟨(R u96 Z1651 96),Z5379,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z5836,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,(R (R Z6840 u34 34) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3758,(R (R Z7249 u34 34) u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u32 Z1216 32),Z5046,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,Z5508,Z2017,Z2017⟩,⟨Z2827,Z6266,Z2827,Z2827⟩⟩,⟨⟨Z498,Z4748,Z7508,Z498⟩,⟨Z1379,Z5164,Z1379,Z1379⟩,⟨Z2217,Z5617,Z2217,Z2217⟩,⟨Z3049,Z6478,Z3049,Z3049⟩⟩,⟨⟨(R u77 Z705 77),Z4831,(R (R Z7650 u34 34) u98 98),(R u77 Z705 77)⟩,⟨(R u32 Z1531 32),Z5320,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z5733,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6640,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1077,Z4940,Z1077,Z1077⟩,⟨Z1799,Z5398,Z1799,Z1799⟩,⟨(R u50 (R u49 Z2529 49) 50),Z5871,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3521,Z6877,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z288,Z3826,Z7309,Z288⟩,⟨Z1266,Z5074,Z1266,Z1266⟩,⟨(R u48 Z2048 48),Z5533,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2869,(R (R Z6362 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R Z533 u3 3),Z4768,(R (R Z7527 u34 34) u98 98),(R Z533 u3 3)⟩,⟨Z1413,Z5198,Z1413,Z1413⟩,⟨Z2241,Z5653,Z2241,Z2241⟩,⟨(R (R Z3130 u53 53) u57 57),Z6532,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4861,Z7705,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),Z5340,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z5771,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,Z6715,Z3341,Z3341⟩⟩,⟨⟨Z1117,Z4956,Z1117,Z1117⟩,⟨(R Z1866 u98 98),Z5420,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2712 113),Z5994,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3572,(R Z6959 u83 83),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u71 71) u83 83),Z3649,Z7177,(R (R (R u67 Z139 67) u71 71) u83 83)⟩,⟨Z1143,Z4980,Z1143,Z1143⟩,⟨Z1934,Z5448,Z1934,Z1934⟩,⟨(R Z2758 u53 53),(R (R Z6064 u34 34) u98 98),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R u7 Z354 7),Z3869,(R (R Z7357 u34 34) u98 98),(R u7 Z354 7)⟩,⟨(R Z1329 u58 58),Z5101,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5562,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u122 Z2985 122),(R (R (R Z6412 u34 34) u83 83) u98 98),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z594,Z4792,(R Z7571 u83 83),Z594⟩,⟨(R u96 Z1458 96),Z5248,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z5691,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u122 Z3191 122),(R (R Z6556 u34 34) u98 98),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4911,(R (R Z7752 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1635 32),Z5365,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2463 48),Z5822,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3430,(R (R Z6796 u34 34) u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3703,(R (R (R Z7217 u34 34) u83 83) u98 98),(R u67 Z175 67)⟩,⟨(R (R Z1195 u71 71) u83 83),Z5012,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1978,Z5480,Z1978,Z1978⟩,⟨Z2797,Z6200,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z426 1),Z4735,(R (R (R Z7491 u34 34) u83 83) u98 98),(R u1 Z426 1)⟩,⟨Z1350,Z5132,Z1350,Z1350⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨Z3030,(R (R Z6453 u34 34) u98 98),Z3030,Z3030⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4814,(R Z7616 u83 83),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u77 Z1508 77),Z5296,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2335,Z5712,Z2335,Z2335⟩,⟨Z3259,Z6603,Z3259,Z3259⟩⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z4928,(R Z7782 u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u96 Z1655 96),Z5383,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z5849,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3467,(R (R Z6844 u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z260,Z3762,(R (R Z7253 u34 34) u98 98),Z260⟩,⟨(R u96 Z1229 96),Z5057,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2026 u71 71),Z5514,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨Z2834,Z6276,Z2834,Z2834⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4754,Z7513,(R (R Z507 u66 66) u73 73)⟩,⟨Z1385,Z5171,Z1385,Z1385⟩,⟨Z2225,Z5624,Z2225,Z2225⟩,⟨(R Z3075 u58 58),(R (R Z6493 u34 34) u98 98),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z724,Z4839,Z7665,Z724⟩,⟨(R u32 Z1535 32),Z5327,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),Z5742,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R Z6658 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z4944,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u67 Z1809 67),Z5405,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2615 113),Z5954,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R (R Z6907 u34 34) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3830,(R Z7314 u116 116),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5079,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z5538,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2891 u116 116),Z6368,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z544,Z4773,(R Z7533 u116 116),Z544⟩,⟨(R u32 Z1420 32),Z5202,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z5662,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,(R (R Z6536 u34 34) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z883,Z4870,(R (R Z7733 u34 34) u98 98),Z883⟩,⟨(R u32 Z1579 32),Z5345,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),Z5777,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3372,(R Z6725 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z1124,Z4960,Z1124,Z1124⟩,⟨(R (R Z1870 u98 98) u116 116),Z5424,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2719 113),(R Z6008 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3591,Z6971,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R (R Z6993 u34 34) u98 98),(R u1 Z12 1)⟩,⟨Z1129,Z4968,Z1129,Z1129⟩,⟨(R (R Z1896 u33 33) u53 53),Z5433,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2734,Z6036,Z2734,Z2734⟩⟩,⟨⟨(R u7 Z309 7),Z3855,(R Z7325 u83 83),(R u7 Z309 7)⟩,⟨(R Z1302 u81 81),Z5085,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2073 112),Z5544,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R u113 Z2928 113) 122),Z6381,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R u67 Z555 67),Z4778,Z7544,(R u67 Z555 67)⟩,⟨(R u32 Z1431 32),Z5215,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z5668,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3154,(R (R (R Z6545 u34 34) u98 98) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R u50 Z899 50),Z4883,(R (R Z7739 u34 34) u98 98),(R u50 Z899 50)⟩,⟨(R u96 Z1601 96),Z5353,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z5785,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,Z6753,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3663,(R Z7202 u83 83),Z158⟩,⟨Z1148,Z4990,Z1148,Z1148⟩,⟨Z1954,Z5458,Z1954,Z1954⟩,⟨Z2775,Z6084,Z2775,Z2775⟩⟩,⟨⟨Z372,Z3876,Z7376,Z372⟩,⟨Z1336,Z5109,Z1336,Z1336⟩,⟨Z2140,Z5571,Z2140,Z2140⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z6420 u83 83),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z612,Z4800,(R (R (R Z7589 u34 34) u83 83) u98 98),Z612⟩,⟨Z1481,Z5258,Z1481,Z1481⟩,⟨Z2312,Z5699,Z2312,Z2312⟩,⟨Z3222,Z6569,Z3222,Z3222⟩⟩,⟨⟨Z993,Z4917,(R (R (R Z7758 u34 34) u98 98) u116 116),Z993⟩,⟨(R u96 Z1644 96),Z5370,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2469 48),Z5827,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3437,Z6805,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3716,Z7233,Z186⟩,⟨(R (R Z1200 u71 71) u83 83),Z5019,(R (R Z1200 u71 71) u83 83),(R (R Z1200 u71 71) u83 83)⟩,⟨(R u7 Z1996 7),Z5488,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2815,(R Z6244 u83 83),Z2815,Z2815⟩⟩,⟨⟨Z473,Z4740,(R Z7499 u83 83),Z473⟩,⟨Z1362,Z5150,Z1362,Z1362⟩,⟨Z2202,Z5603,Z2202,Z2202⟩,⟨Z3037,Z6460,Z3037,Z3037⟩⟩,⟨⟨(R Z692 u13 13),Z4820,Z7636,(R Z692 u13 13)⟩,⟨Z1514,Z5312,Z1514,Z1514⟩,⟨(R u77 Z2340 77),Z5724,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6622,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1044,Z4933,(R Z7822 u116 116),Z1044⟩,⟨Z1770,Z5391,Z1770,Z1770⟩,⟨(R u112 Z2487 112),Z5861,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3503,Z6864,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z266,Z3817,(R Z7272 u116 116),Z266⟩,⟨(R u96 Z1241 96),Z5065,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z5523,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2839,Z6290,Z2839,Z2839⟩⟩,⟨⟨Z513,Z4759,Z7520,Z513⟩,⟨Z1402,Z5182,Z1402,Z1402⟩,⟨Z2231,Z5632,Z2231,Z2231⟩,⟨(R Z3103 u116 116),Z6504,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 Z763 77),Z4847,(R (R Z7690 u34 34) u98 98),(R u77 Z763 77)⟩,⟨(R u96 Z1556 96),Z5333,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z5760,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3327,Z6684,Z3327,Z3327⟩⟩,⟨⟨Z1101,Z4949,Z1101,Z1101⟩,⟨Z1824,Z5413,Z1824,Z1824⟩,⟨(R u50 Z2642 50),(R Z5977 u83 83),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3557,(R Z6946 u83 83),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3618,(R (R Z6997 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z1134,Z4972,Z1134,Z1134⟩,⟨(R (R Z1919 u69 69) u97 97),Z5437,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2748,Z6048,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z316 7),Z3859,Z7338,(R u7 Z316 7)⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨Z2084,Z5548,Z2084,Z2084⟩,⟨(R u113 Z2936 113),Z6400,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z561 u73 73),Z4782,(R Z7555 u116 116),(R Z561 u73 73)⟩,⟨(R u96 Z1445 96),Z5229,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z5674,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R (R Z6549 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z920,Z4902,(R (R Z7743 u34 34) u98 98),Z920⟩,⟨(R u96 Z1605 96),Z5357,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z5795,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z6765,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3670,Z7207,(R Z162 u3 3)⟩,⟨(R u7 Z1160 7),Z4995,(R u7 Z1160 7),(R u7 Z1160 7)⟩,⟨Z1966,Z5466,Z1966,Z1966⟩,⟨(R Z2782 u114 114),Z6178,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z404 u71 71),Z3881,(R Z7384 u116 116),(R Z404 u71 71)⟩,⟨(R u122 Z1340 122),Z5118,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u122 Z2165 122),Z5581,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3005,(R (R Z6428 u83 83) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z617,Z4804,(R (R (R Z7593 u34 34) u83 83) u98 98),Z617⟩,⟨(R Z1490 u13 13),Z5272,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2327,Z5703,Z2327,Z2327⟩,⟨Z3236,(R Z6577 u116 116),Z3236,Z3236⟩⟩,⟨⟨Z1010,Z4921,(R (R Z7764 u34 34) u98 98),Z1010⟩,⟨(R u96 Z1648 96),Z5375,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),Z5832,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3454,(R Z6823 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,Z7241,(R u1 Z200 1)⟩,⟨(R u32 Z1210 32),Z5035,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z5502,Z2009,Z2009⟩,⟨Z2820,(R (R Z6254 u34 34) u98 98),Z2820,Z2820⟩⟩,⟨⟨Z479,Z4744,Z7503,Z479⟩,⟨Z1374,Z5158,Z1374,Z1374⟩,⟨Z2208,Z5611,Z2208,Z2208⟩,⟨Z3046,(R Z6470 u116 116),Z3046,Z3046⟩⟩,⟨⟨Z697,Z4828,(R (R (R Z7646 u34 34) u98 98) u116 116),Z697⟩,⟨(R u32 Z1522 32),Z5317,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),Z5729,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6629 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4937,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1796,Z5395,Z1796,Z1796⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5865,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3512,(R Z6873 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z270,Z3823,Z7286,Z270⟩,⟨(R u96 Z1247 96),Z5071,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z5529,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2864,(R Z6352 u83 83),Z2864,Z2864⟩⟩,⟨⟨Z524,Z4763,(R (R Z7524 u34 34) u98 98),Z524⟩,⟨(R Z1410 u83 83),Z5195,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2238,Z5642,Z2238,Z2238⟩,⟨Z3115,Z6518,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4852,(R (R Z7695 u34 34) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z5337,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),Z5766,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,Z6697,Z3335,Z3335⟩⟩,⟨⟨Z1112,Z4953,Z1112,Z1112⟩,⟨Z1843,Z5417,Z1843,Z1843⟩,⟨Z2647,(R (R Z5990 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3564,Z6952,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3644,Z7011,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1140,Z4976,Z1140,Z1140⟩,⟨Z1924,Z5445,Z1924,Z1924⟩,⟨(R u50 Z2752 50),(R (R Z6061 u34 34) u98 98),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R u7 (R Z323 u3 3) 7),Z3863,(R (R Z7354 u34 34) u98 98),(R u7 (R Z323 u3 3) 7)⟩,⟨Z1321,Z5095,Z1321,Z1321⟩,⟨(R (R Z2109 u33 33) u57 57),Z5559,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R u122 Z2976 122),(R (R (R Z6409 u34 34) u83 83) u98 98),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z590,Z4789,(R Z7567 u83 83),Z590⟩,⟨(R u96 Z1452 96),Z5237,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z5684,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3182,(R (R Z6553 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4906,(R (R (R Z7748 u34 34) u98 98) u116 116),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z5362,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),Z5815,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R Z6793 u83 83),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3688,Z7211,(R u67 Z172 67)⟩,⟨(R u7 Z1167 7),Z5004,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z1974,Z5474,Z1974,Z1974⟩,⟨Z2787,Z6186,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z415 1),Z3886,Z7391,(R u1 Z415 1)⟩,⟨Z1347,Z5126,Z1347,Z1347⟩,⟨(R u122 Z2172 122),Z5589,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6442 u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z660 77),Z4808,(R (R Z7599 u83 83) u116 116),(R u77 Z660 77)⟩,⟨(R u77 Z1502 77),Z5286,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2332,Z5707,Z2332,Z2332⟩,⟨Z3252,Z6596,Z3252,Z3252⟩⟩,⟨⟨Z1029,Z4925,Z7775,Z1029⟩,⟨(R u96 Z1652 96),Z5380,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z5837,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3462,(R (R Z6841 u34 34) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3759,(R (R Z7250 u34 34) u98 98),(R u1 Z213 1)⟩,⟨(R u32 Z1218 32),Z5053,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2020,Z5511,Z2020,Z2020⟩,⟨Z2830,Z6268,Z2830,Z2830⟩⟩,⟨⟨Z501,Z4750,Z7510,Z501⟩,⟨Z1380,Z5166,Z1380,Z1380⟩,⟨Z2218,Z5618,Z2218,Z2218⟩,⟨Z3050,Z6480,Z3050,Z3050⟩⟩,⟨⟨(R u77 Z706 77),Z4832,(R (R Z7651 u34 34) u98 98),(R u77 Z706 77)⟩,⟨(R u32 Z1532 32),Z5321,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z5737,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,Z6648,Z3317,Z3317⟩⟩,⟨⟨Z1083,Z4941,Z1083,Z1083⟩,⟨(R u67 Z1800 67),Z5402,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u58 58),Z5872,(R (R u50 (R Z2548 u34 34) 50) u58 58),(R (R u50 (R Z2548 u34 34) 50) u58 58)⟩,⟨Z3522,Z6903,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z289,Z3827,(R (R Z7310 u34 34) u98 98),Z289⟩,⟨(R Z1275 u17 17),Z5075,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2050 48),Z5534,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2870,(R (R Z6363 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R Z536 u3 3),Z4769,(R (R Z7529 u34 34) u98 98),(R Z536 u3 3)⟩,⟨(R u32 Z1414 32),Z5199,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,Z5657,Z2242,Z2242⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6533 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4862,(R Z7712 u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),Z5342,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),Z5773,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,Z6717,Z3351,Z3351⟩⟩,⟨⟨Z1119,Z4957,Z1119,Z1119⟩,⟨(R (R Z1867 u98 98) u116 116),Z5421,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2713 113),Z5996,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3575,(R Z6960 u83 83),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3651,(R (R Z7178 u34 34) u98 98),Z141⟩,⟨Z1144,Z4981,Z1144,Z1144⟩,⟨(R Z1945 u34 34),Z5453,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2762,Z6066,Z2762,Z2762⟩⟩,⟨⟨(R u7 Z356 7),Z3870,(R (R Z7358 u34 34) u98 98),(R u7 Z356 7)⟩,⟨(R Z1330 u58 58),Z5102,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5563,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u122 Z2988 122),(R Z6413 u83 83),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z595,Z4793,(R Z7573 u83 83),Z595⟩,⟨Z1466,Z5250,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z5692,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u122 Z3201 122),(R (R Z6561 u34 34) u98 98),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4912,(R (R Z7753 u34 34) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1637 32),Z5366,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2464 48),Z5823,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3432,Z6797,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3704,Z7227,(R u67 Z176 67)⟩,⟨(R Z1196 u83 83),Z5013,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z1988,Z5481,Z1988,Z1988⟩,⟨Z2807,Z6202,Z2807,Z2807⟩⟩,⟨⟨Z459,Z4736,(R Z7492 u83 83),Z459⟩,⟨(R u122 Z1351 122),Z5139,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2191,Z5598,Z2191,Z2191⟩,⟨Z3032,(R (R Z6454 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4816,(R (R Z7618 u83 83) u116 116),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u77 Z1509 77),Z5299,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u77 Z2336 77),Z5713,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3260,(R Z6606 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z4929,(R Z7783 u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u96 Z1656 96),Z5384,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z5855,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3495,(R (R Z6846 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z261,Z3763,(R (R Z7255 u34 34) u98 98),Z261⟩,⟨(R u96 Z1232 96),Z5058,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u71 71),Z5516,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2835,Z6278,Z2835,Z2835⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4755,Z7514,(R (R Z509 u66 66) u73 73)⟩,⟨Z1389,Z5172,Z1389,Z1389⟩,⟨Z2226,Z5625,Z2226,Z2226⟩,⟨Z3077,(R (R Z6494 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨(R u7 Z741 7),Z4840,(R Z7667 u116 116),(R u7 Z741 7)⟩,⟨(R u96 Z1546 96),Z5328,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z5743,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,(R Z6660 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z4945,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u67 Z1810 67),Z5407,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R (R Z2626 u83 83) u116 116),Z5956,(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,⟨Z3530,Z6915,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3831,Z7316,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5080,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5540,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u116 116),Z6373,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z545,Z4774,Z7539,Z545⟩,⟨(R u32 Z1424 32),Z5203,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),Z5664,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,(R (R Z6538 u34 34) u98 98),Z3150,Z3150⟩⟩,⟨⟨Z894,Z4871,(R (R Z7734 u34 34) u98 98),Z894⟩,⟨(R u32 Z1581 32),Z5346,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z5778,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3373,Z6726,Z3373,Z3373⟩⟩,⟨⟨Z1125,Z4961,Z1125,Z1125⟩,⟨Z1871,Z5425,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6014,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3594,(R (R Z6972 u34 34) u98 98),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z3615,(R (R Z6994 u34 34) u98 98),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1130,Z4969,Z1130,Z1130⟩,⟨(R (R Z1897 u33 33) u53 53),Z5434,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u50 Z2745 50),Z6040,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u7 Z310 7),Z3856,(R (R Z7333 u34 34) u98 98),(R u7 Z310 7)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5087,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),Z5545,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),Z6385,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u67 Z556 67),Z4779,Z7545,(R u67 Z556 67)⟩,⟨(R u32 Z1432 32),Z5223,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z5669,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3155,(R (R (R Z6546 u34 34) u98 98) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u50 Z902 50),Z4888,(R (R Z7740 u34 34) u98 98),(R u50 Z902 50)⟩,⟨(R u96 Z1602 96),Z5354,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),Z5786,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,(R (R Z6754 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3665,Z7203,Z159⟩,⟨Z1149,Z4992,Z1149,Z1149⟩,⟨Z1958,Z5459,Z1958,Z1958⟩,⟨Z2776,Z6085,Z2776,Z2776⟩⟩,⟨⟨Z379,Z3877,(R Z7377 u116 116),Z379⟩,⟨(R u122 Z1337 122),Z5113,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2143,Z5573,Z2143,Z2143⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z6422 u83 83),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z613,Z4801,(R (R (R Z7590 u34 34) u83 83) u98 98),Z613⟩,⟨Z1484,Z5269,Z1484,Z1484⟩,⟨(R Z2318 u13 13),Z5700,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3226,Z6570,Z3226,Z3226⟩⟩,⟨⟨Z997,Z4918,(R (R Z7759 u34 34) u98 98),Z997⟩,⟨(R u96 Z1645 96),Z5372,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z5828,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,(R (R (R Z6808 u34 34) u83 83) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3719,(R (R Z7238 u34 34) u98 98),Z187⟩,⟨Z1201,Z5020,Z1201,Z1201⟩,⟨Z1998,Z5489,Z1998,Z1998⟩,⟨Z2816,Z6248,Z2816,Z2816⟩⟩,⟨⟨Z474,Z4741,(R Z7500 u83 83),Z474⟩,⟨Z1363,Z5151,Z1363,Z1363⟩,⟨Z2203,Z5608,Z2203,Z2203⟩,⟨Z3043,Z6462,Z3043,Z3043⟩⟩,⟨⟨(R Z693 u13 13),Z4822,(R (R Z7643 u34 34) u98 98),(R Z693 u13 13)⟩,⟨Z1519,Z5313,Z1519,Z1519⟩,⟨(R u77 Z2341 77),Z5725,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6624,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4934,(R Z7833 u116 116),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5392,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z5862,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,(R Z6869 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z267,Z3820,Z7277,Z267⟩,⟨(R u96 Z1242 96),Z5066,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z5524,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z6292,Z2840,Z2840⟩⟩,⟨⟨Z518,Z4760,Z7521,Z518⟩,⟨(R Z1407 u83 83),Z5189,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2235,Z5633,Z2235,Z2235⟩,⟨Z3105,Z6508,Z3105,Z3105⟩⟩,⟨⟨(R Z775 u71 71),Z4848,(R (R (R Z7691 u34 34) u98 98) u116 116),(R Z775 u71 71)⟩,⟨(R u96 Z1557 96),Z5334,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z5762,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,Z6685,Z3328,Z3328⟩⟩,⟨⟨Z1102,Z4950,Z1102,Z1102⟩,⟨Z1826,Z5414,Z1826,Z1826⟩,⟨(R u50 Z2644 50),(R Z5978 u83 83),(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3559,Z6947,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3619,(R (R Z6999 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z1137,Z4973,Z1137,Z1137⟩,⟨(R (R Z1920 u69 69) u97 97),Z5438,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2749,(R Z6050 u83 83),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z320 7),Z3860,(R (R Z7343 u34 34) u98 98),(R u7 Z320 7)⟩,⟨Z1312,Z5092,Z1312,Z1312⟩,⟨(R (R Z2104 u33 33) u57 57),Z5550,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u113 Z2937 113),(R Z6402 u83 83),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z565,Z4784,(R Z7556 u116 116),Z565⟩,⟨(R u96 Z1446 96),Z5231,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z5679,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3168,(R (R Z6550 u34 34) u98 98),Z3168,Z3168⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4903,(R (R Z7744 u34 34) u98 98),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1606 96),Z5358,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),Z5797,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,(R (R Z6769 u34 34) u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3672,Z7208,(R Z163 u3 3)⟩,⟨Z1161,Z4996,Z1161,Z1161⟩,⟨Z1970,Z5467,Z1970,Z1970⟩,⟨(R Z2783 u114 114),Z6180,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z405,Z3882,(R Z7386 u116 116),Z405⟩,⟨Z1341,Z5119,Z1341,Z1341⟩,⟨Z2166,Z5583,Z2166,Z2166⟩,⟨Z3006,(R Z6432 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R u77 Z647 77),Z4805,(R (R (R Z7595 u34 34) u83 83) u98 98),(R u77 Z647 77)⟩,⟨(R u77 Z1498 77),Z5274,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u77 Z2328 77),Z5704,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3248,(R Z6580 u116 116),Z3248,Z3248⟩⟩,⟨⟨Z1014,Z4922,(R (R Z7765 u34 34) u98 98),Z1014⟩,⟨(R u96 Z1649 96),Z5376,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z5833,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3455,Z6824,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3741,Z7243,(R u1 Z201 1)⟩,⟨(R u32 Z1212 32),Z5041,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2014,Z5505,Z2014,Z2014⟩,⟨Z2822,Z6260,Z2822,Z2822⟩⟩,⟨⟨Z481,Z4745,Z7504,Z481⟩,⟨Z1375,Z5159,Z1375,Z1375⟩,⟨Z2209,Z5612,Z2209,Z2209⟩,⟨Z3047,(R Z6472 u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u77 Z702 77),Z4829,(R (R Z7647 u34 34) u98 98),(R u77 Z702 77)⟩,⟨(R u32 Z1523 32),Z5318,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z5730,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6632 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1070,Z4938,Z1070,Z1070⟩,⟨Z1797,Z5396,Z1797,Z1797⟩,⟨(R u50 (R u49 Z2523 49) 50),Z5869,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3515,Z6874,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z272,Z3824,(R Z7307 u83 83),Z272⟩,⟨Z1254,Z5072,Z1254,Z1254⟩,⟨(R u48 Z2045 48),Z5530,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,Z6353,Z2865,Z2865⟩⟩,⟨⟨Z525,Z4764,(R (R (R Z7525 u34 34) u98 98) u116 116),Z525⟩,⟨(R Z1411 u83 83),Z5196,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2239,Z5646,Z2239,Z2239⟩,⟨Z3121,Z6520,Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4854,(R (R Z7696 u34 34) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z5338,Z1572,Z1572⟩,⟨(R u112 Z2390 112),Z5767,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,Z6700,Z3337,Z3337⟩⟩,⟨⟨Z1114,Z4954,Z1114,Z1114⟩,⟨(R Z1844 u34 34),Z5418,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2648,(R (R Z5991 u34 34) u98 98),Z2648,Z2648⟩,⟨Z3566,Z6957,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3645,Z7174,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1141,Z4978,Z1141,Z1141⟩,⟨Z1928,Z5446,Z1928,Z1928⟩,⟨(R u50 Z2753 50),(R (R Z6062 u34 34) u98 98),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R u7 (R Z326 u3 3) 7),Z3866,(R (R Z7355 u34 34) u98 98),(R u7 (R Z326 u3 3) 7)⟩,⟨Z1324,Z5096,Z1324,Z1324⟩,⟨Z2110,Z5560,Z2110,Z2110⟩,⟨(R u122 Z2982 122),(R (R (R Z6410 u34 34) u83 83) u98 98),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z591,Z4790,(R (R (R Z7568 u34 34) u83 83) u98 98),Z591⟩,⟨(R u96 Z1456 96),Z5238,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z5685,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u58 58),(R (R Z6554 u34 34) u98 98),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z941,Z4907,(R (R Z7749 u34 34) u98 98),Z941⟩,⟨(R u32 Z1630 32),Z5363,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2437 112),Z5816,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,Z6794,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3699,Z7213,(R u67 Z173 67)⟩,⟨Z1178,Z5006,Z1178,Z1178⟩,⟨(R Z1976 u98 98),Z5476,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2795,(R (R Z6194 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z420 1),Z4733,(R Z7489 u83 83),(R u1 Z420 1)⟩,⟨(R u122 Z1348 122),Z5129,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 Z2178 122),Z5591,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6444 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4812,(R Z7601 u83 83),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u77 Z1504 77),Z5290,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2333,Z5710,Z2333,Z2333⟩,⟨Z3255,Z6597,Z3255,Z3255⟩⟩,⟨⟨(R Z1036 u83 83),Z4926,(R Z7776 u116 116),(R Z1036 u83 83)⟩,⟨(R u96 Z1653 96),Z5381,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),Z5841,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3463,(R (R (R Z6842 u34 34) u98 98) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z247,Z3760,(R (R (R Z7251 u34 34) u98 98) u116 116),Z247⟩,⟨(R u32 Z1219 32),Z5055,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2024,Z5512,Z2024,Z2024⟩,⟨Z2832,(R Z6269 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z504,Z4751,Z7511,Z504⟩,⟨Z1382,Z5167,Z1382,Z1382⟩,⟨Z2219,Z5619,Z2219,Z2219⟩,⟨Z3051,Z6488,Z3051,Z3051⟩⟩,⟨⟨Z715,Z4833,Z7652,Z715⟩,⟨(R u32 Z1533 32),Z5322,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),Z5738,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,Z6652,Z3319,Z3319⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4942,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u67 Z1801 67),Z5403,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2612 113),(R Z5930 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3524,Z6905,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z293,Z3828,Z7312,Z293⟩,⟨(R (R Z1276 u17 17) u57 57),Z5076,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z5535,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u116 116),(R (R Z6364 u34 34) u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R Z538 u3 3),Z4770,(R (R Z7530 u34 34) u98 98),(R Z538 u3 3)⟩,⟨(R u32 Z1418 32),Z5200,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),Z5658,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3135,(R (R Z6534 u34 34) u98 98),Z3135,Z3135⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4867,(R Z7718 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z5343,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),Z5775,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,Z6720,Z3352,Z3352⟩⟩,⟨⟨Z1121,Z4958,Z1121,Z1121⟩,⟨(R (R Z1868 u98 98) u116 116),Z5422,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2714 113),Z5998,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3578,(R (R (R Z6961 u34 34) u83 83) u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3654,Z7181,Z152⟩,⟨Z1145,Z4982,Z1145,Z1145⟩,⟨Z1948,Z5455,Z1948,Z1948⟩,⟨Z2768,Z6070,Z2768,Z2768⟩⟩,⟨⟨(R u7 Z357 7),Z3872,(R (R Z7360 u34 34) u98 98),(R u7 Z357 7)⟩,⟨(R Z1332 u58 58),Z5106,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5564,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u122 Z2991 122),(R Z6414 u83 83),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z605,Z4794,(R (R (R Z7578 u34 34) u83 83) u98 98),Z605⟩,⟨Z1471,Z5252,Z1471,Z1471⟩,⟨Z2295,Z5694,Z2295,Z2295⟩,⟨(R u122 Z3202 122),(R (R Z6562 u34 34) u98 98),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4913,(R (R (R Z7754 u34 34) u98 98) u116 116),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1639 32),Z5367,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2465 48),Z5824,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3433,Z6798,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3706,(R (R Z7228 u34 34) u98 98),(R u67 Z177 67)⟩,⟨(R (R Z1197 u71 71) u83 83),Z5014,(R (R Z1197 u71 71) u83 83),(R (R Z1197 u71 71) u83 83)⟩,⟨Z1989,Z5482,Z1989,Z1989⟩,⟨(R (R Z2809 u51 51) u53 53),Z6206,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z469,Z4737,(R Z7493 u83 83),Z469⟩,⟨(R u122 Z1353 122),Z5140,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2193,Z5599,Z2193,Z2193⟩,⟨Z3033,(R (R Z6455 u34 34) u98 98),Z3033,Z3033⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4817,(R Z7626 u83 83),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1510,Z5301,Z1510,Z1510⟩,⟨(R u77 Z2337 77),Z5714,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3261,(R Z6608 u116 116),Z3261,Z3261⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z4930,(R Z7803 u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u96 Z1657 96),Z5385,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),Z5856,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3498,(R (R Z6847 u34 34) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z262,Z3764,(R (R Z7256 u34 34) u98 98),Z262⟩,⟨(R u96 Z1235 96),Z5059,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u71 71),Z5520,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2836,Z6280,Z2836,Z2836⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4756,Z7515,(R (R Z510 u66 66) u73 73)⟩,⟨Z1390,Z5173,Z1390,Z1390⟩,⟨Z2228,Z5626,Z2228,Z2228⟩,⟨(R Z3078 u58 58),(R (R Z6495 u34 34) u98 98),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u7 Z742 7),Z4842,(R Z7674 u116 116),(R u7 Z742 7)⟩,⟨(R u96 Z1547 96),Z5330,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z5747,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R Z6668 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z4946,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u67 Z1811 67),Z5408,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u50 Z2639 50),Z5962,(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3531,Z6918,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3832,Z7318,(R (R Z298 u66 66) u69 69)⟩,⟨Z1281,Z5081,Z1281,Z1281⟩,⟨(R u112 Z2067 112),Z5541,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6376,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u67 Z546 67),Z4775,(R Z7540 u116 116),(R u67 Z546 67)⟩,⟨(R u32 Z1425 32),Z5205,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z5665,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3151,(R (R Z6540 u34 34) u98 98),Z3151,Z3151⟩⟩,⟨⟨Z895,Z4875,(R (R (R Z7735 u34 34) u98 98) u116 116),Z895⟩,⟨(R u32 Z1582 32),Z5347,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z5779,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,Z6729,Z3375,Z3375⟩⟩,⟨⟨Z1126,Z4965,Z1126,Z1126⟩,⟨Z1873,Z5430,Z1873,Z1873⟩,⟨(R u113 Z2724 113),Z6016,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3595,Z6974,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33198 ok33198)
