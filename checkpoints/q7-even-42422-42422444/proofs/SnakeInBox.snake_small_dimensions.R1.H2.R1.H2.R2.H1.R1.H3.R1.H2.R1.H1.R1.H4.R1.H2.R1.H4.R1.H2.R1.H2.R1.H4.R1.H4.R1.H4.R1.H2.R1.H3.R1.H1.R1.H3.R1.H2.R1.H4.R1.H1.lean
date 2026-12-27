import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s43790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 9003083075740035301450) (lf 57349)) (node (lf 1384489) (lf 8855148809891132719132) (lf 1384489) (lf 1384489)) (node (lf 14295867593) (lf 90170758889508) (lf 14295867593) (lf 14295867593)) (node (lf 1056863) (lf 7453232281387094294542) (lf 1056863) (lf 1056863))) (node (node (lf 909820592747806859) (lf 3522881) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941189349391) (lf 7379481342685233922078) (lf 26941189349391) (lf 26941189349391)) (node (lf 990906280989769868) (lf 5460866824533992112136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740367253550) (lf 891794097059708948) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674566190327676371080) (lf 3195259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11363464596172608667668) (lf 8043591159733843034158) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544200349672429731860) (lf 9002902895471056437256) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1684415537855774774) (lf 9076707901557701165092) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1946329101) (lf 8043483061248158040088) (lf 1946329101) (lf 1946329101)) (node (lf 16845856939) (lf 738678858970333196) (lf 16845856939) (lf 16845856939)) (node (lf 6376087627) (lf 747674510937079820) (lf 6376087627) (lf 6376087627)) (node (lf 1153060609606975676) (lf 9224263843047671382058) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 9224444009022999085138) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 8043564128240474112028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127007083520135) (lf 891806195512819754) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777825) (lf 9224281842053018107918) (lf 1777825) (lf 1777825))) (node (node (lf 95118293049483) (lf 3457357) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 9150404802561591132190) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 7305550239107557474312) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 9076743921558627172372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046451145187332) (lf 3506559) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 134702322458773) (lf 8043744282121173909550) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 74774039298056) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 1125990074984267812) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 104464343359630) (lf 9371657641756916432920) (lf 104464343359630) (lf 104464343359630)) (node (lf 16980091067) (lf 1125988426924900364) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051474) (lf 891789699281633292) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204310388927) (lf 1107978974741200938) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13745036271621) (lf 3162407) (lf 1108019656671527020) (lf 13745036271621)) (node (lf 129205167038635) (lf 8043681221830785957916) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399305) (lf 1126008769299300422) (lf 14027399305) (lf 14027399305)) (node (lf 16577781959) (lf 6125057704176870785044) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863553039) (lf 3375457) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 7896107270340352737310) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092016033906830) (lf 6125057697579801018376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 6272640672762163413028) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519273109) (lf 6862900443329807499280) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515577) (lf 9150566947541339553850) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 6051171644292049518604) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 891803992664358950) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2751766533) (lf 7600869289869380583448) (lf 2751766533) (lf 2751766533)) (node (lf 8523341871) (lf 1157515274120101908) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 1098955282677825548) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 945864780647383110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187370119) (lf 3457325) (lf 110511187370119) (lf 110511187370119)) (node (lf 90671650296583557193433100) (lf 6715371534432717832222) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053962173398221003) (lf 130852689133672) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1126030764498567338) (lf 747678909252026388) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7600842271574581174406) (lf 3482023) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282405011) (lf 9371909846634584522782) (lf 12282405011) (lf 12282405011)) (node (lf 50033618231379) (lf 8781397851398063046664) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 9002776810074652622884) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107194376) (lf 7896026197850478526480) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 738678858701897736) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 9076464693983683182604) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 1098969576328986662) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1324087980348203014) (lf 8855401009271242670104) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1056831) (lf 1125988427461771284) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 666610817424326670) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 9224444002425929318470) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3227925) (lf 9224480033421971603530) (lf 1204363)) (node (lf 57728185999399) (lf 6862945485923151052828) (lf 57728185999399) (lf 57728185999399)) (node (lf 1736908) (lf 1157562554194542628) (lf 1736908) (lf 1736908)) (node (lf 729121) (lf 7453250295785603809294) (lf 729121) (lf 729121))) (node (node (lf 42332338626565) (lf 3227975) (lf 42332338626565) (lf 42332338626565)) (node (lf 34637770743823) (lf 8043564129339985739806) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 7453115184498247565320) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735759) (lf 9224263830953043476500) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220755) (lf 3309947) (lf 1220755) (lf 1220755)) (node (lf 16443187381) (lf 8043618181331607306286) (lf 16443187381) (lf 16443187381)) (node (lf 14564368595) (lf 909801898499457032) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440055) (lf 8781596025174830497828) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 85837127663781805736230924) (lf 6641539518842936737816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 765700456734605324) (lf 4094124077) (lf 4094124077)) (node (lf 8255135827) (lf 7305676342096147333132) (lf 8255135827) (lf 8255135827)) (node (lf 2089087) (lf 8781559999676346351658) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3195163) (lf 134148204101736) (lf 319495)) (node (lf 828759099802173576) (lf 6863008536317934354460) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575865450695) (lf 93469293740074) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990887) (lf 9224317870850037137422) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3162451) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 7527109338470707314718) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491851) (lf 6051198663690790535176) (lf 131406606491851) (lf 131406606491851)) (node (lf 1974385) (lf 1098959680724336660) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 6715299469142098378768) (lf 117108257235091) (lf 117108257235091)) (node (lf 7986421815) (lf 7896107283534492270646) (lf 7986421815) (lf 7986421815)) (node (lf 6376054867) (lf 1125974681821446152) (lf 6376054867) (lf 6376054867)) (node (lf 113643749955258445950812216) (lf 9076897052742051069988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1318945) (lf 7600815246673852039192) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 747686058359308302) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 7748542315054057996300) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 1107978974741233706) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40133852209157) (lf 3309863) (lf 9224480053213180903534) (lf 40133852209157)) (node (lf 837765199746654346) (lf 8043735265026314502172) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033081294923) (lf 1071967772794011722) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121098345) (lf 7748371182666264117268) (lf 8121098345) (lf 8121098345))) (node (node (lf 9961448981879765196806) (lf 3490145) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7583703057) (lf 7896125284738862252062) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 7748371176069194350600) (lf 7583965201) (lf 7583965201)) (node (lf 2023667) (lf 747687705076613156) (lf 2023667) (lf 2023667))) (node (node (lf 3691192327) (lf 7895918111459421437968) (lf 3691192327) (lf 3691192327)) (node (lf 3825639449) (lf 9150666036628746534988) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 8781289767206029213708) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702429936633724986) (lf 9224263840848648126502) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 99517413531813) (lf 7896026202248525037592) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 1157518572655034388) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1098955282677858316) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 9224317901636362715206) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110512261243017) (lf 3506479) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059301) (lf 7822176178857304195102) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173398212746) (lf 135250735710312) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727060930637) (lf 9224119715764967358484) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854089) (lf 3228023) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308936851) (lf 9371927861033094037534) (lf 16308936851) (lf 16308936851)) (node (lf 185823505580115) (lf 7453250292487068925960) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 7748524313849688014884) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454292) (lf 7896134284241535614992) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4094124075) (lf 909815644542287880) (lf 4094124075) (lf 4094124075)) (node (lf 14564384921) (lf 7305649320498383061004) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 1098969576329019430) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100616656707719) (lf 6198817663272125448220) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564857) (lf 891802890870751265) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 6125057700878335901710) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 945866979670638666) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 2483101701) (lf 3211543) (lf 1108000964973756498) (lf 2483101701)) (node (lf 89464347826477860678565896) (lf 7600833263271384809500) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1468216364308684806) (lf 909818394999078950) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827025) (lf 8781415869095107444750) (lf 1827025) (lf 1827025))) (node (node (lf 42333143932933) (lf 3375433) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943850287122169894) (lf 7600869293167915466782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 8781280757807751200776) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 8781559987581718446100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944596496389) (lf 3441021) (lf 15944596496389) (lf 15944596496389)) (node (lf 12148056213) (lf 8043681231726390607918) (lf 12148056213) (lf 12148056213)) (node (lf 14295916693) (lf 9076707886164538376200) (lf 14295916693) (lf 14295916693)) (node (lf 140204310323415) (lf 90167202086948) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990879889489035404) (lf 7526983234382605828120) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094074909) (lf 1157540562351046668) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 765688909715030028) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 945849387216158762) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 1108016358136594536) (lf 11208302727)) (node (lf 1342104577880981547) (lf 7600896313666168111132) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1035945575865442438) (lf 1107978977626996778) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 958569) (lf 1107963581578412046) (lf 958569) (lf 958569))) (node (node (lf 918828891648401546) (lf 3293523) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131404458745999) (lf 8043618172535514284062) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 7453151213295266594824) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 1098959680724369428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 99516339658901) (lf 6346382602065745772560) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639143) (lf 9371909859828724056118) (lf 12416639143) (lf 12416639143)) (node (lf 7986733143) (lf 1125974681821478920) (lf 7986733143) (lf 7986733143)) (node (lf 1153058410315284664) (lf 7453250308979743342630) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270353) (lf 6641611576436974796824) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 945844441963970574) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 9224281840953506480140) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 9224480015829785559082) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40134926016521) (lf 3195179) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944579064422538) (lf 9371909845535072895004) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181425459019851) (lf 1126010968322555978) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129453998121) (lf 9002749779680795328532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431687) (lf 3211631) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686383) (lf 9150512888952648220702) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 9002749773083725561864) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 9076545771971115532324) (lf 2007157) (lf 2007157))) (node (node (lf 5838921759) (lf 7600815242275805528080) (lf 5838921759) (lf 5838921759)) (node (lf 8120639513) (lf 9298276037806919712880) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 139105067163835) (lf 8781559997477323096102) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 12080971941) (lf 7600896311467144855576) (lf 12080971941) (lf 12080971941)) (node (lf 12819292319) (lf 1157536164841340948) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 9076870017950147264524) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 1107994367903989830) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812294652502150) (lf 3359035) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915460010125) (lf 9297915704756752678942) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285802504204) (lf 137449758998636) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7315497005) (lf 765693307493105684) (lf 7315497005) (lf 7315497005))) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16308986003) (lf 8043618178033072422952) (lf 16308986003) (lf 16308986003)) (node (lf 1089990970954121427) (lf 8781415865796572561416) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135041812513849524) (lf 9002902910864219226148) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6107160605) (lf 9150566924451595370512) (lf 6107160605) (lf 6107160605)) (node (lf 8254873643) (lf 1071945231127920648) (lf 8254873643) (lf 8254873643)) (node (lf 16711885001) (lf 738667311950757900) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084797) (lf 9224443984833743274022) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 127005875364007) (lf 6715326497336932417564) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548473) (lf 909817293339967524) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 7748371179367729233934) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 1071967769371410506) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1105927) (lf 3326231) (lf 1108000964973789266) (lf 1105927)) (node (lf 97318121824393) (lf 9297933718055750565916) (lf 97318121824393) (lf 97318121824393)) (node (lf 127007486189767) (lf 1071947981584711718) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 9002902898769591320590) (lf 1810641) (lf 1810641))) (node (node (lf 9887797121270329483268) (lf 3293515) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221931) (lf 7600878300367170224158) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912858300615) (lf 5460875831733246869512) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407143362735) (lf 945837292588253204) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 8855364992568851546158) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 8781596009781667708936) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957968363734) (lf 1125990074984235044) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 253967) (lf 8043492068447412797464) (lf 253967) (lf 253967)) (node (lf 8389107741) (lf 1071945231396356108) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 9224137725765430362124) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889951) (lf 9224317886243199926314) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 1126035154961088616) (lf 13356032135)) (node (lf 163831125229611) (lf 8855274910680699322396) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027399367) (lf 108862456561734) (lf 14027399367) (lf 14027399367)) (node (lf 958501) (lf 9003083042754686468110) (lf 958501) (lf 958501))) (node (node (lf 17043571204103) (lf 3539285) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959783715651726) (lf 9371783745845017919518) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 8781316786604770230280) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731607728) (lf 9076870022348193775636) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 810733705035423890) (lf 8043483056850111528976) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16577454263) (lf 8043708259921224646714) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415315) (lf 9076897037348888281096) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 8781415882289246978086) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 7600842268271616311320) (lf 1319057) (lf 1319057)) (node (lf 4228309039) (lf 1098966829294845966) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 9076743917160580661260) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 8781560015069509140550) (lf 2105599) (lf 2105599)))) (node (node (node (lf 79791760605864921497911300) (lf 3326251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 9371927859933582409756) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221707) (lf 1071972170840522834) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 7305658332095684329492) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 3309935) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879653521) (lf 8043744273325080887326) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 7305658325498614562824) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 7748398213060121411620) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033116678) (lf 7600842263873569800208) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 16711622839) (lf 137449759055994) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 666609717644263436) (lf 8120901717) (lf 8120901717)) (node (lf 140204578791643) (lf 9076743931454231822374) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10846928735012546469894) (lf 7896134288639582126104) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114325151) (lf 88520619032596) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 7305577264003856629774) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 1107994367904022598) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624254603) (lf 3408193) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580123788) (lf 7527046288075924013086) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13758980237) (lf 1108019657409740916) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574799) (lf 9076563777573532024852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015049) (lf 3473785) (lf 97316511015049) (lf 97316511015049)) (node (lf 133053390684306) (lf 8855220876281263800364) (lf 133053390684306) (lf 133053390684306)) (node (lf 1089990970954113170) (lf 7748524298456525225992) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69827109511223) (lf 909817291662245924) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 155037179559964) (lf 6862891440528599253016) (lf 155037179559964) (lf 155037179559964)) (node (lf 138001394393259) (lf 725160913262510092) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869907) (lf 9224110704167666089996) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792886373586534460) (lf 7748524317148222898218) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1035927981531660455) (lf 7600770212876601507868) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1515681) (lf 945846090358997028) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 9002749776382260445198) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 1071967769371443274) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 17314136068) (lf 3522833) (lf 9076870052035007725642) (lf 17314136068)) (node (lf 22542605918217) (lf 9150296715071022415900) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228750536) (lf 141298250907684) (lf 14228750536) (lf 14228750536)) (node (lf 761945) (lf 747675610448707598) (lf 761945) (lf 761945))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 34637770743847) (lf 7527055295275178770462) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 6051162634893771505672) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 891794097328144404) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593222676) (lf 7600878309163263246382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 9076689871766028861448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672231) (lf 9224281854147646013476) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 4093878293) (lf 6198817661073102192664) (lf 4093878293) (lf 4093878293)) (node (lf 1126004373065261226) (lf 738667313360044044) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8255168603) (lf 747674511205515276) (lf 8255168603) (lf 8255168603)) (node (lf 9445872513900345000124) (lf 7748542331546732412970) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 122887) (lf 3490073) (lf 9224471030620763357266) (lf 122887)) (node (lf 828759099802173604) (lf 8855220867485170778140) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118211393151111) (lf 909820594022334506) (lf 118211393151111) (lf 118211393151111)) (node (lf 1712289) (lf 945833994053369870) (lf 1712289) (lf 1712289))) (node (node (lf 112710479093899) (lf 3490125) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 9297978755151535980574) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439695047) (lf 639585920856735752) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762365821102) (lf 9224317874148572020756) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981059645284720644) (lf 3539327) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 8043618184630142189620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 1071931485487693832) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372058511608756486326) (lf 9003083054849314373668) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 122056529404046) (lf 6420223625954293252120) (lf 122056529404046) (lf 122056529404046)) (node (lf 12685058221) (lf 725160913396727822) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051466) (lf 8781541968785162420236) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140203773386943) (lf 1125993373519118378) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 22541129293829) (lf 3211559) (lf 1126034055449444460) (lf 22541129293829)) (node (lf 102816082649227) (lf 8043699236229295472668) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270217) (lf 945866983227408458) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 6272631656766815633428) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 3408225) (lf 25840603750407) (lf 25840603750407)) (node (lf 3288702993) (lf 8043681222930297585694) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 6272631650169745866760) (lf 5436465229) (lf 5436465229)) (node (lf 2007283) (lf 7305658340891777351716) (lf 2007283) (lf 2007283))) (node (node (lf 2080579591) (lf 7379409277394614468624) (lf 2080579591) (lf 2080579591)) (node (lf 3825655861) (lf 9298140900131284402234) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 6272532573176966791180) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936701104218) (lf 891803992932794406) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 3020201989) (lf 8043591147639215128600) (lf 3020201989) (lf 3020201989)) (node (lf 8523341855) (lf 747686058761961492) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 1107962482066784268) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 8781596043866528170054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261111943) (lf 3506477) (lf 110512261111943) (lf 110512261111943)) (node (lf 90673421238059478307602444) (lf 6862945487022662680606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981897982156300426) (lf 141303216980072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8389533805) (lf 8781397857995132813332) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842271574514024582) (lf 3506545) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16308953269) (lf 8855419026968287068190) (lf 16308953269) (lf 16308953269)) (node (lf 1522266157846528083) (lf 9002758780282980319240) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028053) (lf 9076563786369625047076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715094446217) (lf 8043618164838932889616) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622825) (lf 747686057956655112) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9224038646573628030988) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 1107976775717945382) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 100617059377319) (lf 9150548914451132366872) (lf 100617059377319) (lf 100617059377319)) (node (lf 1056829) (lf 747687708901818404) (lf 1056829) (lf 1056829)) (node (lf 8523604047) (lf 8781316789903305113614) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 9076897071433748742214) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9799024774) (lf 3277077) (lf 115455969525842) (lf 9799024774)) (node (lf 57727112241161) (lf 8043537106642709839900) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 765703206922960934) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 7748398200965493506062) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 24740957921293) (lf 3260743) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810447) (lf 8855220868584682405918) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 7748263089678137262088) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 7748542319452104507412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 3342715) (lf 14161191059) (lf 14161191059)) (node (lf 12685058213) (lf 9297996778346138517550) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 909801898767892488) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 9002956954059747770404) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386137229) (lf 6715326495137909162008) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 891801246301208588) (lf 4094124061) (lf 4094124061)) (node (lf 8255135819) (lf 7453250294686092181516) (lf 8255135819) (lf 8255135819)) (node (lf 69827243729007) (lf 9002920928561263624234) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 581639) (lf 3244315) (lf 135247849947240) (lf 581639)) (node (lf 828759099802157192) (lf 7896026204447548293148) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 963883583378350214) (lf 93469293772842) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1990891) (lf 78072574181390) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3195219) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 7600896314765679738910) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 6124985639985762959368) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946281) (lf 1107966880113295380) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626131) (lf 7600743184681767469072) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 8043744286519220420662) (lf 4228309031) (lf 4228309031)) (node (lf 65426781003847) (lf 1071931485487726600) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 9224471005331995918372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270367) (lf 7895963151853741735960) (lf 270367) (lf 270367)) (node (lf 16980091053) (lf 765700456868823054) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 909804097522712588) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099197104318) (lf 1125993373519151146) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134925950981) (lf 3326247) (lf 40134925950981) (lf 40134925950981)) (node (lf 1053944579064430763) (lf 8043744272225569259548) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1486237360290627659) (lf 1098989370558283850) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7047028777) (lf 738671709728833556) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593097067841052678) (lf 3514795) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11879702701) (lf 8043699237328807100446) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 738665112659066888) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 747687705345048612) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675975) (lf 8043492064049366286352) (lf 5838675975) (lf 5838675975)) (node (lf 8120639541) (lf 8043744299713359953998) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 9224011624975863758860) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204713140459) (lf 7748542329347709157414) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 98967590600869) (lf 8855256894083166552088) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819325087) (lf 891801246838079508) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1107962482066817036) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 108858899759174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 756688309946753158) (lf 3522863) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 95119232770189) (lf 7895963155152276619294) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 137449758998632) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 7305676346494193844244) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 12550856851) (lf 7600842277067709333544) (lf 12550856851) (lf 12550856851)) (node (lf 185823505596499) (lf 7748398197666958622728) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982863572) (lf 891802893152731172) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 972878685320454280) (lf 8043708236831480463376) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8254890043) (lf 945844441561317384) (lf 8254890043) (lf 8254890043)) (node (lf 14564368585) (lf 7453223273088327909388) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 1107976775717978150) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 127005875314855) (lf 6346391615862070296604) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564849) (lf 891802896977936420) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 6272631653468280750094) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 8781596046065551425610) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1409392645) (lf 3227927) (lf 1126015363751673938) (lf 1409392645)) (node (lf 97318121824421) (lf 7895981168451274506268) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762355195910) (lf 945847192018108454) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105567) (lf 9002776797980024717326) (lf 2105567) (lf 2105567))) (node (node (lf 42334217805837) (lf 3195211) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 8043591150937750011934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330831) (lf 9002641686692668473352) (lf 61029271330831) (lf 61029271330831)) (node (lf 131407411798191) (lf 9002920916466635718676) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154597) (lf 7822347324439237607470) (lf 16443154597) (lf 16443154597)) (node (lf 16443449557) (lf 9224281838754483224584) (lf 16443449557) (lf 16443449557)) (node (lf 140204310323383) (lf 1071946878650482724) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 990895282853224596) (lf 7600770210677578252312) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8389107765) (lf 88520082128908) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 8781415867995595816972) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186097745982) (lf 945849387484594218) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 1126030756914511976) (lf 13355786375)) (node (lf 1342104577880981547) (lf 7822257242551085383708) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1646665) (lf 909835987185123398) (lf 1646665) (lf 1646665)) (node (lf 860197) (lf 1125977980356329486) (lf 860197) (lf 860197))) (node (node (lf 918828892453707914) (lf 3342675) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010555477762724118670) (lf 8855274911780210950174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 7748299118475156291592) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 1107966880113328148) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525703317) (lf 6420169578360718196752) (lf 117108525703317) (lf 117108525703317)) (node (lf 16577405111) (lf 9150666024534118629430) (lf 16577405111) (lf 16577405111)) (node (lf 7986667591) (lf 9003083039456151584776) (lf 7986667591) (lf 7986667591)) (node (lf 9445854497302812229816) (lf 7748398214159633039398) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 6715398552731947221016) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 88520216346638) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 945832894541742092) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 7748542346939895201862) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 8855419025868775440412) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 115459526295634) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 9076536755975767752724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 3244399) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 9298086841542593069086) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 9076536749378697986056) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 9224119724561060380708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252030385236410374) (lf 7895963147455695224848) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 12416639157) (lf 88520216551438) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 7305577262904345001996) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 9224281855247157641254) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12081004709) (lf 8043618169236979400728) (lf 12081004709) (lf 12081004709)) (node (lf 17114325175) (lf 945844442366623764) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 9224443970540092112908) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1126008766681907270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652559497) (lf 3211583) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 6936768500368374268044) (lf 6420241643651337650206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432139) (lf 1108016361022341230) (lf 14027432139) (lf 14027432139)) (node (lf 68726792233005) (lf 765693307761541140) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 3408249) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266796671122) (lf 7896107275837910876200) (lf 102266796671122) (lf 102266796671122)) (node (lf 981902380739747986) (lf 9002776794681489833992) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1135043461982617780) (lf 9076689887159191650340) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6107389981) (lf 9298140877041540218896) (lf 6107389981) (lf 6107389981)) (node (lf 11585104751533025091626) (lf 1098966828892192776) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564270233) (lf 8781388846397831544844) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366109) (lf 9076897053841562697766) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 127005338427527) (lf 6862900449926877265948) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548465) (lf 1157536165915082788) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 738668411193950222) (lf 14967038111) (lf 14967038111)) (node (lf 3293453) (lf 1098989367538286666) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1006706695) (lf 3375385) (lf 1126015363751706706) (lf 1006706695)) (node (lf 101716168335497) (lf 9371720694350722990108) (lf 101716168335497) (lf 101716168335497)) (node (lf 113812943986823) (lf 1098969579348983846) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 7748542316153569624078) (lf 1810593) (lf 1810593))) (node (node (lf 9887797121271134789636) (lf 3342667) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 97318524477583) (lf 7896026205547059920926) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 6051171642093026263048) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 945837292856688660) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 9150512897748741242926) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832803989) (lf 9002956938666584981512) (lf 14832803989) (lf 14832803989)) (node (lf 9372063017957968363702) (lf 1071946878650515492) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 516127) (lf 8855148807692109463576) (lf 516127) (lf 516127)) (node (lf 12685107381) (lf 1098966829160628236) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 7453376395475658784780) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889919) (lf 93465736970282) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 891803995215036551) (lf 3490077) (lf 1099009158747635820) (lf 891803995215036551)) (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 1071965573770756166) (lf 14564270279) (lf 14564270279)) (node (lf 16577847527) (lf 9076870019049658892302) (lf 16577847527) (lf 16577847527))) (node (node (lf 25839664226311) (lf 3359063) (lf 25839664226311) (lf 25839664226311)) (node (lf 8781505959783715618958) (lf 7527172388865490616350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 9002677715489687502856) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140753663295664) (lf 9224443974938138624020) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 954848893111279762) (lf 6198817656675055681552) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16577388711) (lf 8043735281518988918842) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 9224470989938833129480) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 9002776811174164250662) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1351717) (lf 7895990173451506008088) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 1107974028549603342) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 9224317869750525509644) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 9076707920249398837318) (lf 2105597) (lf 2105597)))) (node (node (node (lf 79791760605869319544422404) (lf 3375405) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 6346436652957855711262) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314800843) (lf 1108000967859552338) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 7453232284685629177876) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600770206283894702214) (lf 3342703) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 8855401012569777553438) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 7748380183268449107976) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 765702103586127908) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 8043564121643404345360) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 725156514947497992) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 666609717912698892) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791611) (lf 9224317884044176670758) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1324087980348211239) (lf 8043708241229526974488) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 9371806279240076607646) (lf 1071945231933227028) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 7453151216593801478158) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 1126008766681940038) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 7895981169550786134046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849485) (lf 1126034058066739316) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 9224137730163476873236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 3506553) (lf 114908697059465) (lf 114908697059465)) (node (lf 133053390700690) (lf 7527082324569524437036) (lf 133053390700690) (lf 133053390700690)) (node (lf 1744981) (lf 891787499989942280) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 909817291930681380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 155037179789340) (lf 7379400274593406222360) (lf 155037179789340) (lf 155037179789340)) (node (lf 12819325099) (lf 666609719321985036) (lf 12819325099) (lf 12819325099)) (node (lf 6241869899) (lf 6272640659568023879692) (lf 6241869899) (lf 6241869899)) (node (lf 139105067245789) (lf 891806191687614506) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1035923583082487942) (lf 7822131141761518780444) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 2105529) (lf 90170758856740) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 9076536752677232869390) (lf 778333) (lf 778333)) (node (lf 3293455) (lf 1098989367538319434) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 1138823) (lf 3178773) (lf 9224444004624952574026) (lf 1138823)) (node (lf 57727112241189) (lf 9297870667660967264284) (lf 57727112241189) (lf 57727112241189)) (node (lf 1671368) (lf 1107975679092113444) (lf 1671368) (lf 1671368)) (node (lf 1056861) (lf 747675610717143054) (lf 1056861) (lf 1056861))) (node (node (lf 15944059559941) (lf 3162439) (lf 15944059559941) (lf 15944059559941)) (node (lf 25841409253391) (lf 7600842271570151194654) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534087) (lf 6124949611188743929864) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740299874350) (lf 8781541973183208931348) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850312) (lf 3244411) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622757) (lf 7896026214343152943150) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262509879316) (lf 9224263824355973709832) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672215) (lf 945846088681275428) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 4093878285) (lf 6346391613663047041048) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 1157515273583230988) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 9002758782482003574796) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606779068) (lf 909820590197129258) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 9224480037820018114642) (lf 2617368583)) (node (lf 792726454291169416) (lf 6862999529118679597084) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127007486173319) (lf 1157536166317735978) (lf 127007486173319) (lf 127007486173319)) (node (lf 9445732885817342951584) (lf 945833994321805326) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552835723) (lf 3359055) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 9371765731446508404766) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717255) (lf 8781289765007005958152) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762097385646) (lf 81371109064724) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182981059645553156100) (lf 5829855753602429288464) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 5973401683) (lf 1098953083654569992) (lf 5973401683) (lf 5973401683)) (node (lf 2039929) (lf 9076870031144286797860) (lf 2039929) (lf 2039929))) (node (node (lf 122058542678175) (lf 6715371531134182948888) (lf 122058542678175) (lf 122058542678175)) (node (lf 12685058205) (lf 738678859104550926) (lf 12685058205) (lf 12685058205)) (node (lf 1126020867820241098) (lf 9076689873965052117004) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445881521099734106334) (lf 1071950177185398826) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40133315338245) (lf 3227943) (lf 1126035154961088620) (lf 40133315338245)) (node (lf 129205167055019) (lf 7896134290838605381660) (lf 129205167055019) (lf 129205167055019)) (node (lf 972891882211819656) (lf 111061479784522) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503777959) (lf 7305649324896429572116) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 3440993) (lf 43432789794823) (lf 43432789794823)) (node (lf 7583703085) (lf 9150485867354883948574) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 7305649318299359805448) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 7453232293481722200100) (lf 16846348531) (lf 16846348531))) (node (node (lf 3691241497) (lf 7526983229984559317008) (lf 3691241497) (lf 3691241497)) (node (lf 3825655849) (lf 9371927876426256826426) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 639588119879991308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936701104186) (lf 8781541983078813581350) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 3557072901) (lf 7379517368183718068248) (lf 3557072901) (lf 3557072901)) (node (lf 96114251522628260181950494) (lf 1157516373631746068) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853149) (lf 1125976880844701708) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 9002956972751445442630) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92919001391241) (lf 3359023) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292645) (lf 7379454321087469649950) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053955576194228362) (lf 134151224066152) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7584194637) (lf 9002758786880050085908) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 12550840467) (lf 9150566932148176764958) (lf 12550840467) (lf 12550840467)) (node (lf 1522266157846528083) (lf 9076545756577952743432) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 9224137738959569895460) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 828750302635262088) (lf 7600959357463881646096) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 765700456466169864) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 6125057699778824273932) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 1125991174495862822) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 96218610196615) (lf 9371909843336049639448) (lf 96218610196615) (lf 96218610196615)) (node (lf 96718788214909369626001440) (lf 765702107411333156) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 9002677718788222386190) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 9224480031222948347974) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 872488965) (lf 3293461) (lf 1071972167417921618) (lf 872488965)) (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 1157518573862993958) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 765690008958222350) (lf 1827037) (lf 1827037))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637770711055) (lf 6862999530218191224862) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271330887) (lf 630578721601978376) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507191861423) (lf 909808495569223700) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1728659) (lf 3391869) (lf 1728659) (lf 1728659)) (node (lf 12685058197) (lf 9371783754641110941742) (lf 12685058197) (lf 12685058197)) (node (lf 134705007206611) (lf 8781559980984648679432) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421719) (lf 9076743930354720194596) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121506572181645) (lf 6862900447727854010392) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107771) (lf 909815644810723340) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 7748398199865981878284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243728959) (lf 9076707904856236048426) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 4765048839) (lf 3277083) (lf 137447141638248) (lf 4765048839)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 1035941177416278150) (lf 1071950180607967274) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16242262246) (lf 1071934784022577166) (lf 16242262246) (lf 16242262246))) (node (node (lf 774704907479523466) (lf 3227987) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131404458746023) (lf 7822257243650597011486) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 6272559592575707807752) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 1125981278891212820) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670547) (lf 7895891089861657165840) (lf 117108525670547) (lf 117108525670547)) (node (lf 7986470967) (lf 8855401025763917086774) (lf 7986470967) (lf 7986470967)) (node (lf 5839151175) (lf 1098953083654602760) (lf 5839151175) (lf 5839151175)) (node (lf 113643749955257345633878072) (lf 9224480012531250675748) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270365) (lf 8043537104443686584344) (lf 270365) (lf 270365)) (node (lf 16980091037) (lf 891801246435426318) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 8781559983183671934988) (lf 6241869901) (lf 6241869901)) (node (lf 9445881518900173848766) (lf 9076870034442821681194) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981860438154) (lf 8855401011470265925660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181424653697099) (lf 1107996569813041226) (lf 181424653697099) (lf 181424653697099)) (node (lf 66528037642313) (lf 738671709997269012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593105863934074886) (lf 3539297) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879702697) (lf 7896134291938117009438) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 738665112927502344) (lf 14027448521) (lf 14027448521)) (node (lf 2056435) (lf 8781397866791225835556) (lf 2056435) (lf 2056435))) (node (node (lf 5838921753) (lf 6420223621556246741008) (lf 5838921753) (lf 5838921753)) (node (lf 3825541145) (lf 9150566962934502342742) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 6051198665889813790732) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140411) (lf 909818391173873702) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 98967590600869) (lf 9150404799263056248856) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325179) (lf 909815645347594260) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 1125976880844734476) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 1071965570348154950) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900803498022609030) (lf 3391797) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915460059277) (lf 8043537107742221467678) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 141303619682412) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 7453250299084138692628) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 3277175) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16308986039) (lf 7896026211044618059816) (lf 16308986039) (lf 16308986039)) (node (lf 120410953392339) (lf 765686710423339016) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863540) (lf 891802893421166628) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7969822190145161560200) (lf 9150512881256066826256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341803) (lf 88519813693448) (lf 4228341803) (lf 4228341803)) (node (lf 16711885013) (lf 7748371178268217606156) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 1125991174495895590) (lf 2072701) (lf 2072701))) (node (node (lf 127004935774343) (lf 6420178592157042720796) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564833) (lf 891802894830452772) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 7305649321597894688782) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 9224317903835385970762) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 2483134469) (lf 3277079) (lf 1071972167417954386) (lf 2483134469)) (node (lf 101716168335525) (lf 8043555121041219354652) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757849094) (lf 91270270484518) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1826977) (lf 891790798524825614) (lf 1826977) (lf 1826977))) (node (node (lf 9887652997286160605188) (lf 3244363) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318524510375) (lf 6863008537417445982238) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 9076428662987640897544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 9076707892761608142868) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154581) (lf 7896134300734210031662) (lf 16443154581) (lf 16443154581)) (node (lf 14564368533) (lf 945830695518486536) (lf 14564368533) (lf 14564368533)) (node (lf 140204310192311) (lf 1098968476817358884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990895282853224588) (lf 7822131139562495524888) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4094009373) (lf 76973061971980) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 9002776796880513089548) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711701987074490430) (lf 8781596028473365381162) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 1108019656671527016) (lf 11208351879)) (node (lf 163830319906859) (lf 7896044218846057807900) (lf 163830319906859) (lf 163830319906859)) (node (lf 57729259986953) (lf 945864784204152902) (lf 57729259986953) (lf 57729259986953)) (node (lf 958573) (lf 1071934784022609934) (lf 958573) (lf 958573))) (node (node (lf 918828892453732493) (lf 3391829) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8781505959783715651750) (lf 9150422816960100646942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491791) (lf 666607518621007880) (lf 131406606491791) (lf 131406606491791)) (node (lf 140753663541456) (lf 1125981278891245588) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 117110136316053) (lf 6862891436130552741904) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 8043681238323460374586) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 9076870015751124008968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315055288) (lf 765703203097755686) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1319069) (lf 6862972505321892069400) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 88520216379406) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 945832894810177548) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 909835983359918150) (lf 1056889) (lf 1056889)))) (node (node (node (lf 79790579942186610048679940) (lf 3260715) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 9150566931048665137180) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 141301337882706) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846282987) (lf 9224110708565712601108) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198697611) (lf 3260783) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686289) (lf 9371873817837565493278) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9224110701968642834440) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 7305676355290286866468) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047977422454790) (lf 6715398548333900709904) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 12416639145) (lf 88520619204628) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 7453151215494289850380) (lf 8120901719) (lf 8120901719)) (node (lf 140204578857179) (lf 945847188192903206) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1368103) (lf 7600959361861928157208) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 1157540562887917588) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 9224479999337111142412) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 1071965570348187718) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580123812) (lf 6862963501421172195358) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 1126030759531855982) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788193594314162220) (lf 8781415872393642328084) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 97316511015053) (lf 3424633) (lf 97316511015053) (lf 97316511015053)) (node (lf 133053390700724) (lf 9298140890235679752232) (lf 133053390700724) (lf 133053390700724)) (node (lf 1089988771796639890) (lf 9076563770976462258184) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023543) (lf 9224263839749136498724) (lf 2023543) (lf 2023543))) (node (node (lf 6107389983) (lf 5829873772398985314328) (lf 6107389983) (lf 6107389983)) (node (lf 12685107371) (lf 1107974028146950152) (lf 12685107371) (lf 12685107371)) (node (lf 16711884953) (lf 9002749775282748817420) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 9224471006431507546150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127005875298439) (lf 7379409283991684235292) (lf 127005875298439) (lf 127005875298439)) (node (lf 1548449) (lf 945846087204503585) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 738668411462385678) (lf 17114587343) (lf 17114587343)) (node (lf 3326221) (lf 1107996566927245386) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 73735) (lf 3408153) (lf 9003083080138081812562) (lf 73735)) (node (lf 97318121808009) (lf 6862972507520915324956) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023060679) (lf 1107976778603741222) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777873) (lf 909805197034340366) (lf 1777873) (lf 1777873))) (node (node (lf 95117487743115) (lf 3375437) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221927) (lf 8043600158137004769310) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 6124958618387998687240) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 8781596016378737475604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509573) (lf 3408255) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996881045) (lf 9298086850338686091310) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416725) (lf 9076743914961557405704) (lf 16443416725) (lf 16443416725)) (node (lf 9372063017957968232630) (lf 1098968476817391652) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 778271) (lf 9150296712871999160344) (lf 778271) (lf 778271)) (node (lf 12685107373) (lf 1157559254048997388) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 7748524300655548481548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578824415) (lf 1071950177185366058) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1122313) (lf 3178789) (lf 1108016358136594540) (lf 1122313)) (node (lf 96218878664843) (lf 9297996768450533867548) (lf 96218878664843) (lf 96218878664843)) (node (lf 13490512009) (lf 1098987171535028294) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 9224470993237368012814) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 3359067) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 7600959365160463040542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 9076464691784659927048) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 9224470996535902896148) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087250813074) (lf 6346391609265000529936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505322663) (lf 8043744288718243676218) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 9224479997138087886856) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 9224137740059081523238) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 24741763391493) (lf 8043564126041450856472) (lf 24741763391493) (lf 24741763391493)) (node (lf 8523341879) (lf 1125988427059118094) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 76973062553612) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 9224281872839343685702) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92918464454791) (lf 3391789) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 6420223629252828135454) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416439435) (lf 1126015366369067090) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 7748380189865518874644) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 9150548917749667250206) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 747672311913824264) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 765702103854563364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677893641) (lf 8855220860888101011472) (lf 1677893641) (lf 1677893641)) (node (lf 12416622745) (lf 725157614459142152) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 8781316788803793485836) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 91266713714726) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1324083581899038726) (lf 9371873814539030609944) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 516153) (lf 1098966829697499156) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 7748299121773691174926) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 9003083073541012045894) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580074636) (lf 8043555122140730982430) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432077) (lf 1126035157578367094) (lf 14027432077) (lf 14027432077)) (node (lf 69826438094895) (lf 7453376399873705295892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316510998665) (lf 3539321) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 8043618180232095678508) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 891787500258377736) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537923154006) (lf 8781559996377811468324) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 155037179789342) (lf 7600761203478323494936) (lf 155037179789342) (lf 155037179789342)) (node (lf 16845889723) (lf 1157506477490077708) (lf 16845889723) (lf 16845889723)) (node (lf 8255152219) (lf 7305658327697637818380) (lf 8255152219) (lf 8255152219)) (node (lf 139105067245757) (lf 891806191956049962) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1035927981128999046) (lf 7895918118056491204636) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1450145) (lf 141298250874916) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 9224110705267177717774) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 1107996566927278154) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1204359) (lf 3195157) (lf 9224471026222716846154) (lf 1204359)) (node (lf 57727649128487) (lf 9371657643955939688476) (lf 57727649128487) (lf 57727649128487)) (node (lf 1736904) (lf 1125990077601628196) (lf 1736904) (lf 1736904)) (node (lf 1056857) (lf 9002758783581515202574) (lf 1056857) (lf 1056857))) (node (node (lf 24740152582149) (lf 3211591) (lf 24740152582149) (lf 24740152582149)) (node (lf 61026049810471) (lf 7895990176750040891422) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 6272523563778688778248) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735783) (lf 9076689878363098628116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252833928) (lf 3277179) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622741) (lf 9371765740242601426990) (lf 12416622741) (lf 12416622741)) (node (lf 12544308438262711230484) (lf 7748542312855034740744) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204444672183) (lf 945846088949710884) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6241361933) (lf 6420178589958019465240) (lf 6241361933) (lf 6241361933)) (node (lf 4094124085) (lf 747686058225090572) (lf 4094124085) (lf 4094124085)) (node (lf 6107586635) (lf 9224119711366920847372) (lf 6107586635) (lf 6107586635)) (node (lf 1153060609204125884) (lf 909820590465564714) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4764852231) (lf 3162395) (lf 130849266565224) (lf 4764852231)) (node (lf 828755251310133384) (lf 8043591149838238384156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023044231) (lf 945849391041364010) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 8781596013080202592270) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3457359) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458746027) (lf 7379535385880762466334) (lf 131404458746027) (lf 131404458746027)) (node (lf 113813078204559) (lf 9002650693891923230728) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372022478413690945710) (lf 1071938082557460500) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190675) (lf 6420151563962208682000) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655847) (lf 8043618185729653817398) (lf 3825655847) (lf 3825655847)) (node (lf 5973401671) (lf 1107960283043528712) (lf 5973401671) (lf 5973401671)) (node (lf 66528440393833) (lf 9224443983734231646244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 999903581619609742) (lf 7379454317788934766616) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 16980091061) (lf 1157515273717448718) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868874) (lf 9224263826554996965388) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445881521099734106302) (lf 1098971775352274986) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 22541666164741) (lf 3260711) (lf 9076897093423981297774) (lf 22541666164741)) (node (lf 129205167022219) (lf 8043708243428550230044) (lf 129205167022219) (lf 129205167022219)) (node (lf 1663051) (lf 111061479817290) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 7453223277486374420500) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288670225) (lf 9298059819944828796958) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 7453223270889304653832) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 7748380198661611896868) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725145) (lf 7600770206279531741200) (lf 5838725145) (lf 5838725145)) (node (lf 3825655833) (lf 8855365006862502707272) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962176198) (lf 639588120148426764) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1702428837122097210) (lf 9076689888258703278118) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10773132750418941878276) (lf 7600878297068635340824) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12819325111) (lf 765700457271476244) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1071933684510982156) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 9076743949046417866822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261177481) (lf 3408175) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292621) (lf 7527028273677414498334) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173263995018) (lf 141303619682408) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7584194605) (lf 9076545763175022510100) (lf 7584194605) (lf 7584194605))) (node (node (lf 9346855575561) (lf 3211639) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308986037) (lf 9298140884738121613342) (lf 16308986037) (lf 16308986037)) (node (lf 185823237144659) (lf 7305676339897124077576) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 7453376408669798318116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972865490711117960) (lf 7896107262643771342864) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1531963) (lf 891801246032773128) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 6272631652368769122316) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 1071947978162143270) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 127005338443943) (lf 9371927857734559154200) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564861) (lf 1157518573728776228) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 9076464695083194810382) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 945866979402203210) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1409359877) (lf 3326229) (lf 1098993765584797778) (lf 1409359877)) (node (lf 89464347826477860678582280) (lf 6862963500321660567580) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1468220762757857351) (lf 891803996489564198) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 765690009226657806) (lf 1827033) (lf 1827033))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 7379508364282998194206) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 630578721870413832) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773485263) (lf 909808495837659156) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 16443220149) (lf 7600959373956556062766) (lf 16443220149) (lf 16443220149)) (node (lf 16443416787) (lf 9002920909869565952008) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421687) (lf 9224317882944665042980) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 846764701413179532) (lf 7379409281792660979736) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4094074925) (lf 945844441829752844) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439179) (lf 765688909446594572) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634747966) (lf 9224281857446180896810) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9597689991) (lf 3293467) (lf 1099009158747635816) (lf 9597689991)) (node (lf 32438747504683) (lf 7379535384781250838556) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575462789254) (lf 1098971778372239402) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893033) (lf 1098956382189453326) (lf 893033) (lf 893033))) (node (node (lf 918820095555379338) (lf 3277139) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 131403384938639) (lf 7896044219945569435678) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 7305577260705321746440) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 1071938082557493268) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136283283) (lf 5829873768000938803216) (lf 117110136283283) (lf 117110136283283)) (node (lf 7986405415) (lf 9150548930943806783542) (lf 7986405415) (lf 7986405415)) (node (lf 7986667603) (lf 1107960283043561480) (lf 7986667603) (lf 7986667603)) (node (lf 136905641107641) (lf 7305676356389798494246) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270361) (lf 8043555118842196099096) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 909815644944941070) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 9076707888363561631756) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 9224471008630530801706) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204810) (lf 9298122869240100470812) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 181425459003467) (lf 1107996567665557578) (lf 181425459003467) (lf 181425459003467)) (node (lf 66528037642281) (lf 8781388850795878055956) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593105864873598982) (lf 3178861) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11879702673) (lf 8043708244528061857822) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 8781388844198808289288) (lf 16174948559) (lf 16174948559)) (node (lf 1990867) (lf 9002758795676143108132) (lf 1990867) (lf 1990867))) (node (node (lf 5838725127) (lf 6715371526736136437776) (lf 5838725127) (lf 5838725127)) (node (lf 8120639529) (lf 9371927891819419615318) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 6124985642184786214924) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067163867) (lf 909818391442309158) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 11544101029) (lf 9371765728147973521432) (lf 11544101029) (lf 11544101029)) (node (lf 12819292335) (lf 909808497246945300) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9003083041655174840332) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 1098987168515031110) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812294115631238) (lf 3424565) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318390243469) (lf 9150341752166807830558) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493458444) (lf 135250735710316) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8389500973) (lf 7748398204264028389396) (lf 8389500973) (lf 8389500973))) (node (node (lf 82209907429036952849072136) (lf 3309943) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16308953235) (lf 7527109343968265453608) (lf 16308953235) (lf 16308953235)) (node (lf 120410819158163) (lf 765686710691774472) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004367540) (lf 8781541981979301953572) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3959676957) (lf 8043744265628499492880) (lf 3959676957) (lf 3959676957)) (node (lf 8254906427) (lf 88519813726216) (lf 8254906427) (lf 8254906427)) (node (lf 14564368537) (lf 738667311682322444) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 9003083055948826001446) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100617059360903) (lf 6641539521041959993372) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105535) (lf 909817295487451172) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 7453223274187839537166) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 111057923014730) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 2483200005) (lf 3293463) (lf 1098993765584830546) (lf 2483200005)) (node (lf 92919941079177) (lf 8855211860285916020764) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393167559) (lf 91270270517286) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 891790798793261070) (lf 1810649) (lf 1810649))) (node (node (lf 9887797112474236461060) (lf 3260747) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 97318524510351) (lf 7379517371482252951582) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929432590) (lf 9224002615577585745928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 9224281845351552991252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46730922074117) (lf 3539325) (lf 46730922074117) (lf 46730922074117)) (node (lf 101716973625493) (lf 8043708253324154880046) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 945830695786921992) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 1107975676206317604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 88520082161676) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 9076563773175485513740) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 9002956957358282653738) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 1126034055449444456) (lf 13355835527)) (node (lf 163831125213227) (lf 8043618171436002656284) (lf 163831125213227) (lf 163831125213227)) (node (lf 12101532535098593320968) (lf 108862456528966) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 892965) (lf 1098956382189486094) (lf 892965) (lf 892965))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9297996769550045495326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 666607518889443336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541424) (lf 9003083046053221351444) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117110136348821) (lf 7600761199080276983824) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292327) (lf 8043699252721969889338) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 9224443968341068857352) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 765703203366191142) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1319065) (lf 7379481339386699038744) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 1071945231530573838) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 8781596011980690964492) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 909835983628353606) (lf 1056881) (lf 1056881)))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124898341) (lf 9298140883638609985564) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314784459) (lf 115459526328402) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 6272640663966070390804) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 3285391) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686381) (lf 8043735266125826129950) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 6272640657369000624136) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 7453250307880231714852) (lf 8121131061) (lf 8121131061))) (node (node (lf 1252047979033067526) (lf 7379481334988652527632) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 12416639129) (lf 91270270689318) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 7748299120674179547148) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857147) (lf 945847188461338662) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 30239724216359) (lf 7896107267041817853976) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 88520618999828) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 6051198666989325418510) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 1098987168515063878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3375425) (lf 11476770955) (lf 11476770955)) (node (lf 792728653582860428) (lf 7379472335485979164702) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832738507) (lf 1108019659557224564) (lf 14832738507) (lf 14832738507)) (node (lf 1957999) (lf 9002776801278559600660) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 3449251) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053122248850) (lf 7600842279266732589100) (lf 133053122248850) (lf 133053122248850)) (node (lf 1089990970819895442) (lf 7453376393276635529224) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69827109511255) (lf 7748542328248197529636) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 155035032076316) (lf 6420169582758764707864) (lf 155035032076316) (lf 155035032076316)) (node (lf 16845873339) (lf 725157614727577612) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 9076536751577721241612) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 7453376411968333201450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 819750800968704134) (lf 7526983236581629083676) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1515697) (lf 945846092506480676) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 8781388847497343172622) (lf 14966972575) (lf 14966972575)) (node (lf 3211535) (lf 1126010965705162826) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 2617319431) (lf 3424537) (lf 9076870056433054236754) (lf 2617319431)) (node (lf 101716168319113) (lf 7600842270470639566876) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 1125991177113255974) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105561) (lf 909805197302775822) (lf 2105561) (lf 2105561))) (node (node (lf 112709673787531) (lf 3391821) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105904807) (lf 8855256897381701435422) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 6272532570977943535624) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 9002956945263654748180) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182836931263069331460) (lf 3441023) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859460773) (lf 9371873826633658515502) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406036) (lf 9224317867551502254088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150697582724241866934) (lf 1107975676206350372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 122608365592719) (lf 9297870665461944008728) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685107357) (lf 1107974028415385612) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867210) (lf 891789699013197836) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204578824383) (lf 1098971775352242218) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 1126030756914511980) (lf 13745036271623)) (node (lf 102815948431499) (lf 9371783744745506291740) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502125705) (lf 1107994370789785670) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 9224480000436622770190) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 3318163) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 7822320294045380313118) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 9224038644374604775432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 9224480003735157653524) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087519248530) (lf 6420178585559972954128) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974287311014) (lf 8855419042361449857082) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068499) (lf 5460875833932270125068) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727731871803) (lf 7748524314949199642662) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3020234789) (lf 9371729699350954491928) (lf 3020234789) (lf 3020234789)) (node (lf 4228243487) (lf 738678859507204116) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 1071933684510949388) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 945864780378947654) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92919001325703) (lf 3440941) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 6641584558137745408030) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206509461643) (lf 17247862888) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 747678908983590932) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174410) (lf 3457393) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12550856885) (lf 9298122870339612098590) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 747672312182259720) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 8781415881189735350308) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410057) (lf 8043591143241168617488) (lf 3825410057) (lf 3825410057)) (node (lf 16711622837) (lf 725160912994074632) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 9002677717688710758412) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 1071947978162110502) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1324087979945549830) (lf 8043744270026546003992) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 516145) (lf 1107974028952256532) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 666610817155891214) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 9076870049835984470086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624500363) (lf 3506497) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 6715398556030482104350) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 5239505895649074839560) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740367253582) (lf 7748524305053594992660) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 6493974569610265067656) (lf 3187075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987297813) (lf 9371783753541599313964) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 8781541966586139164680) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684412239320891446) (lf 9002920925262728740900) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1286173) (lf 1286173)) (node (lf 138001528610987) (lf 738667307118895116) (lf 138001528610987) (lf 138001528610987)) (node (lf 6376087635) (lf 7748380185467472363532) (lf 6376087635) (lf 6376087635)) (node (lf 1153060609606975708) (lf 9076689890457726533674) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1035927981531652230) (lf 8043492070646436053020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9445588753034933305504) (lf 90167201529889) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 6272640660667535507470) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 1126010965705195594) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p43790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c3e7881502aa1484420800500ee3df445d8430908302b4420826b1dda3c7c78d8f210d92190444e48419f2639cc7d485358d8e125608591288657010c000832b119e1f0c420432b890614d41cc83e3092605cc2bb8011001a003c0d880e90c0a010c020819921ee44bc197832503aa05fc07280b7007a0004195848b089212242c3858b0cea1aa431a862f03ba211c3e7881502aa148424a800900ee240436186cd1f5d240627c8f90913b1e5c3914495815a02bc24a826b113a2374777863b1de5237631e8f12913b22748888007021a10c4774489d870208ec12086a11e4d125624a889d117718f43208fac892b125444ece6b0076445a24ac4310852001c20084f31f210cae2d88011001a003c0d880e90086010487b912f06560cbc192817f000207742418577008203a407581b101ca003c00680110002210c42387c70f9e240440a81550a42448c24a889d015a02bc23586750d5619e43a288bb04d6237431384691e02190477348dd84d6237487ec4791dcd2376218800722220e0412084691e0522ee23c8f84914b11e47bb489d800a01dc03c8f8d1eee18063208430892b175c24a88a50fc6227446e91030cea18bc3574535892616c4008800d001e06c40748605008601040cc90f7225e0cac193817f226620cc0c487e3106a20e445d87d90fba21e4450911b00860664000908b0f6e181c30080430082066487b832f01d6039400680110002440c89587c3119e19d42f1853521fa055229ac4890b0e14d2895c001108321040ee5103889211ba249c04303320004249908b819e1fe43e5884503b9178e89580ad015e44b413584791df5124e02181990002124c1c5912089271814021819900024484006800f036203a4021804121ee20cc3f18919117621c4193832b22660cbc00083730bc6124c24881dd1086211c3e387cf1156240440a874302aa1ec41f288790fb220d40c486030b6e440a2f1d0f706560cbc00085e30e86422c48045e38f62178c3ca5121a24205f287cc7b10f2920ce419887721f144ce3d985bd07ca062443c890f106944c63db86af07ca237c470887ca25f0e54130885d10c21f643ee8879107243e687c911aa25b11e47c3512b80ee01e47c351298a2213da892c17d105a1f3c44b84508bf7003c006832f223621dc43c87e30fb221c445d8919106a06242fd86030b6216dc2de879500024494208912906e605f4414882b0f8e1f2c40888ad22060552894c001225214d40aa88110f8e24043a1512989d21d0c893c8ad120b23ac4825125910e1f1c414890102fa1d0c1b945278a5a149c2c6860b117a246c46051238bba124429684890a4e182c46087e3117a24642c687950e8944868458828a23f01dc13580aca23b054c40a87cf108e077a88dc32706560f9288cc6c90c59445e084800aa22b1b2438f511392362292888c2f305f61b243668f2d06223afa887d083089d31e603c8479015d18163028043050a31e2886c851046931e6000910104691816021804103320a1487b832b064e0cbc192817f01d206c4007800d0022094c1ca8605031220d441c87d90fba21e443083e504c6443431a8c78a21b2e0c5bd910b8622074a63cc2850086039400080ad001231e417d8367220b43ac880d08b10a131e636186c918f143fe19081d28c0b0664020800100860a1487b8325065e0c9c19590ff02aa0e54008800f001a06c4074825302fe039430285b107ca21e43ec885d04c6077442187c7105222ac0be836706e244142968635221a442c880510da2120bec885c6c30d9a1b3c8115109821a04246ab51078c761c7a882c5b10c0a0f9443b87e3117616dc30185fb220713a429a5101815a002417d50ff850a010c00090fd902a1f3c42381dca1f721b443787d90fb621e441b83e521f318140c450f7800207640a990f5908e43ce46b8814a1e3162485c50efa18e1042446c8bf111943b642584eb0fae22ca875c285047143a601780daa1cf111420350e58026438e854800321c3424441550df865e078286ec7d710b1436e42b90d980061f463e987d0a1af114486ad0830471434e83a8410a1a31f5c42550cf90961054866c7d7111d432e0cc817d019e20a4864c9030fed431e44688bf1091431627d8408a1871044860c433080942fe44387c71126114285ed0b3082942ee2998414a17314ac85bc415216b13ac859c8872163240c455489591d62252857c6cd0c5942b623c8408a1570604009809a904f0604009817b024a209c402c8ff100942a60c0817a916322fc45850a791ae22ba852c02d03bd428e1438234a143009414781e0a13f06040098124a13b018c114509b801608fc0e950998052077a84bc10b212d20f647f883c8fdb23fc3f650978a2204fa84ac44f2127000c44a909191d61f22847c0f3005e423603a80dca117415c0ee508980ea41fa636c63118d9421e3de87bb06261bb2842d08108a1420e42b9081917e226283fc037001541f60798444a0f7121c83cc45120ef105483ad05f112541ce03a80f301b941c608682faa0df143c375506d865e00a40f0506b802e097c23690698302026a833c07520cb00bc005506380ea002a830c8570471417e481888690a723ac429505da0a6416e0f0905990a2415e4818842a0ab121c20a5053850e08e2828c413209f10cc203504d805a0782825c6430e35) (q (ReplayFast.packedGroup 6 0x1f1c3fb8811019e05540a983250a42175c2bb800b08f2364c2c38489225e1b343678f5b00723f22897c4f905f60bdc88e8ec700723ba288ec39d04de0c441828ea317a62f540f94d939b26163436486cd0d9e40242978fec8b1b0bec2c682f69b273b145f880390a4e3b9a2c6c39d04de0c441828e9717a22f340f9c37d07fd07b62358577016e003c00884790016364c314858d0b0e448c0fa81f303da0bec52e8f8183660f2c0d0458d8c523cc476b8e6d03ea16326c9c577001e00446c9862b223a161c8918039225a122c24485e31f0144b600080cf089a44ae3fb89031125448e72b91291e6544763158f311dae39b418882f7221307a40e84d939b26161c31686cd0d9e3e6287bc13f02720cc42944d93a15e3e3a539c03b0015210e858884291772254456488582fa1d1c3ebc82f0c0b22fc48445fb819e0a3640a888884870a34021804103321f5c302817f001e0034008803d048617ec8848a73110a43dc14780c100fe364c6d78dad0c7622ea884c0450086003c0068001021244246b086c9223a18b432c865f1aba3554147848b08a20774890d05711254476007800d000219046a9852d216a104a87bc03d00220034007817f0c0a010c02081990fae0a342fd824303aa02dc5398885051e03046c9800b007643dc6d78dd10cbe43f631e862ca1ef003432088bb2117197c3164d9380022e86228912511260d9c3e382fb10220c940a94885807a0044006800f02fe1f5c4428a738d922e7c6b08d77117b0c4409f813903a215bc1b0816a917736b444ec6590c59221600090f7064a0bec1b391208bf735445c48d971ace04242fd46018cb2442a2fdc6c906220bdc09f8139066614a62b7816a84870a34021804103321f5c302800f001a15dc12185890b16442429485fb00fe35546d7889d1b5117ee0ea80b7001a00f400085fb0a6a002c241803b094a1804147908a9083033c419c845102b23ac3fc46019ba221046db45fb9b5e21046d44529a21235446cb889d1b19090e2bb828d008601040cc87d70c0a075407481b1016e003c0068011007a14a42238587221217ec3008243051e20546ea8d63113a36ea40ad1090d9a19741c0876b22220be41e98353067e1c543cb84f91b6d090e3eb800f001a004487b8325225e44441bd8381048608fc5d081a114e51806006800f2212010c02087d703aa004401e860107021f0c888827f064a43da300cdd5108236ea2fdcd97010221046c64529808601040cc87d7001e003400886010bf6205436683810a52002403f82f91aaa0c446b54529801a010c02081990fae180440a85fb0a5209fc3e148159ba636c46ea87958cae1b2488545fb9b32364c6cb8d8b0d9a196c8854529833214a40218001211514a60208043001e00340088483018243dc19285fb0a52002403f8d511b32359c366858c8c03010c02087d7001e00340088001051e077487b8845108e0c943e587cf0ff2205406781550906124429085fb0a52001403f8d970c023622294c5350a5117ee6d88d551ad61b34084858d86220bda29ac65f08d114a66cc8d8b0657196c234428d808601040cc87d70c0a05fc02280e901d606c407280b7065609fc147828d0182163429a8529001e0034000912508a20e2c44988970f8e1f3c408890702aa054c193883322661f8c3a189190f62177c3ca4529808206c42fd84508a4b14a4292860a8bf7003c00680011126225c3e387cf102220b445e4535808601043eb85770b0e162c2fd800900ee43f402180410fae01140078011000214d4366911b1176447444587cf102a05540a98521064a13e444282f6a2373b648948e429177178c20488bb1ef2144473550fd80ee002487e510b8c7618b287ec46b001e004400085350d9a113444987c7102205540a98521064a13e417b8ed9110b0c4473745fb808601043eb81d5008a03940078011007a02b4057846b110a17ec88e8fb1910e233e3e38893089922963cb863b0e45221613589010f863c3c79688418d8e002c33a803a8f87197445246758a8213e22fdc00f007a14d42f188bb00763de4735810b001514d67cc8fb10a6a39ea2f1c6cd0c5a195473a84951f29163613f817f001e00442f1858d10821ce488580ad015e094c23585fb223a43f22fdc00f001a0004442888711161f0c3e387cf119e20a440a817d02a60e2c19385fb22661edc33a510b80ee01e476b8e6d2236442a87ec0ad015e448c13590fd08f23bf478086590c7a4462891c47922373e3476b8e6d0d9209c4084831105f20bdc19c8382908305fc008911b108244760008410a237003c0068001110e222c3e387cf1052205445ec17d02a60e2c1b9883310e3246c43847d780020cbc88e458d8aee05fc00780110b1a162445e87d6920304340848e48917b002403b80791f1a39b47c1889d8d9244a23ebc0ad015e1f5c13584791e02391c29a8ef68faf11e47c68e6d0a6a3e0a2c6c5b102fe003c006801100022104208888f0fae20640aa81530baa14b4293858d07c622f448d88329083227405680af108209ac23c8efd1e061964452c38104a1210645288bb08f23e247c688411f1d227603b80791eee3e247c68f8f1176210636484938caa18b2195c0430332000484584930aee010c020819921ee0cbc192860502fe039400780110002120c19585e3091612242c3858b03ba) (ReplayFast.packedGroup 6 0xffa0fac1f303da090c0bf8199008202dc00081f5117b03045d041f580820394007800103ea0c940a988110f8e20a4428889302fa0d9c17c835306160c44409825304de08d472b8337179107d602180e5001e0bec17b83671f020c44182817d105a1f3c42a889703ea204e05a852788d6113a0fac39b06ce094c13781c9046229741e48bc883e7090c00881f303ea01e476b8ec51e06309400881f303ea01e41218ed7001e391c0f681990a4e44e41b382f9062a1fde77f86351df514a616582d314b9149e17d836702fa20b43e78855047107d60f981ed048605fc07280ad015e094c0cc8041002211e40058ed71d8a3c0c01c8ee70a4e08d4409828b03ea124c77e4527801e0044000885110aa1f1c3e78811105a05540a9817d0a660c941b3911083e7090c0bf8199016e149c00280790fee003c13f81f3179e09c4137852911791fde020800f007a1fdc0e98a83225e0bea3fbc00f002209c41378d93227214a61b387f705f1149e072800f007a02b429380ae83db090c0bf80e5001e05cc0f6827f018214a40038009021a042405680af04a611ac798858d0c521b3417781ff1cd13cc62c38aef1cdd163623c8e5b1d2e39b41458bf11d2114a6121817f001e004401e85290b0e163436686cf1e1e3a8c7ad831103a204e409f8215119f15bc89d458d8a52161c0f680c102e615dc121817f033202dc46780050b1a030413f804101ca003c008800122360a2c798832502a620443e3885111264472798d0f709ee14447278f311c8143de7638f311e11163605b819902fe090c2bb817303da03042948587119e010407280010b1a0c940a988110f8e214444990f6a23b08dc226825308d602d287bd0f7016a4426235844ca1ef003c01e8253014a09c41378409080a15ac11b912306620cdc89d8bc921070c4409c4bc9978e2f241ff458d816e06640bf82430aee05cc0f680c10a52161c467800504fe010402180e5001e00f417b858d062202d42359083224644fc0fb508384fe0004145844d11261f1c40881550a4213e472e8e9d1e6318fc0ff48cf81ca003c00880ad015e094c23588cf22362bbe2269083046d233e07280af08d602b40208043001e00f4000858d064a054c46788108b1b0bec17b8f81223914a60f6827f048605fc072800f002200f42c686290d9a3cc403c8f531d2e31447818aef0a513cc636680af00163cc423c8f029e631b3487b86291e620b8c88450f788f23d4a798c4790a533d4c74b8c5103f20c4410a85288b1b07b413f81730486066400780110b1a001403c88bd179e3b1476b8f03184b0a2c77e8bf18caa2f5631f862c979f2a0c0f94aef862243da294c1390a5204fa541c1d3039e0d4c18583111cb62f445e68337228107ce17d82f707360c441828e5b1d2e2f445e681f303ed22f6020800f002200041298d93064a054c40887c710a222f4129827104de08dc7988c23184a178e19885e28b1b07b40b9824302fe066402080e50022000405680af04a61634409832502a620443e3885108f222f611b8ed690270bec1ce827f08f23b1476b827505160b4c77e863f03f116360bf80e5015a02bc121800f007a149e138826f0a4e11e4005858d0fef0d4c1888e5b17a22f342f1c33707fd163623c82f903a2178c0f48355027204fc60885288a4f11e42c641ed8b6205cc121817f0332039400781ed000e00240868109015a02bc129846b0a4e161c72e8ea3225a122c74e87cb8caa18fc85745278332010407581b1001e000423c8e8b1cb62f3c736857f046221443e387f71022033c0aa84830a42149c89a8e7c8bc711e472d8e9717a22f340e8837d042a0ffa0f6c17f001e004401e8bf10b0e07b436686cf18ba3c3c45e8ea283db2fc42c381ed02e615dc12181990082010c05b800f002200045ea832502a6204440987c70f9621443fc80cf0892122c11c912322362a0c0e981cf062207ac2f18e7a9507029454182df03922bba541c2f903a23e040f18a8297ab2fc42c381ed000a05cc2bb824302fe066402080e5016e003c00882fb05ee3e0489e80b508d62f5488d8001047244b44288483091612243e3881102aa148427c8ec71e123ba431f843097ab003c17b830506220bec1cd8001039e44fc11c88510f8e20440aa852109f23a8c72e8bd317aa07ca8a0c21307fd44fe17b830506220bec1cd9123178e2f2473d81f3842607ca89ec577008a0104021800f002200f40008253014a447489e8449019e1fdc3e388510462446a89eca6713222aec1ad816b836e15cc0b5511d860a44740e484f709f2260c2b1913b836e05aa5f8c1ed00f200140b982430332003c008913917e218a43668f531d2e3c0c0ff831103a60bcc13883c9070544e6020801100020c940a988110f8e214489c913b04723b5a89dc00f03a60c4411c8e6ca273094c1188f3118463b5c6128331066e44de138826f07fd2fc60f68079000a16c40b982430332010407581b1016e003c008803d00020bec17b8d93225e3b1476b8bf1047221443e387f71022033c0aa84830bae14842938ee7226b1914218512f87360c441828e9717a22f340b2837d03420ffc0e782cd130d364e17d82f7073616347628f0317e62fbc723837d060e0ffc16582d303ed07b62d88173048605fc0cc8041008603ac0d880e5001e004400080ad015e094c0f6823110a2))) (q (ReplayFast.packedGroup 6 0x2dc007800d002200f40f6812707d20fc41fb83fb1b26072c2928983131e0d6c4c4839114e208548a88d4c94e326241c8817f22a2353a292c3f906c229942b9810902cd072e0bf81cb13060d6c09c8d4d042a353a0e5c3fb07f20fdc1f8817f06ba0d841b2910d14c629945378a5f0ae6059c09f85250396146c28e8d750daa1e1c538452583a235e41c08272824f07b41218199008a010402180e901d606c4007800d002200f44de852507ce0fac1f7913d024e260c4c78f31130a45041ca91531ac635348a5914f932a10242db818910721f7443082630626453a8a5cd4f1ab20fbc2b5914b0e6e357c4ce82e105d21c9c6b086430f361c6a8a9c395025e26542db818910721f74430826304560c84204914f89a62fcc35d899b228719ac4cf4f318012450c0e48f311af2359432e9158a2870664093898f0012454c6b18d4f229e450c8acc37f22af0a7c128515586fa1b3419b82f4a2a726241c883ef07d60f9c0bf9151a29a05028a7c3eb07ce197413c514d8a36100428e89910b76062441c87dd114211c43c3899f0cd2451e4cd914589b21aea89ec03d0022003400781b101d6010c0208045048607b44de852502fe44448a391452279452e4c284010dd226444cf86731ab545261ca851b080226442dd818910721f7443082630ce61e1c4cf5145a2920c448a25147808200f44de819900860044006800f036203ac02281ed048614948888983228e07248a4cd79227e35928a3c03d008226f4008800d001e06c40758043008a07b41218525222205fc09c91459ac644fc6a7514387d60f9c13c513f86fa0cdc41bc6cd05f514960cc8525024e260c41b913ea283074c115513f82122df46a68b791a9e084c1ff8b9d8616074a41bc127131e05fc89c8989072220dc5ce83ab133e1ecc2de818910761f7c48a87750da21b7436a8995133a15ac39b4b9da27220dc4c482d307fe186c3108b79028214743c38b9b0e6e267c36a899c906f26243dd87bd16fa267c4ce81410daa14745ce4127836e049a292c17f0a4a260c4c78837227a44fc5be8d4d16f2353c1859140a27f261409d8311061a2e145c083ff08020b6c4c8899b0cda35c289ec13903a6353241bc2d3106e44e409c8b7d1a9a2de413483fea2730b4c1d181c9170a2e041ff483785a620dc798c2d30746072413948378272358c5be8b790d9a0ffc1ce82f88a4b05fc89d8f310aa215bc2b985750ad229dc5608abf158a0e542db87b5031220d441b87d90fb6230c45b85250a0143de1c890f6a25f0e4420089950b6e062441b87db116e141436886dd17e6267a093c165227644bc093857307222a3a604cc0718120ffa89ac1c9045544be0db81652276049c09485730aea2a3c55f8ac5069616dc36c8189060620dc896c8f710dd448e362862ca23b19743164f31836e3cc40b249bd816e06cc0d089b502e626f288dc4010169444689d856f13a144361c5834106ba0d841ab8a5f14c243de1d890fb060142c6322862c9e6306dc89d861f0ade15cc09f8a6507460b4c1ff4e5b87d6276c0cc80b7136a260c4c7898d09a60f1c1e481f30182264c11481ff0c8a18fc25d49db836e05924dec3ed016e068c1ea860f0bda17dc89d89bd0182276a6c9c1b30341309689d89d18ae6101a4dac3ed016e068c1e583d50c1e17dc89d89d1018226d2606ca6306c226325e2cbc3178a0ffa5f9c5cd0f0d2f9e0d981b713052f466058c0d07fd2f3e01c800a97430c5c541c21503a1233e09c88cf027d1f4e32a90fc83e72a040b5898683db090c0bf819900820394007801103da01dc05680af04ce09b4135846b03e6042472a8e410f8611e413f82a31c8e393c245912c83e700440f986c30d9a1f3e795858d8c6a3c820f9c46b001e004400081f3064a054c40887c7112611e42c6844f0aee161c3e78e551c922f0432e83810ed213dc287850b0f0d1f3e3e791291e1d1f3e32e83810ed20be43dd85cd0bc70c543c3458d9d8a2fcc5f785e283e70bec17b837b070239546038c09150507b6121817f03320104072800f03da07cc0038009021a042405680af04a61f3c2c686c90d9a2f3a3e7c46b0212001c0078011000224047218e4108f2391c227889311321f1c3e9881110ae05540a982350a5a0c9413f8e450c8a07fa2c6c46b04a606640208043001e00f4000827104de16342278893112e22643e387cf0fa62044416885702a605f4192836705ea0c4c18281c9102608d413f828b03ee39a45e18bc51cc611fc0b283ff0f0e19544c183d90ec5204e73986351ced16361298199001e00042c688130a520d9c5e88ba1064a054c40887c722192e86137827105ea0c4c18281c917412f4623c8e96974311fc23c8e5b17a22f340fe81f707fe1e1c31383d70ec5204e23c8e6c83e707b40bf81990082003c008803d000207cc36486cd0d9e2f3c4098f2d17423c3a5e7c0011d7e3a8c5d0c52f02aa13ac45ed0b11021204e1888139027e07441b088ce8a5305f411881f5905a235c42a41f383da090c0bf8199008202dc00081f303ea22f4020804301ca00440008ba1064a054c40887c710522144449817d06ce0be4409835304a60e8c11a8ec117ca2f9c19b81a10a520ffa5d0c04301ca0bec17b83671f0205f441687cf10aa225c409839b06ce003c00882530a5208c47728e4317ca2f9c1be8a83860e) (q (ReplayFast.packedGroup 6 0x15ac09681950142002c2dc83670ba607cc0608993099a1ebc31281e90bea0f6a2e9c3af079e0f5c4c589a10f620a222dcc03d0022003400781b101d603a40218041008a0664093813102ca263c2b583b9131a0f240f985318182264c266841b08890ee60cc8041007a0044006800f036203ac0748043008a049c098816512ea06d44c183b9074a174c0c985cb0b9e17442988991133e26141cb85b88ba70664020803d0022003400781b101d603a40218045024e04c40b2897507720e940da898f130602dc0958137132a14c44c285d307fe0b6c166899b03e603044c985e308e226442e78839032911c62d9866d08e120e626680a30016106c22284790c1e12e23d7c41b0075178e0208043130625d41d28011001a04dc2988985072e267c2e885e28ba71eec3de87bf133e26744cd85b5072e1b4c2ac866b0a0e098c45b88f710bd14c689c80ab08110ee601e8011001a003c0d880eb01d2010c02080450332049c0988165130625d44c483b90a62174c0da819307fe173c2e882d31322267c4c283930b7114c60cc8041007a0044006800f036203ac0748043008a049c0988165130625d429885d387e60ea48a045b98b7219cc238c26308e2218c46588a28a6306c407480410332049c01e8011001a003c0758043008a04c40b28989077225d40da898f130603941ff82d305b60b344c2899b03e60e3c3db80c11326174c29881950b52172c2e785d1132a26444cf86dd0ce6098c3bc886111c2244a298c1b5031a14c22e9c7b7071e003400880010ba617a42fa85ef133226844cb83c10cf61ebc0a988110f8e20a40bb822f0e8209843c9855110b51ebe1a186fb07ca43e43c1c8770aa3246c48c4531899a262431285510aca15c42b58997133a04f44ca834b0012042c36c8243016216ac4cc852588a6167a1dcc00f002200043d787b90f761ef44d0899f133a0e4c36a834b060621b43ec887907ca0edc1de817702a6072e41481a1920620420b2c03d0022003400781b101d603a40218041008a06640938131016e06cc0d081a307a20f541ec89b5075e0f9c306860f0c2217dc0b28193032a149429887b10512072c3c183b9134603044d44783936e03044ea43b987d60ee230fcf0f0b0e3c0a1dcc137025600f41dc830181461022144c38706860f9414483008a6326fc06089dc8a4b26cc06089c68773002c11480390889072e4d880c1138105964bb80c112f904c605b81b702ca44ec2a8860f0c2e187c2b785730aea15a40d18a6515822afc56289f50f6a04c454786d90696072c12185b30b6a2aec56383ad07fe06541d780ab14ee0e3c18183e5051321b4487887884871ed428388b50fb2230c479860b0a621ca20e5c2d3059a29dc0f9838f060621b443787d90fb621e442f83e505120982093c1990082010c07481b1016e003c0068011024e1ce40e5834107d20fc46c9824313060d6c1aa898913160e4487b8c0d070608b4180886f21f61f6c1dc885f130e098411d898484870fc41f4834106ba0d841ab910d14c6298452f8383072208b4180886f21f61f6c1dc885f14ba098411d8a5a8397049c39c824303320114020804301d203ac0d8800f001a004401e89bd2222260c4c781cb0a4a2df46a68b7b16f2353c109878307fe29c44c481c9130a0e548a78395080226442dd818910721f7443082630ce6267c72dc6e90f0129c61d7839114e226542db8189106a1f6443c83e506860d2c4c5899d067a2e162b8873494e30e441d7856b080226442dd8189106a1f6443c83e506860d2c4c5899d067a1cd23c1cb9d073a09a44c683711aa114964c7800f001a004401e852507d608ac53883ef07d60f9c39c817f039226148a98783027529c639c817f0f060502292c00f001a0044292830d227226144c7817f02120c54188813b170a4522292c17f0a4920ae0be8529915a07b6475882a839700f402089bd03320114008800d001e03ac02181272222260c12180e903960fac294822b01ca06c40cc89bd2222260c4c781ed02fe072405a80ad130a10040028079072a26542db818910721f74430826106e2396a294c03d001a003c07281b101d601040218983008a263c0f683eb045601044c483ef07ce074c1298041072201144c787390362003c0068529081242b4897847f09be16242d289988a5303940bf911f008201144c7873901d606c4007800d080202bc4c880790b76062441c87dd114211c4237858b133216fc2d185eb0f0a16942f489a1133e143c4c9873d0ede03042948e7683db0fbc1f583e703da29c4115478387de0fac1f3851b0a3a45343c18399133d29c60bf81c9015a26140048395229a04ea0f6c17f14e1072e01e8041137a01144c7804313061ce40bf80e5001e00440e581ed227a3cc41d1839b015a263403b83711c8544f6186873902fe44f48a1c109027544f60bf84010a22146c057807700f20e0c2d2898d02e626620f6c98f130605fc0e4911f016a02b4004913d061607b289ec4010275072e0208045131e010c4c1873901ca003c008803d039629c479883f304553cc65df8bc107fe0b4c16d80b5130a266c23f8e4d0f0a450a538c1390282002420080ae8397447c0e982d304e2072c292c109027107b639c83830396263410983711cad072e39c8bc907060dc44c64127848605fc0cc80450082010c07480eb0362) (ReplayFast.packedGroup 6 0x2a427c8e1109d20760d7881c914702a4204481f91ee207a450c87b07c903a607483e490f306bc0b080f1103e23dc3fe48239196208a42fc07d10bd04be097800a90df0e640c4486d821613d2425c6d510951ffe305881f11ee23123eec7dd0ffd20760b0881d0311219648188e6906b085c0e848038a3a10223f0c7e11005207641a890f1039218e3ee88de90bf00d4005485d847e09e242dc0a500151ac616484c90d61212e1c98778904b243c48646a58fc22092351c6a50c4e1a8a41cc07b001520a63619086902313ac3f2c003115e235c3e647e38c761a723edc63d08611f6642988ac8f8f23fc3f247afa182104a3c1c84b219a104a390c10d00151c762c284e88dbb1ee42fa86248db317140ca46bb85a644d2309c613071a0e2450c4613941e0e5c51e45d38b9615520c9c563080d04ae1d281b50256064a2dcc2cd03c608a22d4c39f0aab06d40c945318486167a282c0c1017e261a270c6bf0c5911c6165827888df221c209441b8ad6147a1fdc285220907a626685e9071e07a431284530ad610221f7cb970c6a2e6a1f1c7bf22890f6e309861507fd0ee65ec863517b90ebe3df86ba871f16fc2e0840886872f045df83fe8683114c25c4291932602f44dc428990f20f92130c6ab0d0507a626681e90c49090e27984f50d96168a117c22f018202fc540422f957a02f458741f38f060f920d1c1b3034507a621d84b882cb1c74314872082671b2417c41318d8a1c62093c7e1119903ae3ed88f481d321e4487885c81470114020804301d203ac0d880b7001e00440008199024e028c1f483f107f2364c099897513060d6c1aa83631312262c4ce87b503d205dc41487c71022055409881930b5217142e58999132a17542704131836203ac0748043008201140cc8127014602dc1f48d930266260c1b1899d00020044007835b13120d544c587b503d205dc41487c7102205542aa897507f60fc41a0816502621b4436c86d5132a267c2e5878683d30ec41444165836203ac0748043008201140cc8127014602dc1f48d930266260c1b1899d06b626244c7897507f20fc41a0800f007a00041c78393070e26144cf8c0d02ee02ac2e88829132206543e380a1102205542aa8165132a1b642d9824282cb0fdc1f480b70ad604b400581650a62261a0b2c23b03ca0aca099c3f907e20d040078011007a00041ae836106ae0d944f48a6514c2297c537857302ce04cc53486d90ab204c41c7838714b605dc055882914ce1f1c2d9881104860552098c7b5060621b43ec887911e60f9419687288147049c0cc80450082010c07480eb0362003c0068011007a04c40b28975036a0ee41f380a30326172c2e7840881470d0c1dc83ef07d60f9c0cc8041007a0044006800f036203ac0748043008a049c098816512ea06d44c78983026e265489a8985014626440f9839703d2267c2e8819483e711c48a341e981ca028c01e8011001a0104022800f036203ac07480430332049c098816512ea260c1dc83eb068644d40588079031a04dc4ca89910b66261400083e307120e5c4c68177133e0f341e48829134207cc3e380c11022264c0aa85df09c226642f487530b45028e0cc8041007a0044006800f036203ac0748043008a049c098816512ea260c1dc83e707d60d0c89a8985026e265409583af036a263c05b85cf09a60654051800b0a0a16e44c9841b0f5e07540f481e503e611bc1b3822f07b609842fa885b097e1f8c33b8865052111be1f38975036a173c0ca800f000226340bb83cd105226843e387b1102211bc0aa45b987d603040f981e50451141601e8011001a003c0d880eb01d2010c02080450332049c098816512ea0d0c09583b907ce06d42e781950146002c4c183eb226a261409b8995131e02dc00083e3071226340bb83cd079220a44d081f30f8e0304408899302aa106c237c5df08de17a44cc85ab09c111be2698479097102ae0da85cf015606521a1c3b907ce0664020803d0022003400781b101d603a40218045024e04c40b28975036a262423781930b5217142e585cf0ba226641a1899488df00f4008800d001e06c407580e9008601040228199024e04c40b283b913120fac4c1914107720f9c0cc8041007a0044006800f036203ac0748043008a049c098816512ea06d42dc89950ba606542d485c50b9e17444cc83439322267c41c87b30dba0d0c39f87751222244c3ed87dd116e2284282858708dd174e0cc804102ca00f4008800d001e06c407580e90086011409381310b7226544c783b90ba607cc0608993099a0fbc4ba81b50002063405589910b6620e41a1836710be26841ed87b1064a054c40887c7105205e42ec84e1132e15942f7862489c3154c270860b0a02230c430c90f1169217e26683ef075e0f4c2fa898b0c4a0a242b887b513390d0e1d78001131a05dc1e383cd1052262c4d087c706861ec440883e502aa21fc2a985df0fbf1f7c464860a8ba70f242e9898c907316cc1dc83af02ca00f4008800d001e06c407580e9008601040228199024e04c400083e3070e26340bb83c7079a0f24414898b134207cc3e380c1102205542a985df0df6182c46088c30fc61f6448c889f0f2211bc2f1c58b224916e61dc83ef07ce0664020803d0022003400781b101d603a40218045024e04c40b28975036a263c4c180b70b96)))) (q (q (ReplayFast.packedGroup 6 0xc64541518d89ae04128c5c5750279462618e81d2a30f0d9c11b51858c7e0a748c1c21303f5460623f8408a2ff003c86c5177a2ee45f631786371e2545de3179176a2f3133c8bc517b8f121a9a8bcc2db075d45de32a863f0c6e18d431686bf1e2945d62908483086145ce2c3842d085e120c29084c0a2e322ec470516f8b0e45b647088bb089d45ae00e90d8a2d30abc0fd516787561e1a5c2c4830859271e00d80e7001a1f243f78098918b23144e38f67170a161c47088ab115a417c44a844f0c6211ac7b48bf3080a3d0c21991338056104a85dc25303a5396e43286fe97e7195431e84e0970b3d9c32a852b1e8618f427089d58c623da24e3c62f118925761ce827891af1f7c49048c591ae3b247af8f5d0d9a271c2c3895d11c222b44298895089e18d4235846d0ce23d846c0823708120744462836703a6101428c82f905ea0b4c138855500120d541148067015d271e189890e937b0bf40e949b5889a26ce21989a388d61012237c46f0f89233601388cc92bb19542958f410c7a1384487c6351ec1240e21e803300d923ae236844c91c3161c27548d78c6e18cc7ae48cd89121052463c70109d61e242bb876a918b11ac40148c38b821682161c4c7058522fe33e895c90df06b44374883835a44ca282c02b21750a46282829090eb156c4ea484b8f66268a3c9c7b510951cb63da872c8e571ed43954189835a06223c8c7b10f211e3e3d887928e531ec43c741b18f6a1ca2078c1b101e103b60d880ec82c306bc0b047758f661dd23bcc7b30ef11dde3d987768d5b1edc356486b910621aa3eac8750fa920c643a8830903321d440c480f90ea203a3fac8750fe91fae43a87ea905f22fc4174817917e205a406c8bf10191fce45f87f28fd322fc3f448a791c2229a44fc90f113d20b646b882c9017235c40547ef91d61fba1e2c90307891f9e48187e68c17233430548c1918e182a43fc8c50c1521f6461860a90e7230430543e590fe0f923e0c87d07c90f1643983c480071f0400147d58faa000a3e2c7c5000503be0d880ee868317a41a047b98f7226f23ddc7bb1cb51ef63de8b8492fb06e44e34911837226d247bc1b712f922061ce89b290f706c448846b18f6e1ac236cc1b50db11efe3dd8bf2820f06e408341018372040207fc1b901fd04160dc8104820706e40814191836a06420c7c1b5031d06560da8194834b06cc0d246b98f7e1ae235bc7bf0d6d1ad63df86b482db06dc0b64167836e059a0b4c1b702d11e1e3dd87868e6f1ef439b47ad8f721eb239ac7bd0e691cce3de87328e631ef439841a78366069a3d5c7b90f551ea63dc87a88f4f1ee43d347a58f721e923c2c7bb0f091e063dd87808eff1eec3bf40ab875202aa29ac07f0a69083e10783e510f6213647b884c824f0f9430581271101459631b8fe8a2c718cc8b0c6371fdd457e8a48ef890ef21dc1f2515d87ca220c4404f1d8c623c728adc63d0966456601b8430a2a701d407980b0a2a3113c27490c588d643128a7c0f301b54536319862f1d95452e3178f06a29318cc3178efaa28f14ac8a2c5850983114445d84ea89770a3c1458f2e857b130430884ba856f0adc1f582bca28311e413e4783805a1e0a89ec07b054200d407151398d8e18b248dc07b123541e632e86cb0c59226601390788c0b1d243028898a25f009c24890b68f9b1f340015111854200d40ff510f81ce0332886c20103b944162c484e8a2071b3c31650fb908207823fdc8bf0ff543de2c484ea92db2b4405e896c8f931f2400150ed88f21192870c0310015433639386fea123066454250878416077a476c8d711d9241e46b89069e63030406389489cef105462fd05f10a1303620a86831807234c4444b7d96fa1052469c8eb11a52f06849845097371e2c3a447d180061f444244a77805a29da5bec8890f1623ac469868496f7096411b4b0f8a5a2b1e0158a8e958b223420a4abf8e92449c2754abd8b122aee29684ea957300ac2998a8e90b321643a4887512152a3e20a88878006221c48187c488df240c2374a8ba1da0782540c78b0d09234648188d094ef433c0f04a718a421052537c6331052300a534cc5f0c6a319c31b882917f9299e2c5845092bb19e44ae80bf1515298e240840494bf11b412e8a3e94b70c940f04a59842e073a51fd10f046d286603a8278941f1114202495b940e252c063895a940f02fc0608a8892cb08bc4b249dd8332008c3fcc0cf000642443fc49d5835a04541a681608587013c161808b10f11b7e36f862c938f0b5408149c18d0611344dfd08111b126f62f587ac84674164119416382c604f21a0c4cb068126de26985c10c491abe3db86ae936b136c08149b3847611c24d8c2d504f126a608684f893470e643bb499d8c1a184424049958aca17bc26686249323191431e82ba8b7706c404685bb0311262e0d68395011606224c4c00321c205da4c2c07908c525f62b481688f071e0c0ef49778a3e101a48dc2a104a1246603b800a84230d3c10848cb91c62006465880092230b2426480ec8b5b16b4881486f8b7a21bc4888778922710f42024911922a20ee465883a921b1af431648ff887a01c247ac2e50015239e4738a59147e05d450348e791ce2ae40b88b4491e710f403748e782e605bc57448df8d8618b2464c371046d22de31e869c916b00bc41c48af80fe) (q (ReplayFast.packedGroup 6 0x48240e883132415491e3b587630b8648528c8d2090c5e195490591911ea92e465c88b8f07fd491686d8234a4130a0c9048671248708d4920d1ab10ad48fe31a862f1f9d48f61f182db080a48ee26a83aea46f11ac4895235887a08a2919c2350402488e428905703b5466e31a862f1b814656366830b232942362999222a0e715bc0b449b591da211a462d06305f20ddc13c48a386260742141d19b118a48ac8cd88c504fe138c39c86f50caa18d4317920b1f7e138431f8f55050a00b47119233136a14cc19788a31b660974236844d089e12142bb9073046e214482f905710ca0a0c8df50738caa138431f86bf06ce1dac3cf831305ea0cfc1aa81d0914741cc8468d15233e3a6428e88a321fd48ce44990570626074410091fd865e077a631c02723f9231663188c5050a09fc31792330a5e48d491b8433080a48e6235916ea46f48c48d9d1b3111548d68b784c108d611b42418409080a367c2b5908d20e603dc22252339c2a48be29587ae936b120c9178c5f1369475e297832f23ad48c629591bea45f18a432a84830d2a1134228846b0aee10243b5876106ce0e842e482370f0e094c37481d2a45b171c2405229899e10b28ccc01f2331466e8cd9229245718bc80641f383e61e3a914cbf3241718d4317900ea337482c631919b1189461e0e982f904a6461a913c35b0451482e631863d24162312912c52f24470cbc8cf520ba32e466e8cd92098a5e45ba901c31305ed466e2358913081213ec31a862f205e348c28e8587003e3a9c8cd84e8a3bb18d43178e2e87c70f8c16d82d7039d437e2b290de970b10f45c250df8be615225fed0a723c12e9e18c81d08abb1d4437845278866148421744e389c6157431b8bfd23ba18bc31a92090cca121c2458eeb0d96001c01b90df174e37e442492030a1e42042935209850e0a2c76480351be547768ee8665090e122c77480371be14776143828b1d8e00d46f850df8032437c01c80371bd1476e8ed889a97fb157431b920917fa4774317920b090e3baa905c44d1126417c2828eeaa2ef14cc8cf466d889a19b43414bfda2ee191490486370aba18d4317920b0cca120c2168bfd021a480a905d1770c8a482431b855d0dea09fc14581fb03fe0d5431786350d96482c6f98bfd17f63c54911842d086210ec21c87bd0a7a18943bd86eaa4472fec5fe84a1021a48728bbc62f241218dc2ae91dd22ee3b241438df3021a18bc5fe920b0c6a1b2c90190630a4e35bc44d825d23b54776235920b081119968ee86650ce21a0c11a90dd11b5488611581f6a2fb121c282455d8aba45f2900c32505ed157690086cb17e2157290fc27f0471487636584f709ea14dc8fc521b893e1d9a90cc7690ec60f4c3dc52178ed61d841d08786a42b0e9c3c3521386b21cca908c10d05f148062ae84e30c6e3c2432a863f09c648028fec4891369473642982368abb18dc8fe91cd24121b2c3178eeb241615748e18577241b113c2358408a387043427b455d8d96224c82f810d241a13d2141c02d209a077c14187010dfe15743c7834f2385483e278920d8a42101c21991bea41718bc31a850f1e294826317863709c63c124dac9b50821149e27b84030aee149a903c175019d47f631b91fca40b143c20351fda3fa18bc46e8f1309271b2c24952038d9610ec21c8f1517f6143c8fc84f6a40313848ffc6351e1547f6271862f1e0921b6365810b0a2221b427b84030a6e10e48fc51fb8aee14848f951f98b22165c31251f78ed21e1c1f387aca3eb143c20451f38d9613e28f8c0f50159478600e800f0f9946862438fb120a945de245828b23b945c626786b889c718dc27191e122de18dc8bb84e323c211ac3178eeb080a102421984fb2342472a271c52f22de14bc8b891770c6e11b423580390c8a18bc27189131ade09fc14581fb03fe37cc1aa822b00ea0b6416980b0a3df22ec2745177a2ee45c28f6c65509c147ae27f84e6a3d3214c8c344c18b0e13028f3c8bb08a147963fd8856a3c71f9427351d7805205628b8d171239a475c8be51e18a56477e3178eeaa3bb11344e0889b0cce476e86e8234a3b310f420351d78a5e0a1c271916e8ecf10e421644e388d619c4332823510a2215c46888b109c61a0a3b2c7670c561d9237dc6fb0d0147563178f12a3a70a2c11a51cd8c6e47328e8d14d1d91473e2658404a39b18bc76451cb890e103a8e4c01122d5471e24191c5832e038a463c8ed118d470e39680eb123d4706142802503c1416e82d8234a37f00b420948a7892e229c46051bd880e10142b185c70c4946ee2b38732a2e319dc8b888c4a37310cc27d8406a2e318bc8b851b789f6139a8d8c367064a0bea8b8c7d3236218dc77587af805a45c43d751b5802643623d7c58711c2113c455846b20be1eba8d9d0a711c146c629586371dd51f4e36687d2a35f0a1411a44e38892102427d84e2a35b10d420951ab916242048d4c58722a1469e10081ce98c718bc63151a5864a08040fe5077804e122483b844ca3471014204843309f6104c8d0d0b309cd318e3e58c6118c645dc297858711c222b444a844f0c6a11b48178dbf226f0c4c5419155226e074a8cfc15d001e00740ab90f30f99467600d90d8a33722cc8ccc00f0fa9465e32a90aea32b0ddc17c51938caa464631f84e0a31f1afc32a876b0ed21e7c3be83fe9507) (ReplayFast.packedGroup 6 0x4bf640c888ea5f7158c97cc5ef0c494bde3ae82faa2f31a7c353917903f54bd62cd8466a5e71b3417c52f1879617b40d252ef86260bd2976c6cd05ed4bae3e881dea5d301d40799153015e4b9e1d48554a533041c08082cf25314b9603e865b08cd4b7e33592dea5c7159c39a52538ac613b42a446098c06181c304873d076e494a970c3630e6d0d2e1a586d503614b7e16286aca5bb17c496b52db81c217cc96cc3d103494b5e1e987150f514b5632f8251049a0e7416a827ca5a70eac3c252d18d860c3c17a52cf8aea05a2966c4e10f0d1b8637083a70c5a19543c2510b8d8a442a965c077049a0f2412752c98b82171c27b52c7816602bc16a8104a58b04fc09d835d2275492601190c90342033c8ba815894d329a4924486d94d221b28c7ca69231d46f653491bca43b29a490e51f994d247e24dbca69136d2656534899483d329a40f4462594d218921ffca6907fd4b0e0138410a58315dc2418468a57f16243a452bda5422b9a95dc17114792c3632b862c96172c2c586873b16114ae62538468a56f097411a52b58a3e102259bd06304f12b2e4fe814512fd29f6362911c9487290c565816f166d13be24084ef081129d64f58a7d02e629d2959c4ed08114ac605f80bd23b54abe079806ca55b14bc26052ab80ee445a537c90510a608dc339874694d329bc53452a986e208e285fc58b217d4a9e299832f0f054a965308aed028e2692951c51108114a865a1816f14ad4a7e2aa80b495eb1dbc57a529d8b160dc486b529b80ee02c294cc07b04994a5e075887ea52b00e40fe5293832e09fc07141cb83960562948c78b157d4a3e3fd80cea197008c865528da3ca033a945caaf152a05344c6528980fe093a943c07f04a143b603c90eca50b09d405652838866434a537c62f14dd434e244802718db434c2264b478d56121c5a34a6f98da18bc5375281807210ba93fc26b039d49f6018821700e11bf63c586fca4f7120c3515279839209d2479c03311e5435686a844ca4ef08140ee5275a2fe215a939c48314ed476e8ed844ca4e30664067485990b208e2937c28f004a0772936c033085d49ae412887c953f421442b42438802090a4e5c9cb028e2a7a934c0e712991fae3f5888ea4cf085c932c03103f5498e010905ca4c31a6c3d6525f86b21cd292ec0050206040416c8070a4ab06440ca83a5027949362df85a2a48701f40055241875209e2919c2d10d71473601c81fea3570adc15c8039059a07f28c3c06906c205b289bc43b080d4176443841098cf0be417b8367064a4172632c0e301b631561678106918b007c67c482985c20732338c4870899199e8e6888883b70a0c31784e3045a1bd40ed8c5318aa482c3338f5515060c4c89b81d303a20b4c92a4667850e0c4c0e981d1065e094c91941db83b618bc31a828309c608b433882010cce085c4148d250212161c2978ea917fa13aa414c3130d7e084c10b8215088e1bd40e9925504e2493428e85130a32276c8aa882907fe0f6c5eb8b6d0b3e1524297815d0b0e277a333c62f0c6a138c36686671ec246ac143802910920772333c31303a6094c333832505ea0d9c92082368ccf074c129852f2356215c4778667046919c633892428df714bc8cf41db8506199431784e3045a076c711920b0d7e0c4c0e981d105a623120edc4e3050618bc31a81db0ce2085410986fb0626319c6329195227e0ffa3fac7f511351bee8d588570d9a461a338c1cf04a646ac42b88ef046a09fc0fb83250a5e199e260867d0e01076e317863509c6490c100925d050e490411a86670ce246ac8b7884911b21bec0ed525d9ec249748d586bf10ae461a921c1cf03a2094c92e8287248549761898f608ccb122c1458664a4ab1afc0e482790efa1bc437685130e69494e3ba8825051119b6469889510a6122c145866d0469494686d8236a49f060404d890f8fde1f22141c90f0506138c37a862f0d9618d4927902ea2ff00748bf51a784a6469a85dd0bb046d243e4878282a4570b4c13c490f8c5e243c92884e30caa1b2c316863d24a6495411a823904a609741b381cf03a6491c91e86970f3a1e7c34a86350cce48fc9158489163149564289057247e0cbc826525389c61b2c37a924e921f18bc27186550d9618b431f86f5121e1b2c927525189c61bd431a862f24a20a14929925504ba0c4c71792571b81495627186550d9618b431e86f50c6a18bc928828524a609fc92a923f1c5e00b492e81cf040204341888ea924be418c1b38dc1046e004c86d525f821a195436592470f3a1e7c34a922b05f60c940ef80130fa1497637a84e30c6a18bc92886550d9618b431e9255247e00b41428e2f24a649741b3823710ae04348318dc1062246d4754525d89c61954365862d0dea18d43179251050a494c1d18e2f04fe08b4923879d0f3e1a54915808313620694070525b8f9a20b40bc525589c61bd431a862f24a20a1418992538c5e18d4365822d0dea07440e982d324a638bc92a925984f2495e0869062a4ab074c1ce86cb2421494e287924da49a101a928c6550d9618b431f8f61249f143c2038313249b074437783630f7948ae6e08e2f00ea48260d280e285074824141922aa4930e8c16583fea32318f42164283a322482414184e324920804317920b17e63efc01681dd108a214c11a825324970c4c0e9524989c6))) (q (ReplayFast.packedGroup 6 0x1f02107c61b07ea1ce43c287410e76188c1fe86770d722cfc33c81b912c619ec0d98ab1036a28dc5a185bd07320f0c0db89d30f6206a41f692bd0da2509415d81d5041e2bc40f18145164d083e164804d069a457410789170d561de2a12cb390cee508c31183fd0d722cfc0db89d303662ac49eb9424a57b186c1fa87390f0a1d0439d8b390c460ff435c8b3f03662ac45a181b713a6185495e84bf284b0a840a286631872305c0a38a76a57b129c95e876f03322ed295ec19917711d060d981b50e821cf495e473b836606d439d92bba5762adaa11c6150c4601ec03f84bc825304a40b454218caa18fc88c541f88f243b4233939903d210128f5c353067d472e29591ea9f63121c2038409086611ac7d891caa50b0ff41fa81b503724a12a0ec3d70d2e0aec32187aca8370b2c13e54198b8a1552973c5c525cd505e1ba82f90012093aa0ac1ed02f105b61ae81350ade05b2a09c2a103f5504614586828ab3156436981b0a81f17cc0d253498cbe4d22a06c35f0dce1cdaa05c2d5020d502628985190c49501e32c82a904a150163ed932f2321500e01687d4a257122c147912aa80310bc2668430a7ff00040cc8152a51b4a3411c482ba1ee162441553fd88ce132c23453fb8b821202936c43d24d94fe600d848b17814fde44d8450a7eb170420384d303254fce18986c30de14fc6152829707fd4fbe23c8462a7db196c90b53eb88b6114c22e936aa6470f1c0e9932303a142fe24390bf20a94bee26586cb25921b2c8f992fb09ed4fa632b8468a7cf13a48938746a7cb17242e68408a7c70ccc18482f4a7c300dc06d53df856a03629ddc43327754f76297929085db0bb431647e38f2e1f8a598c62f172d2cb631f82a30d412b6e0dc81b307fa0fb406f80db006a0ad24f0c1b3036e2cb456d814513c127960d981b716622b840a289e4a1d306cc0db8993029a2b32532c1b9036643a24d3c9a7028e29929edcb6b086a314a9ecc1b9036e01aa9ebc1b903664f5601b84a701b54f4e219806ca7a306e40da80aca79f06e40da8c78a79b06e40da80aea797311c3178c44a27318ec89c53c987f20ff4115803104454f1e40f88a0a78b0e643ba53c384162fea9e0c1fd277f188430a86430c8a15329dec6c305ed4eee0dc81b7040201340398b5aa773120c06d53b78d9a0ddc3b153b586ae07f29a3c35b06a607f2070c627043e0ffc1349347049d037e06f800501c14ece035807109b625f29d8c1991bad4ebe4a48145125909ee1978c1084ef09dc1f9827aa75b009c2448a8ea7570d4c0e853a980e201ac2b284db0c49153e16484c90d5d152e2a7860f0a9516e61aa85b8a63f0434367931f1f020bea98fc6cf021a0f4498f81a70bda13e29d3c47908094e962b58563085d4e8e391871b0a761cda174c2e903a54e86306861909794e7e2e285a084df09bc13883fea73b0f4c2f887150f594e6e96d84308f770e9c3dd539980fa129c232535388621a84351865525b948a69a992290d7148ce168923326a64c128b4c0350c7e45a29cbc64322454e5632b84ad08c94e4e29684e6a7230b540e751858c7e00c410b8a5924ce46140e882ad271a29a29c7c15d023d133e26786b4a51f4a3c46c538d80624e341ae81d0a71b01ac488927ca7171e043c3860d0b861eb43b5538987b217e40d353878b861e128bcc63f22f14e163c286f0a707093c128826904ca4e0614f83fea6c309ac126824f25964d829bfc5eb0eba1ea29bec65f07ae0f34943537b8ae215b420353798cbe0f3c1e39286a4c30f5c93053778eca1dac35f8786a6c701fc32f935f03a6073c127839b26c54dd61d0824ea6e717d49b8c3d30f514dbe03f865f26d64d2234ec69d0d4e0b441d741938bce18942b28192a6db26542f784070ac618929b5c40908ce10142b585e90b7e133431253698cbe4d2429a842d08624cbe2f3932ea6cf135c083536184d649fc9ad936103a549ae9358774a6c30e6c9b053658cb209329b1c65f251209341e49361859a0ffa9afc1d306b6073a9aec21f03a14d6e135927f06b6074a9acc00723e613dc9abc5630a994d56418889aa60b00e4982535389b21ae29a8c21726994d3e01a863f055e07fa9a6c1cf074607429a5c03908614d2603f8464a68f0e6c0e953458b0a13aa9a1c3a503a54d0638d8723267f159c39b533d8bea1eaa930c5f524c1473632291cca677057402d532780f60a8401a86590c7e4c9c48d53398a56130299bc3ab07fd4cd62cd91f2a66709441ce824ca6630a5416d82d703f6001412644dd89ba0b7435c532f8aca26da996c48b08a1235647688d4a64b191401c932486f30de4127532583f64c94128532b88ee10ec312532980fe197c3228039250e4c9e0fd9325849a0f1c991c35526314c86128931904994c7e1e885f3034d4c76245912b88a244ac067531b8bee17e435352898cbe4a2298cc2d3073a0ffa407c4e9101e22ca98bc1fb03ee189c1e38250a61f00d49875313837206dc0189312a62b06045e15313842e01aa988c1b903664c3a841c1b5036e0424841530f85420362986c1b3036e417c82b8415213205340a88982a61706e40d981991291450e0da81b7228527660dc81b3036e276449680bf132d4c2636784f4a60f30cc62692a7182148ce267868d24654c16322842ca607136435a53018be6068a97fc159082a) (q (ReplayFast.packedGroup 6 0x17863cb85bb8cc631c22dac61507fa0fb42da45838c2a0fd430d83ed0f0a1e1c3a585830f5a1c4c27045b58f5a1eac15a86c50a0319743b4436b8c460ff434586b8807f07cc0b781b90366252c01f81898592062201fc1f302de0c0c0d9838b02be18840d4915d122e00fc549836b15ca4b8436886e50e760ed63ba8ae686d707cc0b781b303520c0c1c5820f15c621dc438915d122e23f41fa861b076a1e1c368836a807f06a40f9816f06060e2c450881f0cf2044c01f8160876b07cc1c5816f02be06cc0da83f507fa1cec573884b0eea1b543358a9314ea072413a8373845a0dca1b7c18101e10c0e0d987b70313083c571403f836607cc0b7862307fa00fc3db83af15c500fe0f981b302de19e40dc894b007e01043ea88b3009e2b0c08982fd071606a40da915d07ca22e441d85bb148606242008ad6831316ec0dc81b3036a188c30d81b709f616dc0a0898b0312020c4e38481174601f49ea850115762f2a0f9c67907f206e40d981a9036a0fd430d83fd036e27fc49c83b503e6295c3c386d106de1b943718a27028229241c383490232156c5aa857d1416083c52982c91142207c8968161060600f40dd822a8afb013416393c702c10dbe30d83f5036a07cc52b87850f0e1afc36881b313fe0ed40dc89390cf2188c1fe8a5506a215841d78a53059213242be874b06de0e241c38a15144e18b42da8a0b009a193c39688f906261f7413e808301e116d61fc83f507fa072413a827d044601dc0f3825086df06d40dc8939059215841a887b50da206a41b745838d2e13822bec1b5037224e41fe862303e6295c33c8a5506a215841d78a5305921ed430d83f50f0a1e1c35f86d1036627fc1da81a90ed6197432a82c106d20dbe8ae88fd06d7192439642c1985a30a43558c2a83e706cc0da89ff076a19e41c6836b14aa1db41a8856103e61d943d981b5037224e430a81a90c460ff41f683af14a60b24264915d11fa0b0439591310dea19dc3d642c1836a0ff431183af0c92294a0f9c7b3036a06e449c81b313fe057c30a81a90c460ff41f68c7106de1ea447385e505820ebc52982c90d5607ca160c1b3036a27fc2f287b3037224e40d482c114a60b24264915d024e23f43b9872c858306cc0da89ff0bca1ecc0dc89390352188c1fe86b90cee1e3c48f8921124603ac8ae872d05821dcc51087df0d1a1314523436f8dea057c63887b3036a06e449c81b30352188c1fe83af18d6294c164864d0cd245745208a4311fa15642008a4886d70e343d9876d036606d44ff83b5037224e433c815f0c420fe40d4862307fa0dac3b288e718e20ebc39a873718d6294c37a86d10d560b24394891d124620948ae8775069216d451386e714910dae3b686210c2a0fe41f6836b0f5a1ea439986550d7e1da21b5c1b3036a27fc33c8707028a28b20afc615036a0fb439c815f0f520dac383870506de15f433c858302de292c0a88a2c8b0706cc54e814d15b115f60d981b70c360fd439c8785037206a40da862307fa2ac44b18b43146e274c59e8b270f6616f41cc85570bc20d1c1dd83af167e0b24264812686df1ce430d83f50f0a06cc0db836f07be15f40b8928a8afb06cc0da89f307c30514514436f836606d41f0436b82be186c1fa87390f0a06cc0da836b06de0f860ba81730e7e28121b7c7390c2a0fb43d486f50f5606e40da898d06de15f41f08171126a13242628a390d1228c22bec3df0ac20d4430d83f50e721e1447287b30b0615f40dc81a9036a188c1fe87df11f60ebc0d88771024e1d040b88935059228e23a0c1b9036625041648ab286df186c1fa87390f0a23941ef861507da1eac33b87a90dea1d041b7498d836606d455a8171147523960d981b525751d060dc81b507c205c41df8935143a13243458a3887c306e40d9894109921314559868915550f7e0d981b5036e25e40b8898c86df0f7c1ee83e10b0615f40d981a9036a188c1fe85610fbe23ec47183af03621dbc3568ab302e228e21b5c7390c2a0fb40af87ab0cee1ea437a861b07ea1e140dc81b30352188c1fe81b7075e26641b58ab112c62d0c4e98b41167e1ecc1cc83510ac20b242648741033645721b5c1b9036606a41b5836f0cf205bc5728ae7129623945714999837206a40da81b7146e295c52a89391302294c1b5836f11cb1ecc1a88561059213248ae874191fa23940d8876f0d591cee0b785bd15cd19e60d981b5036e26640b789808aa71ed41a88561252e1caa0afc61b07ea1ce43c281b9036606d431183fd11ce1d0439d896302be154c16488d68aa706d451b861b07ea1ce43c28b430b7a0e640d98ab10bca0f0c3d881a90c460ff42a9915d124643e437a867911af0ebc59f4679835206dc4e981b912c618841fc84c9024e158439a8b408aa706cc55885e5078606dc4e981b912c61ec431083f903520d1c1a88349164e2d04591820f167e132439a940d0dea1c2c59d90f9167a154c46b420f8c460ff41d7415f8c360fd439c8785036606d447387410e7628dc5a185bd07322ac42f283c3036e274c0dc89630f6218540d4862307fa19dc35c8b3f0cf60b24264867916162ce495e820f096e12f405b8b351182049c3ee815f01dd2cd62ab855f167a105c59a52bd836e274c0dc896303662ac40d483fd07da0ad415c80b7028a2c9c0f18af1009a0d343e0c0ef0fba) (ReplayFast.packedGroup 6 0x7cc39686350d6107ce0d9810f007e060c4c686491565067601f83df030626340d981b5021e27cc2d886150352188c1fe83ed033a07cc35c87ad15661bd4324855283e7188c1fe83af0366043c33b8189007e0f7c0c1898d0ac206d44f985b1035206743ef88e315661d0432486ae833b00fc0c1898d0366043c30a83ed0baa16042bf85d7155e2aac0ce8ab303e61a3c34a82c705121ea4386862c85131e5c14442c78366105c2528aa70c9a3112144c6210c2a15320f9c61507da06c63d687ab0e221c340d8865b0c5906c630a8623096e1504621419d8c460ff434486b8830706240d9810f007e06d40ce81b1030617542ec8aaf0422239a0c4c1b3021e188c1fe87b7031106c60d9810f036a27cc01f83df0c420fe42ad85570abe2ab45578aa70422239c107874103621cd439b940d0e161b8c5468a9511ca0e4c0898349077a220a0d8c1b3037225040da89f3011a1004554419d836606e44a0862307fa066e2648188830700fc0d981b5021e27cc2d881a90fbe21f448a8861030506261d78ab2830700fc0d981b5021e27cc2d883df02be18841fc81830da21cda0c1c1b3036a27cc1fa861b278a2adc3c386e3155a0454283410f807e0f7c0dc81b3035206d41fa861b036e05c42ed8935021e239c3d8820f147213240c187850f0e4ddc368865b0312263437186e5146628940a085ab0ab6046443e8bcd10c2161c2814189836a00fc0b8820f1472176c0d9810f11ce1ec40dc89350992186c1fa81830f0e1b443c293770cb60f7c1a885610c9206a4622872d0af64a5a0c1c183036a00fc0b8820f1472043c0af8765030f31c463a86ab18d5060e0dc81b5007e05c449a820f147213240d9810f11ce1ec40cd85db07be057c31083f903520fd430d86770f1e24840c2878511ca16bc3ef8561131a060c39b418587ea186c32a937683071b4448e8825124206a40da85af0eea1f7c1c9855b144a1b9c519410f836a00fc0b8862307fa043c1d78a38821f066c0da803f02e20f7c0878185030e19dc0dc81b502e224d450e80bd09920b243db85db07be06a42b081830fbe182c43488e30fc20a4c35780ef0c9e05140a1909900821f420c1c1b5037206cc1fa861b0b5e16ac2bc8a3d14661e143c3874b03061a5406f850f1761061601f8171036a18541f68184821f00fc0b88615036a0fb408781858f5a1eac37a86c5030a26340c485af147a1d2c0c187110e2628d40a88a28831300fc1ef856106a206e40da8171126a132416487b70336176c0d483f50c360ff42a981270fbe193c47d8a0903621b443c388e50ed2184c1c9865d24f228920c2c1b502e206141ef410f837206d40b889350bb60f7c33b86910d2e1a6c51880bf0306043c0c3c98d030b160c1f0410f8ac2043a0c1c1b507ea186c2d785ab147a28cc36f8786821f06e40da893509920b243db86210352188c3ef88730c16238c88987e10d5e125c077864d081600f42228a2e807f00fc31183fd11ae06dc01f89d3021e2d042b08351031206d451b81b912c606cc55883f903520ff416484c9033a061c1c88395030606145918afd10f200f4026913515e106760d9819b1561061e0ce84c90592049c1f281871002066443d410f831200fc0db89d3036a06e44b181b31562057c31082c7021e0d341a3834915e22c9c591820f0b062cfc47384c90bca4b840db89d3036a28dc0d98ab103521b4437386e516764a842db855b24d5062601f81b31562057c0da83f50c46186c1fe87b70f621ecc5ac8b3f11ce4a843a586b90d0e4b32087c03f06060b1c08781b713a606d451b81b912c606cc558815f0c420fe40d483e50512208c41281f315e2013443a8b3b03121cda0f9c03f06060b1c08781b912c6057c10781f309922cfa181c1b3156206d41e183bb11ce160c59342c7836a00fc51b81b315620fd430d839107322c8c2f092a083e706dc4e981b5146e06cc558862103520a2441292e103122cec2db855b033a049a0c4c6d10dc64a842de8774821f06e44b182c9041e2cfa01fc15f037206cc0d481b50cf207cc0b7838b129600fc2fe86070c06156c2ab856115ae2b64572810f0422239c163830303124572181c62103660d341a48a6d15261b9c97042c78c420fe40d98923122e1e4437a87330da21b8c1da42118c420fe43828734821f06cc0da83b1076e2a742c188e6807f06cc0f9816f0372252c1c5867902be0fe40d481b507ea00fc536804d058e0d3418188e706d62b8c3db84c906de0ec454e858315ca193c1ee887901e2043c08987fd152603ac426872d04221b440dd832287bb0d34163804d036606d41fa83fd0106022c0c08a7502c209f441081bb109e08421b7c34d058e01341f2857d10020dba1b5c1b90366252c0d4862307fa1ae4344836b159e037c54484c5140e0ecc5a987c0860719e41a681b9036605bc4a582c7009a0e2c0d4862307fa1ec41db857d22ba0f940c08923100203c42ff84c90f1e2b8c33b86b8807f06cc0f9816f0372252c33c815f035206d41fa861b060600fc1ee834706a20d2454e8ae51526083c57184c90b06239c2da86f50e162b642ef879112421f7c39d85e18dca1e1a2dac62107f21cd22c1c62107f21c1c39a403f83e605bc0d9815f036a00fc1d983b1076e2a2454e88e703c60dac571858315ce16d434885e10c2a0fb43d486cd0ed1))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac3d540eb807e06cc0da89ff05120edc0d981b5076a28142d789f90bae07cc501862307fa084407581b3036e06d44ba81b1076a28143d981b9125e27e426281a90c161a940f98a0306a205843f087df122a0b24093819d13e203c407781490106004c06087cd13da202c44089eb072e19ac3bc87930da60492108c1b3036e06d44ba8351076a28143d985af036206e449784c50352175c43e889f0fbe23ec1fc83fd007a013402789e913ea084437a8559069627ec4f7822b080207244fb89eb011e16b2108c61507f20ff41f687a90f5a1d6c5ea8228833b06d40dc81b3125e0b2435481b712ea06c41da8a050f6627e426281a903e6280c1a887df11c618541f692d70e2a1d6c3d686770d5e193c4f482c7007a08442dc86a0824f06cc0db81b512ea06c41da8a050f6606e449789f9098a06a430586a503e6280c1a887e10f120d9c4fe819d064a0ef407880ef02c2052c041801301821f141e289ed024e22041cb89ea877b06d40dc81b3125e06dc4ba803d009a013c4f489f504220eee31083f90c460ff4114934b088908461fc83fd03d608a20cec1b5036627f40db819d12e907ce0d981b7036a25d42c1821103e50a2601f82890d1e1a5431683b7836606d40db89750c2a0fb43ab87a90e1a1c3c0f943b587ea186c3a68784851306d40d9803f036e25d430a83ed0f561eb43ab875b051218b21d8c1d5036606d41fe83ed016e0a3c15d89ec872b16f43bc4393a13e201400143918a5a13021c6c07908cd0e1e13f80de86df06e40d98acf12d602f458b436b80462f021a6ca9312be02f458043038c7624320cdc6c70ce9062625693e8830f0ff41f682b30c7e0ae20c2c2c90d5905ce3c5870082bf122c14591da821f06cc0db899f1546053456f40eb875e280201fc62107f206e40d981a9036a0fd430d81b702be00fc087817502e625d4497820f14021edc2648189030e19dc07588e7030a0edc3c2878f140a24742a885af071a209443987750ac21b4439b8a0281d7061c33b8189036a00fc0878175037206cc0b9892f041e280426487b703520fd430d81b1033603ac2a788e30fbe16bc2d58a0513f61e143c3874b0dbd03ae01f810f02ea05cc0d88187031206d40dc81b3125e083c50084c905921edc0db897502be18841fc81a907ea186c1fe83030dea1e5c3c28c71140a16bc1c6866b10fa21fc3ef8a75104a03ac3ba86d10e6e280c1a8864f06960f944f489ef076207244f8833b04450c0e0da81b30c420fe439a864914050b1e0cd81b10cee06d40dc81b3125e132416487b7036e25d40d483f50c3621fc460881f0fba218c0b080ef01e21ab400980230f921fbc1638a050f0e1b8436f89ef023227ea163d2df0cd2026a0cdc1b5037206cc497862107f218f431f863b0d2e1a5439a89ed01be27e450180c117762eb45d98ba90c9a193c9534187836606d401f810f02ea05cc0db89750c2a0fb40cd81870f5a0a26388871303e727f40cec14d13e1061e0cd8627036a00fc0878175036605cc1078a0102be0fd430d9377030d066e0c481b5007e043c0ba81b9036605cc497820f1402132416487b7036e25d40af83f50c36066c3c38a050b5e0e340ce88e70eca0edc638866913ee07cc2ad855f13f610044fa41f3836606dc0da89750c4206a443981270aa20d1c1a8879113e2280c37a9212833b06d401f810f02ea06cc0b9819d13de186c1fa8787140a0e342d78189037224bc1078a0109920b243db81b712ea057c30a81a90c460ff41f687ad0f5606c4362876910fa230432d865d104a1f743bb86690cd627dc53a848104ea020c0e480f1009a27a20cec10f036600fc0ba8173036a186c1fa8787140a0e342d78189037224bc1078a0109920b243db81b712ea18540d483ed069206743d686f5036221fc09380eb07620d2c4f88583140506c60da81b3036e25d42ab856113fa0844501419d807e043c0ba81b3036a05cc30d83f50f0e28141078a0102be1d942dd419b831206d401f810f02ea06e40d98173125e083c50084c905921edc0db897502be06a4368819b140a16bc1c68775122a1f7c2ad85570ac227ec4fe8a030dce08444f788e7069218220cdc189036a00fc0878175037206cc0b9892f041e280426482c90f6e06dc4ba81a907ea186c3c286bf03361b943748a0313f618b488e83510ac216ac3a587df11ce0edc1f283690581066e30d83f50f0a06240da803f021e05d40dc81b302e624bc1078a0105921edc0db897502be06a431183fd07da27bc1c383490336239c9bb83b70cb619741f2915d1002248c3c7867b13da0ae405b887b0106120413c89f7011e29d20cdc61b07ea1e1435f874b0c59062601f810f02ea06d40d981730c2a0fb42ea85d90b0215fc2eb89fd11ce27e40d881b5007e043c0b981750366175c4fc85d911ce0fd430d869503120e341c38a0513de1b843c34189821e00fc0ba8173036606d42ec88e70bae27e434d89ed07661a5433b81b712ea17544fe821114060d442fe81b9125e083c50084c905921edc0af86210352188c89883e50c9a193c400882313ea27a420b8445051200f403192dd188203c40b081ff081e004c60f8183a806223a087c1b90366188c1fe810f1282066c107803f07be060c4c68561035206cc0da810f13e616c40c4819d11ce17643ef88e311f60d440dc89411566) (q (ReplayFast.packedGroup 6 0x2d4a43ec65b10f90ba600382ef05d209a41de47718cae1dc2946c3a9031d443688681cea517122c8965287a0a64a0601490daa4f3190453e526b840a494e012910a945f0094517521388d60ed2908c52121ed463e14780cea31b00a40cc848b17a9461e0848e7ea30b042474c439f873e063a89ac27f064a4732899c1091d3937760848ddca263096c11a512d85162772889c5410861442e3e8926ea1f312c42508624a17b150c2588430a17717cc06d50b5889e4d540be50b3850a49da838c5871166226c47085210862120c22847fd852a1ff2635c0e502fe02ba3fec29f0ff9319e00e8c9a945f43645174bd5851e2d4a5acc4df03b5227e0848e6a90fb21f42cc8593113d2d56011828b24892d4e94782609687008c3ea4a25a2b612cc157934f22d22d0c51292da9687456c25982af269e45a496d806708592d06416817c967722c4477487d88d221f42334b398a7610fc2174b35803a328a596c3cf05652c9e253855926d12c2e2348b0b08c92c8e259855b22b60aa407183cb281d274e0038009095a274a58bc71f07a64cf2585c453260a4cbc2ab4b018a7610ba578c02b086a0574105805a95cf04340848e9a95cb082c0ee4ae3821a04247454adf89fe13a216ec6b726060b7416d806e95af11b483587f58fea113a561c48914164fda55dc3590e6d2ade1e581a49133122444c4ab58a422332559c37f04a12ac62359152955f120c0714aad8a5a2382555c48913b92aa63f18f8127121daa486cd711dba333478d890d1be92a9e015888711f52a8e12e809a953b097411b4a39833228e254ac5f7034929c62418a7095271e5c3b54a8d84ba41a253ac2ff072529b647d90b32725295e0c7839f0752093a488c06b122201c252ac2d7075d294e27f9392946310cc5184a499e6e097c6bd40cba192032a523c56b0ade4aba3ffc0270bf610420b0c7ff02c1290e11481cc9483124451ec28f13b928ee241868a947314cc0ac4a3784fe1f0c7874a35a0ae4292519c02b09220a2c0cc928c946303940374a2f90ae46ba516c28b09223032514c02721b1289e2cc84be93a7274c2344a2585b2267a510d0f523ad2876079806a9417009c3ea4a09842e45a2502c0e50199280e3ea89f293ff0cd40ff49fb82aa05641a3816093e7223c459871493e314b485a88fa93df14ac20949e9840201aa4e9c55b05524bc4071499f83f607fc1aa822a924700ac491498b81e6001c4c549998702093a4c6c5870d5d262e95783b7876e01ba4bac8d700d525ae16783fe92bf0cec8884935805224d248ec007001224724a0c33b0e3d24e6296802b082924d61439244924714b4490d0bd27250de61bc83810f8616dc9f8491f867607fa48ec0f3211e036c48ac3d503492436154908e91ff161c3ea88b309c9239e24188e691f714b489948f9866207fa473c4690aee1392472c2a303fd238e295841491af276c0b4857300dd232e30686170a8d230e05680b10b9e15521edc3ff07b618842a348c18bd2493245cc5210aad229621984832609228615c91cc913f01e423a862509321192441c38305f521fe23484650bce230a43ec4a308e902ce056918d016521ee1af873690f30a740fc487587360f82439c4a90f5121be296802b216d21a623285e90b41218e19d81f890c30e8c1cd9288909f0c8c1c0835307c121361e78a68909700ac237483b8a8612f223dc3c707fd11d623a847a90470f1c1e491cc904311a49fe92f8903f0f240ff47fd87fe0cd410d81fc8fc717b40d147e1836e06d409c47df80ee0de23eec5c30efd1f0615193328f2718442d14773821a1dca3bbc587089d1dd6084877386760bda3b8c4a508d25014232475780521f523a5c28724ed1d0608682f68e7f0dc4829473b8b7e171c233472b840a1ca6014832f03be26d48664715882a4b04275470d87020f7a382c59b0b4e4bec23446e58aee089a371c58721290de6136837888f711ec31246e1a65e11a2368c02b0a5a478a358c17f04a602ca357c7e509d11ab61438c668d5319049d146a5806e4d62346c02d26191a2e01592fe8d1301e4a0f4687842e4e3233cc037273519d631e93528c934c4c8c2461388724caa305c07f25a9182699291cc8c0f4dac2324603807e463a161c55f05850d2e1cc886e8593132c1a540ed859203b21d8c677076117fe1aa93aa8bfb195488545e1853e4c5a2efd40b2531176e99491cc825315bc09445d9806a504a2ebc51d080d089e36789a8844b089c1fb82248bab196459645bb8caa1f8a2dbc6c327c516d603c93ee8b5f0d5c0b445ada64e4d3a2d5c5e724a5169e32d92f48b4b01ec988458380f64c3a2c0c6c5114915fe36192ee8afb00b40ee457b806623fa1dac65f076903be1e680ee8af315b4a06455b80f6501a2acc07d27ad155e322934a8aa71914940454f8ae24b82283c10d2611140e1b292ce89930f349bf44c58b9a4b4a24bc65f250d103e2b9918687c31b3c83843df8d9e48421eec5770a4213e21e2c6c306264bbc1b390ba877b07f40ff821504264e021dbc36102d10ed603f8466872f0eac2e4878486f319741bc434b899a1012163c491051e29da0c2c37527e103b626480ed11960612144c5a70c1a1692139c39d07d60dec13942118a66104a0f9c6c30ddd06c616582b2833b385471684871c39049e3138473080a133423240ef8eba) (ReplayFast.packedGroup 6 0x53be11391c30ac617bc2a654ed8c860ceca7154eb83f207ec19d80390a9953a63c087870b2217248e154e780fa038a99fc6cf021a539c3b9857906264cfc28354e78e6a4b8c2b684f4a9cb07fc018822aa9c707f416681fe8ceb00e414e81fb05b619d2a70c3a10f024e1c2868784a9bf0e841c154dd8f5a1ee42f88226a9b70d743a054d98ad215bc27a54af8ade52ba825c6c9209652942b3887a8eeb1b243ba54d785b2041aa6ac5630b9218928b8c65522e1534e03c85a2a20f1eac88387a8a9a3172c1d480a10aaa04b4005548186ee4bcaa12cbff284a3eca5ffc5870b163f225cac07900152dfe5bf8bff04b22e524b5c3cf12d52dfe12d825d16fd029e26b80a707e6040a053c0a72901533e26b8404a99b0b3c12654cb89ae100aa64c07704d60922a63c265298b08740e7532b804a530c99554798d860c4ca3c54c3804a4362920c2d324815056a0a88aca983172c28f54bf8a5e139aa5ec64524cd4e4e9c991b911f514362869474a977004c3e254b9841610d4953447b86a611eaa5bc28703b9443600c910ca3070a6c8c1480f89fe203c84f484d86a616b442687c2832b0ccc18382f6827304e409e85cb03292c8e03d8b22a96b1b0c17c54b3821a1b3c8cf91e1064a202c17b82fd024552c62df85eb0c4952be09a8168854f19743b54299854e0a62a56c6590c7e4cc434f461f8c3e162c2c48ef6a9570cdc0d254a98a5e14b477951578cbe01fc1bd91569eb713e429f833e9ea70c4c2bf823b03a53d467b8858b1ea13d2e7a98f5b0b163d2a7a9c5891ea5470e36791c290431cec41054a780fe197c1265499a9320a22a52c6c90676190c39151eb87c247ac1ef54a3912652864688a80a93f06646fc549d871e1682a4dc54b0a92159421654998b4217049a4549780121f0aa4ac3df25e60a22a49c3e105f61b341445491875e1a8aa47c6170a992e761348b9ca8fb084ca3e548d81b22a5406e548b8a5e3c223a0c6cf0e81522601a81f6a90f1b2417d54858ba20652a41c6c90d9a1e9aa40c5cf032951fe3648600a8fb09940e7547b800e1b0c18982f728f34c8c17c54778d82001ca3384f4a8eb1b0427b5473815e134406892c6824705740078122a8e31b0428784f49043158c4105263886a498aa37c5bf0ac6179c3125467a8ce101a8c5d18b0ddd51b63178f36a8d74ff436e8468a8d30d4c1ac86eca65f4cbc23b899508d1519e204932f09ed51962c48b40a21f2054887546386420742a30c4db281550c63208f168ffb190c3fe437980f60de2070c21d01c150ae018942aa5eb133497a42e98c520ba2578c00f15e1289631e8a24945b009c51646a58d961a9294cc07725310bbe32c82eea4cf00c493346e180fa1b82950c00f25411c1632d87048d0f0fdc34353f5a7ea10221a5c7b3069527fe03d89fea17b190ca18495f8c86257a59cc037217926663208b3891cb18fc47247c18cb21f023b9c6c70ee516b632e89988b4b16b401a85a4a8bf00dc921545d806a20e2501c02b0a5a280aa2dc03112315166151863f03f5515e32d939685330a641ff545585a60eac13c46098072169403d8608a8a3202c09049ff8c8600d415085a513fe51423edc4a50fb54d8603b9360a8a744ec30b8194a8a31764150943126414c4603e84a7006e4c428acc4a722b12c9e01b8b26980709846018410a533197494c544f86324d72a26c4872671512e2418920a8574d44989821714b20994a155449865e4702a23c1091d2951160159426a887042474654418212392aa1fc1091ce150f63218a7ca8770424742543982123a02a1bc28703ba1944341543582123a1a119c1d103a60804129823303b950ce0e881d3042a09baa18c33d055607faa17cf7d0cbe3edaa16c585090e21baa15c5e107fd50a621988fa8723121c1c854278fca2ab28bdc6570605274e32f89d2922f14ac9484749a2f61d22435c52f262d1de63bc829310d6245a177c0070c7e2394177862ca84b16247de541f909249ba3a1c78b0e854fbe29793eea8270c4c45181d3043e09bc1be940f867215faa06c58708a1501e0cc882aa80b0b6408253f78be21e929f8c52f23c54fbe1979358a7c722f427353d78f1621629eac27f25514dae376935d26d54f1e2bb90a8a78b0a1471353ab80e201b49d1c2d904454e6e14592a8a71b00949c0c7d121414dfe29490a8a4930664924536b8ada1cd29acc58502e62cec2755355803a05740ab5087803e421a9a9c61b0b414d2e0cc817ca3df161c8f78776a67b0a2c11c533ba1ba41c27a9c5871ea54cae42481dea6530a1c898532786e243aa992c5f10f5528760038a1c9bb704246ed53178046066497fd2ff0f994c4621686e108612d06011819916821f3258bcb170e314c3e0848e909ceb042473a530d82123ae2984c1091cc54c0e0848e52a5ff43cc0ac52138aee484a97dc8ed02e54be62e592c6a31309a48c452f58c32184426985a108c5499e9899266a5af0a1c86c884910ae4b5a891c65b22451b862ac84a70dc24e62977c32507894b7e14392d7846a469c0ee52d584d6074a969c65d04a14b3e2c5844ea59b1bbc1cb86eca583196c85752bd8d9a4472933d35124ce085c52c81fd03a20b2c1e7934707fd4aee9a38a68a55f0f343d652a1803a4cea94cd36104d64f42304c2a10c114a5e37886eb251f0d7c9714b538332))) (q (ReplayFast.packedGroup 6 0xece05d802f04622c0ca9f86210c2a0fe4311861b07fa550c84186cd0caa18b431d8229088a1a941a4c8a312ed0a0605d8b03037206cc06c80db0d321a4c8579542835302ec11881b9036630cc60881a904fe037c06c8483005e2da400381b5036e0a045e6813b09f6248c2888c428503001c0169199001e223c54789390a42310ca388c4b0c6a311a0d4c0bb046230cc6088c232a7e06a4428885720ae15f41009083179a06e40db917f16d200bc03541a984a608d20b7d1eb0b3d02ee05d8baf21a630441428253046a02ec5d790d318220a141188c33004e0fb40d8885120be415c8e0857d040205bc4138b6882df06e40d981b700e610cc20980c3829a05444c340bba1a608c430a862309720fb40d8953f01762eb45d4802d018611ac9e68b77176654fc129816f007e0d9c11b908310ae46d45d1416f8c2a186c2cf91f50c622ee2061d53f04622c0c1f681b10c2a188c25c90d30176094c30d80c30aee28fc1b395430b3e195436580f18c5a18ec8f540c384a600fc1b3823710ae420431086152a861b3432a87771762089c316863b0a9902ee12981b9036606d405d8489181e46bc14288572102030c49f893301e205c422740f184a611ac9e68b8b012228ba061c285091206cc0da81b7052202fc4f68a2f0222420c5e540bb84a6030c0b7893715de476c22692b107160ecc14282810176224c44a8c0f20be03c404287c881e306cc0db829125862d5c0dc81b3035206dc219804f098e2d8c0788073100207241f28349152124de0b781b703660a44129846b279a02345c38b8b005a46bc142885120be415c20893bb0af905be0d981b5143e02f44fc40c384a606e40d981b512b2251c49b82850186303c0b7846b279a2e1c04884050866480e44392c282df05bc57750d38462185431184b907da06c41fc81b9036606d41fa83fd036e308c5e88c211756122486989471256480c057846b028e41da869c1b307ea0ff40db829104f2122401681b9036a06dc057846b21a641dc2268433009e224c5b2905700e608040a681dea4070fd41fe8278960718543118231096e2b6c1fe83ed056a094c0dc81b507ea09e4057846b1606480a9efd519175a057c61d520387fa0fb415a86150c4612dca8d8c2296072c0c61d8c492a2e2eda581c6150c4612dc581815f2a322eb2581c1b3036e30cc6088baf09220a3c51789b9150a0514a8a4231837206cc1fa83fd07da09e4118803700ea27a49ef4231aa7e420caa1823104a606e40db89030fa630b45ed8bb716e2003c5178c1892ab2c0c4aa80bf14fd27a60dc81b309664f82413c20b188908c61fa83fd24062864118427b978e209c5c4423184a608c4a9f908304f627a2901c253046254fc841827b07fa0fb433b82b5037206cc06c89e997562ea41ddcba3050e08d4428905710ae06e40db802922fe52dc4f48b5c84f700cc01b8b5d17562ea45d1800f126908c61fe83ed0cee0ad4a9f82530c421854311861b016e12f413d864121061b24aa883bb2a9200fc1b7836704620c94316875b0e36554c2168407000e480c28f555387f20ff491a88a32a190eee36486412a7e15042148431044e00cc31683bb0eb2228ca868718aaa309ec30a861b2a3e15042d18226aa3f0fb430a83f50c36547a13dc6230cee0ff435c827aaa9f168c01f4231960e552c01281e1108a214c1188c230b0e309aaa5cc110b0e304aaa4c6150c36167a2cec6150c3600fc979859c84f70fb430a86770f5a2c1c31180b7097a0ff415a83f9036606dc19f827a960f0fe41fa83fd07da552a13dc27b13722a140a28b02917f18543118677016e12f41fe83ed056a0fe41fa8c2316ca2f44245828f2a9109ee1fc83ed067e06e40d9848b117e313413d8b06aa9b18843118444aa970a2c1478bd0aa9306e40db89b912b2013457550e983322a660d990e91531551e3108623216211124adc631185d0dbe0dc81b312b60dbaaa2c48709162eb254fca9f0469550e30a861b0b4654aaaa0c48314c954fe1fa83fd04e948861fc83fd244145061fa83fd228154f62488414818b0fe41fe822327b102e60dc81b50302026c3f887ef105a1f240bc80b9018a24daa9dc3f907ea0ff41f68beb180a30248788bf6aa7308341058be2aa6f18cc5b65535970218cc5c944258c2a188c212863b097d08be0dc81b3045d54ce8f595318c824462a97c2850af954b611488a2aa5700fc1fa83ed070554a686d88c8aa4f304c613928718b1259661c89578c5e30da117c22f12ca255c063894292cb06e40d98964aa4b18540dc81b30c4600d406c80db055e12daa91c57706ce00faa90c61507ea186c1f686cd0d9e547e2ce8383007d547606c80df006e12daa8dd51b18762eb40af8c20aa370fe40d983f507fa0fb40db9519185a2f445d5848b051e41dc4dc814715095466a8b8bb717520a1c24391daaa2f12240af91db050a3062a8ac00120b5544e28a851b0c49544636482f6aa1f0b4c114550da6f6153c43d81d0a48700bc921550b879a0e0aa84c6c32405541e3c88680aa0b171c28f5503842a0c140e8533783a2074c1099336aa0317bc2a454ffa6f61cd2a7ec62903d60bdaa7dc51d03e54456321911487ab538c0ff83d507fd53e618981f2a9ef08749c88072a9eb53640b454f383a24c640e94875867621d43b954f18bd6089a431c64310c5) (q (ReplayFast.packedGroup 6 0x50843ad875104f20ae456d94a50d5202bc241852127e611ac27d93cb15de2d946138bc7003a003c47f413183520294098803507ea0ff492c4827836606dc41389c5131e05444eb4827904e2ca40a38a96904f05340a28ac08353185430d859f0c2a188405285490262550c366825307f206e40da83f507fa00fc1b388270c8a155c0d4848300120b9431682790e6a1d4405786ed08d64f2c577895b1851209e09880a507ea0ff450c9524835300d41fa83fd166d04c605286210c2a188c4138645026215242ab84bd232e547a098c0a5104e191401c83fd07da043436781a903f60ae4098800a83531b3c08680a52a7e420c98981a9044e13dc29084fb0a1e253c1dc4977a33e2da24a7d4b316da18c45b9493f89160a2c5404827aa7e420c05288270c4218542a6862309724c4c0da894f005625a449f8b6916ba2dac5af848913b2291408a8920927f25a4015908312ee2f345d18489127d25de4b4815d22fe478442b90a713b2467c5d58bbb17620c948e583c5177125a6296853318b5253e5b38bad187e2f2c61a815d0a5e2762413c621014a18542a6953f21064c4c113857712d22d9c6198bcb001e253c31f882692d354fc8418621014a18542a682270aee4c4c4b4801912ee14cc6268b7517762f7c244800f178125dea9f90830c42029430a854d0a0e089c31184b90aee13ec989897713b222645b4815d179902f630a8623097206e40d983fd07da0ae440080bc92ef2d74a598ba292d354fc8418621014a18542a682270c4612e4367810d2626094c0dc81b3001606a44c386270c7e061caa381f7080a0c9423589771002273c29980bd959a25a405e8b14939f3134618815f18e5261e1fe83ed03f604c415c41a98d9e0434052953f039253f41ef81a90c5925de5dd853316ba467c5d1494f96ce2eb49fc8c3a927f4c2c0518a8e8ccf31142cec6210c2a188c20584350972111411743b3939a272437b89ce85031f9c3e2427b896e0ad406f42318bfa550a098c3b30c5902ee0dc81b70176253c02089a4817706e40db8047008624a2052c0a52a7e420c11880bb000a00240db81b904f601ac0e4859d06ce094c0988c21181e2f2c0148233046e0a1442b8bad21b201d4140413181760014052953f036e06e413d806b00da10cc10090830262199c60992a718b618ec1d991188ccf09eca9f80bb036e00140dc806b014a00240e4859d06ce01b421982530cce14b43c183252a420bda333cc0b0cce23ea49bc489175109eea9f8231014a420c31086230c3609ec28f90e6904f465caa1427b87f20ff4a9640a5aa7e420c05d8009000a08c412986210372188c0db86cf104e02946198c11175e2f340168075171a004c0c091b50f9221243f7809b08d606c40358a0e836308040e4920121490296052953f210604c41fc863b07da0cfc052953f210604c431d86cf01760024002823104a6188430a81b90c4606dc17b82fb0a9a06c417e81c906ce141c27c807500d613ec2bb8445080a09ec45fc46b147d1e0e1fc81b907fa06dc100822927a61e0a413c0b703611a4e6088c0b182e0a0c60e41b18462185431184b907da06c4052953f210604c431d86cf0176002431083fd0a9a47ac27c84c9292104c605d823104a604c225dc285185904c60dc81b30c2a188c25b83fd07da0ad406f80050262200401186930976209c142828b1831209e0d981b7046a26e4542885120be051c20a44bb87fa0fb415a81b5036e30ec25d8bcb143e26e40888b5490031a94619954518751a96244849118911a660d981b713720514542469387fa0fb415a86150c4612dc0d981b5036e308c6168c21178e12245838a1f13722a140888147151d19a68d783bba0b24702098c1b90366185431184b707fa0fb415a80df07750296367953f210602ec00480050462094c30a81b90366188c1fe83ed036e440c1d984b7056a037c09882f705f607241b3806b0352089c29080a5080a10cc33483bb87762ea2334c3f907ea0ff41f683e50cd208dc5e2927516c519a68d7885110ae417c8df8bcb22fe2d9a1f2c8bf185902961fa83fd014a09e20d4c75f2a8504c60dc81b30c2a188c11880bb0d9e440c1d984b707fa0fb415a80df001206a428384f901020fe41f680bb00120cfc30a861b29a61d7c3ac81310af24bca1ddcbb707762eaa1d9c61507ea186c1fe865504f2534ca9541a9837202ec00283fd07da0ad430a8623046212dc96d8521064a440c36780092a7e094caa1808110b60ecc16f81a901e2308c6198c1118920a142488a7687674acc01f41a987fa0fb415a832505be1d440e8820101e206a46058c19181e305c9ef9545145a2c1c3348b1c835300940ef8849108a223442988cd235e3082078cbad176e2eac5d4802d0d5902eeaa180f107da0fd41fe83f92a7e420c5e28231181e302c05d8b0304a61954366862d005618ec60e853302de0d9c11b885110ae417c8bf84152a822d8a0b7c6150c360fb40b7803e81e308c405d8b032a7e094c30a861b07da06a461095430caa420c3668bcb0766215c11b8367007e03c42cf43b3837206cc8bf8b67005e299406c86990c590a060098b8a83530a041d980bb005e001c0d48b030c2a0fe430d83ed2a86167c32a86cb0c5a18ec19f83e50d260d9ca4946938aee094c1fa83fd147e11ac9e6827887cb2d9461494b91861) (ReplayFast.packedGroup 6 0x120c06f49eb8a5e204249ec1b9036606d453c89eb011a24f260fc57710dd30561c18a76980f43648304b8196f2420c5c04c0397ca0dc46034beb97c641345f54b57805200ac6074b158046066492d4b0798160dc460f4af389062a3a53ec02917564e046164a77807e18549a94a65a21e1f22522c0171021283e151936493af096411a49cd806201b24e4c0a507fa0fb432a8b03057127060528b03030d269e287947484f718541fc81b90366188c1fe83ed036e08a448188b504f526460858a4492cf06d40dc8c7903a6447c052404380f6010a4abcc790149254e4e68147165d209e3c387608d5302ec4aa828f16e11a3602183fd07da1f0c4c892bc80a706e40d981b7128601244924043837206dc021802f14ca014c346841900d91a360dc81b3008600bc06c82a904fe29942418583036e4f64100806d08661aa43468c57182e30e449c90c70af91a36346802903ba2124446841112ad1aa6021810d11691a366078c19182a00ac6014053808600bc02992c1171d014e5838043837206cc021803701b2036c24189e90ab229dc2c1805316ae06e40d9858314ee010c01b855913d2036406d848300a61a342ac80370c2a186c1c0803f24ae167a346c01f165209fc3468b93001a04ba346c68d0c662e02346c00d04fe007c097c7d103b9014e31183fd07f208a413f81b9036a186c88f8481025e4304029412f983230545c38c11182e1aac23689c080a700740dc81b5223e09fc1fc805318c22e4c006916b109223640f0906d0d0a0c9463487890d8a3d4c3544053803a06e40da911f0416077442488450fd2420446992a100a6098462488eb1731014e0dc81b5223e188c30d81d117b212040978408808729dc6238827086a010c01081b90366160c1fc83fd045227b4029895317f600443e281b90366415c34681dd09060e1a4a9d54d037206d4311861b036e447c203840514fa1204494892d27b614b44a9804f135524b62cd822692531b1431086150c3624b2029c3f907fa08a4362954d0c4218540dc81b50c46186c02880531652447c203840503a229f42408929125b151c2768711141d24a60dc81b3036e2494496852d02a24f6c49482e12669209e32e80430d8a553453b81b90366160c1fc83f50c360ff411489c9104e0e044b389a71652228c3c387630e2644624d3c1b3036e269a4b3c1b9036e259c4eb804d15e5272631086150a8e2efc38b92bc808729dc62381b90366160c3108615036e15344e4884921a642bc9d781b90366160c1fc83ed067e008436683810f862efc01f82fb04fe15dc00380db09062c54547804303b9434e01081b90366160c1fc83ed067e1b341c087c3177e0bec13f8969021207848cf8bc2939306e40d9858314ee008444689c9215e434c20950e78d9a0e0417d50d3804206e40d981b721a64eba857c3f907da0cfc4b48bbf87020f824e4c88d037206cc2c183f907da0cfc5df8021037206dc4b089c9009e104a5dfc88d037206cc2c183f907da0cfc0108969215e104424180db000e2efc86c50af804206e40db90af1252434e02290d8a15f008402490d8988f29dc0dc81b30b06303c01487c304fe311c42481dd041630da623d17f23922f2c8418bea94ef06e40d9858316c629dc1c087c3021a00fc62385770b362da48578b67037206cc2c18b6304fe0aa48268b711092121c8424b8f8c2a06e40d9862301b62e3c06c50af805206e40d9803701b60364241827f03c244842284a7794ee0e0401f4a8b8a5a27ca53bcb6b0cba18541fc83f50c360ff41f6859f0ab20f6c1c0855916ce14b40dc81b30b062d8c2bb802904a209fc53b848301b6001c5458c47864a0cbca438b7494ef00a40dc81b3036a06dc53b8a8f275e2b2c04293cf16b5306e31c8c1a988b0a0402c4c29a62a2e1a5dfc00d0022003c52281b9036a2de488f8bbe97ef2fdc8418bd2983b06e40da800d00222e7c88f8c04976700b43e8857c972f122ca064b8f855212da5c6cba5002e2e8a5abcbe30c6630525a3cb8f171a2e7c5c48b59172d2b066108ac1175902fe05f8b37979606045c54b29965254e460a4b07837206dc48149ed981e27b45b144bb960e12ea594c203278525560dc81b312a92c5660990b7181d2c0e03a93d095df0c941b383e09583303c1ddc3bb21d52a5e9898beb0c6630da548c00f148a2f2a49bc9371821286650c8b5e948b06d40db8511027528b6311861b14c528660068b78941f143c9f649ed886a30524e7c1b9036a188c30d8405138b447c240498797ae18bc5ec4933890e31b21d8c20303b902fe6078c3b0c2a06e40da862307fa0fb45d684bf05760a3c1d88933017e287a3c1c1b9036e1e0c035495b801e004c5ad41a98fa6550a0afc0130fa904c62bc8718814b02941188130814b0ff41f686150c4606a425b895b057254fc052931304a618842228987138a1014235866702be273a333cb690cce30ca4c3d53f014a4c4c31181a90c2a12dc4ad8986939f30ec5b8859d18c127161fe83ed0c2a188c0d484b712b60ae4a9f80a526262d94610859d1851261e31183fd0d7218842228615096e2ebc5ae8bb3176e2ed45d68435168d256e05281b903660fd41fe80351432036a0d4c0a5007204c4321953f2626094c1fc81b9036a0fd41fe83ed21061b2419d91cd03fa0724316877305ee0bd4aa1800906ce)))) (q (q (ReplayFast.packedGroup 6 0x4f4403a81cf0c2a188c25e811703d64efc322880121d1045e02981b5037231e488f80a527a201d41fe83ed0572185431184bd26260014004808503521c2c4c880b508d607fc19281170aae2004333844d112606841a5800f152216745eb434b80022d9c51c8b74822f014c0da81b918f2447c05293d1000a01d41fe83ed057207fc1929313010a264429081170696003c4bb848b16e10d2e5e6848b17b5045e02981b5037231e488f80a527a2001430a862300ea12f404281a90e1618841f6896707fa0ae40ff82df007e13b429083f50c360fe418987870e6a0ebc9898991036606dc1a5896d0cd6253c08b86008cd72f5c5ee872717bd0d2e0298083036a06dc58989b916322bdc50f8b1d16361b4c08b866b06951c2e0dc81b5223e31e4a9086150c460ff41f68231097a0ae42068643123d1a4e38586ea881b0fe40d983f507fa0fb46088bd11832122c1a3c19905162a120d4c08500a606e40da911f18f202949e8952100ea00140e786150366188c1fe83ed03aa0acc0d48231097a12ec12188012121090e1fc83fd0c82150491a842e83530ff41f68053036a06e463c911f014a4f4403a81d50566073c10080b508d6000430a83f90c460cfc07584bd097607744aa8849065e42046268c73021f122c22640eb810a014c0dc81b5223e31e405293d100125484aa18005039e02d4310861507f2186c1fe81b70caa18b431e82290a9a090c0364085836a06e40298c79223e0294aa193d100ea00140e7820112ce000431086150c36167c8418313007e147c16f840708660214075810f262606a433b840d0d260d1c3948849111a06645d68bb124622eea394c1dd2132031c1978bba868f06d40dc805318f2447c05295430352186c841862112ce0c4c28f84070866043c98981cf27a201d430a859f007e0b7c0428201081a4c1c00286770d2600041a3889320be415c20881dd18420a145d6434780a606d40dc8c79221202d20d4c1b50372014c63c911f014a073c9e8807512ce185430d859f007e0b7c84186210626147c203808508660d9c05a846b000206a410784111112222c44a90a7089a2f346218a531895083e02981b5037231e405293d100ea02d42358c21186630ec5d6828b21a9043e0da81b900a631e488f80a527a201d430a8623039e259c30d859f007e0b7c84186210626147c2038085088903ae0da81b900a631e488f80a527a201d430a8623039e259c30d859f007e0b7c84186210626147c20380850972151caa183f907fa2a640d4919701d618fc11440eb837206d40298c79223e02944b386150c36167c01f82df0c42073c9e8807521060c4c28f8407010a151c31184b9153206a4206867707ea1e1c087854f041e0d9caa1800507fa0fb401e931305661a8c34980eb073216f41a3896915820cbc61f434780a6020c0d981b7132e2a6c56e8111068e158440e41a9836a06e40298c79223e02940e793d100ea259c30a861b0b3e00fc16f90830c420c4c28f8407010a20045d68bb1175e2edc2968fb0810b0fe41fe83ed0352228491a405387f206e41fa83fd07da06dc3c18947010a014c1ed908312061ca2042c94712861e0c841808480a7250c009878300a624bc92c49479286004c4c8898692872cc45c94783aa6a00545fd862f18011ca64ad8a1884f700bc9ec924304f51806148892a810b004c0068b5f26262f0c0db81b912062f2c310861507f20fb45e985470a5a18040428783067e00bc2068ba3058e2f6a042c1b9036a28ac04289608c0306e40d981b5036e05445658085275d109627d8a6c846318ec30082310c59103631d947f223208c632b823080a7014c4c7840d21062d7a206c943080e10140dc81b712064c4c8bf807300da0804002802f13ee26442878bd717962f0c5d18bdd081a1ca492c8bdf09da1094241848909222f349f48bda884b18543118947084a12fc25c8657223110364c88bcb0a4214cc2068bdf128e1b1c1a084f8928706e40d981b5128602144fa4947837206cc0da89f9010a251a4fbc1b70372240c31086150a8e496484189f6931f06e40db8b7916b626444818b8080a706cc0db8053008201144c74b8187da0fe41fa83fd1722188430a8547171614b45c04bf78c46186c8918480928b18541f682fb02ca1d74883492f802600344978401128927de5e5852d17a5251629081bb037206dc841850716be2fdc481852d179524be0dc81b3036a2514497808913ed25160dc81b3012202144a24b81837606cc0da81b713fa265c0888b80a4b7161c2725259837206cc0da8949010a27f292bc1b9036e01cc9e4806ca4034784405811ea3b70cbc85251cb8a4211ba8bfc1b9036e001c036516b837206cc014801d215e160c5b15121837206cc01780d8a21f2bcc2344ac78a5a120c5635103814a4f424ddca87028a26ea049c0230f9a20b40494afb88da097c57d40b5837206d405a80af00ee0292869c02914b74a1c14387c506ce415c52d82fa927b1b14a52833b25ed013602680c8811f023c49e50c784fe0d9c6034093833205dca918b14811f06e40d981b5011e27dc0458944811f06e40d981b50126023c49750c18e6e1c62857c01d00462d725decbaf0b162ef2830d06118863d4c62e5061968251942c38c509ea7162c5a04c578a5a2042623c07d272929e60dc81b30faa301c44d827f08a2) (q (ReplayFast.packedGroup 6 0x202c5bb909f174502f61f683f5007e0e0c0dc81b5223e2d5c31086230c36111420284810a6a120c02987cd151e202c59b8125179502e601f91c30a1e026ca3f82270a8214844c8810d0d9244648458241048a091c08b80b905be074c5398b5700a6495c9e8843308de02fa05cc6c90e3615e417b409b8676412c3b94073821a1b2430a83f50c360fb42d180730c860cec845888280e7185430d85a3036a06e463c8991021a1b24029862107f20ff403980b9211645ac11486412a9a04c413f81a9017a11ac20384fb0a1e13b439b8945064a07ac129823b07be0bf410781e110921fcc406809b024a2de2107c3f9036a0fd41fe83ed036e2f145b189ed02ba25ea0f5c1cf036221240f08c1b17d506c602990d8817b185430d85a3017201cc364908b0c8202f20d4c27f0d9206d40dc8c791322043402990d9109230a40f0832505ee0bec11d88af13220fe41fa910d080e143c1914131a1161904062803b115d02e603983ed0c2a186c2d187950f5606d40dc8c791322014c1fa83fd07060ad41f08325017200a40d48131166e436442480c5036104c61ef86c90c8215040988506835315dc0d483ed07ea0e0c1ef82fd0c2a186c2d1879513220434364802900a61f3440581eb041e2f841b88bc6841f014c9c741eb80a62dc48698b64835300a402987cd105a05ea05cc3ed07ea0e0c1fc81b507fa06dc5c38bc516c64c54583815d12f101ce30a861b0b461e540da81b918f22644086805307ea0fb40db890324862d5c05c807307060f8419280bf21b21f34424882d035206c6826805314fa47041438bb6835306d40dc86150c36168c63c8577170e4c54583817a80e706dc0dc890316ae043492181b518f2264436480530c420fe41fa83fd07da51fc32f807f057602fc128824d05be09f40e4831300e61cdc21991cb128902e60db81b912062d5c30a861b0b46043492181b518f215dc4c886c900a60fe41fa862307fa0fb41ef82f70706422ca3f865f00fe1c5c15d84bf0a0e09349a4840104a609f42358073017e436442481b1170e2f1405c8ba881d700fc062c1b90366037c03e912108a602f6aa684048177113c6194085805600745b34053817602140da81b900a631e430a81b30c46031401f80bd00ee160c1c093d1068608ec07591cd09720dbc11789910212438430f8011069503ae02980bd00ee031401f80bb05be0bac3f090e1046102f6062803f06ce02ec0428053036a06e463c80b50c4218540db92852a42550c002800900ea03ac19d82df0fc208c45c6890300d601b42a681eb080213d48cb8801017a25a410740eb80a602140da81b918f202d494280052a86548405d81b701d6450c200806d244227044e4862c81d7014c04281b5037231e405a92850012550c03a80052a42031405d86210c2a188c0db8231171a240c03684b9080213dc2a390e90f962002062c0bb00a606d40dc8c79016a188430a861b07fa0fb40db859f0b462644367810d0462240c83390e1006201dc036840109ea15349df942106760ae40ff40bb836a06e40298c790c2a0fe430d83fd07da03ac05b81a900ee02ec19f83e5007e167c2d187c30cba44e415d40bb817608c40628007036a06e40298c7907ca524c01f43e5835206d40dc805318f203ac05b86150c4606dc05d8231120612e403b93d10c3608ec1c085a306de08be04281b50372014c63c83f907ea0ff41f6822f002e2fbc2c58c08845f2f342c58be08177014c0d4807727a203ac04281b5037231e405a86150c3606dc4c8859f007e08ec05d834b018a001c09d840124ad02ee30a861b036a06e40298c791322167c01f83e5010a0fe41fe803d044208bc05d43e585be04243f0434b8c2a186c0da81b900a631e42cf803f06ce06cc5b48b6b0332161c544894b01824492117c22f0352014c03b93d10c2a186c0da81b918f226442cf803f048203ac05b80b5065e042442d87e100760b9c3168641183a2dd2117c08517c600445b141a9810a014c9428005018a08c44c881a8818b021406241a98c2a186c0da81b900a631e41fe80b5010a167c01f9285001200141f680eb016e0acc31083f90c4606dc3f0813b05be10040368221035212f41f2840d050a1aa434c8801085a10ac32085488353014c04281b5037231e405a9285000a06dc004813b080201b430a861b0b3e550c05b86230fa612e4333836f045e161c9ed8c3481d703ac0d48343810a2e344c88bb1036e06e45d2801116ba240c5d6852d036a014c63c8baf247202d20d4c053036a06e463c808500ea4a144f482a9224206cc06f84830086000430a861b0b4606a4a3f953b002254da118c08504622d8400b8b5e846302141fc83f507fa0fb4008800f068506a6a3f94ee81d7021402981b5037231e430a861b01d601d49e892850086045c11d954e822f18540dc81b30c465472075c08500a606d40dc8c79016a11ac0db8ba5171a2ebc5db801113222d745d88903175a551449c90750ce1021602981b5037231e405a846b000206dc88f80a5039e4f44100800500ea5484042899101d62e8c5d7800f16ba240c989806d175a2ea421992a718da2eec2438231176d03ae02981b5037231e488f80a527a201d400286150c460ff41f681a90e16045c15980eb097a103208bc053037206d488f8c792a42550c5f88053037206d463c911f014a) (ReplayFast.packedGroup 6 0x2c145978aed0cf6193c63041eb8c420fe439a83ed0c2a1eb40d981eb14fe2a94550867b0dee31ca0f5c62107f21cd40db814712a60ecc4d2864f18d102fe0d981b7017e272c4f041178c460ff435c40bb836606dc05d89ba8187030c60c40f1836606dc4f28151029a2682061c32f18e502fe0d981b713c205440a6899a817706cc0db80c2811f18543108073017215240db81b91206186c1fe83ed0c8a00e44cf808f007e167c2ac87db0571023e05c81b70372240c322803907fa0fe411581fd01d61b3417582df0fc242c41b38645007206dc0dc890307f20ff43108073045607f4192899f04fe1cd402983f50c46186c32d89c90ea209d45a384810dda023c05f80bb029e301a075c3f507da305205cc1b70372240c03983f507fa0fb405c80eb0c4e03c41c1954323d6156432b80390572267a078c0eb0c4e02e44c881b70372240c03986210c2a0fe41fa861b07fa0fb432f85a3007e470c11382450a1e0c8c3a0822b29d60cfa075c0b9021a1b3c4c880730c420fe41fa873501d60c8c28784f7270e1baa075c6cf00e60fe41f6874121620cfa05cc6cf132201cc1fc83f507da02e401f91c3044e0d9c1c0850f0a420c8c3a08325067e4efc85880bf807201cc0db81b91206014c1fe865b133e09fc4e480bb047221444328c07003a2db45b990cd16e902ee30d862309020ff41fa827507f20c8c1f68c2317ca30bc5c48bc918560bfc57d40b9821a1b3c4c880730c420fe41fa859b01721d7c3a794950646143c39a86ea81731b3c039862d0c420fe4367873513220fd41f686452a660cfc3a9874120de0c8a039c62107f20fd436480730172264408680bb0c8215041139471017e0c8c1ef875d218102fe2a0810d0bfa089c49e8641017e1b2430a862322324af43ac80a50e32073caa98243085200dc25e40bb80e602e405f899100a618541fc83f50c4602ec32e8655014a12dc07881eb064603ac0e7875f04020f84192833b16ae4bac08b41eb821a1b24a38850f09ee1d7c3a7869307c103c630a8073017202fc31180bb0caa12dc32e810d0d92014c0dc81b307fa0fb43a08773064a2d5c15a811721b2037c42480f109760782075c0b9238602ec039803f0eb602fc32e80a50c4e1b240e982df0af21c6a05dc07301721b241fa861b0176470c113850f22321c4441340bba23202e40298073017e043405d893d16ae1f5444d90d910921b2431083f928e21cdc4a283250aee03ac2fe871303d60e04923870c83d72d5c0dc81b307fa0fb415a80df022e078425d8baf176e55142284117837206cc1fe83ed056a037c2068ba8817701cc05c80bf0a4213b42038409272e10cc2358b570aee014c3ea889b08de02ea075c0bf0c2a188c2fe84b6817f04342cd93352386150449492c0817301cc02986210c2a06e430d81b7017202fc2cf803f0bfa0d9c1c08c272a4e190c19d81170a8e240c8e6820f16d502fe03980bf018b190496040bf817201cc32d85fd18b2014c1fe83ed186a4e5c1178c13056a549c520836701d62ec205cc0730bfa01cc05c83fd07da07aca2b822f056a02fc2ac80c4817f01cc05c81eb28ae08c42bb81b5037231e402986210c464b043208b570f9a429c1238445007615dc0da81b918f2101c20284fb08b21394005852d021202fa13dc6210c36420c1a4424780a62d5c3e690a70d92091c84180bf0a5a2a9c8dc84e4848f014c1fc83fd0446495c9ec8433000e2a9c61d90d3181d08c602983fd07da4b04320822f185a0ad46058c21018a29045d5422f8cb60ff41f68043070201fc15d825083d701cc05c865b007e0e04960803f06ce014c0dc81b307fa0fb43218641056a2d5c11781eb181630842968a8f1482120c06f8baa845f014c0dc81b718c230ec2968aa7151e10cc21a848316e211a4002806c83d7014c9438c0f154e28cc21989ed175245fc13d40b980e618540dc81b30c46186c1fe83ed0b3e00fc1b383810bfa07ac3218641056a12dc06f80b9175e308c6248a33186507ae01f838106ce014c3108615037206dc0f58c2318924a1c608833b022e151c48191cd16d2083e13f801d180d07ae01f8381014a0d9c02986150372188c0db858703d6120c25b84bd120600dc10790d714f209fc014801d123e2d8a107c05316ca00745e041eb807e0e0436486210c2a0fe40dc81b30c360ff41f681b701722b6c06f8b03000a002415a833b03fa0bdc08b8547120608ac841831317ee4ad208bc33b0c420fe488a94a50eb6138439b40b9807e0d9c029858716820fe41fa83fd07da0ae45d58bb7250e2ea419d91cd07b655145d6852d169501ce364805303720fd41f681b700e629dc1b3838328fe02e488c908b048a091c08b906117622ebca228bad120645ac0d4c6e3218a263205cc3ed07ea01cc53b838328fe190c32083ed07ea0e0c30a861b0b4202e2098c3f9037206d41fa83fd07da310c63c8b9081732d5c02989650f8a1f343ea905f214e226c05c8c1318a6316462e8a41176202f462185350906498c2088b6b086645fc45a40bd890e299a05cc9390a5a120c87b853518ea4154628409b87f20ff484d81d1213a101a039c6c900a618541fc81b9036a0fd431183ed13220434039803f2386089c1c184fb0a1e14842a0947f0f56026c5ab80b90e2e0bdc17e8323223e02f445a84bf017e14d454787cd0d4a))) (q (q (ReplayFast.packedGroup 6 0x30fc62d8117027613ec36840c380e6188430a808f0a9a026c0049335016a06d40dc8c7900a6030c61a852f168602e445980d5a36e450a061c0730c421854047854d013601fc05a8199004606e402981b307fa0fb42998a8f1e622a1c0c39197057102d604d80730c421854047854d00a62eb45dd802b0a661f143e68a8f20be429c24180a51762139c27d85330185029632d93350b360024234409b80e6023c029809b016a11ac05280d5175a2ebc5dd8bb5005614cc3ea884b0dc6223c2198bb1240a18d40b740d5811e01cc0298b43113603546268c3f0912113206ac0530046023c3e281a11686226c44786150c4612e403986210a9a035461986e3089e1b9461a40d58046014c0dc81b3036e28e429982110a0a0cbc9d793ad13b210cc49b804f139a2da2052c0750086440a04dc0d5132201cc02980f100561f1482f80a50086026c08bc053173e2eec5ef81810125026e1088433139e029406a89910136143c1fc83f506461c32052c0d51322014c078802b0f9a202c3e2905f00e6026c28784fb014a045c10884331459045e5cf811718ed05be2998c4b119a2ee208bc05317be29d484f89bd180903c604d80d50a1e023c61e808f0c6230da06ac09b09f6023c03986210c2a153402981b30c3606dc2cf80d5187e30d4619852f11fe161c4ef814315b1035603989690056185430d859f007e0d9c02990d90f8a1f3442b905f214e0354273802b00a606e40d98a8f090623345d8804301be487c61340d589ce310a04dc0730c421854047854d013602ec0dc81b501aa30fc61a8c33171614bc2c3916f12de023452540d580e6014c01589690f8a417c061c02b20a102fe029802b12d211ba05dc6cb09e102e60478053166e024c5d6409b811e01cc31086150a9a186c298862309de167a047c1b70372240c02986150c46186c0479083017202fc04d862d018600fc2bb80bb081211ac22b85a30b3e1f4c08685070902148484490af01aa42544bb40d580a62d7c5ed8ba327f22f3205dc073011e030c01f83f907da02fc05d833f0aee026c3169083036e06e448186150c360ff427d85ab0aa6155c21984010906116c05a85a30b3e44743e99171021a51c41ef80a505fa073c10080f117ae2f6c5ec86ab01a903c6078880710121f9c44a92a108a22da206ac62107f21cd43358b7917b22f342368b488187023c05f809b0c5a06dc0dc890307f20ff411081cf04520fe43108073011e02fc04d862d0442074c1898733039e08041f682df05fa0d9c05c9083036e06e448183f50c46186c1fe8039239a09fc12283830fa64b0406189c90d7212049828409086613ec06a81170cd62cca04dc08f2106188430d86c30d9a1b3c28f8a7701d60b9c178909b0072026a05fc0b9036e06e448180730c4218541fc862307fa0fb4322863d067e08a435c81eb02de0f842ac8549057602fa0f5c08f07f206dc0dc89030c8a0ff411481d1039e06d4311861b05ca07ac052911f047e12040058421080907ae04783f9036e06e4481864507fa08a40e882e50c4618f435c83ed00e60cfc05c85590576083c4578427017f07ac05f420f836a06e463c808f07f206dc481864507fa08a40e783f504f102e604781b70372240c03986210c2a0fe41fa83fd064a02e42a486cf021a0f84107822f0c5a08a4213841d039e002c202885b10b908be10783f90c4201cc04783250c2a02e42a483e1036e06e448183fd044208a40e742218c4e0fd41f6824107064b04052420f864a18543108073017215241f083670e820bf4047810d0d9e420c0db81b912060fd41f686450072473485893c104fe091410083832582030c3af89c9260a13dc21984fb130e045e078880710121f9c42992a104722d92078c123213e2d6a06ac2c10472215c40680d50772048c5b686ab16dd03565ed909f173102e6192808f07ea0fb405c86450072155c8e680bb01860e0c11d824503a60b9c31640c387da0e043e992c12356029406a88f503a502ee30a861b007e0f842cf92c114ed02e604781b70372240c1fc83fd0452074405d87d301720b9c3678a76817302ec31e83f9036e06e448183fd064a08a408b80b88177023c1fc81b70372240c1fe83250452073c03986150c46186c1f687ad0d72030c07880bf0cf602ec15a82bb047a1a3411d85592a9d02e604788a3039e420c310861b0c5a10c410784090a3e0f8405c8226841f06e40da86230c3611544e280a4822f023c1fc81b70372240c1fe83250452073c0da83f5000e0bec08b822704f61084316824112ae09e208bc325000e0bec01b808f07f206dc0dc890307fa08a40e780730c460fb426480f1017218b431e86b90576030c10780be81730fd41f6875f04820e0a047c1b70372240c03986210c2a0fe41fe80b90a92023c1108231022e08ba047c08f0c2a188403980b90a9206dc0dc890307f206cc31183fd0b06191401c85570456267c0fe82a3097a508c32f868d05da29da118c6150c4215240db81b912060fe41fe83ed067e0884118811796522db45b0820516c5023e30a862100e602e42a481b70372240c1fc83fd01d6023c11087d3022d08c60d981b7254908be1178151029a2f9a117c1b3036e26ac0a28a6a822f0fe41f6833f0c2a0ff43d682b5022e02fc0f580f10186083e33d80ba83d718841fc873507da18543d681eb13ca) (ReplayFast.packedGroup 6 0x74c0e882f329fa201e40f820e900318fc47c47fd807219140fd929503a2073c1fec3cf07f91f8628480f08f0707a4134947d22ae540c07543b3a15a0ecc2da4771822a119a3afc6570ea711e40d847518a1227421eac50f07a91d3e26894d68e5314ac89747178ae21c2e26680f08e0b18c466846f78a8610c236ec2b501c51b4e7af820d1d991ae626d84048d5339041058e4a8d4b081465546998c6633ea349c3f5080d1a363198fa0893f127c0784689840600445d9466b84b2005492246679c9a09746a6464f8b26119a312c857105e05ea311c2591b0518861ae89da8c37042c28883fe8c2b19142ab94010bd203c2309c02520da066442046078bd216fc28482ff01e204548e746018026060458a45f98bda17cc11345db8052078487a815887b3176c2fc83d913fe16943d645db8bf20f642e8c65d0cb21eaa2cec48b294611422c1c78b06e20a1c42c455986e221622a2d0ad21da13eca25421b8432086c07545318ba20eb42aa44ef8d8a195454944c98bde10142658170897713d446084f889731b0428783fe88f7101423e817088eb0fc41ad813888b3158c2a244558cb64c42229c48922890ffe1ff84f4884f1024203846b25051086004800701b91066867857c807f00fca3c440d807e51ea1ffc03f28cd0ff601f92ba87f300fc4b54299807e0a621fac03f2a250fbe01f933687db00fca6a43e5807e20821edc03f28d50f5601f9476877b00fc42643b9807e52c21d9c03f28dd0e2e01f847a86f300fca794373807e4cba1b7c03f07a90d2e01f9412869300fca1942e9807e0ba21a1c03f26c10cb601f8b0a865300fc3fe42ff807e43e2178c03f10f90bb601f870485cf00fc23a42e5807e1dc2161c03f06f10b0601f940884f700fc1de4275807e1a220c2c03f030909be01f826e81c300fc0704247807e4e0a121c03f275108ee01f93ea846300fc9fa422f807e4c8a110c03f2641083e01f9318832700fc0c941eb807e4db20f4c03f26c506e601f936e836f00fc30941b5807e4da20d9c03f0bb506c601f8606831300fc5344187807e21b20b8c03f237905be01f921c828700fc8fc4131807e26da08bc03f1329045601f81e8822700fc36e40f1807e1892075c03f07fd035601f80c308ca11a4200946f0851030e21c8473080902fe01f803700fa10aca378468817316148b640b5a0da210c27340a5a3ae4a4c836409b80fa0622049c0a92815023e244808b804e480a042c10312fa5332039c4831271014e321911880871064202403f80a6188430a861b036e01cc047854d008602142d1803f06ce089c0458c3f1882509461a852f105620440a189de8117185430d8043010a168c0398621011e153401f822712d20d9c02981b3036e418404989df15b2022c0a2810916560b7c3f04093810a023c30a861b0086168c03986210a9a0fb401f822706ce014c83089692a860fe40dc81b3036a06dc5de8583067e024c5658a2a8127021404786150c36010c2d180730c4215341f6803f044e0d9c0299061177a550c03d8b8f005e06e40d985832a960fe419f8969036e05c405f8a9b132e2524027832f16e9022e1f680430c2a186c04285a3007e550c0398621011e15341fc81b9036606d40db89df15b2292c0a28b2b067e0b7c2c18b2502262e8a042c043011e01cc02981b9036a0fd41f68c79010a31f461f8b9f00561f240f6808b13222f7c0498383186200fc1b893c6812701cc0da81b918f202145cf808b13222f7c0c0808f187e045c029802b0f9207b431086150a9a0fe40d983ed0b060cfc11383e10aee0d9c0bd408b80e602140478c3f00861854029861b0b42316c0758ac70a6902160478965036a06e463c80430c2a014c1fa861b07da00ac299846f0866022c1c1803f0aee16844c8920507de02141fc862100e61854047854d0c36010c1f683f5070600fc2d09205132215dc02990d911de06cc0da81b717c231ec0c090e30c7225fc5658a2b18060574866833f262634a2045c02b00a614cc2378433151e120c0da81b918f2010c30a85350aee52644c8920507de010c0428c7b0c6a31c2042c0430c360fd43c283b90c2a0fb403980430f521884047854d00a606d40c090e314a21cf45274043813601cc3108615011e1534029808b008624b40428c5b187e30c4296802b0362215c57981b5037231e45cf81b301be09fc95b8c6e810b01cc3108615011e153404d808b008624b403e81b5037231e402983f903660fd41fe83ed010a25a401581b1151e212442b848301be036c13f803520da2f445c392b7182d021603986210c2a023c2a6809b0116010c4968c21186a14bc0498b57152e0212049cc35036a06e463c8b8b00a606c440888570aee00fc1b38a9d1871022e03986210c2a023c2a6809b036a06e463c80b50186022c0498053168602e44598991186a14bc06a40938332008c32d81b5037231e4223873900a606cc0db8a0b0a66024c3e288b3151e11bc98b89970342120c194832d014a11a42bb8b4101e2060408a84e7026103c61c581b3037225240db8997009e157c1fa83fd058627ec53d881b04f221c41b9408b816a06640da81b9013631e403986210c2a023c2a68053036630fc5cf8093022e26444b48949011a022c5648a7b21064502061c1b50372026c63c80730c421854047854d00a606dc00493350186)) (q (ReplayFast.packedGroup 6 0x102420284cd07e92c1e1ae94ae839b03ac137821d03992c1601b91909533184432b8a98960700bc03a80f329192bee0168ac695ef0a148d7802522012bb604986b929ad2b7616683cf03c60ad256dc00f02ba4802565c0390c8a07ea564c6cd07021f0c00482f8958f52dc82c90a2922b036c48a80dc9583002425c4aa580224672106c203041a397a550d4e504452a6e2d08460953312a434e46a5996a1a946544a978406081467646d395261b4c6704a93840608146914a9182120bea544ce4b0c62394253fc62f1df11e466b8862f1add0f0e1e1879092a729fc4a98f9a94ff18dc3178eda826304c42cc899c94fb294417b4a7b8c2218742a34117822e1012276c65b08c108c6276823094f3128401b8439085529de23590c294e7004c6434a6d88e603c24a7c65b21da4e9c85684cd129d29ae1f0871f02ca18ec0774a698922248a530c74114a320341f0421180560842527c71f0e360f34992480da9c607fc9a3880c94970c34a404a2d80fa0bb250cc4f909ee280629e89fb8a1603c2058c0af25ce02c24fcc63719dd27dea6e876093eb18a437740b58a5e02d237bc6410ded27b621c80f093d3133426d80da93cb1b1431686410889278624e846493b310bca80842c93a31b2c30d49cf80f211e423344af80f21d7a24fc4af093d273629793e323ad272e2a984c9260906b61c182f2835706b40d58587282a23824e4c6ab1401271629584e693830c549de49bd8caa16ec35382d11659268608483110d9226841888132936f0bdc4db82f893770c54a5a82f7136f0d9c19283ba8317062c46749ab8c5207f40e881fb03de073a4d2c31105f2268611782f68bc706642f1499b8c8600d485e94e301d5265e666863519a1263e5d0898e932b179c2d14991855a45e41e981fe931f0d2418e80ea86cb0d9409e498799fa18d4680497f8c5e33ba4bcc07523e1250619785da9053043401f469b867e084c075437787d60cdc11441e783ce1a6c1eb9503053a03ac1ce880d03a5079e4bc837703ce073a1bbc97907ae520ca8183770f564c943d3860f1282492c39b43778d360f5c1bb897912fd1a6e1eb95030d36520c4bc8829061603ac4bfc2cd039d25de248912c90530bd417c81e310511a6e3e583d72a060a74075830b12ee0f5ca81829d01d60c2c1ef869b0d861b241a487a90c1a183c2f5897f03c60bcc004810927d2147c4ce840892ff540c14e934d01d525ee7c986351f2d25e61eb9503059603ac13788810312520c4bbc2f503c64d321bbc377070203aca8182b492df0c140c443b388621d9c1d940cb8036039c06587c492db00b487149378d9a24da4b5c07d25711dd6364819500621dd4321833b29da0bec40681fe92d319042a0896789f213d421894010bd216fc9d280f0834f52240d343d987b24e224b2c3c9041d0bc603c82f087170e6c1c5495b8bd2132c078495584ca03ac1e683d704a1088616683f707d6197411049498bde05c2274c6311f4d0e5e4aa83970a1e3e4a1cbc51d1ce6144c27d89491efa3e6c2748fab220a22ac3f3839712a718cc76e43978d86147473985130626228c0e98201072e1bb41b187350c82254c219843d254233ba274c00909d23e1c96088ff05e2190479b8d911f5200a400993f089d3161c27488ad214e22548f08777246e33ba4a4c51d1ce61464289800909f614b427390a712b63eac4a48f87288a248c8f08013091233bc6c88e0f1316258620092e8929300ac28e8e7300124b04093894f1291256e29684e71156415c853802b0b12256c7c38e7323c22044677801700263b746c88313114611e43af92e9106a08047d28e0f24de3cda4adc52d1ce6511449180b9001e004c244846b19de36449748e0e92af13ec23591ee92ab3e9c3188f9a92a7001c21684c9085d253e32d82c10802166423349498cb6101c9d382c11b221664009910e928f417ca14494588664a824a1c29b03ed24f6a7a856f0b5e536a49bc38107fb0be41fe82fa925f074c0e782fd0402048c8dc92a08a731b1c27b84f50b1e14e407844f3800e001428891290c56119c2798406925b0664296882a89e7100427b84f30c560dca384c3590e121ef21d0c6c30de20424a5a83a1027d24a68e9849118be4b0a159c2cd05660fa411443fd86a6125c944937903110b8e16f82e3243107c68c481d103a60b4c07541ef83de07c41fe491f8c8a4a5245bc1d326be0b3440646b38f2e19542dd869d0d6648ea3aac3610451173e2e7813a89b3164c3aa80f109b222da47fc65b0d7e42c23f5c7eb00b523d607b80ae9183495409d48a18862500408948838b3613da43ec00d0f990d061a0840887cb089c1f291c287430e84a42487185b621b61aa80ea8c9f196c327432980620ca242ec37d0ed60f4c17d485987ce0fcc15c484d8bd212f21b5c48b06d5212e3c083ab26e921061eb87a8904f142c2044821894a195c061863d0a16142406a80f1000a14f43ed403f807e542240fc36301d51136849844c87330e74075837f04f10e561cc83948aeb1eac8bd87a886cb0d942ba913a80c301840b5409389ae024a40ec07522a60ea405741518aea0d943994147903a051c4d581511349051e0a2814715d920765358983029a298240dc81b0b8a3df412f8d8890373bb46b4825d1da9171612d82591b4106462e28190901b0e6c1e480ea9013) (ReplayFast.packedGroup 6 0x10e425384a325f203c21d9c00704ea189c22d83b28cdf189c00481270cde4e9c23c90ed0dfa1dc2337c67f0cde1c9421994411dd635bc0098aa691cf00840168cc08edb06644e64725880a11ac20384fb0cfe19bc3928eeb1ade00aca2081810026189c00387d50f9a000c459880b0fda2714090809702b60394036815d19a6014c66047258cfe189c33780091dd635bca20802d00261f5444788b30a5a239c49c46fd801242b49d390ed0def1cec2b586bd895603c2337c66f0cff04347824463800e2c04004842d0dee06dc078838f08c519be33f84fb0012102420390ad226e06dc251866f1e32196c09884688cdf002400382e51e2619fc27d8409080e06dc25186f71e2e476466590ad1ade0034788846b0b121af4313864508d23b242f6801f01b61f546f9890b138e19bc3a146bd8b1219fc27d8409080e06dc00384a30dee3c5c00482e51e2610c40da85211db60dc4948467f982a19fca188f171e2a3c4489186bd1e32422c2c491051db622b41b8885327ce19bc464467f8012001c1728f131e221bf417e87251e3244143c58c17288222ac45688a90cc619bc4688853100a19fc464909f09063b6c3af8d6e8e4b30543928f148dfb002400382e51e26305478a86fd1e321c9647f894f1d9235bc297802923c6004ca2046fd8b1214bc27388ab115a219448287430dfa1db439286c30dd9306632d84e0982f162488291270e85305631a8f10982710ec29b842e9823082ca5b4c0f801e3302605c00f199d30260cc815d23c243cc0aa4c0597ce276a601c479188d300625480f097f747940664bf785b252325f8d13117df47945f5c02324e12f960148be4960310ec58041a3a602068c2fb843097cf0d849da485990b2267a5f2c023003a327223fc47f08052f8e00e87d497c3122c2604bdf87d208aa5eec0130f992f6e0888178937f26fc1304bd988da004c3714bd7a3ce2b7a5e9d33b11912f462c38ade979b001c00480f316060f2c06c4bcba3c2202c0914335866a09ea5e4d37d0f5518860038009086242ec48a4141815605020b6c16d0c420c5c6124bc7841649ba5e2c58f01e12f0e37686f10ada497a5dec33b101b203417d43b98ad60ee2167c2cb059e230a30ac5bf274a18525ddc2f9045e54425dcc0390c8a2526936843d06362524216431b85921d9a0b1c31b02c528e60158a388a2f145c8c547eb80421faa4a7c079129d1b4e0dd86d28d6718ec35949918c7e264234dc3550d3525b6009896c81970034065495584d2255249ec6cf127902fe25380be976f0cec8254b23806e2c8a5dac00528e50dde1f483769763196c87e485d8d9a21721d0c51d0741185601c8614975f540c99f46758c7e19d2512c03514492826012912a8c93282432446bb86b61aea5d6c02923f90f0e2f283c2928700d44a148838d96220a3bac1090ee92eae01091ac975318f490d4195821206525d2c03523052e8e14a94ac973f0c54a7d4b0589662c12525c1091495256e2e0895a9673190459c49998066266253ac01314e92e6638f85f10e35136e26d806728092e4e9198aca8fd710d410587eb23590776921800b00da01e492e40db800e002407180db03ba533c62a4b8f854a0942465c7230e36232c53d85f30ace03c24f4c637072d1d7e32f90ec83bb001c00489e918c904b631b8de08093008445987d511560684010852d20be077409688fb009205540cb8415092241548d6843309060034007803d02121d7c6ed93a71a7d1d7e20280070012038c06d82cf09ae041c9d3944283bb003c455905f004214b48d690570342001c004875f171e46fc20a804b0092120c0ee815504fe065c0cc80e3172304246ef4b8f8212397a3afc00d001e22ac82f80210a5a46b445681090c7e14b444a8853000e00248cb82ef1ab23ab4a1f875f25520dc4496882b288609fc6ef8197155e5032096c8ab20be008429691ad001e3a9c455905f004214b48d6800d1b7e22b444a803d025a11ac23c87771fe104b62058009080a10242b5812d015e136c222415782ba001c3f381a1254246940ab4ae5803e2b925c6c46d0b0a42525c5c2b7059e4b2c15d4b89845608941aa91cc96632cc412c825b1a8d2e1e3178e04970318dc7074b7984b2097c7074b7787e61552121c24300d914ee2f780f10a7612da20cc02d0831090e07885690206040416c824296eb18dc7ae4b738c6e34825b8c637196d2dbe31c8d2496db18cc6464b6b87d20692333c66704b2096c6ad4b698c2206925b3cb671e8e14b47ac4b678a5e14cc79f4b6583b63d5a5b1c57720f52d860a191f296bf0f5c1e4876296bb17c4957492b8ed217ac3b1492787920622354c18119191a963198d44841b1a9410686a8924b17042f380f085230a444958925018e249a5adc6331f7d14962e085e90a492d5e320854108512d2e08485110d9e0ffa0f5c443080e15bc0364193837211cc23b819303d614d2528c7730676190c5284a6b8e821b3c11385070af229aa2a6c5e70a9a185c2d14b49977e0ef4386433d8b0e4fe219ac33d066a03aa5a3c309061e03aa309c28f0c252cde01b864122252cce32d859b08c12cc66a0825d1be92cbe245920726592cb60038949085d1c5e2a084a30932190407887170ada10bc003853896574cf414594a110a12ca636384f8962716249bf91048c4b23241b886249617)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c284865b07b64fb2099c3e9021204cc1e39511277a0542099c10907d204cc0d7815182a21ccc2b6813c81fb03f4018821900d531be6378d80a21318cc813419d833a44247f884891f994426248848b1f69441e3198ca287db17cc1f6469f94aa1a7a881c53705fd44062fa87a4a1fb3e341439002a1df00b421a90ef15c91c3e2fa870ea1f30a2c60350eb9cde005c76c50bb805a14bc003800920be068482b84150906029255dc8570f1222c490894a49177113c45d871c91c7009c47147dd84b22bda3bfc77f0fba142c8e147198e322aec39143b98a1619043638719077242ea874c3ab04f24e1c1da43ad875a5212871c5132159435e66d8d15040a332229cc6c70a72165427b50d5879e1a8a867c079016130061e687aa8d7b195c23084cd8936300208bc0790a22045c25286b90161045e2858227022e16d2089c4cd0225127624e86bca19b15ac22250c38dfa418a638d05918e117de06c85f7096d1856367810d0c2915962b585650a0d4306306860f0a3d42f69a48115076942ee32086c716521c6400388a0a15f28045b084bb08514166284843b080531c685780c320b2128c63850afa0c2189c31584090a12142c2028439094a03c427c84a3000e10c2265c6c70c82132c0cd84f108022cb284ec1430175424631486eb0e6a0fc41af93848dd718a44fa90910dd52dae01b842a93b7059c4ed860f16d5426e367810d07f9129628484a4a12b426c2f69094a13725ac3139158a12b036ca2f5093898a1e141d381d2a1230e9c3c24575a6fa15d2841c1810c4941d61b88fc881af143c36084f081a7034c06b806c8e2f19043638717162d27ee2b189faa0df0fac13e50618a7a14dc536904b0a7a14dc5368a010811416606184a508c1414603c80430016107c9d3425f84be36d412c8f0684bf097412f8d6ca09710e4202495d85a625727cbc04317293cc69f287849cef065c06f4441805e110407d806c9cb714448ec4dc58d824a5c2e691f49b0b34040784d4788fa101223fc50b08fd350e1f982d3253d34062859180993b096c57b4c878872101a5aec35f23751b8690b8b5d23ed179e32d80c3006e01f44b584a70dc202fc2f390ed23b2041a63ed059296d31ee22080f08e1729b42858b330e1610124dac287136931de13b941b25a5315656091f506e64812083c915020e31541f5920898eb0cbc2ed4a6d88ee29b2639c371255207d60fa934a93c301f44f04c71904e03c22e0d3990b8225aa637c6311b092f6e0cc8bdb27fd31a64278bbf18cb0e9c171482186e22082630c6c70c3504d6019843d23b204d49d546158c8a13d430a84f898bf190c0cd85410c2a13d25e2c52d11312afe86890dd18692a6621e85d69083383c00d8cee89d713ac45e93549043162455f47db802600540068ca88e1f1c3c9b846a186e2519234ec2fb07360bda12fc25f04b636322ddcd750c6235ba252c59517890356252863d0cae035406185bb000a4fa423285950b1e06dc0788537085116ee41084a50c7a10b43ed86a108110b962dd869c81ab129431e82e501aa4fa4002842d0fb61a8631e81b70be22a622ddc8410f521a841f5923a81ab0b942e080d50c7a168426cc5eb15310b96252865708c2035423280050fb6179ca4e40d5894a0b9426c800505da0cac2c985990cae11942dd80f101aa44da4dac32f136a41b25dece41002a353a4dac9b50e012ec619793168b7718f430e84d509a616ec2a4842896f3097451744d9894a18f421686571762136423084d30d3a1e740db44d9894a18f421687db0aca195c2cc84d885cb002400382e48b9f173c4604b319662350c5bc8dea81ab18f42528657000a03525a8c63320252076109821501d51ede109821506920c7c07547b581e620722afc3a10a3a2e7c084831520ce0d920d7c315296905863648009000a2ef2027c55f035e131c02781608f671edc3d987b516a11df635f877d0dd9317600d8bd895bb101ca828404903f18dc80545b985a6207a070c3550b720b341e78add04460aec03d80e098b70dec0754c59911222b49c945db83320a142ed4c53941627ca628c10d145931362fc8ab687470dd41d14c4b84fa092a1d1c3a304950a5614a837501d5185601c86148ca722ac3298e5a98930be417d91eb06a6310e1f383228fc316542c787e10a0d0f9603f83e49883120c5ab4c3f84220cbc97e8a38987b0d9c9a54c3b968e116a61cc6cd05f61da43b28655273930de08694e9074e52021d0c315074130d687591b1238130ce96e9373086130c601384911cee4cf2616c32f045a30b46e28371077530be2449146985b363c1428c2d021a36cc295894183322502616cd8f185a0d9ca248849102e1b3417d8325147130b66c78285185a214411c4c2da0ae5122615c52b13e520ce4198bea985314b40ac4c2788fa100a406c80d05ed308e2b489249843019ca304c1d8756506a60dc35506b61d0260bc4d70201305632f875f093a1bf22a3c5650a8d2fde1f58bf6954701fc04d8c47095a156c15492f126ca024c06f49cd84364992097c285025d22fe99883ae815b02b40578253117d2616245828b21ad23fe3188f0a8ee30a2c99e924910a11c9624885048cff11b40c080131545116ea4092ed066203aa1d9c6cd05f61da417c83a706a603aa021c007001211e485693a7076626144898043274a) (q (ReplayFast.packedGroup 6 0x3452163c325058d2ec62998bb093ef18cc7c845818c76160242ecc3710ba27da3efd38d23823e72201cea51d4e4ca473842f18a56204204cc65b18464b6c9658c23013201fc96d82f10fbe4b8430e861708f210ec20192c70a2a1552970d2db2576308a5c5cb8b04994b6e61181b703aa308c06a924901314b2e37b9310a593436442494b6a58718bc71a52bb80663e5a941ce73247718bc738409981324884611409981324b025b6c6331c5d026661181b70131179e3198d8e836f196c4b58599094e4e6401b85e7036e10aa04cc0991846035494192b9247600540088b6ca573007c0129106a477436442488570c6648ec09794b71c594a0e61180d5013218cc21f523b84062a4c9418c8c887f33b47068aa51f390266611865b0066026403e9399094e17044b58599247603c421f85e70855026661180c30c660264583c6371c550266489846b23b210f401980d5004a254c04c8015002e35646df80330c5204243568b0703b902661428025025e43643e4820110ae1fbc037913101ca36f412c8098a53f005494f52b5850a44c2959c47921da0e342cc8b0a8a5314a40bd46fd88f2278437e52b1840a3272650c01f19414abe2358c46a54b18e431b8fd6a53f09645174c7798f610121d5c6290cb60e042d68c7710c20eac9db92958e260bd2949c02913d54a163198d9ea5070964851524980fe0e042d687c30596492293ad0d91092215ca5b81bf214549c60128a2f037e04ba423c52f108d495e37b9256a4cb009409752598cb6495e9d3847921da04541c64c238c66308a37bc079274e42b487681270ded308e31b8fca8dbb00dc48a84d7020e03c407c843f0856308c038822307d2069436e52558c7a1904314865b16bd492615d83e718ed491631c900ea47700cc25384d7122948e6319900c903f18cc40f5233894648c62cc8534a443196c13a4b5f870216b43e18c1d16bd487e833810925d1315662a80d68e231c443b043738012169c9fe847702a2101c1b984f0a42f485c2cd82272386158c314870b243b1e749f6521b8c663f3290bc59b23860434314865b2592172459986950ec1484663e9328954b080c552941e918f18cc7114847865e41b442386290c4e429c4634c1b821a00cc8ec843d0a1224f41db857b18364e8a904c6290c36189c5a4870d1582213c1d183a70d2e4eda5b1d47116c6269a634cb490e1a2b0463452078a0e2d8c8e143298d920cec903803103fe07f40298547053e0ca412292d105ea4b845db860f0f55481e19d86c90af2001ca7681fd0a8e0d8c1154579867654445278579080e102426985710889153e19d916b03fa04242a78adca40708ac0fc40fb81f610149168406971300e45c488e4a40300e42ec82a100f625245fb899e96bf2d7c3b1892b0f5931b628e85d7081210cc2358c6c96c714845b151fd890e248427d8fb0a3f700d483151f9817226cc4f851f78022479a8f8c52f2689479e00e89eaa3cb121c55c44538a5a114a8e7c5851781472e5e088b9102146f601189eaa377094c13f8234a36f00c41c183e9235f0fac1e4822b10c546b629085771651469654791fb1781315e19d90e694e3197461b870d05c62efa302c60508a11a9e0158c56877b0ef48734581a0ae417c3cb8655005a42942be832504fe160453886a6827b101c289898a80c31b240ca81090bae0e8409e8061123104ce084851d173e0c540d7813329be1bc2413c4070a260eda2aec1090a3a0c542ae81ae89eb321c2a086c7033613d428491a52499132e64385410d8e304c217940108621c640a184cb104e044a8d2c5eb0e31086610c83b6a33b30cc466519184b624d2527c6c9149e0bea8c5c52126891f963f2871c8e9708140168287090e1d2c20c88490a424204113857708a1145e8c1918a82c71b0c28e8365173e0c54084851702c61cd28c5c6cf0a2212542a68506a307043436792a30a22125496485070a7a168a8bfc10d132945d612c8ac6a28f121c8a349958a1e51c44d38dc5132925260198948990f321c4ad49b58f1626d2619c57718650ef61c083bd05f130ce290822697130a8c31f8039177230cc5658ba317112e6619090ff0bae05ac0a048a986761b243218039123e53b45dc805304560fc49a383630ba20bd238fc8a9100a048a2a3c6430e3e2e640b8ca7b0a8e05c28b8d2fb111530ee89f8c3aa2d71b2419d880c9173120c45c5153968e52d28a1c2870465450619090ff0bae01a40a045438c8210f401985428eb714b43ad512f8c82001c2a1c42f0636150c0b845d197321742896c61d090104f628e83150279050628e8141081144ae8dc9230a1eb14bc197935521ea2eb2894c491051e1062893d1e3237211ba1b2c109173e0c5428e83648eb317ac3ac924ca2430c441174927842e00c452c892703ed1fae1ea8ac10e411d6e007815d0fd5174638d83cd0eb61744a85495b87aa035c8fa8c1312b610c2643c5410a7a14dc2878dc5190e03c253ec6cf14f908be3a0822f07bd317e3638c5e862f0c5c9ae450d8b2214322c9c5990b26101c63dc44318f5266608686410a82066c4cc9115a2321d6438c51138a1e47d4887c407126711ac2198932a21b10cc90246bb870216b435d82f49823007c6084733a2ea2042293c01f03be21243f488172542149c9aa43b7876e01b210cc56f0ad601b20a8c6cb0902) (ReplayFast.packedGroup 6 0x24dc76d92431986170621a8aa68a4700346bb42e7808a0b9c29145bb8dee4b02291c07d03aa196c29180d526224e6425385c112d649542cc86dc8a4701cc097ceeb019f18bc77640a78bfa334a045c12f1e25011692c804500e63c1431780731e0d021e016849117a901160538073008a37cc6a08087002616ec6eb408780e607543528deb005a436442b83651bf617f46fb8b31214501160538073086e01146288073014e1b3421b808b008a021c32d8013019e002408485232762179c72940cf886e022c03986cd008a021c06784c70c5e01cc2fe8f1a8a4717f472744c78c5e3c7a067c4370e221b343274087850a00b4248808716a635c2043c491050a00b40098087109223648ed943702124ec43ff408789220a14016888d0ff610440668087158e428c328885111a25042022c6cd00e6196c39c8307008a3c4c067812f8bfa3c5a067c52b18e9022e016807321b204bc42488d9098e022c2918d730c96033a291c02d21b2212446c84c70116215c1428073256e3c6c2fe88f2811700b424894370115131ea0186cd00e6196c39c8307008a3c4c2fe92cb1e2d10de0ea86a518ed0f0e0cc8a3a86cb500c96540cf88de14ac2fe8d76808b0a14016849123b622343fd8a2911c6105420880cd019e148c02284c7086e22442a883c30d0a2afc46d43078cde18b2053c1d50d4a01cc0ea80a71e0a37c46b68ee91db2030c366802501aa0a1415b8f0906ca04243568307026a33241128101041649a21b2c0731db200946b68e49236a212442b8a22814f3094053807306ca37cc2ddc3a116ed0d9608486cd00e631dc6e18ef1007a00341b285ba9de303540398ef1199e25248ec864109f61db47924ef1804a042436681d500e61ab44dd8307026a265a6e1c02521b2193a63bc073186b3b6c3c8c62f1db9029e03980a71bd635046eb802901aa37dc14391b510ae4adc6fa40a783aa035415b8073014e030c5e38285186a1e42628c62f1ae130d65e380d50026392c72782771c9a199c35a86ab15f12f1e6b380131c85029e01290d91092215c0538a2380e64b043208a23289235da511c641050a01cc95b88f3a8923c7a053c02503aa035415b80731ace3b6c76f8e43051e442c5e3818101860804661843d11e6101476e86b5014e1aac5114c2580e63bac0398c3500e6309261ac3a1185b18c47784c259bda3b54585881b145d2dde3188df8961735a40098e4493ef009464d464f9092215c61a42e785ce183c32d847921da2c2c06842e780f2196c327846508d21664173464f80f212ac24e82e70c9d218680885fd20191b6614291db09221fec5f545e7805a30ac40c91d681a301e423c90ed05920e3486180d10161169e9638b77020901ce03985a70cb64aca2d3c07300f2196c23c90ed05920e3405885a701a2430a2d3d25900e50eae891807d075501ce03981bf8c6618dc6de4099802e3582039c01500e606fc04c802d21b2212403e86cd070216b43e1827f052e413413e832510c20bd2039c1bf18a201cc9078073037e01f404c802d0cb6169c2f38d5b0db200446468c8f040a30b49088c950d66324236cc07d005a196c36c45e78b4e01cc0df807d013200b432d85e7002e1b663ea90d91856215c36c86b30c6636fc9948dbc8db318cc6e145e780e618cc6ac45a78bce01ce0df809900e61b620c1c1830b4d1b660168c5113ee44c44fb8c510d9a01f40848a4b1ab631dc623809b08e6166436c83f5027604fc1ae8c24a5cb18cc74c4c77802a00b408490d923b648e24fbcc5113ed100e2fe8eaa80e7196c04c802d037e01f400a94031856223c86c88570f8a4b8412c86332146100c0398581074229d43598639205d1ace62384ad0d6501ce12c80150f921fbc03e865b20d211ac03984648b0307541068eab0b023a9a201d2e104b200b400a90d910ae18cc32d807d280630ac3e487ef1ab6100c834846b25ca193c2cc8c768807100c3ca8eaaa5c318dc3198f9aa55f18cc738524988662a9a907c6331b65476e42b8849050e414c8d8904ca263096400a90d90f92215c3f7863321463a64806912ba55e41a2711c27f01b9356e0849064837f075435281be985b00b461590d123b5307665a8aa51d4d2e0631b8ea494eb18dc8154711911a22c46da45a78b361b2c2d38151241d1a9603f865b0d9a4b041c085ad0f86492460e86970ec512562cd86cb092906fe0df8b810d4a026401687110c661b3432d8e230b36043424a888318aa377c27d8a751c5d1c4612c8015005a4364a0188570c66428c71692cb0f2a38c20dfc0990e2206fc8988c2d0bfa356c00b92e09ab70a14366802d2256356c93b512b9b6644ac6ac52e1805a04bc1028a411b7d30b63198c2ca26344c42fe86331b7e290400b8d5907424b6e31c8dc0a2630a140168c2d24ee21148688853259644c46e54c2d985a370a0dfc711037e0262895c59b09291c462f3809922561c4290bc6391f3d1c46366865b2582485c4fb859b0fd630dc3888226a42f102c96081d50c8e27dc3f59216a25744ac00a85fd0c6629047ce52cb9166223c6da512b802a500c459888f0d1a36d689589c493f71b2c0a8c4730b8e166c4fd800902a12176366865b0b3604344d3885c9ab7211442991311b6a186c6ad41bf802a0a140df8bb293f7166c4d3933513f617c62f893ec837f06fc51751c18c66))) (q (ReplayFast.packedGroup 6 0x4d461144cb8c82132a09ac0330cba04b436581d516921c341c090e700ee0d4ca9891eb07d61f7c09a94f48fbf088c4884613825a184c019800b15821b2c4cc8633004a436436587df0c9e3e823efc0250f8a415c19787d30fbd184e012812d0d96184a382c6331d01184e86c86330c9e3dea1b9c2850e0a301c0ba8bc082ab122c309412d82aa0dcc00b812c90ef2ab4384c843175904b609688770abb1b345cf855d1382175c38484e08f2f42048ed45bb887a10144ab91d882ab055440f45b184b64052277cfbf0c623f120aacaf302aa123e2c38bc4858f17f46b041af89120a1454f415582aa01141b98af3002e005419382c7091e13dc1c08a4b00ee06bc2778dae891f16ec57942c794520b1a20ac28f07872fac1468938858f14b46d682c721cd0c9e5148d54837b070c0e08af6832b17f46884155808a0dcc57981bd082a075400b83c3050a14b432a86cd0eda055431d8797060606549a0832524e626f20aac285002e00046278ff50332176c193820524ee0c9420c884905f6123c44687fb102e20bc1b38413019205540bb817d0b62013a3b6c5fd1d290f0e32a8f8d1cda1b340ca863b0f2e0c0c2969341064a0f0c4de441586e62bcc2958c750dea005c0228e6d1f0a058c3188f8a837b0dcc57980451716005c296876d037a176c19289c1147506f60008491225210540de888910a6474a5c5cf890a5a44a41028f848edb3a44366876c953f2a7c22881bd1126415ca974b85a10a193a559c299156603aa277c7970d8a19542778b838ec6170c3c34b7f8c663f425bbc6331b552db63198d2296a7004400b81d5196e083464e4b339d024ac47414b3180662e12583c6331a4d2bce1b98af30fa6308a579c6cd0022005c00a81d5158a161c5638af309ee0e04873807705f20d4c6ae8da3026a3242579c01112a6193c840844f08d618cc7e689131a452b1e5cb889320ae07049374ac5808a458a1b9cac506e6231a475cb8b25350dce1b98045158a45943668489005a500c86c86331136193c7c884f700ee36cc475900a958b1c541b9804514592a363198ff4947718e48004a2d8c6618dc7f785871585288e31b8f8686e7207c38a83731846288c514c07709ed288e02289fb004a1f5444d8b970c6618dc3e9902693f7009486c88490c6e00947c390b31fdd273e31b88db8c723fea27bc6cd07790dce40f8715008a308c27b88db09ee00944e7929f091a1f4c7d28373204d273e3e986bc926b18dc68548f3a48e0be227bc0250faa226c86c8b9709ed238e0ea820321ad10de31c843691b71f4c448c6331b7d21de31c8b6c904f18cc70e479189ee1af63198ff089ef1b34935938d0c9e0c9424ad0e71f0901662198058891b11b43714373840a0dca21bc633201d0dce9958073864a439a022c65b008a166c4e780728307393c2fe8e5280e701140398a2d02a31b2c2cd865b06e501ce21b848d0306011424a802d0d96166c039810d044e470c29085090a16054459986bd09061e443424183808a123401686cb0b36060c00484f909ee14840a88af316651db6016876c8f232b148ed448d808a1b2c2cd8791008a125403986cb091a10dc6b48ded1c8a04348da864e900b18d478347ff801a498a3fcd14b1e091e46638906113f613c208ac115274d1db62488ac50c9d1c563198b068e2318cc7bd4705804a0a143fc44c7898e3c5a37bc62f19991b766fc86311be51ace78986a58c5e3c6a2f3cccd0c5e332a2ddcc3f23721db22becc2d1dd5123601283ab9be60b9e3178df48413190484540f99ad203546b9408b9de617f477740719daa035476f4045808a196c2dd807300e20b9c016840b008a07546b6808b1db203e4480801304be1f2449a87ef22563c2207cc07300e2075402282e70816022c76c8d6d0d9a490c664800d21a63c2478286b3041610d49538f0c811724dc1d592c080e30b9c038865b08f243b41c68483183d01c636682e7005a011403e807303aa196c2f3808b0412001c084862d060e049c328848d0d0a311c256809b0bfa11dc2cc859301e231ec48a856f01f201c4100822307d20694a73827f0afa2124422820710a635dc95b8f1e8d0b35cc0098e4e891b1234328c7db1906003c6a6448d850e00b432d848d1ae214b43558c0d090611a42cc85930c620b046ba448d80260da63178e4c84131b34039924306d208246b78c831ae652e43598d7686d3476c44682091ade320c2968baa841300343ed8ccb07421c12103c8b1111a14ac38a408b8bce011417386cd005a01f4039865b0faa1f2400188b318561fbc3e3808b02120c1c10383691c9e08245788cce86d3311c2fe846b260635dc5468f1e8413001c6b98e4f1e3606045538a5304ba02542198f2301ca209a103c65b00e60b9c36680450bce022c1838109005a000c40290d910ae212403e87d51856236c4478739050e4b2482990a3209a081c104836706da0da419282f505fa2dfc3338651170635c443b89390d56154424695068ca3427c27d904f154d022e01690d90cb601f43ea8c2b0d9a01cc8ed808b2486194435984c68ca3170466745e7808a0b9c366840b00e6075432d85e70ca2042431683ab178d194649b92430c97359c0068cc28bcf011417386cd0816075432d85e70c5a192c1d5c9d30756191a325c65b00e60b9c36680450bce1e4418345e780e6) (q (ReplayFast.packedGroup 6 0xb0e18a82c700520b0c86c8849021204343668007035e023c6d983270402238c50e80f311ae0d5c1ae83e905ea431c5814327805252dc5d6886085870b1c0d7808f062a18cc086800900523e441938db304fe4364424863920da403c1619010862b01141638029035e000c3f68633021a3f9c8c2906b20150b1e18a808f008a1b342fb83b3002a005c00885650896186c395874b106619543f582c720ce32ec24a913919790b1e6af8495058d112e20a86cd0c36112a2b2c08f0d9a186c6ac906719690ece18a86330bee2d2c022808f0bee0ecc35686cd005218dc7f791a50906000c3e390d910921f1486986390aca00f4101868903be2eb413f83250b0220dc0ae8c4d00aa039406f45659b7a419c3f58d248893159422243b3808a17dc3668029011e1ab42249160862b18cc18a8b4b011e0ecc00a80171d0242246ac43b3811e1ab431b83b31b7a418c01b83d514ed0ece01490d910ae000c41e86cd21a6096411b863906ce0f7c1f082fd06a6071ca7a8201076615ec8328ac11f9d0c5604781af082a3e44366802913d63a6418a86d293d710547c886cd0052005c52d86d28893112430d8b808893096400a818100061f248d2866b0fda07b4241827f20d2025422480e51cee05e2356c08f082a254a2fbc1af103d0c5635683152489070616485f6835f07045628a3d011e00a44fd86330a5a161c83d8109035e005ca1341c18c6607045628a3d011e00a4003800913a227aca1c927902123aaa0e0c6330381210e2978bad108623820e0cac5147a070401489ea838350fca1c81c102121f4c75341c180520a1c93a81c3038231f411a4a8d91624e4a53bc6391f9d20e601b8838947b29dc3198011002e00540478a3d20ce32d42ae8b6e94ef0114319916114bb00a40d44a4b8a5a00a489343b384060ecc5494a3d9ab2157496d4a3b9f7242246d64a299f7642246d74a21911a42043384a05805a06a24c5ca47131519c62438a770ce127ee85d88ab155927ae00b81a893a314bc47084c11156120c0d090570149270600b8011196110661438487083126f629691269347434c68c4999911a29da3cbc7970ce1255e016848723b62234840905507ba11423d7c52d0f5d20ce6ae906719711cae6aa90671961112e6a890671959105603d84f68807005400b8d5686e73a343178e8e84471f448364205a1a241b2096c6370c7240ea047c12d021a023a0d7c4031d4d023e0968045035e088c04780171332005c244848f230a06641028957106644cc2fe81091d41023e04788c7005a500c44d85870e560bc43198e2d0bfa38c2047c00909120dcc0478aab04fe18cc193c7c31f21023e04784330912500c44d85871346112a111c223118e088c1938011008a04b40d78633082a38524ccc6331721260e0848de6917b04246ec4223864e005c022812d035e088c8c28205106644cc3e991869067122c147883324dd088e1938017008a04b40d78ac7044608140cc8983117a26642fe92791cea32740848eae93331f4c98648bda87617f4a1a4223864e011409681af158e0664111852f23ae22f44704327808a04b40d78327118e18cc70a81a9003e10562dd8ca2864f011409681af064e105431986d39f7e1f4c8064415825a01140d78327004a161c4f586330447088c2fe87d31fa1088e096800703aa3f3481886cd0c82150c88e81a30da608941114327891628f20d7c1af064e005c6ed8017082a510c57185fd040a06644cc4327835e209c52086bd0bfa2ec454641af835e005c0088ddb28862b8c1028199064e2666a23898394422eb2193c1091cfa150c65841af904e00943e281a1035e066435e87d30bfa3ecc8eb8fba835f19dc935938d064e06bc197843d225e3fd23efc1091bc51cae243940c882b4c3c571849108290a361468bea89f31f5444d940c825b04b438a44958a661caa21fcca70c62328a1d3c4872349059e3188e18826b1f445d6412d825a2744096813502ce005c008801519020e9c03b8b48874f005c0088b531959061e288818708fa05ba0b3c4f902cd088e0ea843f056e0a140cc8a5c82cf0094111812d0fbe04d40ea8225025a0e9c0b380250c66080c3e2905721b21b2c3e980250c9e077c0398f7a82cf080c365931f0c6630740cc815d130653640b343a7844604d41d3849516d91e4631e8492892b04d431983b38fa633ea1d3c02509164e348858373064a439c54b4223808a04d411180250f8a24d482b82032a5e4294192863309290c9e552926b1a11088e11186330fa63ed2111c02521b21e420d7cfb924d63ed209ac12d169604b40d7870d21ce0d4c1928b49000a0e0432e8135004a1b2c02281d51332005400b83270fd6122442783e707e60e8c1d383b304fe24ac2c8904d18f62124111806f0ff628124ccc1af025a04d401287df21ce0c943198045271a3fc49049078835f13e40d749578a660cbc34544f9969604b20d7c135025a1b2c0228957002e13e40d792ae89f300947368e8d050a49dc4228853256a3a3a0d7c1af0c9e15dc4468ab509f1255e09a8025025a01144fd87df89124692309c62f1ce50dce0128372826b04b409a8015002e184c3ef8033001601dc32e81d50702439ca9891eb07ce24461f583cf18951f7e5a480771696354a309c613025a396c0ea8c1a8c2704d400b812d16962ccc73541358c26) (ReplayFast.packedGroup 6 0x148448884a111d2138c7184417927e0db401c86cf0c8a04344068331066e111c20b8413139b51f4075830b06ea0f7a20bc36d082e23fe31788fe90b30fcc42c493f86da24f601c86150a6e04343678ba9124b28643cb89250811244632288e91c550a76075829d139923fe32288e91375238e3188eb086db0db4471810d0e96066c2bb80190a82141c2848b61178210e462048e391fe244449e946d0c5e238a488c36d0cba0c3c1b688ff14e10c3e086870d21ce0e045a48313061e47ac03b8910927b380c7af928b1e6923fe31e919706d91b96145931c86db0434223836d0c8213d21b6c4470dca0db449f893d11fd24fe372836d0c5e18c44f5436d9c063d941b68f34927b45fc49e46e5927e189c2238b4b0dca0d0c4ea863122fe31bc7ba8e650b16180470349d59c063d9472f8d810b161802372c10d082e1b943198631083a4814767493f8d9e275449f8e0293ab111c317917f13a924fe7b2858b06d618b432c8f5e927b008c49e48ff8c7a19044fd90d90faa18c446c889b11fe1fac70348ff8c8218f447f893f1e7527ee7018f651ec63cd428b8f5e927f3dcc7ba893f1edd27ae6438f6893b717fc19f468f8c6a3e7a2fac5f50d1e12f24ddc6311c6d26b63188e3c934b18c43198df8933318c43198ee0931718c479549698c6a40da4a0c48b14cd01663fe89cb01ce080402c493d8c62381a450cb871c050ee636385410c820ee42bb8b2909e2001c9d2850b11421c621dcc7d5113615045e0844f090611ac5ab840920b2543421c83b891ff18f422391f508d6043c7a8844e91e718bc4ea48ef8c6a3d722edd14d0bb51b96318863328e23b3a2cec6310c663b3a28bc51705161484372859c91d300e430a8a610a420c9498b48e39ece4a2c70245d18c56174235dc6cd0d751c2e284870a8e2f035438b48d7804a43ea341c6c30d052026a81880880ab007402a42238052088a099c55d0265235626290e890ef0b646a14861a17a101212fc22d04bd20f62878dc4906f0b345fb44638c82118a167c3f3059d20ce3648bba88eb04244d2436186c211d2030c06102c51dfe61b877e8283050487f41e388e61022070c1e301c10a5614f82948f2f142450045cd8b9a424a3b7c01b1811116e89f845a8ecf043449e474b8d8e25a22aec1090ab91d0e321916a8e574504a3141618c860582369c47708110f9632f83e48d5b190458041af837606ba0abc01d02ad1a0e08489ba87670ecc764444b8b162f0220bc4170d9e112c79a8e031eca162c1b58f5f0ceb18f444e4565990e310c8f5444b8d9e043432280390c2a29f4290832508961284322889c89434c5c706444b8c8a043401c8a7d064a18542908c5f088e321c4a491830aca112c250858b02e623bc4749081120a4cb43a18e2f0ede38aa329d2171db5105e20b85db96ea3b2228bc48b0bb62bbc5954417821a191401c861514fa14841928417262e37ca20bc645021a00e453e83250c2a14dc29086530aca145c2418417093e299c44d863721ba232412c847f1b79145e3228039085a10f428b4565a62e38ca28bc645021a00e453e86530cea111c62f83250c2a14844cf827f0a2e15941b89317166a301a329c6cf045a111c20945db82e6235449f45659a52467c75644a19d56467c693444b9a46467c75344138cc242c21d9c6391ec10e260118c6686db0dc47a943699de60d162718eec858b33240068d6c8587476c4cc879684c71b34479408b811615920c1d4d1015d022e084808a814f12843b3408b811606bc1b4408b814e060c045800f0b760eca0c1c0a7011606bc48087d3001e004c7848cc91ada476421e83571e0e46346f840a78212098c225852d011600040d78587178a41ec16180a706da060c00982c50bfa0d121b6c5870a5a0cbc43b88e10ca627c2162c0010a5a41ec3428bc51bee14b431882c51e450d166bb8bc51bf614b43188f29058b04f421988fb1112222c44a90a7089e431427242c3835e003ca5c8182814f06bc64d8ccf13f6029a131c08b000200240d7890117f22fd4774801305863c242438a211092215c46c80e921d61f0c130c27f04c23c1a074c001050e428c82994b703c209843418389058a098c1b6834501d10b0e0d7808b1202004c6b6800f199200042fe8f0d0a66104c76c82c311fd104e0d785fd1e1a00241c087c30ab609fc4a08df0858714cc19780070012176c6f8813d08664a9c20982011112214c16145f78c623bfa2c0c0e50841022e0458565808a4522045c1090115125600f81a88117022c1ae85bb06ba2814225c1af019d0d760d7914a86af001c4c5408b835e0754225835d035e022c6648c9b004a1f5444d88b3284e2f445cb8cc519a22fcc667408b8416007c0d783570eb643d404584951bf61f4c19e8f24892b44bc21982812541022e6f6833d01150d760d781d506ba112e654820d035e39240d7801f1086509c86c8e531c8a21242fe927915ca393c1438e4286bb06bc1ae86f6876706bc37b435d86ae0574105801f03aa089400380090b0e436400188490f8e2b94950805504fe10cc07280d9084210144ed852513590d5e105801f035e436400188490f8e2eb49508af11e1a10cc8978ee8864f01ec96942c7a1123582161c0f312ea0fa41f8948d2376230a0d7c2c7035e04341618315802e18cc8c242c38c660b0a02ac15d00a9)))) (q (q (ReplayFast.packedGroup 6 0x1f8c00780131921051e3228039101a1ff419b881c8163011c3f583b914e24c7c02680410fd6011c890810d0d9e0ffc3b3809f077208bc18580b1018e02ac28482b70efe051c1138b610aee181c21c8405085211ac313844f05c6225c17d882d1879051e22380810016027c29085ab083e108c61c840506ce305c1488a2f065e05dc0aa81110fc5031e3ed801318dd02c689f88fe808f01340208b4b0ca22ee460d4041821a1b3c020863d1a020ffc284849f158a1e5c058404188f608bc185810d0d9e0ffc22381871556174c020807704d649fc88f82d9016501060268aab0fd6111c0c3819b02da1b3c23d810d07fe011c68084130cc218b42d482270f260102023c43f001e2802020c447021a1b3c25d82b7263e08bc185830507fe1d9c02382df07060fac1148105039e0a4412980410cca16fc0a3814d028a075c5434047856e4c7c08686cf05f647ac19283eb06ee04140e7829104a616fc020c041008e24ec4a880c7129916fe332866919e2055467a45a98f2e10746a3447b809a2aac2238187152e104c36787eb033605b4086847b044e141c2bb85bf249a184423f83670b520f1c03b92c708d6113c44b882d26950f1e17b83c7067e0fc41c1447f821a1b3c62440b18a0e089c2df8447030e2aac08686cf12ce10a400284010b4e02c223dc53d08fe107423d447f8a7a14dc086874b00ee002c20f847f1a8e03c23a5c4470d9e066c4f542f785ee1a7419183e90705104e22386cf033600e439080770825066e2238187021a2ad42a0874b0336141c0028a9e956b04343678ab5044e141c2cb85910a122b140784ab58a6e2ad450c8ac58872351a55ac5ab028610e46134187830e460a0e5c1990b1628220bbc0010332072c0bb4aab821a396c8ec8767013d2a7e2cb85910a1203c421c847d16ae256e26880b08fc735740068cb88fb7353c0068caa8ca319443ed8011002e3202332ccdf19c2199466b41878216061a3c3c7870ec917d66c785cf8c62365227ad3010fc647ca0b6c6c70a8219044ad84f5000e1ab4a0084310c5a17d438c40ab953e042c95180ab0a22074c0b685ce953f2a7c63f800f1a7d2a7e009800d19312a5e5498c9b002e3262549c011001e375a53ecfab0c6a3eba055c10b0a224a8c055909702da04ea53bcd290c6234ea51ecf6d0c5e3d92517ca2f192a004c65e4a2f801a003c6b04a1d991a18c46494791996a18c465d43bb99a6003c729436d9d5a18c475e430f9abe18c46ac41238c6634a2026c04d021a00fc1b681d507761e4402683b9061e048c08686cf005228723c8c7910777111c28b83ba943b28743188e2d14b6383250ece3914b6384a500cde50c6a37821ddc123009a0eec4fdd1dd136f38dc3188e2a87771b3c08683ba935b212442b92de89e318bc70741d98d8247d42878c870b9a44dc94b84f1071e4242092c9ad1c65048e026812503b2048a1dcc5410c821b2c08682270a0e00fc284911483b30db401289030771048e08681d9024a1b2c1b68025009a44844db83ff045e1d9c17e809f024526de1b6804d024a07540ec830f22420434365832f12060ffc11784fb0ece0bf404f938d004a15945e590d90c9e33c2187c65d061e29c2481d1f50a1e321c203913709a6107484e41e183a2543c0e941d98f2204962238517021a013401f836d009a0764092412387fe13ec28487d50f9a226c40589031d72048c69a4125821a1b3c012812507fe14243ea889b03c2240e1b5810f0aee11ac8258a1883c340f431a9046824b4484367810d07fe1d9c197812503c1027e019843d1226240c00584d7013e49720f0c02521b24e3432781e11f49049611782fd0d9e04341ff84fb22420cbc01290d90f9a4e34424880b175a080493f857b0aca048c09281811921159675786351d6d07660ec810d0c7a15920ecc04d0d9e04340ec83bbaa120c4c5e194e107bd0766026836d22420434367802521b2193c31e86cf021a19d44a483ff045e13ec17e81d903c318bc34741d99ce62f2c677413f82a604fa0adca2f234e49920a9c1d12482074a026c36d077606bc026810d136e07546fb86cb0052434c6f590d90cba1c34873838116922124192800500ee07843a5827f23d60e8c837824a809b0db41dd810d004a26dc0d7819921b21f243e28849102a06844ea815b0a8229ac3a58325000a00cc0a984f7199e3b7c142804d03b1056e1b683bb033200943e4881513aa1f140d090d9109204344db81af0d963c94327832f20da2eb476f815304fe080432e83811692056c125800500ee4ecc50049d5804a122c8c749b78f220eee08683bb0c82159622384f48a2f190408684f48777111c1dd85171be645fc4d245178c6618e48bf8e2e8777111c8bf891106da27ec1dd856513aa18c47898edb0a2e3c622b2c6330c72485c81b8517205d0eee5a5810d0d9e075431e8953065e26dc1dd836705f60d4c2b249fb83aa2d2c60d86cf0cea27ec500c025065e43649c68849199e421c78949fb8c6618e46928aa5205d27ae330862c93ab3c8c79585171dc124fe20b86dc9223105c79486311e2d105e31986370c7240a21b6c36d0c8a321c20b44a19a5e467c75944178d9e0db425080390c8a04344068337082e465447fc81d0ff923a6198833708b6319407544a186da23fc1b68039082e191430a810d18be41e4367880d064a) (q (ReplayFast.packedGroup 6 0x1c8c3a5c58921c91cde03c8045005a3b947718bc70b120bc2103c6310c5e254c78f8e4d0a5600b410389f30a8a193c3ea86c3002635d2391c3711e591c869a488c10ea229b22efc5df1e0a3b2401680451e3204343908df32486026c6018aa30aee35bc76d8f1106e218d48728f150abe392a390c657021a1b3c5a5862d1c96495c6b791b50c9e3b6c84d83e506ce15dc87246db93a6490a2efc7370995160e043915e8a6b0c946b580132719021e36c85db008a021c7758f131e32162401685351db60a1c39f83710b061564603885110ae215478b878920ae20bc45889070d9241340bd90f7220a1d1c192811d0a421b6c3918e4b1e2a189c92b83a08a6b0114016818d1e251326248905c831b197c03f8f190b12137c0c689f110de10cc24184910a6a52646f9860f2486356c18386c315b906362c48ccb0a5a21bc87b8483214e1d7c43e8d6e810f021c35240cf831a5062043c0cf0bb61b64043804505ba1cfc1c3c85318b10b9e8da8857256d0b763178f20810f176c36c802d008a0e1c043807d248600bc6ad82dd12a6197c60a8a5705ce177c24185350aee18bc7268d710a5a004c408427380fa529c24b860b04e65232173c4df1e4239546bc86ab0a5a0604009846f149a10cc264887e810f011404385df09220b9a2efc58910dd0e1e02287210e961bdc105862f070e120c3ac8f20870f197c02284df21da14d49a48d71293211cc00685ed0bbe0e1c5d947598cbe43bc13f849706ce075c2c4855f01a239344b68d708e9701147728cc30b1210d44f847218dee18bc3908df48db31b6477b87179df218c43f58efe8db31b64097411788f2045c85646d98996176c35987170e6e1b646f947378fd6075a399c0e51c451b661478491021a1b3c36c47178e661c5a043cdfd1e420664043473387aa13541ea81d68db31ccc36c8eda8e67426c1f283670aee432a390c491051e43ba38ecdfd0f1637ea38cc021086a11ba38bc07d0e411b8600e85a88d1f1c7430ac58509f64832304c63314e917be3198b728b7f006c2d4c733178116462c2878b252222e4302457ba3fe3c1a2b8c2c1230115a632e86088acb096c12f90631c49150602084ca816b0a1c05a44f189e2383229ed05b0cd20a1c71344d79f2218cc76c44cb903e1fe2217c62f1b050ede21e80331532144c1db84d702060fdc16c90730af5090e21e8033008249b4121842c827f0c8409f42438bde276430e8242878f16148e542438ad2185c12143939f0a0ace3178f8684633d543178f5683b30d740d78f0482df26fca064147a0e220c49a540d785663d32020c041006e035c3208541085e456c59b8b390d8e05bc58b8571190e051a0b7c041006e132a0a3c71903b21cda06bc041006e16fc367810d01ae0ffc0b7863d045e0c2c0a3804105fa13ec01b87eb0d1e2d2c831849f00520f1c11883930aca296c20f439380520e4a20ec80b213d0f1e50e8bcb061d08c6009800d0f2105be0208037014e1e5c4b340d7821a18541e380d7083a14f42cb8591046203c4284816e846301041188a788a7b18f431386cf2386089c285853d0dc114366b7820b1905035e5a580d70b5110760868041006e2b04287850d28e205bc881853d083a532c48a43c7969604343678041006e304c64380a708fe28640a183c68c2b043402080370d9e191430a8c13014e2492347cb4b008200dc8ec843d0a1614243b382ff08821e5c21546659a22467c74a465383022b6a303c58b06e2297a2fbc58b06e242a22dfc07b0e4116ae8cf8e968b53043436783c708fd167601b829b106e2b2a29cc5370c6a37040098ea88a6f36f40098ea48a2f105c274c1d709ab3c4431a8f1488634fdc880843082ef3c8c3188f1281af321c902841d01ae0e3c0bb43b38b3a0eca24fc8f311de3d8223dc253125d0b3e16782b4887315c43754429a04e18c481d40a7806e029a211c9990ca5107e20f868f1f35107e31784e886ef243c33f404186ee0102209cf350c623cea0ecc3e90f5505b65f3913a819b38743178e1e8083104c066804107c503360b681d90199104e020890307c70ee431886351fdd0ee67f9862f1ff50a467c586311f0903361bb80cc83af18bc78e4187801e082c92940cd819a01048af40cd819a0a44638847703ae06bc0c34291821a03340d7816d0082273c643850f28e220f429b9090819b01041bb8291019a0dde06190610fc2089a159c62f1e9d0a467628ef90c8a321c2fb41d7a0c231c423c810f08ee030c38b846316ae100429c419b9ed618bc7b14187882e05de643850f240a10ec848410f82a24cd2066c041019a18cc7a640cd8082191464389ce818f18cc7fb40b1a7ee53c43d240ab9fee18c4803409f86e24a1a047c371180d0226700808f1bdd0136a71891f17be46aa023cbe711ed010602086cf009a18f4223810d013e011c33a87d3011208bc185851701620ffc284850b093e18b4040800b0156089c214875907c61a8a058c4710566073a055c5090a16127c36786750fa6107c3cb840509aa02aca85838307921a8a055c10d0d9e0bec8f592dd21a9027e31e8033087a47645d48c13215d022649e804d809a1fac020810d0d9e0004223804722420ffc11787670616027c05580b102da28bc0a380c7065e055424590a1051e212442287fb2102234c066810f1502028c0448c9682ab) (ReplayFast.packedGroup 6 0x108436c80810cbe455c0298df109220204787840b1e1a152c3d385330f160fdc13f84971f02066457044218102111c110840b08421b62110c52d005647f41d28221010215144af88f28a8b0884040945d0e52187c2d042218816111c11082070102116e32f80528443116c040807f21c214b4015865f0b06151411082730fc643c22c1c07f21c21a0c210d1fb04e70a8401a8272844333542c18d78834f022c77c40dd982a197c00380090542246ca53860b2666036406e837f04fa12ac11092d9034d0f2e32f800700120a8448d860b01b210841e58a9491e71eac30f886e91b300346b545fb83b217ea1aecf0506ba3b1a443c0131ca9033e0678b94900b197c03f83e707e60aec99947e389220eaa3d5c487092237ba394cf2d285a3c02341cdfb14d213ec85685230d0519b624384f88b431ca433640cf88f21d7c13683b5176a17a406785a08e2f13ec213466d91ee37ba302c487239d17ee9cb8ec68b1b121c587444d957e2e14447919c88831e2c2c5860487ef00ac2998b7c8767470c9ab8226868f00c43a142c3832e4ee215ccb472779075e0138491151d03f60458f128103020435940e98a5a16148fc40c1801a06a2040c08111e63b643f58422810303a408680e907ee020436789570fd60eca040c02b01d20b0c0188a5121c20fdc24387eb0182102c903887d0ece075c15e931f010203f422083471bf60a2c51981990e462a1489f82b8868f4c7c243858d227e0ae431883471be511062438f291bf2527c8be828b0bf5075e43e92070ece142424387eb20ce110422681d716c2148482a905f0c62392ca5d8d6e83af163479687230b16075a2c6c533217e1632226ce511e5223fc6ba43f781d2030438b42c381d2030436782c3090e255c1fb88e7198221f4720800f17820e9c2c58ed287ef1b3c30d802b090e0fdc29082270aee1144449889b21921f5432891fb152e0a2c5f543f7a0aa222440a8895110e19448fd8a9705162cbc61842c3998e2d2c77c8e47001e1c64318852128e23bfa130d4b318662f02074c7e3090e0b0c1fb839117f22fd4480802b14421134424885711b2004c1308ec701d23c12130c901090e00ac22680131ada288446c80071e0a19b4786833b0c8609840ff466d805614cc8be880523423ec44448f0b08d6146490f8f070cda37c21fbc487072233244808021001e1132161c7e30f560e441fb8ec7005a0b0a1fbc48700621d0c786802b0a66201485f8a8f1e163c3c7d8855d1876144c72483f702d2004c07e8d6c9207223c44d8c6291ff004c55c48f7a28e37f23d5c7e311e61eaa161c287090e4a7478786cd05851eae6648021090e1eac636857a8c0b0dc430247ab8f563922291c52319a523ce1c887e291df14ac8fe43c389220a2c1e148d397fa294a460c00f14b519c63ea888f113619c245cc027005a37a243ec511221e1022422c61b1c8d20f60068a648ff714b48fe47e38182457a3f0c815219222244498c62889b11344d9905c8f57003c9318f048f4b003c72a479780fa1274195475d8a261464160849d0b320caa3acc4070f7a27d239bc00d0e31160e01085828d6f14ac89346a589f642b2341c491161d160e00691268af3419c66a44dd8d82186a26ac2872099133e6fe871d1041131e66980210ea110969d390ad0866109222dc447074b102c10343a18a5a1e4a16ece5305ba334a17bce4919920b76007808e8183102c22380c1040d0b46321857883af394c8728d768183030408483a102c613540b181d681a34e6c6fd40c185ee131c2c180c101a23c6433792c081a3452c16e865b2582495c295862f1ae200ac3c98e4c81831bd417b80c11e0a3c6476d8e4b1e2214ac31a8f15129e30ec6b7827707e6060412e818f0a96284a060c2f701820b7432d862f1c9a0b440688d7085a314ac0098719199a490c3528df481833c247878f070cb61aac06080d180f211e406890ed08ce0b2451340c18cb6392476c82771ada097c0c080c10d6e116c50b83a5031d03067248d6d03020fcc0c78a1709ba133c35a82d11262284423989e1141a03046f84583898e0bdc34185828d4b009c18345839e0a3c4c2c18eda8d07254c35284cb0b0714ac3c58820898f160c26386432582177e16e8f1887430cec32186c90e860e84a8882fb000a00d432d8c19176e1d743cc846927fa12fa2c1c2f70e72131c321833b0742001c0ff827f0996254c1c392a887430cec36487430d3a46dc17d42f79696045c1d082f710ba3c643f5898a85ef043452882f7000a0bb21d0c3a11e221fac78e43a18e720bdc13b80b112a60dc43178f131ade392c78b878b0302097450d839f15fd0bde08686cf14a20cec1ea82f707c1081e0978583040e457a183c52b0f25081e2ed85df0cae081c00481090f2a0c1c016865702bd0c1e3178635060e1b0c78a415f82be3c7a103c02d040e1e5426386830756300c1d084e88d0714ac1d5809b1806490c2bb86511021081e32b82070f2a3c5c29586831c963c4431a8f150a3a42b41d04683805a15143c98d6e840f081c0eb80610c5e3b7434181d6840f1e54317802d0cae081c03f873702bf3934295854513e6057c6b847378f2a3c7a103c631008a00b410380790e6e1d4429587590f26395472886c321ee22c432747938026449a3acc079008a35e499387d921ed1d467298f2d1aee))) (q (ReplayFast.packedGroup 6 0x4b241058f188f57133c2dd83a68c17182c72942dd81a230d416e85048ea329bc45642dd8ea20b743208b39014e1dbc7238ec5013e003c4a48cc68edf00dc3b742dd8f4e0a1c0ab80291e0202fc16e47a79da21e962c486d28edf129c03e80bf1f2e041a3a8c0371caa3c0c76980bf1f2e0a1c66a8d791e42007c17347299da2479c66044cf9da63cb4143822282af14bc4da40d18a0a191401c84cf088e055c30f80d11bd641c45a185bb0575034601c8645115241c486e872901a23cb2394c6d30a5e2f846fe4721891614bc8a24157899e111c282861f02ae22a45dc8ee30576479c661470d807219143a18ee308461b0c40683250a5e4d620abc4470c3e141438680090b3a055c45480390c8a3cb48388bb921ba4f544cf41578072191429786d322e6238472a843311562ee40ab8cd48e1b111c30f80390c8a1d0c83888310e1a1c8c72990a9211235da386c52f11c2429c3698e5523c22ee466a44cf8e1a133c6f78f031dae187c333c28b18e5133e38685050102254c45480390c8a3e5c12181a107121d441c4852f099e2d5487c83710cce1dbc66a470d8a0a1b643868f031dae187c1b888a927ba3c02386c0390c8a456425388a9293617cc36ec4a7017e3e5c06d46d980721d0ca2f8f031dae3c0430f86d386e24f72345cb3b02e51a0e0188b948c1716142fdc3710e7e215c41788b102f6441408e809e82bf057c8a245bf803a06a2139c65f10be1bf413945a78836102216dc0390c8a2e4c16d92288b43003c21c808b1c95126659c82c106450d161a28ee6836b01fc0da84990c8a10f459690e08b2b33541d38dfd067a3c0a04bc00f0302039c8549213012d163e00d801f1bd1125600784948b0701ec32f84a712d64e6443f949916d6100485690948af742a43eb8b9a8a8b19149004505810204ba279d3ef1ca513469f78cd288ff00dc3208b3906460c6c16084e88823006c41e43dd807219146fe8f0319aa006c7cb81b3036a35e413f848310790e961058ef88647101c89b9181167227b215dce43001e330a130c5850b7d072e00e8cca8343063401c8176817f10f44a491d9018602fa0c6c6511f2e05de722800f198905367728dfd1caa33546bc828b00360b9c79040bf8c4e02fa040c04b010e1fac0bb404b874a012c0c68001010e0434040887d16c6053432e8bbf0e1a0c8c634884f06720fcc15d83a2829b06340008087074a04345b1887d0816012c22382bd240e1d9c130931f029a02f42c590bf1126225c29081a1105a241c1ee8a6b064a10440e586dc882337a45ed8e4087bb162c23f8367173637ec0e58ed0876b2a5c0e58438829b121c0008dfd1da6066414789d51326235c40a814d11124152130c18d0002021c1d2810d16c621f4205808104c20ed485f853312210ed672a83a70026516c6bc43a58816081c043818d0fd60434040840b076a1fda025c18d010e02041d28487021a517445a8415000221f45b18439074e141405e90bf112614841dd905f20ae29ac20883252132012c4cb43a78f4a33521d2c081010e043445a86cf074a1b3c30d81170ca10e96663800f10890b4601587d4831b021c0868081031a1054168832311720e9a191c081010e2efc3868353021a13dc560865d18ae23a401583f310fa0c8a168c087021a02040c6840b040e105449b87ab18ae0e920c6c2210816081c043840b031a0986086834705a10636130818d0f560e9655c8f00831b021c040818d09d109861d2808100f6021c086906509a2239c5b1887d151213cc1d28087010201ec086906509a2239c90384fb090e0f741308cd289e747941d2c3a509a302040438451821a51721dac07f21c2217c0f183b48873303c7204421998e003c72343b580fe194423c875f076a433c268858f0b4d0f7654791ad17810f669d683dd17810886015867083c701fc288800b0da613cc1a085950ebe1c820c6c65f0a1e1b0462a86d3080e078c3168595087203c2043c6b304420024040840b010e063415e87ab08423bdc6f887e103322fac4ea827f1d8e1f0c30f828911322b3c290853307b2529478644218f5600ac296893923fa22244458def102a429c5f590f704fe1f0c781418d810e00ac0848009010206344808ef7090e288442485451d8e15ec78684210c3e19742fd442188a22f044498013001e417c6b68cc9082210cc210457b8a0a28dc83645459dee00ac150895f0f863c3430f853320f50636043802b00120204205852d031a47f4103418d8a5a00ac20582a112be1f0c394854b0c3e0a2459090b90cfa057e2418b4f07b244f2043c0810816197c043890102be37c4430849108f235b40098a4115723b1c0298f0c82bf111c2a24087888e102c04382070102218423c865f0012014c0af86cd16bd057e040865f00a600ac0848009031a18bc0af4545982a09cc103442186ae101a043c081088e102c60a8273010d088604082210842105427b90e7126e1eac6f88077064a35b40cc868b019614cc6648f0d068e0d72210c2210102105487389370f560c94015852d23fa1a2c0cc8dee8443088478784211dee15146f8857b03963b1a2bdc02b1dee3c3c2c180050e8615ea2c1c40b21c20b440158ef71e1e15ee7868533217d151677b8f0f010201ec8328cc928ba3b1c05e889b233239242af857a8a0b14cc19791710a091086110840b088e) (q (ReplayFast.packedGroup 6 0x18cc81992a9119209fc12c908f1b7d0c6e18d90091d2a16240d390671b5d0c6e063858906e2245c35e4257863602dc0ea8257160e0044a2242578b0e14ac99c88e1090e22b40f68853120a18e431b832706e2208495488c90e8e05ec3c6825704aa16f43bc43279a6e3aec0108a448637270418d90091d2a16240d391fb1b5d0c6e16e858906e2245c17880211a190b762958d130e323fda15bc85f006a021c30f82af269e0c9419b828f056e2c0c0158aad01d2429c72a8bdd1af10ade01590630ca20bc4263428f9e06391c1b881b30056331c8728b031ad508662998ab9238e4bfa104d0251d4645dc68f41b581ca31120d9c52d09d5025e2e28096834f0964841414d806a07f40ff94e304560aac1f89347035903467d0862f1f51033e31b80979d063df46d08fdb0302025a05acdcb1f523acc822818104b2025e2c48624811718dc8844089863e1bc2039c5d32385012e33b80730096043402084b90af901ce03987f8810b003c9fc40738cee141403985bb0cee141401980b5010a025c067814d03aa02247238ef90116439c48c853480e719dc28280b5010a025c067814d034e161c0398a9703322822039c1d50b1e1f1406890571be6326c0458073210d069e0ea858f0112391c77c8cc7051e2b9400787d0829b1b341c08415064e49e4045827f223a211c78b40cf816a021433b8505012e069c2dd80cf0cee02d404280970cba1b34282814d216210e20a6c58706d605320d3cec5031b191495e414d9bd237bc64d88a90b0e479c6fd40cf8cee02d404280970cba0e04282891b24f23b142c385bb08721ca204bc677016a021436683810a0a4b0449b9233008a06dc24b9289000e0b2ca0e818d0aee0a9a042c0850cee06cc16e85050b7607540a683b503aa163c27c898d0006122c27d87c71bae326c6f9840704162512042c677010a06cc16e85051e06391c6f78097198e069c2fd8f00812f003c1d29252810b02d403f865f0cee0b7428280c3012e00cc21e8f97010a086420340978cee141405a865f0366025ca9881b50cde18bc78f85fb1e41025e33b80b50366075416e80cf0ca2025a067c07f0cbe033a04bc6770a0a02d404b81cb8d92082204bc1b303aa19dc16e858f0f9207b43f790d91212141405a865f04ea06d431483fd06ce072c929820d0a1a42a404b858919a9072e6fe871d257d06d6305908a836719dc0d985050b7619dc0d9844705ba14142ca8389035210e454b88a90916451429783ba81a3122c01284f8816b19dc06882b706ba19dc28280b50b7606d48af41a7887a00cc320926d063620ec21640b5856e19dc068835d016a06d40d38deb19860aec19e8ed6834f19dc15b80b517ca03440da81cb034e11fc54b84d10116168466544d189161b342c38b84834f06d415b80b50cee03445f281cb0d9a391c66381a71181072e6f481cb1d8911fe3668a5b0faa022c44d8b971be5072e6608439067902d633b8505016a150c0e5432da33241c205ac2b70cee03441ae81b50cee14140e582b7065a476427d85bb1d8a02d478041cb856e19dc068835d0cee141401b81cb20c60adc0da867701a2457c2f385a10b7d072e0da8651039606a48af43dd8c2218742a48a78865b3b043d38ed685ef066437242b7899619dc0688505007206d44548bb9056e0eec15d852f22be2d6447085e717fa393215bcbb9007219140e587d520e2457a0e5c01d0dee072a0dac6770a0a03440db80c3244201140da8de91d820adc1458ec91aca3b0433b8ecb0d6a09dc355825d15f106d633b850501a2196c36690b083670b740688505036a06cc144861f1bde3b14322803911523c04218878b0346066457441b38a0a034416e81b50cbe01fc2c4818d000e00e401982f7019f033c23c88ea831b3e5c17b86451152090c32f807f065a02040c681b285ef37a46b286011c8106ce24181b304fe27741d541b59da63c0c3228039036a0f7216ec2f70a0a034401b82dd0ae213443209173087a11fc32744d189e616ec24a84d08c9f41c432887568ae301ec01b8e5500522744796864116721ab405380f11e4218d45ec8f2b0ae235e216ec2dd22bd17ee19784cf8a5e1a2c87b42f78a0a03442a291d085bb02fc2c1414d9bfa0e9c66a94c3051e21245728f1881a3034476c8f0f0a0a0dc40a68df105164e6c42888552192234448382f71e1a19044548ec705ba2cc45f542f785161e2c3a286810cc63c1a0a6c0d11db23c3c282814d1d8e0a1c39f885721020b7405f8ef7246e4b3a16eccc9003e0bda0a6c0371e1e3b641b88645115210c4786878b029a0a2430f8bb927ae2d1413f882307060fcc4cf414d8c8a00dc253945f017e3e5c8ac930521be036a068c95301a20b7415b85050cce053422382890c3e17ec1b88985099e375a2fdc447050e37f42ca848b004a2e5c21e889316223c6482b88d1286d053606882dd0cce0a1c0a685fb1bae162463945fb829a034416e8667099f16242fd414d8a0a3954781814d00260e9c95d8d78829b141406882dd0cce37f401290d90f56193c021814d0a86133a3d5c6c9099d199e7698de90b12199a2c7c58f13ed182e36184e885bb034428282dd0c163b043d3ce430b761254661460b888e187c01b87ab0da6182c320917320e210f486e873f08722f8c660460b8c161e9a3d5ced30f56150c01483a719aa) (ReplayFast.packedGroup 6 0x2dfa16ec505051e06ca15fc047016a0a3ca1281091dce3ef47bb8e7d034e0afc157934f064a0cdc19d82dc857f02d414794251f7a3ddc7dc86d31f761984029428f838a03a40e28047016a16241478109001200d415f8e6d06e214b4353882b10de00544e081970906453c6aa42bf838a162414780170d4d0a3e02380b502123b5c28282af269e0c9419b828e838b177c02380b5070a0a240848389269e0b8419d8587057e152c2958b25038a51121c4d4450002005c3fd8eba870b04247818e97002e0cf216dcab1089d09ce00885be816b09cc05a40cf802e1f243f7800904b206043358733012902d602380ed0a0a0b6c05a8479215a13ec2c49105115a07b4429825513d102d605a804701da141440d8109019d0d4600a80171aa502d602380ed05b6141401a80b50dfa11e485693a70c4e18ac27d8433070a162488288ab115a417c0f6885304aa0844346425580120dc446486b102f502d628280b50c6e095218dc015002e357212ac3511b8d02d60848505016a095418d40b5821216241b889170c6e02d4321833b03fe09fc9548abb0ab10b6e07685050366109416d4385806a53b419d854703fa0d8c4cd87b504550c3600a80171ac50b6e07685050c6e0d446e6414d829a011a15bd1050fb2232212ac015002e35420d5c6371b99053660a83ca81db00d4157863f269e12b432b94e726364b62023c0ed0a8203b40a68035008e1d0c0b18436829b03b442f8047006a3c3c0a78ef70c3e0abc2d2863f269e45a476c88f906e20cdc0a68d6d14be3c1a0c5d2a90ab243748388254829b01d4581883701d60c340c5413b80f60a8401a948d0e9e535c5b4913c81db011c15b945f051204eca2e8a25006a1d0c322843102c62ee40a683370356273c83890dd01da09fc954842281db162432280a72112108c51282db0c8a00d405b8acb133e535c1f982d307060dc45a28b0915fa258c59f825904b619ec07641ab806a2ee484486450156161c83881ab21ba0e1413f89d71baa47dc64b43858c8a029c8448acb29ae19e424184c10c6e14bc822413b856e517c023861f070a00d43a1945d144a191483890dd106245cc0b18bb9029a0cc43e7816b027609fc954870d1dbd04ee5dc8645014e422456594d70cf212c41fa813b02fe05ec1b88952870b0adca2f8a2528ba1b6477e42b7808e217c15b80350e86058c1ae92a501d2458a1aec6390c6e410a1a8c015067b00ac4de42b790be0a2401a8743008e187c15b833d0a9600d43a1945d02c647ec1a88ed501d23b5a1a8c37106a23b9c6b48a5f1dd90d46157803510021cc429680e9169a3c0477f87271df10cf601a8743010e0b1e0b1857c856f058c3e74293a1b62dea12acf010f163bf20a7c0871dd1011ea2e804682933a643178e9a80cb18dc319902c808f01942a08065144a0adca2f8047255e00d43a186450292161c19e837117a641c412c883121ba05f4954819704fe0b1c2c88d5d0a5e01d455784c082933a5474887a51d2d011e032945f051200d43228a250e8610c415b8017029e09542c381ab008e3eb48f38bb919e1011e01a8587002e19142d48743008e00745dc8cf4808f161c00b86450b521e2c2979359169e052402389e684ab1d0c7c48f8d1f1e18e47c586c3101a0c94267414f802e075401a8a250c8a02dc1a8858706ba0dc45e990710b52096c12a883121ba05f40bd92a9077e18e41c2829310ce20941ca8747121222c40a788e0870b00d4322907121ba4aa40a788210cfa13021aeca2506a200d43a1835d0b0e191401a91fb177237546028d3d04b206040ae89af251a26021aec587002e18cc8f385bb1a510d4601a874308160d442c481a714521b4c51d4351806a1d0c804852f23f62ee46d88d13003a19ac89a85aa867b18dc75a42b780ca2894322803500963b7c7938e4f28be3bf42c2837120e220c485490891ae5019603282b7064f1c4476a409786e24d148b784c1105622b45378483032e038c03a809685bb3eec6cd86fb160633da15bc85f00ca04bc15b94250e0a069c31991fb1b3d0ade0328209825e06ce3198fd280cb00d43a18064835718cc7d1406580ca135c42f8065035645940d9820916a2419c972858b034e483a104d34f04124b9401a80b7002e00ac86c88570aca2322104c325041106ce0d98b510b16419c15b82571d42069c6dc42b79d3a069c6db41b38366162c15b901f1a3a121c010801117810ade2c582571d3a069c8fd8db684af121c22041b3a0423a8c68f8487002e498c80941ab90be021c30f8e491e1e0abc9a7837103660cdc581802b035506ce1b88e49006a3324005802100ea06ae8728d6c80cb254c42f8289056e095c157934f066e152c0d98b0322c601940d58d61002a511215fcebf0357005ca224065a69e0cdc8b482af267206ac24185af00ca183ca5580de83674d3c8b48337064a18fc1578035180a0b742c3854b064a06ac0d9852d06e2161c8b788e1115a29bc25041b39a7a06cc75f41ab8b0e0c9433b852b267206ac4708b2113be120c24288ab115a219442987010dfe18e431987890f620f042b083510d461cb443888f111fa0e142a8915d0f1e0afc46442dd85ba14b433242dd93820b7418dc5890d4d095e42f82b704ae0c6c2c38327067a50b475c81a720ce374219ec63320710c9e295933911c2120c24388ad10a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c7c0cc8b4b09260eb47488017073d0eb624883ac8927401474b801703ad0eb63c58ad482e718dc0858243077a3e1a085c46504862174299810d022e0eb408587251112222c31c890511da05cc19283e106ce2e6c2bb83e5134e3e9a085c041022e371c7d283e5021615dc3008eae875b40fc1d68dcd002a2d0a242cfdd0c623f32232c2430082308a1dec10d0d9e2efc1c0865d077a4864560877e875b223c39243898d86422a194c6450c863f1a177c3710651090e12182ef0712005c1d6877506810eb620b816306810e2600891070022005c00083ad09120e221d1c2592a510bbe232881e843718fc01888e528b20afc17782a30cb21f2c19b821b06ea0e8c17c917926e21c3c30888bf0ba9119619e824288ab0f1c20b42e58cae4fa423284d908e60b921e3c6c30749090e1218c22865314bca0342bf8c8651fc95e832884872ee412180110bdd0a8645487cb171109f603f827c84871c541218c2284fb0a8c32c825106f6283c3e0863f057e09f49988ba310e61752121c81f0542090c01183c68487090c06a916285430a840324243984622a440f860904860a848b180650e42022a121c455103e191411688a900723e5c121804d0c1211fe192886a88ab254c322908b0d86105a150c4550fa60a8222acc2308aa105c2ae8bb9103e08b40268325115218dc3198ea520561bec69044558c8a105c270865d12a50f0601383c0884f13a4287842688a73b5c77284531db111064438d78887335ac0098e46885b1224013842c88633cb42969144885b14ac38b8920821f142c2cd810f0be21c2a1cfc633139e0e7c7f844238cbe01fc50143898c6e0e246368cb6875b005400b8011071218dc1d68d0a87eb223c459839487b3122401383d887971f143e4905f112a318a1e0c489239d0e2631c8388877f009c248828b17f6474a1dac07f0cbe009c2958c52875b323c856851d196d0e9631f8b0c873f443401384c8872b27bc8dc89c4871b189c92b43898c6e34b21c2cfeb068a40820f1c6330339042e08581e2868b122453343418c6e18cc75242eb802e00445b842dd9416223c46681d72005098677e8f271bee098466742d1802e004465742bf8cbe01e423c875f022a0afc1c6834103c6256c25242bf8cbe01e423c875f022a43845ca838d176a17a49cf40e78036039a150d1932549039e0738c448527096c7ea404d8072191402691cc851f012c605826c822b00248768479022a119a139c8d9198d09b60258e4e84af18bc75842559efa18bc7bd42218c5e363a10cc01505250826611815e838b005c0088cbc82bf012c7774123802a005c6aa40f58c7e124a023c0470995014e07a88c2808f014c5dc80470ad2048c322845522c618dc13986331a41048e02988a900a62894023864508aa048c78d8efd1dbe138c79241238096157c27440dd80963bf2029c05301ba169409140dd808e014c32e89ff0412071402980dd184604ba06ec5a50102057c06e8046841308247ec86371de50826023865d13fe16943048080838b5174029c0530f96011a05ec0bd06ad064690c82f4829f005c0088cb2829b0eb41cf81910ed1014e0298122817b14644b0405380a6308c0a64053808e1f2c0294099802a0262029c0bd029a011c0a7805322c60e4404540538cb6014c304414f829e057e8b1944d0115053e08480470cb61bf431b86330a6e0cf205ec047029a02f48c98416817b053420b814d10be18dc0a780170abe02f20a7d1630b1a022a0a6c047029a053c084804b0f963bba0a7ced5006a1d0c779885f0689053602384e92326020209dc27f0b0103ee0438ed4817b00ac74787fb1d5d025e7c9862f1f21011e04b8545012e011c05e82a1001200d407d862712360934999837b05d65234a44821b01262bb4202840901ee433207dc2a1001200d488885d911f20bac19b883704925234075826d0276308407d40bd829a025a05ac04b1e11025e04b8541012e011c0af80b5055e4d3c19282eb066e0cec26b80470a96025c0848009006a02f41b8814f038a18dc80c8fc1005608620e2c015002e00446ab8b031965053e1448ee90c3e3c342998b3c817b025c5a88f0e816b011c04b815f021202d47cc8f791f2a3e0c87580bd05a2226a05ac097029e057c0238109016a2d6c31b86611fd240540298257203102d67e48fed204202d4751418b8b164b3c235825482bf025c0768123903e053a05ac0170441025e04b86452402011c04b80b5177228943228009006a048c08488a90b3a267c13f815f031641c486e92a90c6609cc676418b8b12270451183710316301c00e8d0c83170dc495493d710ae4724688415f8b12012c0c58ede8247011c04b80b5144a2ee4084815f036609cc09141b380963c9a0afcff70c663c0a05ac645014e00d425391590dba4c1423190de812f02d402382890012025c2d282a112be14142a581c5284a06cc104921b16fe14bc3c5815e841308b47dc8fbb27ba0d9c31b942f04a1071602380b5012e04242d2850512be071407482a10a5a00ac2c48811148a00544e094471aaa423c24190f0812f02d40238109006a0a3ca1282bf05ba0abc9a783370676082409782730e22025c2978d03286a2c0c0d38da485bb02d414782bf284a00d428282dd070a190c19d81ff04fe1c44954855910ae1e24458918b29490e1690d87110da6) (q (ReplayFast.packedGroup 6 0x9403081d70b760a3a0ebc1730365023e0b184e903ae063402581b31dfa3b7c025808f051e4aec342408f850a009404741d782c613a4361818d0096111c330862d03433c6c31788dc831b1b0c099416382c605ac27441738faa226c459868e82d71b0c33a41638c7a13a48f680d50192058c7818ed7050a187c63941638192035430f81630c7a05ac4a483a705760a14639416b804a1f54459889b22a1058e274880308d61ddc44d90dd0bbe4c9c4a940fd82c64af431e804b01fa13da0b1c10909ed05668cc88b315bd044e06487f9091e044a0a3ce531e3e2f646bb41138816013410340fb8702098a065c10905e50326020812f009a109c02082068163197455940a383322212043c489021a1b3c226404d809a02c41d5404d8162044c02688a90196021c15f80fa810f044c02686c9067622a405880cb010e057c54883670eea33140118eef05164cf487c8851014643240cc80c88197044c026947f12a602c4089804d0d92508419d86430196001ca7681fd03fe44643ca827f055a1a4430f871b294a159c1b1854f01d64b441b381f50471044e05887eb09d1032e19d86c90d3a0beca3f94210c860e0c1f483eb055a2a84431404d809a02c40898df102c637bc3e58dfd019603a46f640cb8162044c0b18def009a37c43e58dfd0b0a2ee40588c9b1bf6479c0658a928227132c0588113028e3bcc02681591e0212243e5843082b3051c05881131de601343e58f2d04fa3b8c391892c828f044c02680b1028e05ac10d815902e6123c22982ef1e0505ce76a82ef1de905ae0a381130a9602c4a54804d0c7e058c30f828903322b646c983e907d60cdc0b94163809a056605883c709d1051e3e5804c8227132c058804d01aa044c780858705423b8c31f803902b21c8c0a341598fa60132089c04d05422ee4058811302c6254c17787d30f9d044e05882a102260aec17787d3074d044e06a91bd0f96187a026c0b1009a37dc02580cb816237cc0b189a4809b02c40658bb90099032e040818c809b056411680b10c8a00e4065804d10b20c9419881a10aae154ca0093a1109a10ec3de811302d608ac0b181d729163c920ebc19900461dc41b383710f0e187c3728f0283431484971816b89d22e7c14793168197090c0ac822d009a0cc419b8645007221647cb80b103ae155c2a98483094605ac3d681a104560424005813908be117416f876b0046032c79287230a4643e2115c04b016a14bc79241a18662154c3de83250102068427441d782b208b40268331064a02c4040852125c6075c0d0cb9f03424c5a0acc0b1010205645dc818c82b302c40408159031b0b1c0af4159848602c413981590aae120c0c68ed91dae4ab4771418d8aa610ec01c864501620634115925f048a13a20acc0b10a42056476c8edf17c23b5a0acc52100721914058822b064a0562122cb9f009602d41478260845700e432291cd123e538c316822b048a0d6c17a4159a62e0564955828e84e700e412180b11f2e09cc76c864b1dc611fc02642738c8a422a065c52f033235b40658cc882b3008c98b8199058a09cc0ac881920e1090e36181d789d202c638a8243016229441ea841682c312242f140b18162090c0b080f5021a265420b4173855a480a0b0c4550161042e1e48295070502c6121817302161484058846506760f841b38c31021a0d1c0b0801700222d2c65c4161848611940b980b10216148419d83e106ce30c4146833b07c21dcc0b0810d068e190c43a822d05da293c1c1835f235d05ce0eb80b108ca090c0b985210a66141c113857705ba400c5618511002e3ae216ec199004e124414586e517e23ff20b9c46503ae02c4121817305ba005c3f5863916963ada16ec0270c6e4eb42378433240a236a146c637275a3fe20ebc0b108ca009c121810d051a148499a81d7051614841138577021a4cd4299897718e600541cf80791ba90a36013885d02e6075e367811703ae186c18d41d78c6e40fc1d18dc682e71244145828d02e5042e19d83e1044e03bca5240b18486042c058810d068e0cec23286cf14d6148416e81d71f1233c400883d883af009c0eb8017002233a443e8cac85bb14fc19d83e1021a1dcc62b8c0109722eda085c243021602c20b9c0272a79042e3b98643067604340b082ed149e0d7c22d83e1068e21d48d783828163090c0208173057a042c232931f004e02c47d68f8d10fa39e400b867081630664013810d077a02c416e85210a0e089c2bb8345002a005c00883ad07ca12248928ad506ce1cf41ef87bb15a50d16058819916862d0444d836707be1eec1b583452006124456a873d15a50dae804836b20910b760cc802700820b7400a801700220eb41f284890b162b342a68ace87cb3444a2d8dae875b4024824887d1d7d05ce12181730a42089c2bb850702160eb408b85111b2e180473c43ad8486426c03f836716820e7e08680150022438408b8c9482e7090c232810b004e05cc7d68491022e2a3c00a8d9682e7090c08683e5213601fc2bb83670c6e2d0400890e11a5d042e2328243008214cc08584470912233415e888b21e605cc058853300824c7c0cc8a3915aa2b3419286f90a9a1d0456891c30dce2d720b9c041057a14cc086913f09ea53740cc8a3915aa2b3419286f90e824a3c568410b848605cc05880410c6e042c15e84650a66) (ReplayFast.packedGroup 6 0xc1418586cf021a0ffc284882900be53a42e98087062e050c5b08c3906fa03ac1378978810f00ec0ea8041045e20a407883eb06fa489c1f081cf064a094c334808681e300ec414822f061653a4020810d01e20c1436783ff0a12340402f80eb04de073c100887708fa050c5b08c3906ce0fec043c08702cd00ee01d810d20ce1304414808787c6021c4fd42279c5e18bc71b403b898208b4117830506161b3c08683ff0a123404414805f03aa00ec075826f039e08041c1887707c211ac23e83251b0a42947ad88490aee420422783e28077075402f822d096a130411783eb244e073c0ea82530d9e04341ff8509008200ec42d840508661114308924d044e09142908339237e0bec8f48888896b08bc182830b00ea12d4075826f00a512d6117830b0d9e04341ff850900820fac2e983171b0a0ebc25a86610c5a191c19c853f14d512d615884b50f461a8a260c829008206b2258c0eb04de5312078c01920c603c2252c7e511361852251ce6f00263632250cdbb00263a8a249cd9d002639fa247c02924a1088623f8013044111fe02f928288cb39ac0098d8888c71024203844314d9117e7d5862f1f450ece00083b288bb3a043178e82832b06546864151801e00346ab410f82a212e43658151021e220a22dc76d1d21115631a8e8e88a70dc42c5896c858f466c163422b894e08aca2f444d89161042110c2211b2110ee007800d1aa10f760e983dd03a1105e1f9839d148501ae0e7934d136201aa166c265039e0b341244139882e04e221cc6270c564d0206cc63b005e03cc13780750f4203641e888ca88630dc42c58a3e884f1c248f84417a8a6233a1f2c2d30cb618b413c945512ba1df4381876287bb0b4c13c83f104510f663cf83bc878f09bc0e743bd97061daa1ddc019003e33dc67e8b5919f10ece86890dd25bd0eb628a913685bb0b7431a862f20690eae3188d1a874718c469c439f9fc618c47e8437f80f20dfa1a8d20b06a10b1614393c4835b48fc0d6405f858a017c2ae8516858b0b1402f437f8cb61d4a18bc07508fa23d217cd2c31c590bce362860d0b321e649f642df8c6233ca153c37f0cba1b143cd8b83054d0b76820863120550b16366847481970a7416f40699c72018e3188e2c80bf017c890805f09ba145a02fc1d5058a0afc162806303aa0be416281bb00be0d440658063058a46240ea81090622074496a813905e601a4203840509f611ac8f783e281970b1403181b908f207a4065825308d606ec02f82c705ba271c4db42dd9a4218c469640cb83d209948c4831701d64de4188837b01950a6632f82990d3e529a162c061082e0b12078c02505b9029e59c80370c821ab405380f0831b4224833844480c706340dd805f00c50186361806086d7345c31a8d1a86c34034318901c868f00b451089ac85db468483b8e1082cf059c70a42c79b9218c46de41ad9fae18c47e5412588f20d1a031c1d5024a018c0d64125858e268418881d103aa0afc08481ad05da419c092836b052a3df47c983611f0d0dae7128e1701d2387a1b0cc2f1f510d7e0068172824b049414a8a7c86a3402c318901685bf410c318902c858b03242af851680bf075402f82c5057e0b7c1a882f903aa018c0ea81ac86b718d4317902e85e7042418882f303a1018e08489a10622018c0e8435183aa0afc8ee43478a5a468a1a2c00d06790afe39582be85f301ec08483111ab6074496a82f386c2078216fd20b068e46240ea810913420c440e981d125aa0994100836101d60dec17982f9079e18ac128807b06a20b7c1a243519c7e210c7104347a4160b1c14e8345a47e03a41f143219ef2509431242dd805a3282163c1d5058d0b1616282dd0a2e200c23b85d70a3a032403e91df010245ec25682e50dd6424439787bc85df1b6c55142dd858a145c03284cb14fe175c219858513e2477a162c0c9031a01ec084907e854300dc253945f017e3e5c14280db027b17cc09e418d831a145a02fc0b701920b7402f82a083e312a414c86a280bf462401281d502120c4401f81d125aa04e4100836103c207c402f837b115e032c19281df21a20f8c481923e854302dc06482a1058a1cac20f406385da4e9c0318b9485db087418881d312ba09e406583e713b50b7605b80c903aa0b7416fc1090622074496a836103c207c44a4837b0c520be216ec0b701920a841628a99083d0b160ea80b701920a8416242c782120c440d681d303a200cc489894910b618a44ae82f8858b107c15fd0ff28c605041698754835b042418881d103c20d541f483f103590aee15d84050812146c63d42bb88ee11cc63d869285430c4414a429d8c5e25a214ac1d303a2094c1008af681f7197407d428d8082160a142c0c30edd09f603e875c84e7189c2e8406580ca177a091c1230871039e00680e684c7001c36e426180820f72122c041076507160e283ba848718fc14e4239aa06273202ac00f00a904ce1a88b0a80c30184099422b8186118a10dc04129dd057e040815e822b1bf408a41f5805e291a0a0c3210281075e343804c82c7011c763408f816e023a023c047009904f625590948227175c09e40c98756032404781130a823ba2047c04d0bb6044c0978163011e03e602586b2811f023c2ae84e8811f058c2748113011e075c030804b0366393c77e865f0b12180413a80f883af))) (q (ReplayFast.packedGroup 6 0xadc7448afb1d75098e15b802903be098c82b81972976352c24e94e684c7077c4249057102e52ec6148da6814b017401d805f014a040c02f841d082e0732115c013058d029602f805d08560294131822b04af009400f8c988457017421580a504c6035412b805f25ae378c6ae8b791d5d029611581cd00ba10ac12a8263014a009400f843e84c7517c09ec285027a098a052c7cd21e6436442492d701aa115403e8037094e029416e422b8856017406a81d5045609545f28457a5ae11560ad8068889f00346a9442b839a017c20b8791068b0b1c1a281ac882f00a41d043b380be0ecc0aa43a1858e0e840d6437788ae0e3c1b6c5a708090b169bd887a84af017c12b853885631f5444788b3035a36d416e42558026003c50e41cd80ba050c0e683130d86074c966827103d6228c1b181d503c200ec01488a306c60c4c0e982710b7210345ca873522f60ce42bf8367079208cc5e682c483d7185c2b6878527e5019e85693a729a2019c63c41cd82860754043803b039a36ec02f8ea302863f24451820106ed07360a181cd03aa021a0e6c143062600ec02f88a303a6080412982b101e223242bf8851064a28d20c1c079215a030c828838d08f24e9c20d915925f1040e01980c3087a02fc8ec8add03d615bca7b8102823705440098c8a812300b44624089860a4d7202ec1d501220174044811184aa021e451831303a60b4c3618087007d022620f805d812200ec02f81d50222017401f86c311460c4c0e9825305a602240c1808782361bb42628913010d060e73e8fbd284a00a4a94811d856e047431240898626074c3618161082e228c0b0821f0626074c129803f00121034361803b17fe022413881cd259a53fc19c857f06ce28fc23584050812019c0c1408980be11740448da70052004c2468fda81130c4c0e988a30d860b4c129827928aa022427d82b6810f0c4c04381e08643017c20e405d8076017c190805d158a07d41b683e283eb00cc4a4843d23b218f456e90c103ea158c25e842a86db04441b680ca8863007c0bc436d80be0db420ec2571d4a18d475442578c62095a1b6c02902f20d7e06c829d9a4a18d469040d98c6218bc696405d864200ec02f805d015710f448991d915ba171c896405d86be02ac014805f053a01741b6837101b10db668786311a110d7e19081110b76017c20e836d00be1e4400f84310c620d7c6af443186be356220ec41d092a29da20ec02902f21074649801302e5107627f86310fca004c6464321812206b2088c0910076017c0ea8143007e1b0c451831303a6094c16992cd0a06046c0888fb282370d8c91a912f29fd04461448e7f1f922ffc19080292a52044408d89c2882f150c48991d9098a4daa158c49320ea123a0b0c8a30626074c16981d50452021e1f485ff010e15fa06cd1e10f8a494440587e708f5024606c8091072603a422f409181b2024401d81d51f06050c36188a30626074c966836329fe228c18986c303a64b341b182710b723e6401f833903c215fc1b383c9179a058470540d98122036415886c30626074c96688a306c60c4c0e982710b7253fc19c83870789103e45183130d86074c1c1d2cd06c60782158c0d907c603a40654179801e466425240d9812200b4205803b00be050c36188a30626074c14a8253259a0d8c0bc8fed1d16386c1b895290466003c13f82871a0e03647f541798286228c18986c30122074c966836304e216e414a840b007607541a38179204238a415880d903c105e60a188a306261b0c04881d3259a0d8c01681d502f2078206cc0d929fd05e645183130d86074c966836304e216e401f803b247a53fc19c857f078a0d9c4b2950b10ae08cc5e69081058a49ec533414380760d42048c03b00be050c01f840d11460804048817907063e3c7368d8b0b120fee00986a68707017c01d8143007e10344518201012205e41c183fb002603a473d43fb80be00ec0a1803f081a228c1008091140a05e21c1c0e91b3105e6004802d1cde36347cc84a31f0606045ee8bb30b161804225882d04fe382c24191c502f102460a1831303a6094c451820100be02441c1840f07f63a5a207c1430626074c1298091114608041c183771b620fee1c388c8870700ec02f8da906ee3a2a048c14300760a243d7831303a6094c016803b00be0e0c6ab8ea30b1610c4a9480910c490e0e18981d304a6228c100802d0076017c1bb8dbb0b1610c4a94862508d6044408d8405081e270a1bbc02d002652ec86c905710ae4bbc852414382860a4401d8143005a017c4bd88130bea0c5e00981a8853b1154749416789fe1c7c529405d802601720a1c03b00be0f8c01682c70286059c0d4801311c614da0b3c6070539050e08b8ea309420ddc80d411786e2162c30390e51d3503c60e9895d03a100ee01d84c080bb003c644403b805a08bc17e88290076017c07886cf021a0174758862f1d5101761ff84fb00b903c601d822f05fa1b3c08683ff09f620a4016805d0c6a017c3188ea480bb0b1c20e8bdc8077043402f822f06160c14039803b04d601dc93f8919223e017416c80eb01660dec15294c8807700ec414841e8077045c01d408787060fc41c1830b082d01cea0c8072807720a408686cf07fe3404117850906160c1401d808709620df41f083d30f0e34042cb814318f6351a043c03b045e) (q (ReplayFast.packedGroup 6 0x63c04494ff02d253e405e80cc831f0c4c0e8820103aa00a40f083550afe0f141b388510466415c5d690fc82c300cc18981d1247a074c02e86cd007607543e991ed0caa063c019831303a2075401481e106aa15fc1b3831303a6094c1e2925110a2215c007905f116234441ca8cf682a300cc01f831303a208040e9825300f202ac02e86cd00be075414a811302a20224a7f816929f209bc05e837d0afe0c9417c82872446428a0a8c313052a00fc00481d10402074c129840d03aa07841aa857f078a0d9c4289057005252dc928800f1a6a2744652411380660c4c0e8923d03a601e4055805d0d9a00ec0ea91ed0caa063c02e87d30626074491e86cd007607540f0815106c60d54376857f078a0d9c3a688570466420413f86a30906503203cc0ab007600cc189805d0d9a017c0ea81d303a20a5401f820100f21f4c0b08e7f1d323a846ee94b9254e32cc2198089022605a203cc033007e0c4c0e982530076074402e86cd00be075403c808929fe05a4a7c826f06fa15fc19280bd005214f203cc31303a208040e982530076017c0ea81e106aa01e42bf416180660c4c0e8923d03a600ec02e86cd03aa1f4c8f6865502c2063e04494ff02d21d643be826f0a320df43cf93770afe167c1e785e90d45058618981d10402074c129805d007607540f0815106aa15fc1e2836710a2494482b800f03be0cbc68e40ab8156017401983130dea017c0ea8295031e00a40f081610b6e116c1b39142831f075402e80330626060c2fe81d303a20b4c15a803f00121034366803b069603c4a2a857f27e61bb428c87070eca167c2f685e901c603320b0c31303a6094c37a805d03aa00a40f085b706ce08cc9288287001e0652055c0ab00ba00cc18985fd0306103401d81d503a6074414a803f05a6002415a818f02c20d2c0448543073248aca2a857f0efa4fcc38385190eca167c2f685e901c61f7c1a388bc82c301741898160831f075402e80330626060c2fe81d303a20b4c15a803f001208041298295081a00ec0c7834b01120e6491594550afe1df49f983250e0e14643b2859f0bda17a4071802925d6416c00982871a91063e18981d100ba058636681d503c216dc1998363078a53e4376885709f61d3445881650a42496a055c05d00660c4c2fe803b03a60744129820102c218bc055900c82c34054055d0a3005231f2019c41f07c6017401980ab0d9a00ec02f81d502c2063c04481d303a208040b4826f06fa4bcc003814305ba07340ed852f035a1064214418f80be050c20e849506bd01e61b3802900f105860b0814282d348ac4ae83e7067e0bd20b0c05d0fa602ac0c74151803e0542055c3e3083e01740198143030600ec02f81610112074c13780ab03e9058602e8033028617f436681d502d2074c41981d103c2094c138820106660d8c17a836704e608dc316885110ae190482b88b1005252dc9288161155a50ea0b0c00f02c233fa0b4c05f083a01740a185fd02d20d7a0c1c6cd06fa0ce417a4079846e21444299057296e1f2468c800f1d3900ce1f1805d06160c1403c8033096206c40a1803b00be07340c141eb8caa0f62019c033028601e401d805f015607aa019c14300f20c14185805d00be06c4075821d298a26c401981f507c500ce019897483eb017c20e81ad005a0c5c16341eb80be10740d6802d04560ac20e6cac503e906c61be86cd06721e6c9a08627248d064e96b8db6831f0f8c0c1c1ad245e0b720b4d1991166003c00f8bd102d23e9c2468d9482d3007c00790d9109246644598bd102d212348148c11207505a66e08c111b9d05865298d3282a300b41dd8d0282374b5c1b0411182a2046c65940ef82c2103a02ec05d01de04440b0c3130d86531c04481d304d24b3407581eb06f6503c39a411181de0c4c36181d5020b074c1c181d081df03bc0828110825718740b4410580ba531c0448b9d01d60dec02f865f068604149be937904fe00ec0c98103025600a41a881ad05ba08141fa412b8d9204aa088c0ef0112017401d805f022209ac03b834324fe2e7410084b106f6230ca6483f907ae10e41f183510196109c16e411181de017c01d80ab022104ae0b282c505e904461f18351019603a40d64105973a529c24b826518b503be0a1807900be107402e81b908ee064c5ce80a5031e075408281e103a208041b1835502220b7436480ef05e9044619790f50a5e28ac06c86a8820b017c05282c7083a004c0f48265032601fc5ce865f060a0b144aa80eb06f64de424b816504fe088c16e40ef8cbe01fca3f8165179203bc30783da814b01dc5ce826b06864b549ad927f0c56230c16c80eb06f6532415283cf0166041417d8619025501e603c8142810f0b2425b407980be0d7c00f83e3083a003c0d4405d83aa01e4043811100f200ec04b802d014a021c451821d04020c4c0e9840d00ba019c13c895d25a20c940ef8849111a2a32052c161010f107c03cc0790d860c4c0e992cd11460d8c16981d50452021c03c805d0626074c451840d00cd01e602e80870076017c1c680791292060a03cc07908f2017c01d90ad274e15aca6081b106ee16d463c841b0c324304257907d097d021e0528313081a1b0c0e6805d00be075404381d303a2094c10082d304f2235407892cd07ce0fc496893f326f60c9419f84fb0a3245ec15a829504c6) (ReplayFast.packedGroup 6 0xcc091922f02a105be019805f03b204120b2c2f103523c02082c0331c923ba477b8d6d08a63c3a057c0331e1a3924774908d1991006602f811900660064022807d023602bc08290e3274e4bd40c64105a0c6490c23c838d215a44641b683770b962ed42da40afa48602bc8bd8033020a00a402f86510d92059452d921a82cb490c0b24105812205ba057d24300be00a401986510d92296c3ca812c80330464057810520c6419c00c816f035e017c0c386371f6e3a0c7ed843119f9061e0d7805f067a060e0088017138205f60748cbe82df2d6c02f814f0c6e1f1468b8e9b0fce2bc48054133835e017c01984030c6e05bc0168fc0820b0414019805f026606bc116881b005218dca948fda820b06bc02f8033005a05f4082833c82fb017c0bcc1af0066100c31b816f84be49441b8901a82cb017c01986511495058610c91b125d502be02f803302be17f4057906320ce006402e8ee91c8a3b9c77a817919890176019805f02be17f402e89bd022f0e9c074842080bb017c0198e4900ba3322057c03300be057c2fe81171dd204cc6b48ee71dda02bc77a41178066017c0af85fd005a045c4de8105824603a408241179e1e3bdc08b8d6c80bb0174782415b9992003c72441519ca6004c6bb41498b16069a0a1c0331de6394c02e8f16823700cc22381d5040d046608684b9022700cc28b4105861a1102081c6bf03d209a413281b908ee11cc03f80b106322e9c1b186ef0a260b04266923081f706e42e681e904d211dc239807f01f618a417284a9099a0b042ba937b0de60c6414c40fb83d206e42398a5501f609a423b865f00fe18b4082831929fe25540f882c10dd503ee0f48269037211cc32f807f289e25540f880bb8582118a057c029171902ae13f816e812700bc07980750382423a02dc11900b501e6009924e80db01042038409133a134c9fd8481291e02ea02ec00f003e0a04578403b887602bc656403380ba1b34019865b00760e0403f92c10126125c16680ab077a01b403c9261269102ae2bf88a326f221b203cc6cd0cb6024c960838100f20ef403687bf26fa1ee4280403b80ba00cc01d80ab018b0c4c32d86cd129e074c0e880f128aa0f940c840ab80ba00cc01d81d50153196c18183130d9a253c0e981d107ba087c0b4403b883e02a4055803300ba00ec02f81d506fe4b0406281030c8d0316019805d0156017c06281b7083a00a407d8456818b02a40558029018a046c02f803300ba0dfc014814325ae044c742414380be28bc1d983f5089e261a08dc0330052031402e837f015202ac12a92d70226261c9128fde8227044c31a86b7208d044e35b903c818b00cc02e837f015600ec02f8111023502a6054841e815f003c53940a980be1074019805d015e02ac02f803b06fe040c0a180a9018a06b401692d6818b00cc02e82f308c613ec02f803b06fe040c3688484815300cc054805c815f017c20e803300ba00a405582f3015e00cc02e837f018a0e8207dc00f06bd03de0078013192502be019803b00be052401d805d06fe017c08880c5012202bc0ad92d71c4d02be01d805f00ba0dfc08880c50122064c960807d024e02bc00392d7020e40347e18d1909061ffa057c05d0d9a00ec41989a305fa194a055c0ab028600cc3ca80d505ba0d940d640ab80ba00cc02f841d01530dfc115403380ba1b34019865d0702024c0548313296a15fc5648009079e0b3443688a28153017436680330cba024c1c083bd015201e405587ad271624aa055c05d006601b495e407980f24af2054c3d307ae525c87340798cba0e043668093077a1a5c564824b060a099403c4093861609a4a0b407983d603aa036c3810cba1b340368009173a16b43e183bd054e25bc94a406d81f61c4c873403380ba1b3402f81d5006610341898093011200fc45181d3001201e40b4826f06fa15fc5e1853129fe53e483980bd015602a4200806c815702bc26d840480f3024c01988a3043a080418981d30112017c02e80790156060c1a5820f01d651542a1857f0efa4fcc01483250e0e13ec97581df0eca11944248577116214b4272409380f20e4c049803300f202ac02f831303aa00fc45181e104020d8c07b94f909f60e5c91d801f014f003c4c64093812602ac01980790626103402f81131cda3e146748f8904161d6c0c38f771c12190429383250afe03c41918519014d044e049803300f202ac02e831303061034366803b03aa00fc45181d303c2002416983f10b6e0ccc1b182b529f21bb4139877b0e9a1b7c0b286410a4229ec29d856307da00a44f280e3080a11ac176889f19ce003c371409380660c4c02e86cd0076075432a91ed0c76044c04488a303a608740b4826f06fa1e7c2bf86030ec60f3c2e18092822701e41c9803300f202ac02e91ed0c761f4c02f88a3040203dc08988431cf1044e0079225288a3dfa07bc84319e902ae03c803b012d024e301859f0c2217a4a48407980be05441b980330626017c0a88295007e07440e980790156017420686cd03aa05840898093011253fc0b480bd29f1024e01f80090626074c0e882d3081a07841f483f106c60d5415a948d04f253e42bf83c5012603dc28c851306ce215c202882f088a0bfc07181970b0e05f20b0c98316b237820a8c033007e0c4c0e881d300f202ac02e86cd00be07540a88161052a)))) (q (q (ReplayFast.packedGroup 6 0x3c625781030176144c2768a6d0f3a1d843b586e901e105960b0869509da0cac23984012a0a0014004856f03b9058631484af0262189c0b082bb02ca08ec1c7836d0a3e106c239856f29ee52440b48763110222dc0e74169a2ce48540e941658c52189c3b085c927d90586306859927d904c6203840908c6110c0988477243902ee24d84a90175055e31f80a701ad02c6053863f01ae02c431f84af028f10bc6c040b1895e02c4067863d0c7618fc3148475028e00ac35b80130fb5051e7b18ce516ce1cda058c63f0c7a04d2053c63f0c7a04d4058863f0c7618f40678629028e11d4314863f02ae029c3188ce2814f18ec31f8021086a029c29591b313dd029e73380a71ee5055e66e8f61004211d472f80a789fe029a0a3c147057e055c7b18cdd1cbe008400786b682af00fc18988a30012074c0f08b6704a60d541b1857f0d7653e41b384fb09ce22ac456905f10a62eac11b8cd6828f103c24f40b18c7e18f405881359e8218bc7a140b18c7e18ec31480b1011253fc24f8313017b4b340e940b18c5218fc067863b08ea189c09a80b106860224a7f849f007e1034a7c80bd085a37fc0ed8e04816318fc31d8629011253fc24f803f0626228c00481d30efa0b4c0588168826b18fc31d819a82670afc24f40cf8c7e033c118412f80b63e62091cf4d1c06490c66e411790d2119a07cc1bb002e2ef2079c05b0066254a056c05f029d026e07980750b160dc4056405b813e006404d805b01f2045c9388714822f06f438a40f980be00dc8318f9701f210f41ab91d881f3017c17586370c6603e4014927503523fc207cc63d160a12cc69086210866007c10181b480b7026c04f801900b6045c31991d909f603e400a8259056e06bc9388e3281f303e40de8d44822f06bc05f863323b213ec08b82590b760adc7fb41178b7636aa07cd2711a89016e2f7805b0c6618dc6de8203003e45d4813405b8c6618dc019805f0ca23484101805b037e1f7438a405b8406007c02f8b0522b610cc29081bf0682096486c94bb23c620fc3f3805b038d033e01984ca813f006404f805f01aa00cc07c409f8032026c04f80ce820b16ec14781a8819f017c019804b04da06840198efd019200dc4a4832d199d02e6019805f036502be02f804a813f00cc00c809b22be027c08987d30066032401b8075222e2c145d4843d00ca1264014817313a2071204fc03322be1f4c02f803301922c1421e80650ca200cc0648b05087a456c29080b902e6007c641846d1999026e00c80330a81017606485791af1006600c805d006603240de927080bb00cc38a80c88033017400c8119000e02bc06781050136045c0149529013e0a4a08bc1af1fb646447f0409b835e300c04d84ad0b8a52742f694e704fe4a0411a41058212045a067c105015e06bc003802d024643643ea86b710ae22cc0978abd021200b486c8857035e001c5538b0f0866120c9d3813304b2033c8518eba826706bc6e993291b9904be3ca8c03013612b4a4e85ed29ce09fc33592a91ba9048e08481af002e316442986370386232475a4105815e00a40d780070066041486c8857024604bc0d790212652406a097d5290e7e16c2091cc03013612b412f949d046a17b413f94e6820b005c31b8ae6815f04240d780af020a048c73e8fbd002e00a4a94825b1f6d048e0848a5d022f005c3824105835e50940848fb31cfe3f2400b81a700521f5486c87c91b3a226c42b81ed031502be057802d035e00cc3d7833d0212001c00480171382048c74b80f30a5a16241b890b7058620aa057c02d035e02bc5718fed002e54a412d8fe8815f00b40d780af0c660c543ea90d90f92226c42b81ed0316404a057c02d021205e202ec0190232017203ec371157a1d4405c405d806604bc00481090236017401981d50f5e081a02ec0331dee01f430f81051e1e0dc402e80f3015b02b40bf817b0c4a20b4129889705b50176016805d015d01f601981d88033046400c8117035e01f40148133026a300c0a386371fb23f540ab8fda828f051c10181610c11051e6019067160e0fd4868832f09aa2db209ad067035e017c09a82d1028e080c0b290f51cfa109c744416580be3f947dd84311d0d051e67b8d031a0a16149494135828e04d20b0cbad21a20fd20a3c011067904d60d7805f026a05f46584135835e04d40a1c01706c904d668880e91a7904ce833805f0286053c0148fc719f2080c09a407d8266059403e92850c66017c01992430ca200a495286c3028d01f60df802d00be490c0198651280649d431b807d025a34ac361820302c101f603e8657151505965ad924300be050a099c05f0266059438281af250a18cc7da81491fa5059602f816502de005431983651d5505be02f8d55245e35820b2c02d035e005ca0183f502ca0964a9481a9201105960d48dae828f05841018cfa828747043199011211a3a6208bc01900be046401981d502be051c8338c03005202bc08b82070286138c0b2805f00660fd472691991999045e019805f022e3bcc0b2ce4502a3489466241178066017c08b818c828f00cc00c811903aa046c0b78151040e0da4019805f005a48bc0a341518066017c30f81511ad239147738ef50bee0dc44168b13112e18520a8c033005a05440b241438066050c669418d805a00cc35b8f01030f03a4796415180be) (q (ReplayFast.packedGroup 6 0x214c95b806e80fb03cc01580bb0a5a0424086858723fa4c240a18e6100fa39a2001c0bb01e6030c03780130006511406b400380562f748538abd0026000c3f681810a5a195c32d8f711eda0f0c547825d05ce2284241813b0129030e05d8425011b02ec29680f301ae161c8b688e108d622ac4a3840480df03cc6c080f3085d010e2c3867f08da1fd201ec043017603cc084803d1cae3cd479b8d7b0302004c03788a102f6066458a848d0b12035c79e80c301aa196c3668aa90d6a3ce40a689c880df0424079803d1cae010c6bd80131e6e02ec0ca8cd7003a123409e80d6807b010c05d80f302120434003800902ba01bc0a180d5175225247a5828901ae00f404684b322b6041c2f980da811b22840bd81a30202066458a86a10dc6252c0468d8682bb03cc0ae8f670c5e3d7a0aec04302ba065402180f30326176a0aec04301e60424450815d007a2d540bf80c903270f74189849e82bb244c8ec83b7093d010e05d80f3021204340ae819d008610f48ec894901ae0d5c00c8f3703263d9a0cec15d01e6010c06b80bb01e6042466f80571cc1057605d80f302ba010c2dd80d68327161c0c6415d81e6010c06b80bb02ba015c3178cdc82bb0424079819c80af0074004800f02ba1f1437187e708d61014204843309f6015c6358192817702ec08680f3046102ee0d98109021a001c023950302de02ec8088ea1036a073c0e8825305c207f40fb8019065209fc0c482ab203e08d40bc849117dd06d60238201042e3474007801d0f8a1f9c9508433086a272c7e340bb8366043402380bb036a06ec0de8201042e06e20dec10d008e540c00381cf03a2094c17081fd03ee00640c482ab02f224a41b041bb8376043402380bb09dd06ee0da810d008e02eca5e87fd040206e61b58109021a06e431881b7230906e674f81b7801e4a8400e8280836b001c086804702de540ca7f80bb021210cc20389cb09f604a4860845924fa04340da91851f7e403c68a853302ba2f2c36b89e2836b0434277843506d505be0be833b02dd06ce086809683632b5c7c9419f8212001c004914f123a423c0cf82ce832f00d4026403d8fb600f40cb41a792e61b544b841a187ce0f441b7419d8c5e397a0cdc7eb093d065e0098c848207189c5d28035021a44fc53091950d36040a0cac0bf0a86476448982612459064e0ae945123c10646030849e831f0a2c226418d914205ec17b418b8b0a22ea0c3c31125a905fe524825b0c4505ee0118029114105e6026817902f605f6a8186430d920ceca8881d105ea001c40381d282f705e402689fb017b1b0ca8194ff017a1bb48aa83ee80d30c2c18986c9176e01a417d4179809a0c4c4fd416f8626190c5db81e703fd0596a818337272203aa0b0c6310339040e9a685ff01d503d6075946905710336243844a80db540c10b8031106a2964188810280d3079c1e6881d10c5018e031802b008201a2031c04100c601a670a863100821fac70c4063821e03340b0804d00c6190c9338c6100d2444c500843f001e19c2034c0f500d20584414804c80c703d40878161009a05940b78e3b00c638e41ea850f1c6a01b4141817880c703d40b7806282f34a64708416f82ca05bc317863502f224cc8fa8e2e82f3101c2878e2e82df38ac4dd911302cb043c06640f581ea05864508157806606bc06440ed81da01320a8c0210d6d050e00c9196807b00f400787da821f0dfc087413195061edc1e3412b8066011208dc04b1d99042e085807703ae085c01889ab28fa29649a8823d047e03ac0fb83d3077a518c081410ba8564a640eb410392ea4ecc095897c81f7499c02340f18716249a067c04708a2013205dca830626228c05d9155103a0de43be857f067653fa05dc31303a61b0c54180bb29fe02f205dc40d0676190c2bf81ff073a042a058c0471d8102a60648eed16463c6a04fc03301922c8c04f8ee4811f00cc0324019815201bc01980cf0c7a18ec31f80bb040e023c00c922f1dc5023e0378033017603242ad80f10c7e18f4103811b016202a4067863b0702187c0c380330192156c1b3802d21ca08b4047867721720bc4241800f0c5e2432078c63f00de00cc31e80bb040e032405480cf00323b6c2ad838101d23c6205dc63b0c12033c03780a9028602c6037863d003201bc058863d0236017c31d80bb00de02c431e811b019e017c1c680a90c6639c46ac82ef002a0ed46ef40bb8c663aaa058c06f0c7a02c402f80bb00324aba05dc0330032390a058c0cf015201bc02f803301620324723855b070203a472a40b180be0d02054c06f00be00cc31e80a90e0a3912054c06f019e02a40588017005218f405d40b1815202c4067806f006618f431d80c91de63b9c017809f1daa01ec4e840a980de18f4054811a817718cc0d48fb4816301bc01980cf0c7a18ec05481511de502a631e8c2280df01bc31f85da814f3d043198ec280df18fc05380d7016202a431d863f00de101c204844308ee424424f406f8152189c07880bb0a2614640378a6d153501be078924b0c2218ec078944f29fe02ec31f84af015218a431380fb259a295418f81c908e226c435185eb08d21184002840100dd03c631f849e815318fc058815701520e3c2cc846318f6101423982c1093d02a631484af0c7e03c40988103015103c6314862701e205840b2879d0575) (ReplayFast.packedGroup 6 0x2c04a80eb103a053a04ac0bd01760cdc1bd827b0c52030a02cc0bd0176001c4fd811d00fe0f8c0a880f707820162003c9fb000204fc05f80bd017651f403f82890b1202ac96a883503a6074407f82690f0220741f18007012a0544322816117ad001e03f80bd0176074c00381d104d220741f1829f042a1cc42c4834d0b12069c5038bd702a102ae4fd80ab001601dc17e8589017e05445eb86350916203c6e34151823a1072055c07f07c5000605e80bb023a197494c80ab000227ec02cc35f0036107400787c50fce0b1c02c81ac822340ec6998c5d1b9d000605d943d0cba02ac000813f05ba0d7c0a88350800302f494c813f017e02ec08e807f00020554088943d145e23bc1f1413f817a04fc05d40bf817602f4a3e86590546239405f81d30716092a05fc0bb0c7e0a8c47c80bd28fa09a405f80ea829f4d7c1a9823d03ed04fe11c833706f60f8208ec0bd030e047209cc48912460d4208ec0bb017a2e8408e80bd0176462441a8138823b0c4405e40cf858e00341af40bf817619644c840bd819e02ea03fc0bf033602f203ec07f023a197c03e4003800604fa034c00300d103d600180f48247000c091405d8006017209cc0030271053600188388297000c962414780061a0a09ec00322a504ee001945c826b000c15c4129800647ea093c003082904860019064823b000c27b411b80061a7208bc0032779045600183fc821b000c5e7410b800612ea084c0031011041e00183fe820b000ca7a41018006490a07ec00321c103e600188ce81e7000c84440ef8006217a070c00320cd0376001919481b7000c45a40d3800644fa062c00320c5002e001800a8187000c17d40bd817a08c405fc783019d02f605d84df0f06011a05dc5db0173127c01fc003007d02ae085804c800f099400340a782ae023a051c14f02b5026e16881768133091c067409587d20682049c7eb0efd023605b80c880fb42b423c873b022d01e607382c680df011c05340678fd606b202bcee900663cfa024c72b1731001e3218006808b07240fe81ef03f500ae3f58516805303240af82ef1da900562228adc8013499c0a085d70ae605b2003c2690669000e0018033021a132c00a8003800e176c0158007000603bc45180030d86012400492bd0f860e04070857e802b00ac361804900060424086800900660054014815f01fa02e2014c637035e011400a80290212015c0d48ffe80af005c75a4045802a00cc022808e802b00a4019802b0d86012400181090e7200540af80c900ae037405f828c80af04140af4015805200ac3618003002a422c033801702120d0200ac0030c4e015c08a806f2a6206fc00a8423184501be3138057022a00ac3618049021201bc3048589252501be18d85fb0131015e319802900ae019e0d4916280af042400b80111d1a32d407485bb18450126001810d0087006444e402b800e044c24f4007800604340038009008e51f4a8182e9173a03ac1bd8337053e178417a81c90491000e0868003008e010c01594bd0ffa272c1008433009206dc06c810d0006011c01587fd0402272c2198049036e52f4021829c8093010c084841c8057010c0038003021a011c0b782dd009222ac4498043017652fc8d481ad09f6102405d852f008604240158057058e1e4c20e405788f20f8a024d05f00ae010c0d680bb0086043400180472a0608449c984330092101c094927d06bd015e021800700060434023816f073e010c0038003021a011c0b795030176042447d8433080e04a493e80571d5640d44698d2680af14b45d583a28087001c001810d008e05bc18980bc807b18bc7d24003817603cc086803d00063cbc296802b0086035c8fe8f39028603a479e4043800603cc01e8f2f0176042472b8007093e0cf400b8013001e3b046bd8cd70626228c03381d28007010c046806f0006015c366862d008602ec0798009022a049c437848308d2166424f810d028602ec0798109018a0b04040840701f24922037c00300ae04340a18043017603cc08480090aee161c06b8115065614b40158483151e03e408d80c5093d015e0218003017603cc084810d0012015c2bb85891e96119c734811508d600ac7b68d8704ba01e202bc00301e6042402b806f022a01f473481811b0d01f602180bb01e604241b8807d1cc2353c55e87d9153901f60798181028d01be046804280af010c0468043000602ec0798109022a01f402b8e6900de398203ecd8706e214a455e405780860fec05d4043800600f405d80f3021239640218f490b12025406b811500fa3d0a021c6cd01e600f40848e59000602ec08680091e86010c2bb858701ae045419584671afa053423584770302004c12e8079215605ec00e87f10fe61e5c2558cd91016215c0b8846308862a7427d856f01a605d4090814b13f9010e079803d1e86000c366862d021a050c0848e590176001c004849f00ae35f40a6818104ba180402188a101ae049c062827d04ee102450a85930a4a16640834057807a03cc08681431e8a042472c80030176045406b818d00ae33640cf80931e82120c05540959e860dc42c380431afa015c66c809b1142066435080a3216a19cc08e400381e600f4001813480fb35f40c0806f84ba1892001c0bb01e60424001852d00fa035c32b865b1cc2398c734858910423164212886f0cfa))) (q (q (ReplayFast.packedGroup 6 0xa429680a100da33b2050c00d138e26cc237409b813a025470692e11db600cc03a80eb269a4d441008ced013600a44e5843301ce01ac6c7898f1ce1026e9708edb006601d404e80eb26a2026c04c803b80760cf204ec09525c23b6c019807507d22a0c10a8ba11f3e07443fe8e7105fa00a40b3809b03ae33b204dc131083d02569708edb006601d4094803501de363c7c28587012a00a4322806f001a1b8204cc003083d02569708edb006601d40778f850252363c04c809519d902669708edb006601d432492671f3a51343218fa0812b00840604091800a4b8405780b080df2524676402980520014048806e80fb01f40364091807e06b2046c975013a2962044d50306920c2c05d404b8282200c2eb872b0ae611f4222402f86160422014c05b005200cc1934029805e000402f8033045a016461180c9011a2fa45f680291dce3bd40258e4500f61614090809b198a007c371898d102213e42d984c309fa17744534057800a000402f800b00320e22017c005000207545ad8056805700bc0158073800a011c2ed402f805602e4017807d007e0362017c08900fa00bc01580b8805f001401580471e82001404480e100e600ac02380d7005e161c048852b22da36042368f5c812300140238f62811300ac66e802f00e633ec0448d091a461f2c0748d288113349ca268d08805f00140158073005e336c68a8005008e00fc00283aa80fb00140448046805f0014017800100fa02540448090812b001403e802f0002011c048cf5901ae2d94799407d81c201f401f809081130224017821700c64d444ba80a502ca07da048c00506a101f60028001008e058c06b8f331afe28f40a481911cb900ae00280730066016c03e809119d63b647c180e1035e04bc6c6802b0b1606c2048c07d00e6001404a80590066036c66480911a32006432c863911be346a048c005006633240568d1f0122033467c4095800a01ec0908d0680fb01cc03e8095013201ec090809f806624d4663409980fa48bc03e809500f6048401986991989025602d8033012a03844fc8cc2812b016c110803306ca0c9a03ec05b03aa01cc03e80e1024201ec04a8f8d005a08840d4407d80662c1c669407380e603bc223807d0c66081a04acf4700b63dfa03ec033017101ce03980ef00ea040467682ef00f9024e177800a80eb000479a4073888e02dc02d80ef024501ae00280470ffa272c1008433036d01a6019809f1e4d019e0028047067601a40be4063800a011c188883480c3247c10091cd04fe104445280e680b3049c0ab4051800a03ea001c05f00021474001404f863a01360a980f8808b04a43fe89cb09b60eb408680391742499c0268045009e446c0a5404f826e0c02026c1d3014203e2015c02b000a011c01f841e805711fc72b8061082500160858005066e00ac05f86cf012a013c076804d22d20abc02c806301be0b6402883af0d464b743d485eb1351018e367809880b31f2c015404f809e001419b833106f20f7a027c02b0d9e0e94015863f000a0cdc198830b017e1a6c12191970d9e041c1e38092800b00ac31f80bf0d9e4d3c3a0811b14c201340028031060a0c4402783eb01a60ab403981f903920e94059806b00a3186430885a30489013e9a7804d0c7e207443c80ea8083037c071807529ad00ae02080670056013c36586c70d820162027c10b0056013407f80ab008202f4031828b09221fac30d810f020e0af42858169017e034ca818baf01ba1d9c98f80a929ba207407583c7039e0b54165806d04a60b5c4ac8a85163a2c6c58f8aeb143e2c644dc89290f6619342f2834f00a216f4354804e81970efc5188928817b042c05f87eb0056016607f80ab05ba032c4fd828b09220fda015c10b0fd600ac28b80bf0d9e04a401a805901de041c049c06b0c224934122406b8d9e041c28580bd14c500ae085802b01a6024c05f950301ba040c11780eb103a0b8c4a14059aa061b3c02c8217106a01ac1888104821704640cd40ff8fd603de1ad84288133026408540bf94a20cec3b98069032d02f60208448817720741e340138026003465a40ab80b21fac20f40a98aaa0ea49a140a585360aac075408f8c72023a04cc0410a9a086a04ac5f90349023e319805f1d51022e00b940280b31fac02c408580be000203ec05f0015019600f83b080170004095807d0116023c00080330016012c2a080850b120192042c6370c66197c13a8dbc80cb002c003800100660754041806506ce4a2424b8115283618a4593880480cb0004019804b0af60192005c00b000200cc104407d80160004019804b23aa02a2032c1cb0c11002e02c87eb00160004019881f0101002e005805982260002005c4df000200cc040807d037e0004019812b00ca001c000802d0d8604541b3874a800f0004019834104d9000605d80bd023a0004018800b014a001c10a81d105fa0b1c1af86530839001e05e8059000e09a405d800128fa001407580990c5601fe19b80c280b302f405d95030176016405e826928fa316a02cc0bb017a51f40e9935f0736316a005c001081a02f2003c001000a02f405d81cf03ca0922000c0bd007e000409d80ba800304fc1a88001019601fc00383b9017a002c08e80bb26a202942c4800713f602fc0a88111010a0d7a005c0bd0176002c41a92d500b1002e05d80bd28fa) (ReplayFast.packedGroup 6 0x540439503002e003410980a503fe18a40618ab701be01049b386b8803b002c01a8005008e0c440844017800a002c02381092a06073c0fb89ab03120f240614015800a18443078014801b0014017804680170014023800b0252019c03e803f001a005c014802b083a00840078010802f0014023800b025201f4006803f00270d7c035841c80170014023800b297a272c3fe843304020cdc0bc803f011201e41af400b8016001402380630011002e0028029008e002c0bc803f004e004600289bd06a1002e005800d800a000c0238ba106220cdc044804c80170014005804706be0034007833701120c3a005c005007e011a004d5030062085c03e808d01f9001e0658000800708b4000c0090006002c008814d003a000402f8007002600cc0648017003e18cc0d48e1d1a122a947f8401f80664ae4064401d8002017c00380130066036c06480a7002e162401980c923b2244c27d846b0d5e062c01288268023001400480191292000c004800b000200cc59180c902d601641ae80050002017c009858900b20a240198b23019205ac32c81d5044a008c12b820d003e004400e8cbb00ee212c57a8cb6803f05cc00f40238066032400b8639044e00940b989ce8017000c004800100be004c0018009001605ac00180010012002c59180330192001421b400b829a0014000803300be02d40038017118e0014019805f016a02dc0539239000a00943ea889b24d625047f34009800a000c0008059006600a401680090192002c361805f00ae008c0038017006e022c44d803b007249ac7f380cd202500ee0028e1b1c4e03347144039800a0e1201bc0010066032401b8827000200cc064805f000e005c014802d03c613e201bc00100be001c00b8a2d0051002e0018009005200e40008033019200ec4e780170002017c0058795006d00ee19080008073000c000803300120324014802d00b218e449f8043002e001424484f91586162c8114037800a00040168033086e1adc488401f8066273c06440098052000c0008033003e017c04980370012196404089cf000a000401980090cb20204008802d025a19b421b40098002017c0498033007200ec77f8635001100ee000805f0126273c01cc00100be024c01c803d00860004008807b005a162c066868904fe09441b3803b0259010e0478000807b0014000805f012600e401680590066020430f855b05520d9c544803b800a006400791991782242c241874880730014000805f00b200cc01c8f2b1caa187c0ac8f0e8073000402c835c806f000402f80930052016401986c3004602040038037007a00ec01c80c680770124014800100660204101801100f6016401d8297049a099c021403b805200b401d8134807300f4024800100661b0c011808100be024c00380370072014409e8375009501461338b7680970004361803d0092016479880f4809301ec1bd8b8e8073000402f809304061b0c011800700f6093c126837506f609fc14b818500ca04d45a38359109207cc3f488b109f6441401c403d800200cc36180230102017c0498007006e01ec02c803d0236045c061830906f60904075805316ee010e019802d0102004402180cd1121010e0d58080807b00043618023006602041018011005a00ee19292ea807300146d488c301ca015201bc00100661b0c011808104060034361802d17ba0604975880b064a045c06182fd06ce047c0a2898880470014021401f803e036c001401f8006000402f8029003e000c049802b0052008c0028001005a0164019947f010218dc68b8d310c0a34aa011c09f0001007e001800100b2036c00f805f000a000401980a30126060c663401f800a000c00080db003a020c02c8033088e007c051818301d2017200fc08500050076019805f0ca1004e06a800a801300040198efa8007001404b801312a600cc00e946d001200a4278862f003e000c01c8f870046051c01b40238052009c0118fa88073000c317801f001200a43218051007600de7c388410249008e6c883071ce5007e0018009005218bc7078027079610b473980d1001e190c0288cee800700244a9841f0096000a00ec01d12a6007c0948098803f254c0198132803b004c00f8013003a03bc159864301a2001400c80090052513401e401d8026007400f805112fd007e0248952803b004c4a980090052008400e800f002600242e08028803b00cc72b812901de10ec0d48e6c80130014970840b001202c4064809100e200dc0628edf1dae088400c89491986007c0b9814300d10026011806d297a007401c806b001100e664f80ef19d10026011806d003a00e4322806f01de39b4004829080df008c278401d804601b4a5e862f003a364409484f0803b0074677406d8066228415080f301ae35ec2dd8cd7003b0074060402380460126019946c8047272ca5e87fd08660804011897f036e184a011c0390ffa08044e58433297a1914004802301ce0b7a011c645008a00e400485ce80274b8476d803300ea02547068013005219144e587fd00de10cc10081b701ce39c40228d8e802701b404e80951c1a008c9708edb0a5a01fc8d1846b20ee3e1423c841f1b1e0124009833c80ff0fac9708edb006601d40188217106a03c44d5807e80db027404a8e0d00464b8476d803300ea026c1f982130176073c3fe8d8f04a6)) (q (ReplayFast.packedGroup 3 0x499c018821714b200a400c89fb03ee094c13f8007046a0e1c1b040098012000c4fd835f083a006c007800d002200a2006c0130013000c4fd835f00120f8c00a80290c8a003200ac00506be005407b801b06a2004453486a5019d00560028351095e03541a24009800a000c4fd800901ee006400680290e2e04e2006c005000627ec0058047008a01841634009800a00041a8800313f6011c0c78391058e00a4322804480070014001800b008e04a40048029297a247c8e68215014a013c00280090052272c219800b008e247c10094bd06be06dc20e4009800a011c00e8009000a0074205800b269e011c0778129006a) (ReplayFast.packedGroup 1 0xc000805b00e5000e000800300b602e2001c005008e00fc00080050016011c00180091772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43790 : (runProg 6 (evenMask 217) (s43790,get4 s43790 0) p43790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h11 h13 h50 h66 h75 h77 h89 h98 h116 h118
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s43790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z7812,(R u1 Z3 1)⟩,⟨Z989,Z5069,Z989,Z989⟩,⟨(R u98 Z1749 98),(R Z6382 u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2459 48),Z7099,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z244 u77 77),Z3619,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1151,Z5225,Z1151,Z1151⟩,⟨(R Z1974 u118 118),Z6714,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7259 u116 116),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z3867,Z401,Z401⟩,⟨(R Z1328 u25 25),Z5516,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2158 u34 34),Z6853,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7544,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z676 13),Z4916,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u89 Z1510 89),Z6046,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u13 Z2310 13),(R Z6965 u116 116),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R Z3206 u118 118),Z7659,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,Z7829,(R u1 Z92 1)⟩,⟨Z1036,Z5110,Z1036,Z1036⟩,⟨Z1801,Z6458,Z1801,Z1801⟩,⟨(R u112 Z2483 112),Z7151,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z281,Z3675,Z281,Z281⟩,⟨Z1186,Z5255,Z1186,Z1186⟩,⟨Z2010,Z6739,Z2010,Z2010⟩,⟨Z2836,Z7276,Z2836,Z2836⟩⟩,⟨⟨(R Z481 u9 9),Z3885,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1353,Z5572,Z1353,Z1353⟩,⟨Z2189,(R (R Z6869 u116 116) u118 118),Z2189,Z2189⟩,⟨Z3050,(R Z7560 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4936,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1549 96),Z6098,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u77 77),(R Z7004 u118 118),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3255,(R Z7676 u116 116),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z152,Z3498,(R Z7846 u118 118),Z152⟩,⟨Z1077,Z5152,Z1077,Z1077⟩,⟨(R u98 Z1857 98),Z6598,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2615 113),Z7202,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z310,Z3758,Z310,Z310⟩,⟨(R u32 Z1209 32),Z5271,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2029,Z6793,Z2029,Z2029⟩,⟨(R u113 Z2927 113),Z7489,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z511 u66 66),Z4773,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1413,Z5744,Z1413,Z1413⟩,⟨Z2229,Z6887,Z2229,Z2229⟩,⟨Z3121,(R Z7599 u116 116),Z3121,Z3121⟩⟩,⟨⟨(R u50 Z899 50),Z4983,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1581 32),Z6180,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R Z7024 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,(R Z7777 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z176,Z3531,Z176,Z176⟩,⟨Z1116,Z5196,Z1116,Z1116⟩,⟨(R Z1918 u97 97),(R Z6658 u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2731 u118 118),(R Z7222 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z351,Z3830,Z351,Z351⟩,⟨(R u89 Z1283 89),Z5302,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2084,Z6814,Z2084,Z2084⟩,⟨Z2979,Z7509,Z2979,Z2979⟩⟩,⟨⟨Z591,Z4843,Z591,Z591⟩,⟨(R u96 Z1456 96),Z5974,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6915,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,(R Z7620 u116 116),Z3152,Z3152⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5043,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u32 Z1631 32),Z6230,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),(R Z7048 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,Z7793,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3415,Z7817,(R u65 Z28 65)⟩,⟨Z998,Z5077,Z998,Z998⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6400,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2467 48),Z7110,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z260,Z3645,Z260,Z260⟩,⟨Z1162,Z5230,Z1162,Z1162⟩,⟨Z1990,Z6723,Z1990,Z1990⟩,⟨Z2821,Z7264,Z2821,Z2821⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3871,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u89 Z1337 89),Z5537,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u98 Z2164 98),(R Z6857 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3034,Z7548,Z3034,Z3034⟩⟩,⟨⟨Z697,Z4924,Z697,Z697⟩,⟨(R u32 Z1521 32),Z6054,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u13 Z2314 13),Z6973,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3211,Z7663,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3443,(R (R Z7834 u116 116) u118 118),(R u11 (R u1 Z102 1) 11)⟩,⟨(R Z1040 u116 116),Z5127,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1812 u97 97),(R Z6470 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2512 113),Z7157,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3697,Z289,Z289⟩,⟨Z1190,Z5259,Z1190,Z1190⟩,⟨Z2017,Z6750,Z2017,Z2017⟩,⟨Z2840,(R Z7280 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z489,Z4739,Z489,Z489⟩,⟨(R u11 Z1370 11),Z5666,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u11 Z2202 11),(R Z6873 u116 116),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3075,Z7564,Z3075,Z3075⟩⟩,⟨⟨Z777,Z4944,Z777,Z777⟩,⟨(R u96 Z1559 96),Z6118,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,Z7009,Z2348,Z2348⟩,⟨Z3260,(R Z7680 u118 118),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z156,Z3505,Z7851,Z156⟩,⟨(R Z1089 u81 81),Z5173,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1873,Z6614,Z1873,Z1873⟩,⟨(R u50 Z2639 50),Z7208,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨(R Z321 u5 5),Z3762,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1221 32),Z5279,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6799,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7495 u116 116),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u11 Z520 11),Z4778,(R u11 Z520 11),(R u11 Z520 11)⟩,⟨(R u32 Z1425 32),Z5811,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),Z6897,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7604,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z920,Z4996,Z920,Z920⟩,⟨(R u96 Z1600 96),Z6188,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z7028 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,Z7781,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z187,Z3542,Z187,Z187⟩,⟨Z1126,Z5201,Z1126,Z1126⟩,⟨(R Z1923 u97 97),(R Z6666 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2748,Z7226,Z2748,Z2748⟩⟩,⟨⟨Z359,Z3853,Z359,Z359⟩,⟨(R u89 Z1290 89),Z5306,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6821,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z7532,Z2991,Z2991⟩⟩,⟨⟨(R Z614 u75 75),Z4877,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u13 Z1474 13),Z5998,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R u112 Z2275 112),Z6950,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,(R Z7624 u118 118),Z3156,Z3156⟩⟩,⟨⟨Z970,Z5057,Z970,Z970⟩,⟨(R u96 Z1644 96),Z6365,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z7082,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3357,(R Z7798 u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3424,(R Z7821 u116 116),(R u1 Z38 1)⟩,⟨Z1015,Z5094,Z1015,Z1015⟩,⟨(R (R Z1788 u33 33) u51 51),Z6418,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7114,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z265,Z3652,Z265,Z265⟩,⟨Z1170,Z5239,Z1170,Z1170⟩,⟨Z1996,Z6727,Z1996,Z1996⟩,⟨Z2828,Z7268,Z2828,Z2828⟩⟩,⟨⟨Z470,Z3876,Z470,Z470⟩,⟨(R u89 Z1341 89),Z5546,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u98 Z2171 98),Z6861,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3042,(R (R Z7552 u116 116) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R Z719 u77 77),Z4928,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1531 32),Z6076,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,(R Z6977 u118 118),Z2327,Z2327⟩,⟨Z3234,(R Z7667 u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R Z7838 u116 116),(R u65 Z117 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5140,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1817 u97 97),Z6486,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7161 u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨(R Z296 u66 66),Z3704,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1194,Z5263,Z1194,Z1194⟩,⟨Z2021,Z6756,Z2021,Z2021⟩,⟨Z2866,(R Z7284 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z497,Z4753,Z497,Z497⟩,⟨(R u89 Z1388 89),Z5697,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u11 Z2208 11),(R Z6877 u118 118),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨(R Z3100 u116 116),Z7570,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4966,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z6142,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z7015,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7687,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3519,Z160,Z160⟩,⟨(R Z1094 u81 81),Z5182,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6626,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2647,Z7212,Z2647,Z2647⟩⟩,⟨⟨Z333,Z3820,Z333,Z333⟩,⟨(R u96 Z1236 96),Z5289,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6803,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z7499,Z2946,Z2946⟩⟩,⟨⟨(R u11 Z531 11),Z4791,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1432 32),Z5869,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,Z6905,Z2242,Z2242⟩,⟨Z3140,Z7608,Z3140,Z3140⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5004,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1604 96),Z6204,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z7032,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,(R Z7785 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3589,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1138,Z5206,Z1138,Z1138⟩,⟨(R Z1950 u34 34),(R Z6686 u118 118),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u50 Z2753 50),(R Z7232 u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z379,Z3858,Z379,Z379⟩,⟨(R u89 Z1299 89),Z5368,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2130 u97 97),Z6825,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2997 u114 114),Z7536,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u13 Z622 13),Z4895,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u13 Z1486 13),Z6014,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u112 Z2285 112),(R Z6954 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3165,Z7629,Z3165,Z3165⟩⟩,⟨⟨Z980,Z5061,Z980,Z980⟩,⟨(R u96 Z1648 96),Z6371,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z7088,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3376,(R Z7804 u116 116),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3430,(R Z7825 u118 118),Z88⟩,⟨Z1021,Z5100,Z1021,Z1021⟩,⟨Z1797,Z6434,Z1797,Z1797⟩,⟨(R u112 Z2478 112),Z7142,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3668,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1178,Z5250,Z1178,Z1178⟩,⟨Z2004,Z6731,Z2004,Z2004⟩,⟨Z2832,(R Z7272 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1348,Z5562,Z1348,Z1348⟩,⟨(R u98 Z2179 98),Z6865,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3046,(R Z7556 u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z4932,(R u13 (R u11 Z735 11) 13),(R u13 (R u11 Z735 11) 13)⟩,⟨(R u32 Z1535 32),Z6086,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z6981,Z2335,Z2335⟩,⟨Z3249,Z7672,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R Z7842 u116 116),(R u65 Z130 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5144,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1845 98),(R Z6582 u118 118),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7167,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z305,Z3715,Z305,Z305⟩,⟨Z1198,Z5267,Z1198,Z1198⟩,⟨Z2025,Z6760,Z2025,Z2025⟩,⟨(R Z2890 u118 118),Z7288,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z506 u66 66),Z4763,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u89 Z1399 89),Z5727,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2218,Z6881,Z2218,Z2218⟩,⟨Z3105,Z7574,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4971,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1577 32),Z6158,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z7020,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7772,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z164,Z3525,Z164,Z164⟩,⟨Z1101,Z5186,Z1101,Z1101⟩,⟨Z1906,Z6638,Z1906,Z1906⟩,⟨(R u113 Z2720 113),Z7218,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,Z3824,Z347,Z347⟩,⟨(R u96 Z1244 96),Z5298,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z6809,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,Z7505,Z2962,Z2962⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z4818,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u96 Z1446 96),Z5951,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R Z6911 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3145,Z7616,Z3145,Z3145⟩⟩,⟨⟨(R Z957 u17 17),Z5030,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1608 96),(R Z6214 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z7044,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,(R Z7789 u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u118 118),Z5213,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u98 Z1957 98),Z6703,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2795,Z7236,Z2795,Z2795⟩⟩,⟨⟨Z385,Z3862,Z385,Z385⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5427,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R Z2135 u97 97),Z6849,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3006,(R Z7540 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4910,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1501,Z6034,Z1501,Z1501⟩,⟨(R u13 Z2302 13),Z6958,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3184,Z7653,Z3184,Z3184⟩⟩,⟨⟨(R Z984 u81 81),Z5065,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1653 96),Z6375,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z7092,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3385,(R Z7808 u118 118),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3399,Z7813,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z992,Z5070,Z992,Z992⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6384 u118 118),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),(R Z7101 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1159,Z5226,Z1159,Z1159⟩,⟨Z1977,Z6717,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7260 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z3868,Z403,Z403⟩,⟨Z1333,Z5524,Z1333,Z1333⟩,⟨Z2159,Z6854,Z2159,Z2159⟩,⟨Z3030,Z7545,Z3030,Z3030⟩⟩,⟨⟨(R u13 Z677 13),Z4921,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R Z1516 u77 77),Z6047,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u13 Z2311 13),(R Z6966 u118 118),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3207,Z7660,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3437,Z7831,(R u11 (R u1 Z99 1) 11)⟩,⟨(R Z1037 u116 116),Z5111,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1809,Z6462,Z1809,Z1809⟩,⟨(R u112 Z2485 112),(R Z7152 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z282,Z3677,Z282,Z282⟩,⟨Z1187,Z5256,Z1187,Z1187⟩,⟨Z2014,(R Z6742 u116 116),Z2014,Z2014⟩,⟨Z2837,Z7277,Z2837,Z2837⟩⟩,⟨⟨(R Z483 u9 9),Z3886,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨Z2191,(R Z6870 u116 116),Z2191,Z2191⟩,⟨Z3051,Z7561,Z3051,Z3051⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4938,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1556 96),Z6102,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2345 u77 77),Z7005,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3257,(R Z7677 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z153,Z3500,(R Z7847 u118 118),Z153⟩,⟨Z1082,Z5160,Z1082,Z1082⟩,⟨(R u98 Z1859 98),Z6602,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2616 113),Z7203,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨(R u32 Z1215 32),Z5272,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z6794,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7492,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u11 Z517 11),Z4774,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u32 Z1414 32),Z5745,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,Z6889,Z2232,Z2232⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7600 u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u50 Z902 50),Z4986,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1582 32),Z6182,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R Z7025 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,Z7778,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z177,Z3533,Z177,Z177⟩,⟨Z1121,Z5197,Z1121,Z1121⟩,⟨(R Z1919 u97 97),(R Z6660 u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 Z2745 50),Z7223,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z352,Z3831,Z352,Z352⟩,⟨(R u89 Z1284 89),Z5303,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6815,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2984,Z7510,Z2984,Z2984⟩⟩,⟨⟨Z605,Z4854,Z605,Z605⟩,⟨(R u96 Z1457 96),Z5978,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6916,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R Z7621 u116 116),Z3153,Z3153⟩⟩,⟨⟨Z967,Z5044,Z967,Z967⟩,⟨(R u32 Z1635 32),Z6350,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2409 48),Z7049,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z7794,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3417,(R (R Z7818 u116 116) u118 118),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z999,Z5083,Z999,Z999⟩,⟨Z1765,Z6402,Z1765,Z1765⟩,⟨(R u48 Z2471 48),Z7111,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z261,Z3647,Z261,Z261⟩,⟨Z1164,Z5231,Z1164,Z1164⟩,⟨Z1993,Z6724,Z1993,Z1993⟩,⟨Z2822,Z7265,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z3872,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u89 Z1338 89),Z5540,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u98 Z2167 98),(R Z6858 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3035,Z7549,Z3035,Z3035⟩⟩,⟨⟨Z714,Z4925,Z714,Z714⟩,⟨(R u32 Z1522 32),Z6066,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u13 Z2315 13),Z6974,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3222,Z7664,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3445,(R (R Z7835 u116 116) u118 118),(R u11 (R u1 Z103 1) 11)⟩,⟨(R Z1041 u116 116),Z5132,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1813 u97 97),(R Z6474 u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2515 113),(R (R Z7158 u116 116) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3699,Z293,Z293⟩,⟨Z1191,Z5260,Z1191,Z1191⟩,⟨Z2018,Z6751,Z2018,Z2018⟩,⟨Z2841,(R Z7281 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z491,Z4743,Z491,Z491⟩,⟨(R u11 Z1377 11),Z5693,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2203,(R Z6874 u118 118),Z2203,Z2203⟩,⟨Z3077,Z7565,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4946,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z6122,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R Z7010 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3261,(R Z7681 u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z157,Z3506,Z157,Z157⟩,⟨(R Z1090 u81 81),Z5178,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6618,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u50 Z2644 50),(R Z7209 u116 116),(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨(R Z322 u5 5),Z3763,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1229 96),Z5280,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R Z6800 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),(R Z7496 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u11 Z521 11),Z4779,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R u32 Z1426 32),Z5823,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u75 75),Z6900,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3133,Z7605,Z3133,Z3133⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4998,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1601 96),Z6198,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R Z7029 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,(R (R Z7782 u116 116) u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3543,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1127,Z5202,Z1127,Z1127⟩,⟨Z1924,(R Z6670 u116 116),Z1924,Z1924⟩,⟨Z2749,Z7229,Z2749,Z2749⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨(R u89 Z1292 89),Z5332,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6822,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R Z7533 u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z616 u75 75),Z4878,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u13 Z1476 13),Z6002,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2279 112),Z6951,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,(R Z7625 u118 118),Z3157,Z3157⟩⟩,⟨⟨Z971,Z5058,Z971,Z971⟩,⟨(R u96 Z1645 96),Z6366,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z7083,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,Z7799,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3425,(R Z7822 u116 116),(R u1 Z40 1)⟩,⟨Z1016,Z5096,Z1016,Z1016⟩,⟨(R (R Z1789 u33 33) u51 51),Z6422,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z7115,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z267,Z3663,Z267,Z267⟩,⟨Z1173,Z5242,Z1173,Z1173⟩,⟨Z1997,Z6728,Z1997,Z1997⟩,⟨Z2829,Z7269,Z2829,Z2829⟩⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,⟨(R u89 Z1342 89),Z5559,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u98 Z2176 98),Z6862,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3043,(R Z7553 u116 116),Z3043,Z3043⟩⟩,⟨⟨(R Z720 u77 77),Z4929,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1532 32),(R Z6078 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6978,Z2329,Z2329⟩,⟨Z3235,(R Z7668 u118 118),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R Z7839 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5141,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1818,Z6570,Z1818,Z1818⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7162 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨(R Z298 u66 66),Z3706,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1195,Z5264,Z1195,Z1195⟩,⟨Z2022,Z6757,Z2022,Z2022⟩,⟨Z2876,(R Z7285 u118 118),Z2876,Z2876⟩⟩,⟨⟨Z498,Z4754,Z498,Z498⟩,⟨(R u89 Z1390 89),Z5702,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u11 Z2209 11),Z6878,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3101,Z7571,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4967,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),(R Z6146 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R Z7016 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7769,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,⟨Z1095,Z5183,Z1095,Z1095⟩,⟨Z1899,(R Z6630 u116 116),Z1899,Z1899⟩,⟨Z2648,Z7213,Z2648,Z2648⟩⟩,⟨⟨Z335,Z3821,Z335,Z335⟩,⟨(R u96 Z1238 96),Z5290,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z6804,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z7500,Z2958,Z2958⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z4793,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u96 Z1440 96),Z5883,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z6908,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z7611,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5007,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1605 96),Z6206,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z7033,Z2401,Z2401⟩,⟨Z3326,(R Z7786 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3608,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1142,Z5208,Z1142,Z1142⟩,⟨(R u98 Z1951 98),Z6694,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2754,(R Z7233 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z380,Z3859,Z380,Z380⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5376,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2131 u97 97),Z6826,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2998 u114 114),Z7537,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u13 Z628 13),Z4896,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R Z1488 u25 25),Z6018,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2286 112),Z6955,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3175,Z7630,Z3175,Z3175⟩⟩,⟨⟨Z981,Z5062,Z981,Z981⟩,⟨(R u96 Z1649 96),Z6372,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R Z7089 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3378,(R Z7805 u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7826 u118 118),(R u1 Z89 1)⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨Z1798,Z6438,Z1798,Z1798⟩,⟨(R u112 Z2480 112),Z7145,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3670,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1180,Z5252,Z1180,Z1180⟩,⟨Z2006,Z6734,Z2006,Z2006⟩,⟨Z2833,(R Z7273 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,⟨Z1349,Z5563,Z1349,Z1349⟩,⟨(R u98 Z2180 98),Z6866,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3047,(R Z7557 u118 118),Z3047,Z3047⟩⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z4933,(R u13 (R u11 Z736 11) 13),(R u13 (R u11 Z736 11) 13)⟩,⟨(R u96 Z1546 96),Z6090,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,Z7001,Z2338,Z2338⟩,⟨Z3250,(R (R Z7673 u116 116) u118 118),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3456,(R Z7843 u118 118),(R Z139 u75 75)⟩,⟨Z1070,Z5145,Z1070,Z1070⟩,⟨(R u98 Z1846 98),Z6586,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2612 113),Z7168,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z306,Z3716,Z306,Z306⟩,⟨Z1199,Z5268,Z1199,Z1199⟩,⟨Z2026,Z6761,Z2026,Z2026⟩,⟨(R (R Z2892 u116 116) u118 118),Z7289,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z507 u66 66),Z4768,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u89 Z1401 89),Z5733,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2223,Z6882,Z2223,Z2223⟩,⟨Z3108,Z7575,Z3108,Z3108⟩⟩,⟨⟨Z883,Z4973,Z883,Z883⟩,⟨(R u32 Z1578 32),Z6162,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z7021,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7774,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z165,Z3527,Z165,Z165⟩,⟨Z1102,Z5193,Z1102,Z1102⟩,⟨Z1911,Z6646,Z1911,Z1911⟩,⟨(R u113 Z2724 113),Z7219,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z348,Z3825,Z348,Z348⟩,⟨(R u96 Z1245 96),Z5299,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6811,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2963 50),(R Z7506 u116 116),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z565,Z4821,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5954,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R Z6912 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3146,Z7617,Z3146,Z3146⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5031,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1624,Z6218,Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z7045,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,(R Z7790 u118 118),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1146 u118 118),Z5216,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1959,Z6706,Z1959,Z1959⟩,⟨Z2796,Z7237,Z2796,Z2796⟩⟩,⟨⟨Z386,Z3863,Z386,Z386⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5434,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2136,(R Z6850 u116 116),Z2136,Z2136⟩,⟨Z3018,(R Z7541 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4911,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u89 Z1503 89),Z6035,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u13 Z2304 13),Z6959,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3190,(R Z7654 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R Z985 u81 81),Z5066,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1654 96),(R Z6378 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),Z7093,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3388,(R Z7809 u118 118),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z7814,(R u65 Z24 65)⟩,⟨Z993,Z5071,Z993,Z993⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6394,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2463 48),(R Z7102 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z258,Z3642,Z258,Z258⟩,⟨Z1160,Z5227,Z1160,Z1160⟩,⟨Z1988,Z6718,Z1988,Z1988⟩,⟨(R (R Z2813 u51 51) u53 53),Z7261,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z3869,Z404,Z404⟩,⟨(R u89 Z1335 89),Z5526,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2161 u34 34),Z6855,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3031,(R Z7546 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R u13 Z679 13),Z4922,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1519,Z6048,Z1519,Z1519⟩,⟨Z2312,Z6968,Z2312,Z2312⟩,⟨(R Z3208 u118 118),(R Z7661 u116 116),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,Z7832,(R u1 Z100 1)⟩,⟨(R Z1038 u116 116),Z5116,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1810,Z6464,Z1810,Z1810⟩,⟨(R u112 Z2487 112),(R Z7153 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z283,Z3680,Z283,Z283⟩,⟨Z1188,Z5257,Z1188,Z1188⟩,⟨Z2015,Z6744,Z2015,Z2015⟩,⟨Z2838,(R (R Z7278 u116 116) u118 118),Z2838,Z2838⟩⟩,⟨⟨(R Z484 u9 9),Z4734,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1360,Z5638,Z1360,Z1360⟩,⟨(R u11 Z2193 11),(R Z6871 u116 116),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3052,Z7562,Z3052,Z3052⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4940,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1557 96),Z6114,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2346 u77 77),Z7007,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3258,(R Z7678 u118 118),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z154,Z3501,(R Z7848 u118 118),Z154⟩,⟨Z1083,Z5166,Z1083,Z1083⟩,⟨(R Z1869 u116 116),(R Z6606 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2617 113),Z7206,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,Z3760,Z318,Z318⟩,⟨(R u32 Z1216 32),Z5274,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z6797,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z7493,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u11 Z518 11),Z4775,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1418 32),Z5746,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2236,(R Z6895 u116 116),Z2236,Z2236⟩,⟨(R (R Z3127 u53 53) u57 57),Z7601,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u50 Z903 50),Z4992,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1598,Z6184,Z1598,Z1598⟩,⟨(R u112 Z2378 112),(R Z7026 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z7779,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z184,Z3536,Z184,Z184⟩,⟨Z1122,Z5198,Z1122,Z1122⟩,⟨(R Z1920 u97 97),(R Z6662 u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u50 Z2746 50),Z7224,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z353,Z3832,Z353,Z353⟩,⟨(R u89 Z1286 89),Z5304,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6816,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,Z7511,Z2985,Z2985⟩⟩,⟨⟨(R Z612 u75 75),Z4860,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1458 96),Z5982,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6946,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,(R Z7622 u116 116),Z3154,Z3154⟩⟩,⟨⟨Z968,Z5046,Z968,Z968⟩,⟨(R u32 Z1642 32),Z6354,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z7050,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,Z7796,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3418,(R Z7819 u116 116),(R u1 Z36 1)⟩,⟨Z1005,Z5088,Z1005,Z1005⟩,⟨Z1770,Z6404,Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R Z7112 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨Z1165,Z5236,Z1165,Z1165⟩,⟨Z1994,(R Z6725 u116 116),Z1994,Z1994⟩,⟨Z2823,(R Z7266 u116 116),Z2823,Z2823⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3874,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1339 89),Z5541,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2168,Z6859,Z2168,Z2168⟩,⟨Z3037,Z7550,Z3037,Z3037⟩⟩,⟨⟨Z715,Z4926,Z715,Z715⟩,⟨(R u32 Z1523 32),Z6070,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,Z6975,Z2316,Z2316⟩,⟨Z3224,Z7665,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3446,(R (R Z7836 u116 116) u118 118),(R u1 Z104 1)⟩,⟨Z1042,Z5133,Z1042,Z1042⟩,⟨(R Z1814 u97 97),Z6478,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7159 u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R Z294 u66 66),Z3701,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1192,Z5261,Z1192,Z1192⟩,⟨Z2019,Z6752,Z2019,Z2019⟩,⟨Z2864,(R Z7282 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z492,Z4745,Z492,Z492⟩,⟨(R u11 Z1379 11),Z5694,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u11 Z2204 11),(R Z6875 u118 118),(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3078,Z7566,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4947,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z6134,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),Z7012,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3262,Z7683,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z158,Z3510,Z158,Z158⟩,⟨(R Z1091 u81 81),Z5179,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6622,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2645,(R Z7210 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R Z323 u5 5),Z3764,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1232 96),Z5286,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R Z6801 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7497,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u11 Z522 11),Z4785,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1430 32),Z5854,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),Z6903,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3135,(R Z7606 u116 116),Z3135,Z3135⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4999,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z6202,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R Z7030 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,(R Z7783 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3564,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1129,Z5203,Z1129,Z1129⟩,⟨Z1934,(R Z6680 u118 118),Z1934,Z1934⟩,⟨Z2750,Z7230,Z2750,Z2750⟩⟩,⟨⟨Z377,Z3855,Z377,Z377⟩,⟨(R u89 Z1293 89),Z5357,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2110,(R Z6823 u116 116),Z2110,Z2110⟩,⟨(R Z2994 u114 114),(R Z7534 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z617,Z4880,Z617,Z617⟩,⟨(R u13 Z1480 13),(R Z6006 u116 116),(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨(R u112 Z2280 112),Z6952,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R Z7626 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z972,Z5059,Z972,Z972⟩,⟨(R u96 Z1646 96),Z6367,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z7086,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,Z7802,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3427,(R Z7823 u118 118),(R u1 Z41 1)⟩,⟨Z1017,Z5097,Z1017,Z1017⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6426 u116 116),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z7139 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z268 u5 5),Z3665,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1175,Z5247,Z1175,Z1175⟩,⟨Z1998,Z6729,Z1998,Z1998⟩,⟨Z2830,Z7270,Z2830,Z2830⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨(R u89 Z1343 89),Z5560,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u98 Z2177 98),(R Z6863 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3044,(R Z7554 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R Z721 u77 77),Z4930,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1533 32),(R Z6081 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,Z6979,Z2332,Z2332⟩,⟨Z3236,Z7669,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R Z7840 u116 116),(R u65 Z126 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5142,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1828,Z6574,Z1828,Z1828⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7163 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R Z299 u66 66),Z3708,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1196,Z5265,Z1196,Z1196⟩,⟨Z2023,(R Z6758 u116 116),Z2023,Z2023⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7286 u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z501,Z4757,Z501,Z501⟩,⟨Z1395,Z5712,Z1395,Z1395⟩,⟨Z2210,Z6879,Z2210,Z2210⟩,⟨(R Z3103 u116 116),(R Z7572 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4968,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),(R Z6150 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z7017 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7770 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z162,Z3522,Z162,Z162⟩,⟨Z1096,Z5184,Z1096,Z1096⟩,⟨Z1900,(R Z6632 u116 116),Z1900,Z1900⟩,⟨(R u113 Z2718 113),Z7214,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z342,Z3822,Z342,Z342⟩,⟨(R u96 Z1241 96),Z5291,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z6805,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,Z7503,Z2959,Z2959⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z4814,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u96 Z1444 96),Z5887,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z6909,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3143,(R Z7612 u116 116),Z3143,Z3143⟩⟩,⟨⟨Z936,Z5013,Z936,Z936⟩,⟨(R u96 Z1606 96),Z6208,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z7036,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R Z7787 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u118 118),Z5211,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1954,Z6698,Z1954,Z1954⟩,⟨(R Z2758 u53 53),Z7234,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z382,Z3860,Z382,Z382⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5410,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2133 u97 97),Z6827,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2999,Z7538,Z2999,Z2999⟩⟩,⟨⟨(R u13 Z634 13),Z4904,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u89 Z1497 89),Z6022,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2287 112),Z6956,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,Z7631,Z3181,Z3181⟩⟩,⟨⟨Z982,Z5063,Z982,Z982⟩,⟨(R u96 Z1650 96),Z6373,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R Z7090 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3380,(R Z7806 u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3433,Z7827,(R u11 (R u1 Z90 1) 11)⟩,⟨Z1027,Z5104,Z1027,Z1027⟩,⟨Z1799,Z6442,Z1799,Z1799⟩,⟨(R u112 Z2481 112),(R Z7146 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z276,Z3671,Z276,Z276⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨Z2007,Z6735,Z2007,Z2007⟩,⟨Z2834,Z7274,Z2834,Z2834⟩⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,⟨Z1350,Z5564,Z1350,Z1350⟩,⟨(R u98 Z2182 98),Z6867,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3048,(R Z7558 u118 118),Z3048,Z3048⟩⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z4934,(R u13 (R u11 Z737 11) 13),(R u13 (R u11 Z737 11) 13)⟩,⟨(R u96 Z1547 96),Z6092,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2342,Z7002,Z2342,Z2342⟩,⟨Z3251,(R Z7674 u116 116),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z141,Z3488,(R Z7844 u118 118),Z141⟩,⟨Z1071,Z5146,Z1071,Z1071⟩,⟨(R u98 Z1848 98),Z6590,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2613 113),Z7171,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z3733,Z308,Z308⟩,⟨Z1200,Z5269,Z1200,Z1200⟩,⟨Z2027,Z6762,Z2027,Z2027⟩,⟨(R u113 Z2921 113),Z7291,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z509 u66 66),Z4769,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1404,Z5738,Z1404,Z1404⟩,⟨Z2226,Z6883,Z2226,Z2226⟩,⟨Z3109,Z7577,Z3109,Z3109⟩⟩,⟨⟨Z895,Z4974,Z895,Z895⟩,⟨(R u32 Z1579 32),Z6166,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R (R Z7022 u116 116) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7775,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3528,Z173,Z173⟩,⟨Z1105,Z5194,Z1105,Z1105⟩,⟨Z1912,Z6650,Z1912,Z1912⟩,⟨(R u113 Z2725 113),Z7220,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z349,Z3826,Z349,Z349⟩,⟨(R u96 Z1247 96),Z5300,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R Z6812 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,(R Z7507 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u11 Z567 11),Z4822,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u96 Z1451 96),Z5958,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z6913,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,(R (R Z7618 u116 116) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5035,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u32 Z1628 32),Z6222,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z7046,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,Z7791,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u118 118),Z5217,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u98 Z1963 98),Z6710,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2807,Z7257,Z2807,Z2807⟩⟩,⟨⟨Z391,Z3864,Z391,Z391⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨Z2140,(R Z6851 u118 118),Z2140,Z2140⟩,⟨(R (R Z3020 u51 51) u57 57),Z7542,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4913,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u89 Z1505 89),Z6036,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u13 Z2305 13),Z6962,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3191,(R Z7655 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R Z986 u81 81),Z5067,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1655 96),(R Z6380 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z7094,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,(R Z7810 u118 118),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z7816,(R u65 Z25 65)⟩,⟨Z996,Z5072,Z996,Z996⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6398,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2466 48),Z7104,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z259,Z3644,Z259,Z259⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨Z1989,Z6719,Z1989,Z1989⟩,⟨Z2818,Z7263,Z2818,Z2818⟩⟩,⟨⟨Z405,Z3870,Z405,Z405⟩,⟨(R u89 Z1336 89),Z5531,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R Z2162 u34 34),Z6856,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3032,(R Z7547 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u13 Z680 13),Z4923,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1520 32),Z6050,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2313 13),Z6970,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R Z3210 u118 118),(R Z7662 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3441,(R (R Z7833 u116 116) u118 118),(R u1 Z101 1)⟩,⟨(R Z1039 u116 116),Z5122,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1811,Z6466,Z1811,Z1811⟩,⟨(R u113 Z2511 113),Z7154,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z3684,Z288,Z288⟩,⟨Z1189,Z5258,Z1189,Z1189⟩,⟨Z2016,Z6745,Z2016,Z2016⟩,⟨Z2839,(R Z7279 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z488,Z4737,Z488,Z488⟩,⟨(R u11 Z1368 11),Z5658,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u11 Z2198 11),(R Z6872 u116 116),(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3054,Z7563,Z3054,Z3054⟩⟩,⟨⟨(R Z774 u77 77),Z4942,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1558 96),Z6116,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2347 u77 77),Z7008,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3259,(R Z7679 u118 118),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z155,Z3503,Z7849,Z155⟩,⟨Z1088,Z5167,Z1088,Z1088⟩,⟨Z1871,(R Z6610 u118 118),Z1871,Z1871⟩,⟨(R Z2626 u116 116),Z7207,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨(R u32 Z1218 32),Z5275,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z6798,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),Z7494,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u11 Z519 11),Z4776,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1419 32),Z5764,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2237 u75 75),(R Z6896 u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7603,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z904 u17 17),Z4994,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1599 96),Z6186,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z7027 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,Z7780,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z186,Z3538,Z186,Z186⟩,⟨Z1124,Z5199,Z1124,Z1124⟩,⟨(R Z1922 u97 97),(R Z6664 u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u50 Z2747 50),Z7225,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z354,Z3852,Z354,Z354⟩,⟨(R u89 Z1287 89),Z5305,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6820,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z7531,Z2988,Z2988⟩⟩,⟨⟨(R Z613 u75 75),Z4862,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1466,Z5994,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6947,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,(R Z7623 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z969,Z5050,Z969,Z969⟩,⟨(R u96 Z1643 96),Z6356,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z7051,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,(R Z7797 u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3420,(R Z7820 u116 116),(R u1 Z37 1)⟩,⟨Z1014,Z5091,Z1014,Z1014⟩,⟨(R (R Z1786 u33 33) u51 51),Z6414,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z7113 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨Z1167,Z5237,Z1167,Z1167⟩,⟨Z1995,(R Z6726 u118 118),Z1995,Z1995⟩,⟨Z2827,(R Z7267 u118 118),Z2827,Z2827⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u89 Z1340 89),Z5543,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u98 Z2170 98),Z6860,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3038,Z7551,Z3038,Z3038⟩⟩,⟨⟨(R Z718 u77 77),Z4927,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1530 32),Z6074,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2326,(R Z6976 u116 116),Z2326,Z2326⟩,⟨Z3233,Z7666,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3447,(R Z7837 u116 116),(R u65 Z115 65)⟩,⟨Z1044,Z5138,Z1044,Z1044⟩,⟨(R Z1815 u97 97),Z6482,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z7160 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨(R Z295 u66 66),Z3703,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨Z2020,Z6755,Z2020,Z2020⟩,⟨Z2865,(R Z7283 u118 118),Z2865,Z2865⟩⟩,⟨⟨Z495,Z4751,Z495,Z495⟩,⟨(R u11 Z1380 11),Z5695,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u11 Z2205 11),(R Z6876 u118 118),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3094,Z7569,Z3094,Z3094⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4961,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z6138,Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z7014,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,Z7686,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3512,Z159,Z159⟩,⟨(R Z1093 u81 81),Z5181,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6623,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2646,Z7211,Z2646,Z2646⟩⟩,⟨⟨(R Z326 u5 5),Z3810,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1235 96),Z5287,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z6802,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7498,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u11 Z530 11),Z4787,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1431 32),Z5856,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u75 75),Z6904,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3139,(R Z7607 u118 118),Z3139,Z3139⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5001,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1603 96),Z6203,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7031,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z7784 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3566,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1133,Z5205,Z1133,Z1133⟩,⟨(R Z1946 u34 34),(R Z6682 u118 118),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u50 Z2752 50),Z7231,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z378,Z3856,Z378,Z378⟩,⟨(R u89 Z1296 89),Z5364,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2116,(R Z6824 u118 118),Z2116,Z2116⟩,⟨(R Z2996 u114 114),Z7535,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u13 Z621 13),Z4889,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u13 Z1482 13),(R Z6010 u118 118),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u112 Z2281 112),(R Z6953 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,Z7627,Z3163,Z3163⟩⟩,⟨⟨Z979,Z5060,Z979,Z979⟩,⟨(R u96 Z1647 96),Z6370,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z7087,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,(R (R Z7803 u116 116) u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3428,(R Z7824 u118 118),(R u1 Z43 1)⟩,⟨Z1018,Z5098,Z1018,Z1018⟩,⟨Z1796,(R Z6430 u118 118),Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z7140 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3666,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1177,Z5248,Z1177,Z1177⟩,⟨Z2002,Z6730,Z2002,Z2002⟩,⟨Z2831,Z7271,Z2831,Z2831⟩⟩,⟨⟨Z474,Z3879,Z474,Z474⟩,⟨Z1347,Z5561,Z1347,Z1347⟩,⟨Z2178,(R Z6864 u118 118),Z2178,Z2178⟩,⟨Z3045,(R Z7555 u116 116),Z3045,Z3045⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R u32 Z1534 32),(R Z6082 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6980,Z2333,Z2333⟩,⟨Z3248,Z7670,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,(R Z7841 u116 116),(R u65 Z127 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5143,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1844 u34 34),(R Z6578 u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7164 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨Z1197,Z5266,Z1197,Z1197⟩,⟨Z2024,(R Z6759 u118 118),Z2024,Z2024⟩,⟨(R (R Z2888 u116 116) u118 118),Z7287,(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z504,Z4760,Z504,Z504⟩,⟨(R u89 Z1397 89),Z5720,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2217,Z6880,Z2217,Z2217⟩,⟨(R Z3104 u116 116),(R Z7573 u118 118),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4969,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),Z6154,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z7018,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7771 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z163,Z3524,Z163,Z163⟩,⟨Z1100,Z5185,Z1100,Z1100⟩,⟨Z1905,(R Z6634 u118 118),Z1905,Z1905⟩,⟨(R u113 Z2719 113),Z7215,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,Z3823,Z344,Z344⟩,⟨(R u96 Z1242 96),Z5293,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z6806,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2961 50),Z7504,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z4816,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u96 Z1445 96),Z5903,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z6910,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3144,(R Z7613 u118 118),Z3144,Z3144⟩⟩,⟨⟨Z941,Z5015,Z941,Z941⟩,⟨(R u96 Z1607 96),(R Z6210 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z7039,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,(R Z7788 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3614,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u118 118),Z5212,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u98 Z1955 98),Z6702,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2787,Z7235,Z2787,Z2787⟩⟩,⟨⟨Z383,Z3861,Z383,Z383⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5423,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2134 u97 97),Z6848,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3005,Z7539,Z3005,Z3005⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4907,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u89 Z1499 89),Z6030,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2295,Z6957,Z2295,Z2295⟩,⟨Z3182,Z7652,Z3182,Z3182⟩⟩,⟨⟨(R Z983 u81 81),Z5064,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1652 96),Z6374,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z7091,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3384,(R Z7807 u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3434,Z7828,(R u1 Z91 1)⟩,⟨Z1029,Z5107,Z1029,Z1029⟩,⟨Z1800,Z6446,Z1800,Z1800⟩,⟨(R u112 Z2482 112),(R Z7147 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z277,Z3672,Z277,Z277⟩,⟨Z1185,Z5254,Z1185,Z1185⟩,⟨Z2009,Z6736,Z2009,Z2009⟩,⟨Z2835,Z7275,Z2835,Z2835⟩⟩,⟨⟨(R Z480 u9 9),Z3883,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1351,Z5565,Z1351,Z1351⟩,⟨Z2185,Z6868,Z2185,Z2185⟩,⟨Z3049,(R Z7559 u118 118),Z3049,Z3049⟩⟩,⟨⟨Z770,Z4935,Z770,Z770⟩,⟨(R u96 Z1548 96),Z6094,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2343 u77 77),(R Z7003 u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3252,(R Z7675 u116 116),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z146,Z3495,(R Z7845 u118 118),Z146⟩,⟨Z1076,Z5147,Z1076,Z1076⟩,⟨Z1853,Z6594,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7172,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,Z3756,Z309,Z309⟩,⟨(R u32 Z1203 32),Z5270,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2028,Z6763,Z2028,Z2028⟩,⟨(R u113 Z2924 113),Z7292,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z510 u66 66),Z4770,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1411 u75 75),Z5743,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2227,Z6884,Z2227,Z2227⟩,⟨Z3115,Z7598,Z3115,Z3115⟩⟩,⟨⟨(R u50 Z896 50),Z4978,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1580 32),Z6178,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R Z7023 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7776 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z175,Z3530,Z175,Z175⟩,⟨Z1114,Z5195,Z1114,Z1114⟩,⟨Z1913,(R (R Z6656 u116 116) u118 118),Z1913,Z1913⟩,⟨(R u113 Z2726 113),(R Z7221 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z350,Z3829,Z350,Z350⟩,⟨(R u89 Z1281 89),Z5301,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,(R Z6813 u118 118),Z2083,Z2083⟩,⟨Z2978,Z7508,Z2978,Z2978⟩⟩,⟨⟨(R u11 Z573 11),Z4833,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u96 Z1452 96),Z5962,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6914,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,(R Z7619 u116 116),Z3151,Z3151⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5042,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u32 Z1629 32),Z6226,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R Z7047 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z7792,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3618,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5223,Z1148,Z1148⟩,⟨(R u98 Z1968 98),Z6713,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7258,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z400,Z3866,Z400,Z400⟩,⟨Z1327,Z5463,Z1327,Z1327⟩,⟨Z2146,Z6852,Z2146,Z2146⟩,⟨(R (R Z3023 u51 51) u57 57),Z7543,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4915,Z671,Z671⟩,⟨Z1507,Z6045,Z1507,Z1507⟩,⟨(R u13 Z2308 13),Z6964,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R Z3205 u118 118),Z7658,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z988 u81 81),Z5068,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1658 96),(R Z6381 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z7095,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,(R Z7811 u118 118),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43790 ok43790)
