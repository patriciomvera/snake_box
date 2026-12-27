import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s34353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 7305658328797149446158) (lf 57349)) (node (lf 1324087980348203014) (lf 8855364980474223640600) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 2105521) (lf 9372026953419035902006) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 1157518573862993958) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 756688309946753158) (lf 3211639) (lf 1126008766681628692) (lf 756688309946753158)) (node (lf 103915460059277) (lf 9372062967922403770396) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432139) (lf 9372081009808703979598) (lf 14027432139) (lf 14027432139)) (node (lf 1974385) (lf 141303753916520) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697611) (lf 9371702673355143708688) (lf 135250937036836) (lf 113811198697611)) (node (lf 102266796671122) (lf 9297942731852075089960) (lf 102266796671122) (lf 102266796671122)) (node (lf 133605361377491) (lf 747686058225090572) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827377979483) (lf 7305658325498614562824) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 8855148807692109463576) (lf 1098968476817408036) (lf 1253401)) (node (lf 12685107371) (lf 9371756733043346669614) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 17248206870) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 9396092940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 78072708399118) (lf 2483200005)) (node (lf 57727112241189) (lf 6346391615862070296604) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007486189767) (lf 8043744288718243676218) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 891806195512819754) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3375485) (lf 1108019656671526932) (lf 11476787339)) (node (lf 34637770711055) (lf 6862972508620426952734) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534087) (lf 9372026973210245202010) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389599349) (lf 7453115184498247565320) (lf 8389599349) (lf 8389599349))) (node (node (lf 82209907356971112272592904) (lf 7896026197850478526480) (lf 111063962566726) (lf 82209907356971112272592904)) (node (lf 134702859460773) (lf 7600959370658021179432) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416787) (lf 10805690382) (lf 16443416787) (lf 16443416787)) (node (lf 9372081034554964132026) (lf 9002902895471056437256) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10478164982626875768844) (lf 9150341748868272947224) (lf 9076707904856236048426) (lf 10478164982626875768844)) (node (lf 8389107757) (lf 7822347324439237607470) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 1098966829831716886) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3490065) (lf 7453376395475658784780) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134610055) (lf 3227987) (lf 11140382740) (lf 10134610055)) (node (lf 828759099802157192) (lf 9297933718055750565916) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 57729259986953) (lf 9371873840927309676616) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1157536168196784198) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 6715299469142098378768) (lf 9224110709665224228886) (lf 95117487743115)) (node (lf 855780147877691534) (lf 8043618172535514284062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999913480378728590) (lf 141296371138568) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511255) (lf 639585921259388936) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1728659) (lf 8855364976076177129488) (lf 901224) (lf 1728659)) (node (lf 12819292311) (lf 8043744278822639026216) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415303) (lf 88520216395790) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243729007) (lf 639588114242846732) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 855771900802154638) (lf 9150368770466037219352) (lf 9224480031222948347974) (lf 855771900802154638)) (node (lf 4228309023) (lf 9371927869829187059758) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 13557309514) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 747675606019375118) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 909818389160312852) (lf 22541666230281)) (node (lf 129205167022219) (lf 9297996768450533867548) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410416455883) (lf 9372062994310682837068) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517069) (lf 1098989370558283850) (lf 16980517069) (lf 16980517069))) (node (node (lf 43432789811215) (lf 6641539514444890226704) (lf 82470754910230) (lf 43432789811215)) (node (lf 11879686313) (lf 9298140884738121613342) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 141296371875848) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363702) (lf 7748308125674411048968) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84023517546404981246148614) (lf 7379400274593406222360) (lf 9224119724561060380708) (lf 84023517546404981246148614)) (node (lf 8120639529) (lf 9297978762848117375020) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 108862456250388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056881) (lf 945832893064839180) (lf 1056881) (lf 1056881))) (node (node (lf 3020234789) (lf 9297978751853001097240) (lf 3020234789) (lf 3020234789)) (node (lf 499761) (lf 8855337975369133785142) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 765702107411333156) (lf 6375989279) (lf 6375989279)) (node (lf 3195179) (lf 90169483231246) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 9002758783581515202574) (lf 155655)) (node (lf 127005875314855) (lf 7896161310237346398232) (lf 127005875314855) (lf 127005875314855)) (node (lf 14228750536) (lf 8855337977568157040698) (lf 14228750536) (lf 14228750536)) (node (lf 2105567) (lf 1157536166049300518) (lf 2105567) (lf 2105567))) (node (node (lf 900812294652559497) (lf 3309943) (lf 1098989367538040852) (lf 900812294652559497)) (node (lf 12684992677) (lf 6862945487022662680606) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 9372026969911710318676) (lf 14832738507) (lf 14832738507)) (node (lf 140753663295664) (lf 141303753916526) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7600842263877932630150) (lf 6715398548333900709904) (lf 111061815083046) (lf 7600842263877932630150)) (node (lf 133053390700690) (lf 7822239234749645635624) (lf 133053390700690) (lf 133053390700690)) (node (lf 1089990970819895442) (lf 891801246301208588) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1702429936633724986) (lf 747672312316477448) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107210760) (lf 6346436649659320827928) (lf 765703203097755686) (lf 84628054252200188107210760)) (node (lf 138001528610987) (lf 9150404811357684154414) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 765700457405693974) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7305649320498383061004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 10066509844) (lf 2617319431)) (node (lf 97318121824421) (lf 7600770212876601507868) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007083520135) (lf 8855419042361449857082) (lf 127007083520135) (lf 127007083520135)) (node (lf 958569) (lf 945849391041364010) (lf 958569) (lf 958569))) (node (node (lf 1155085) (lf 3473789) (lf 91269531746326) (lf 1155085)) (node (lf 97318524510375) (lf 7895990176750040891422) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330887) (lf 9298276037806919712880) (lf 61029271330887) (lf 61029271330887)) (node (lf 136905641320629) (lf 9002641686692668473352) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 79724190736521) (lf 9297996761853464100880) (lf 134153707094086) (lf 79724190736521)) (node (lf 34638307581975) (lf 9150485872852442087464) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 747686058359308302) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619420) (lf 909801898902110216) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 120958896832669) (lf 7600833261072361553944) (lf 1098971775352242218) (lf 120958896832669)) (node (lf 12685107357) (lf 9150512897748741242926) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 1125988427595989014) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 9002902897670079692812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 14093533204) (lf 13355901063)) (node (lf 1342104577880981547) (lf 7527055294175667142684) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14564270279) (lf 9298122893429356281928) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605859799080) (lf 108862456578118) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 112711552835723) (lf 8043465042451602014224) (lf 9002776802378071228438) (lf 112711552835723)) (node (lf 3288719377) (lf 7600977379558972555294) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 738678858701897736) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923153974) (lf 747672307484491784) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 9371900831738748370960) (lf 16375513198) (lf 46731190542357)) (node (lf 16577388695) (lf 9371909852132142661672) (lf 16577388695) (lf 16577388695)) (node (lf 135804116164807) (lf 1107974028549603342) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186097745982) (lf 6124958620587021942796) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191210140627843072142) (lf 7379508360984463310872) (lf 111058057232458) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 9372080992216517935150) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1319016) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 78072305057806) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 891806189405683732) (lf 79790579942186610048679940)) (node (lf 1053944578930204810) (lf 9371864809538799108124) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129206375243915) (lf 8855401038958056620110) (lf 129206375243915) (lf 129206375243915)) (node (lf 138554573144268) (lf 1157562556744679498) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 43433863667727) (lf 7822131135164449013776) (lf 1125982378402889750) (lf 43433863667727)) (node (lf 16174686377) (lf 9372062969021915398174) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 1157560353292206088) (lf 14027399313) (lf 14027399313)) (node (lf 9372058511608756486326) (lf 9076473698983914684424) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171548823) (lf 6198817661073102192664) (lf 9002776810074652622884) (lf 118208171548823)) (node (lf 12416639129) (lf 8855364991469339918380) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 115459526115348) (lf 5973401625) (lf 5973401625)) (node (lf 2105585) (lf 1107962482066096140) (lf 2105585) (lf 2105585))) (node (node (lf 99517413531813) (lf 7896044216647034552344) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 7896134305132256542774) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 1157536165915082788) (lf 17114587355) (lf 17114587355)) (node (lf 3391789) (lf 111060204470286) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 765690008958222350) (lf 1204359)) (node (lf 127005338427527) (lf 9150548914451132366872) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 141298385092646) (lf 2105565) (lf 2105565))) (node (node (lf 5033271307) (lf 3449251) (lf 115456103563284) (lf 5033271307)) (node (lf 1433647) (lf 7895963155152276619294) (lf 1433647) (lf 1433647)) (node (lf 1810637) (lf 9371927891819419615318) (lf 1810637) (lf 1810637)) (node (lf 2007283) (lf 1157562559697469558) (lf 2007283) (lf 2007283))) (node (node (lf 1187857) (lf 7822203192758487072784) (lf 134151559610406) (lf 1187857)) (node (lf 11363716799950966136868) (lf 9297978760649094119464) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51132995624981) (lf 88520082128908) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067032763) (lf 765686710825992200) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972865490711134344) (lf 6862945483724127797272) (lf 945847188595556390) (lf 972865490711134344)) (node (lf 4094124085) (lf 8855274920576303972398) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 909815645481811990) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 7453232280287582666764) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 891795194289242132) (lf 4764852231)) (node (lf 101716168335497) (lf 6346436651858344083484) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575865450695) (lf 9150666026733141884986) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577781927) (lf 93469293789226) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 3383707) (lf 115458787917846) (lf 15944059559941)) (node (lf 96218744414351) (lf 7379517371482252951582) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 1319041) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 5534662808028219293704) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 7896107262643771342864) (lf 13556842570) (lf 7674638256168252850312)) (node (lf 11437512784544570728486) (lf 7822347321140702724136) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003847) (lf 891801246435426318) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025498824769596) (lf 945830695518486536) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 34636696838159) (lf 6862972505321892069400) (lf 909835983762571334) (lf 34636696838159)) (node (lf 16980091061) (lf 9150539919346505515054) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 11006910500) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 945832894944395276) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133315338247) (lf 3539285) (lf 16509747220) (lf 40133315338247)) (node (lf 102816082665643) (lf 8043564128240474112028) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270217) (lf 9371927884122838220872) (lf 14564270217) (lf 14564270217)) (node (lf 16846250187) (lf 1107994370789785670) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907479523466) (lf 6420169578360718196752) (lf 7748542320551616135190) (lf 774704907479523466)) (node (lf 7583703085) (lf 8855364983772758523934) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1157533965012746248) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 945830694041583624) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237015) (lf 9371927853336512643088) (lf 137455329034356) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9371927866530652176424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1318932) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118619838) (lf 639588119879991308) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 270361) (lf 7379517368183718068248) (lf 1098993765584797778) (lf 270361)) (node (lf 17114325179) (lf 9371909858729212428340) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 16375881844) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 6124994650483552600078) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3309935) (lf 93465870680084) (lf 84122371432583)) (node (lf 90671650296583557193433100) (lf 9371873816738053865500) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 981897982156300426) (lf 8855419053356566134862) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 138554572898476) (lf 1157559258746617938) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 87420906365067) (lf 9150296708473952649232) (lf 91270471270436) (lf 87420906365067)) (node (lf 16308953269) (lf 6715398561528040243240) (lf 16308953269) (lf 16308953269)) (node (lf 50033618214931) (lf 88520081440780) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950812216) (lf 115457848393736) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782210711) (lf 6715326495137909162008) (lf 9002902910864219226148) (lf 118209782210711)) (node (lf 16711622837) (lf 8855419034664868462636) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 10805428244) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 7305586270103599759372) (lf 3252619) (lf 3252619))) (node (node (lf 12080971941) (lf 7896107267041817853976) (lf 12080971941) (lf 12080971941)) (node (lf 1548473) (lf 9371900852629469298742) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 141298250874916) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 134149948997646) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1409359877) (lf 3260743) (lf 909805197034340366) (lf 1409359877)) (node (lf 1035927981128999046) (lf 9371927857734559154200) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468216364308684806) (lf 8855364999165921312826) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1777825) (lf 1157559255793827878) (lf 1777825) (lf 1777825))) (node (node (lf 9814001136676590682123) (lf 3219847) (lf 135247849914388) (lf 9814001136676590682123)) (node (lf 25841409253391) (lf 6420241643651337650206) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 9372062999808240975958) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 76974940848136) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 9297942718657935556624) (lf 11409358890) (lf 26939175854089)) (node (lf 12685058213) (lf 8855274917277769089064) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230484) (lf 1157562552583929868) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 138004481663163) (lf 7453376393276635529224) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 33537050976269) (lf 7822176175558769311768) (lf 9002902914162754109482) (lf 33537050976269)) (node (lf 4094074925) (lf 7896107279136445759534) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 88520753217558) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375377) (lf 7453250294686092181516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 82470754238484) (lf 9597689991)) (node (lf 828759099802173604) (lf 9371702679952213475356) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035945575865442438) (lf 9372062984415078187066) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584161865) (lf 1107978977626996778) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217707533) (lf 3539327) (lf 135249997512726) (lf 42334217707533)) (node (lf 855780697969082534) (lf 8855256897381701435422) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122609439662223) (lf 1157502079175065608) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117027414004367540) (lf 7305550239107557474312) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 5570207763) (lf 7600977371862391160848) (lf 14093713490) (lf 5570207763)) (node (lf 12416639127) (lf 9298086847040151207976) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 945844441963970574) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980598973) (lf 1098953083654619144) (lf 16980598973) (lf 16980598973))) (node (node (lf 10551960982613844549654) (lf 7822203197156533583896) (lf 108859033976902) (lf 10551960982613844549654)) (node (lf 1564735) (lf 9150548926545760272430) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 11409825834) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 1107962482066833420) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 909817289648668692) (lf 22541129293829)) (node (lf 129205167038635) (lf 9297978754052024352796) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486237360290627659) (lf 9372081006510169096264) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175161517) (lf 111061479784522) (lf 16175161517) (lf 16175161517))) (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 9076707893861119770646) (lf 918828892453732493)) (node (lf 11879702701) (lf 9371900839435329765406) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1157540562082611208) (lf 14027448525) (lf 14027448525)) (node (lf 135805995245751) (lf 1107960283042840584) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447000599) (lf 5829873772398985314328) (lf 7748380198661611896868) (lf 47832447000599)) (node (lf 3825655833) (lf 9372062974519473537064) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 141298250317844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105473) (lf 747674506507747340) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 7896026202248525037592) (lf 134148204118120) (lf 1319065)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 16778535034) (lf 6376087583) (lf 6376087583)) (node (lf 3260711) (lf 7748308128972945932302) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 945864778902454292) (lf 92919001391241)) (node (lf 11879686315) (lf 9371909845535072895004) (lf 11879686315) (lf 11879686315)) (node (lf 1679437) (lf 9150666037728258162766) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 10805428328) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431687) (lf 6420223621556246741008) (lf 115459727441956) (lf 113809185431687)) (node (lf 12550856851) (lf 7895990182247599030312) (lf 12550856851) (lf 12550856851)) (node (lf 120410953392339) (lf 10805673996) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812229816) (lf 7305649318299359805448) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7896026205551489900690) (lf 7600770210677578252312) (lf 9224281854147646013476) (lf 7896026205551489900690)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 135250735710228) (lf 16711885015) (lf 16711885015)) (node (lf 3326211) (lf 93467883945996) (lf 3326211) (lf 3326211))) (node (node (lf 10846928735012546469894) (lf 7600977376260437671960) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1515697) (lf 9371909859828724056118) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 1157560355171254308) (lf 778329) (lf 778329)) (node (lf 3424567) (lf 7305649321597894688782) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7453232281387094294542) (lf 90117)) (node (lf 100617059377319) (lf 9150512885654113337368) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 9372062982216054931510) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 891803996489564198) (lf 1827037) (lf 1827037))) (node (node (lf 900803498022609030) (lf 3228023) (lf 945866977925742612) (lf 900803498022609030)) (node (lf 11611234445) (lf 9372080982320913285148) (lf 11611234445) (lf 11611234445)) (node (lf 14832738507) (lf 9150548947436481200212) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323012656) (lf 141304022384744) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113811198828687) (lf 6420241635954756255760) (lf 137449960325156) (lf 113811198828687)) (node (lf 133053390700724) (lf 9371729708147047514152) (lf 133053390700724) (lf 133053390700724)) (node (lf 1089990970954121427) (lf 1157516373094875148) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979451) (lf 7453232278088559411208) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 9150296712871999160344) (lf 9224480012531250675748) (lf 13745439023113)) (node (lf 16845873339) (lf 7600878309163263246382) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 738678859641421846) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 134149814779916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1107963581578412046) (lf 1105927)) (node (lf 26940786663433) (lf 6420178592157042720796) (lf 26940786663433) (lf 26940786663433)) (node (lf 113812943986823) (lf 8855401027962940342330) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 1157533967294447658) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3391869) (lf 1126034055449444372) (lf 13624270987)) (node (lf 61026049777679) (lf 7379481342685233922078) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 9298276025712291807322) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 7748263089678137262088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 9150404794865009737744) (lf 115462009143366) (lf 82209907429036952849072140)) (node (lf 1098981675520925860) (lf 7822320299542938452008) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 17248141326) (lf 16443449557) (lf 16443449557)) (node (lf 9298289549712696230074) (lf 9076689871766028861448) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164998020239958036) (lf 9297915701458217795608) (lf 945849387216158762) (lf 10478164998020239958036)) (node (lf 8389107741) (lf 7896134300734210031662) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 1157559254720086038) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3522833) (lf 7748524300655548481548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 11408850964) (lf 11208351879)) (node (lf 1400875) (lf 9371720694350722990108) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095304) (lf 8043744296414825070664) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528037642281) (lf 945864784204152902) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112709673787531) (lf 7600743184681767469072) (lf 7453250300183650320406) (lf 112709673787531)) (node (lf 1450033) (lf 9297996769550045495326) (lf 1450033) (lf 1450033)) (node (lf 999913480378695822) (lf 725162012505718792) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511223) (lf 675614712372822024) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15944596496403) (lf 9150512881256066826256) (lf 16375513192) (lf 15944596496403)) (node (lf 16577454263) (lf 8855401018067335692328) (lf 16577454263) (lf 16577454263)) (node (lf 119311441649815) (lf 141296774529038) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243663455) (lf 5534662810227242549260) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 999887088878010510) (lf 9297942723055982067736) (lf 945866979402203210) (lf 999887088878010510)) (node (lf 8523341879) (lf 9150666020136072118318) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 17248632906) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 765690004797292558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 945847186716147732) (lf 40133852274697)) (node (lf 837765199746654346) (lf 9371783744745506291740) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113813212455051) (lf 9372081008709192351820) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980517037) (lf 1157559258209747018) (lf 16980517037) (lf 16980517037))) (node (node (lf 43433863553039) (lf 7379409277394614468624) (lf 1107967979624923158) (lf 43433863553039)) (node (lf 11879686289) (lf 9371927861033094037534) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1098966828892192776) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968232630) (lf 675614717875765256) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100615582834835) (lf 7600761203478323494936) (lf 7305676355290286866468) (lf 100615582834835)) (node (lf 8120639513) (lf 8043618180232095678508) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 141300532297748) (lf 1777753) (lf 1777753)) (node (lf 2105599) (lf 76972793430028) (lf 2105599) (lf 2105599))) (node (node (lf 2751766533) (lf 9371765728147973521432) (lf 2751766533) (lf 2751766533)) (node (lf 466993) (lf 9150485880549023481910) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 1157518573728776228) (lf 8523603999) (lf 8523603999)) (node (lf 3244331) (lf 91268994875406) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 9224119712466432475150) (lf 155659)) (node (lf 127004935774343) (lf 9371900836136794882072) (lf 127004935774343) (lf 127004935774343)) (node (lf 1671368) (lf 9150485882748046737466) (lf 1671368) (lf 1671368)) (node (lf 1826977) (lf 945847192018108454) (lf 1826977) (lf 1826977))) (node (node (lf 1138699) (lf 3342711) (lf 1107996566926999572) (lf 1138699)) (node (lf 11611185293) (lf 7379454321087469649950) (lf 11611185293) (lf 11611185293)) (node (lf 13758980237) (lf 9372081013107238862932) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 141304022384750) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842271574581174410) (lf 7379481334988652527632) (lf 115459861659686) (lf 7600842271574581174410)) (node (lf 1482805) (lf 7896026211044618059816) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113170) (lf 909815644810723340) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204713140411) (lf 7305676339897124077576) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054252200188107194376) (lf 6420223625954293252120) (lf 891803992664358950) (lf 84628054252200188107194376)) (node (lf 16845856939) (lf 9371765740242601426990) (lf 16845856939) (lf 16845856939)) (node (lf 67626206978131) (lf 1157518572789252118) (lf 67626206978131) (lf 67626206978131)) (node (lf 3211529) (lf 7453223273088327909388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 738672804676943892) (lf 4764803079)) (node (lf 101716168335525) (lf 7895918118056491204636) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023109831) (lf 9150566947541339553850) (lf 127008023109831) (lf 127008023109831)) (node (lf 860197) (lf 1157540564364312618) (lf 860197) (lf 860197))) (node (node (lf 15944059559947) (lf 3506557) (lf 93468555034646) (lf 15944059559947)) (node (lf 97318524510351) (lf 8043564129339985739806) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197523471) (lf 9372063014101892137072) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 9076428662987640897544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697059465) (lf 9371783738148436525072) (lf 135253218738246) (lf 114908697059465)) (node (lf 65425170161687) (lf 9298059825442386935848) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106587159) (lf 1157516373229092878) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227619388) (lf 9002920909869565952008) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 990895282853224588) (lf 7895981166252251250712) (lf 1125993373519118378) (lf 990895282853224588)) (node (lf 16980091067) (lf 9298086850338686091310) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 1157562553255018518) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7748542315054057996300) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 851988) (lf 13356032135)) (node (lf 1342097980676988938) (lf 7600842270470639566876) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 13490512009) (lf 9371909869724328706120) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 141300532625478) (lf 2056427) (lf 2056427))) (node (node (lf 95118293082253) (lf 9371630615761105649680) (lf 7453376400973216923670) (lf 95118293082253)) (node (lf 7583703087) (lf 7822347315643144585246) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 747686057956655112) (lf 7583965263) (lf 7583965263)) (node (lf 1684412239320891446) (lf 765686706262409224) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801187861) (lf 8855401004873196158992) (lf 16509747310) (lf 46732801187861)) (node (lf 105015642742935) (lf 8855419032465845207080) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1157560353694859278) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711701987074490430) (lf 6272532573176966791180) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1318945) (lf 7600869289869380583448) (lf 1098989367538286666) (lf 1318945)) (node (lf 12819325111) (lf 9371864822732938641460) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 2105448) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 78072707710990) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 909820588183601172) (lf 79791760533807327459983364)) (node (lf 1053944579064422538) (lf 7896134290838605381660) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314800843) (lf 9150548944137946316878) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573144236) (lf 115459526295634) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 81604190059559036492267526) (lf 7895918111459421437968) (lf 9076897045045469675542) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 9372080983420424912926) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 1157562552315494408) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 90169080578056) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879239) (lf 6346391613663047041048) (lf 9224137738959569895460) (lf 118207768879239)) (node (lf 16711622839) (lf 9371873825534146887724) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 141301337702420) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 1125976880844013580) (lf 3195139) (lf 3195139))) (node (node (lf 98967590600869) (lf 8043618169236979400728) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 9298086854736732602422) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 1157540563961659428) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 115458251046926) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 9002776797980024717326) (lf 1204363)) (node (lf 819750800968704134) (lf 9298122867041077215256) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 47834058006599) (lf 9371864826031473524794) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 91270270533670) (lf 1810593) (lf 1810593))) (node (node (lf 2885804043) (lf 3473785) (lf 1098993765584617492) (lf 2885804043)) (node (lf 61026184060971) (lf 9150341752166807830558) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832738445) (lf 9150666042126304673878) (lf 14832738445) (lf 14832738445)) (node (lf 16846348531) (lf 5239505895649074839560) (lf 16846348531) (lf 16846348531))) (node (node (lf 9346855575561) (lf 7895990169053459496976) (lf 108863060230186) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 9371765736944066543656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 141296640262156) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204578791643) (lf 9002776794681489833992) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 972878685320454294) (lf 7379454317788934766616) (lf 91266847932454) (lf 972878685320454294)) (node (lf 4094124077) (lf 9297996778346138517550) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 1157536164975558678) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293453) (lf 747674510937079820) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3342667) (lf 909809593067159572) (lf 2617434119)) (node (lf 97318121808009) (lf 7379454319987958022172) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350214) (lf 9298239979323086733370) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15503777959) (lf 141298653577258) (lf 15503777959) (lf 15503777959))) (node (node (lf 42332338626565) (lf 3408255) (lf 10067181590) (lf 42332338626565)) (node (lf 105015105904783) (lf 7600878300367170224158) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 93469293944874) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664330421) (lf 6051171642093026263048) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 8855337954478412857360) (lf 13556891722) (lf 7674638256168252833928)) (node (lf 11437512784544570728470) (lf 7896134297435675148328) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 47834326425623) (lf 1157533965415399438) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599029) (lf 945830695921139720) (lf 16980599029) (lf 16980599029))) (node (node (lf 52228882882575) (lf 7379481339386699038744) (lf 9076707920249398837318) (lf 52228882882575)) (node (lf 12684992669) (lf 9298113871936450363438) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 17248321572) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 9076743917160580661260) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 16778215444) (lf 40133852209159)) (node (lf 96218878664843) (lf 9297942725255005323292) (lf 96218878664843) (lf 96218878664843)) (node (lf 972891882211819656) (lf 9298239987019668127816) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846250155) (lf 1157560357452955718) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095555379338) (lf 7379400270195359711248) (lf 909809595080851478) (lf 918820095555379338)) (node (lf 3288670225) (lf 9150512888952648220702) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 909815644542287880) (lf 7583965257) (lf 7583965257)) (node (lf 136905775440087) (lf 74773770174472) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 17044108140563) (lf 9372026932528314974224) (lf 137455463252086) (lf 17044108140563)) (node (lf 1515577) (lf 9150666016837537234984) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 1056788) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099733975230) (lf 675616911396077580) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270353) (lf 7527091320773662916632) (lf 1108000964973756498) (lf 270353)) (node (lf 12819292335) (lf 8855419039062914973748) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 17248977012) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 6272568603073497448462) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454791) (lf 3342703) (lf 1098971775351734292) (lf 92918464454791)) (node (lf 11068316686594672508964) (lf 7896161312436369653788) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1053955576194228362) (lf 9150566958536455831630) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69826572574799) (lf 1108000967859552338) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96216999387275) (lf 9297870661063897497616) (lf 93469494558756) (lf 96216999387275)) (node (lf 12550840467) (lf 7379481348182792060968) (lf 12550840467) (lf 12550840467)) (node (lf 1522263958689046546) (lf 141296639574028) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 113643749955258445145505848) (lf 9127657480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782145159) (lf 6862900447727854010392) (lf 7748542328248197529636) (lf 118209782145159)) (node (lf 12416524441) (lf 9298140892434703007788) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 17247879188) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 675616917301673996) (lf 3260675) (lf 3260675))) (node (node (lf 12081004709) (lf 9150485864056349065240) (lf 12081004709) (lf 12081004709)) (node (lf 1548465) (lf 8043744286519220420662) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 90170758905892) (lf 17114587343) (lf 17114587343)) (node (lf 3522863) (lf 135249460641806) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 2483101701) (lf 3293511) (lf 9224281842053018107918) (lf 2483101701)) (node (lf 1035927981531652230) (lf 9372026936926361485336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468220762355195910) (lf 9298086856935755857978) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105553) (lf 1107976778603741222) (lf 2105553) (lf 2105553))) (node (node (lf 9597722763) (lf 3244411) (lf 137447141605396) (lf 9597722763)) (node (lf 61026049810471) (lf 9297933719155262193694) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806791) (lf 9372081014206750490710) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056435) (lf 6051162634893771505672) (lf 2056435) (lf 2056435))) (node (node (lf 44531361898505) (lf 9371729694952907980816) (lf 11409408042) (lf 44531361898505)) (node (lf 16443220149) (lf 9150422822457658785832) (lf 16443220149) (lf 16443220149)) (node (lf 14564368595) (lf 88520215658510) (lf 14564368595) (lf 14564368595)) (node (lf 9372081034555501134042) (lf 7748524298456525225992) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 51129237020685) (lf 7895963151853741735960) (lf 7748542331546732412970) (lf 51129237020685)) (node (lf 4094074909) (lf 8855337970971087274030) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 141297311350806) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408145) (lf 7748398199865981878284) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 1098960780235292692) (lf 10134560903)) (node (lf 792726454291169416) (lf 6420241642551826022428) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 7584161833) (lf 1157560355573907498) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143932933) (lf 5829855753602429288464) (lf 137449020801046) (lf 42333143932933)) (node (lf 792729753094504590) (lf 9150404802561591132190) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 999913480378728646) (lf 725157614459142152) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135041812513849524) (lf 7453124191697502322696) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5570224147) (lf 7822347307946563190800) (lf 14093762642) (lf 5570224147)) (node (lf 16577405111) (lf 9371873823335123632168) (lf 16577405111) (lf 16577405111)) (node (lf 103367511432038939215052822) (lf 1157540562485264398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549821) (lf 1107960283043577864) (lf 16980549821) (lf 16980549821))) (node (node (lf 10551960982613844549646) (lf 7895990173451506008088) (lf 1098987168515031110) (lf 10551960982613844549646)) (node (lf 4228341815) (lf 9298122879135705120814) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 17248370730) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 675618010907705358) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 90166933094420) (lf 40133315338245)) (node (lf 129204227498123) (lf 9371765730346996776988) (lf 129204227498123) (lf 129204227498123)) (node (lf 1486230763086635018) (lf 8043708269816829296716) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16980467917) (lf 141300801011786) (lf 16980467917) (lf 16980467917))) (node (node (lf 1171471) (lf 9371648630159615164432) (lf 945838392099880982) (lf 1171471)) (node (lf 11879702697) (lf 8855401012569777553438) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 88519813693448) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323383) (lf 1125974681820758024) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836371475) (lf 6198808653873847435288) (lf 747687705076613156) (lf 47830836371475)) (node (lf 8120639543) (lf 9372080988917983051816) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 91270269943828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056895) (lf 765688905285664780) (lf 1056895) (lf 1056895))) (node (node (lf 1319057) (lf 8043600154838469885976) (lf 137447141654632) (lf 1319057)) (node (lf 17114325167) (lf 8043618185729653817398) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 17249026170) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 675618016410648590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 108858631045140) (lf 110511187435657)) (node (lf 103915460059301) (lf 8855419025868775440412) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495245659191222346) (lf 9298239990318203011150) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1648386740367253550) (lf 17247879272) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113810124972175) (lf 7895963147455695224848) (lf 11006705700) (lf 113810124972175)) (node (lf 16308986039) (lf 8043564134837543878696) (lf 16308986039) (lf 16308986039)) (node (lf 118211795902611) (lf 17248124940) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315055288) (lf 7453223270889304653832) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7896026202252887867526) (lf 7822131139562495524888) (lf 945846089083928612) (lf 7896026202252887867526)) (node (lf 67624059232299) (lf 9372080991117006307372) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384921) (lf 141303753916436) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 7822347312344609701912) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 9298140897932261146678) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 1125990077601628196) (lf 761945) (lf 761945)) (node (lf 3473719) (lf 7748371179367729233934) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7748380186566983991310) (lf 155653)) (node (lf 96218610196615) (lf 9298086838244058185752) (lf 96218610196615) (lf 96218610196615)) (node (lf 9445588753034933305504) (lf 9372080996614564446262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 1157533967026012198) (lf 1827033) (lf 1827033))) (node (node (lf 900812294115631238) (lf 3252619) (lf 111057654333460) (lf 900812294115631238)) (node (lf 11879686309) (lf 6346436652957855711262) (lf 11879686309) (lf 11879686309)) (node (lf 1679563) (lf 9298122900026426048596) (lf 1679563) (lf 1679563)) (node (lf 111225898279995991730552880) (lf 141303619682414) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6420178585566483398790) (lf 7600833256674315042832) (lf 93469628776486) (lf 6420178585566483398790)) (node (lf 133053122248850) (lf 7379508369780556333096) (lf 133053122248850) (lf 133053122248850)) (node (lf 981902380739747986) (lf 765700456734605324) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727731871803) (lf 7748380183268449107976) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31337759285257) (lf 9297870665461944008728) (lf 7305676356389798494246) (lf 31337759285257)) (node (lf 12819325099) (lf 7822239238048180518958) (lf 12819325099) (lf 12819325099)) (node (lf 14564270233) (lf 747686058896179222) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 135249326424076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 1125977980356329486) (lf 1006706695)) (node (lf 57727112241161) (lf 6715326497336932417564) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 9298122885732774887482) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 909820594022334506) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3416479) (lf 1126035154961088532) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 7600842271570151194654) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 43435743043599) (lf 9372063002007264231514) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 630578721601978376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 9297978747454954586128) (lf 13288407110) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 7896107275837910876200) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 738678859104550926) (lf 16443482325) (lf 16443482325)) (node (lf 9372076526007534436538) (lf 9224263824355973709832) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10478164998020239958028) (lf 9371702677753190219800) (lf 9002956957358282653738) (lf 10478164998020239958028)) (node (lf 12685107381) (lf 8043708253324154880046) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 1107974029086474262) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178773) (lf 891789699013197836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 13288128532) (lf 13355835527)) (node (lf 32438747504683) (lf 6715398554930970476572) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532535098593320968) (lf 8855401035659521736776) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129453998121) (lf 1157540566243360838) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049483) (lf 7822104113566684741648) (lf 7748398205363540017174) (lf 95118293049483)) (node (lf 3288719405) (lf 9371783745845017919518) (lf 3288719405) (lf 3288719405)) (node (lf 999912930287337614) (lf 10805641224) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440148023) (lf 9126969352) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15944596496389) (lf 9371873810140984098832) (lf 16509747304) (lf 15944596496389)) (node (lf 12282290327) (lf 9150548923247225389096) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631495) (lf 1098966829294845966) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243663423) (lf 78074720927756) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 999903581619609750) (lf 9371729699350954491928) (lf 945866979804856394) (lf 999903581619609750)) (node (lf 4228243487) (lf 9372026949020989390894) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 14094180434) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 909805195020632078) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 91266444738580) (lf 40134926016521)) (node (lf 1053944579064430763) (lf 7527172387765978988572) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314784459) (lf 7896161339924160348238) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174915757) (lf 1107996569813041226) (lf 16174915757) (lf 16174915757))) (node (node (lf 43432789794827) (lf 7526983229984559317008) (lf 1125982378402840598) (lf 43432789794827)) (node (lf 16174686381) (lf 9298239963929923944478) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 1157559253780561928) (lf 14027432081) (lf 14027432081)) (node (lf 9150697582724241866934) (lf 675614718278418440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118207768879251) (lf 7895909108658213191704) (lf 7748398213060121411620) (lf 118207768879251)) (node (lf 12416639157) (lf 9371783753541599313964) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 111061479538708) (lf 5973401685) (lf 5973401685)) (node (lf 2105597) (lf 76973196083212) (lf 2105597) (lf 2105597))) (node (node (lf 3020201989) (lf 7379535382582227583000) (lf 3020201989) (lf 3020201989)) (node (lf 96718788214909369626001440) (lf 9371846809433940754486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 1157533966891794468) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 93468018163726) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1161938600137375748) (lf 3506497) (lf 7453250295785603809294) (lf 1161938600137375748)) (node (lf 100617059360903) (lf 8043744270026546003992) (lf 100617059360903) (lf 100617059360903)) (node (lf 1736904) (lf 9298059835337991585850) (lf 1736904) (lf 1736904)) (node (lf 1810649) (lf 1157540564095877158) (lf 1810649) (lf 1810649))) (node (node (lf 1006739467) (lf 3408249) (lf 1126010965704917012) (lf 1006739467)) (node (lf 12684992653) (lf 7600815249972386922526) (lf 12684992653) (lf 12684992653)) (node (lf 1712333) (lf 9150566962934502342742) (lf 1712333) (lf 1712333)) (node (lf 16846332147) (lf 1157560360539963508) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842271574581174406) (lf 7527055287578597376016) (lf 11140923430) (lf 7600842271574581174406)) (node (lf 64324987297813) (lf 8855256902879259574312) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1157536164304470028) (lf 1744981) (lf 1744981)) (node (lf 139105067229371) (lf 7453250292487068925960) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 119307280507017) (lf 6641584554839210524696) (lf 9002902911963730853926) (lf 119307280507017)) (node (lf 1126004373065261226) (lf 7600896323561772761134) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626341195859) (lf 891801246972297238) (lf 67626341195859) (lf 67626341195859)) (node (lf 3326217) (lf 738667312084975628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3244363) (lf 747680004065902612) (lf 1543626759)) (node (lf 92919941079177) (lf 9297870667660967264284) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007486173319) (lf 9298140900131284402234) (lf 127007486173319) (lf 127007486173319)) (node (lf 958501) (lf 93469293740074) (lf 958501) (lf 958501))) (node (node (lf 42332338626571) (lf 3539325) (lf 108861718052886) (lf 42332338626571)) (node (lf 97318524477583) (lf 8855220868584682405918) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 9372081028500401651824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028053) (lf 9224002615577585745928) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 7527172381168909221904) (lf 137452242026566) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 9371846801737359360040) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907539) (lf 765700456868823054) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672658288700) (lf 9076707886164538376200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224588) (lf 6641611576436974796824) (lf 7748542346939895201862) (lf 990895282853224588)) (node (lf 12685058221) (lf 9371873826633658515502) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 11006148641) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 909804097522712588) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 901140) (lf 7305658333200028598407)) (node (lf 1342104577746755594) (lf 7822203199355556839452) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 119310502125705) (lf 8855419050058031251528) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925323) (lf 1098987171535028294) (lf 1925323) (lf 1925323))) (node (node (lf 112711552868493) (lf 5829873768000938803216) (lf 7748524306153106620438) (lf 112711552868493)) (node (lf 3288703017) (lf 7896134291938117009438) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 765700456466169864) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 891787497707831304) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 83418980732527781374738436) (lf 9298122862643030704144) (lf 16778215534) (lf 83418980732527781374738436)) (node (lf 135802505322663) (lf 9150566937645734903848) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1157562552718147598) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578889951) (lf 7453124193896525578252) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270367) (lf 7896017195049270280216) (lf 1098989367538335818) (lf 270367)) (node (lf 12819325103) (lf 8855364995867386429492) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1319022) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 1098956382188765198) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 945849385739436052) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8043708243428550230044) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 9298122896727891165262) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957100478636) (lf 141301337882706) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 81605370723237347941498886) (lf 8043492064049366286352) (lf 9224470997635414523926) (lf 81605370723237347941498886)) (node (lf 12550856885) (lf 6420241649148895789096) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 725157614727577612) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 93467615510536) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782161559) (lf 6420178589958019465240) (lf 7748524313849688014884) (lf 118209782161559)) (node (lf 12416622761) (lf 7896161321232462676012) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 10805379092) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 82472767504396) (lf 3219847) (lf 3219847))) (node (node (lf 98967590600869) (lf 9297996766251510611992) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564833) (lf 9371873831031705026614) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 90170758856740) (lf 14967038159) (lf 14967038159)) (node (lf 3457325) (lf 9530310670) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 9799024774) (lf 3211591) (lf 891790798524825614) (lf 9799024774)) (node (lf 1035927981531660455) (lf 9371909843336049639448) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 7896134307331279798330) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 141298385141798) (lf 1777873) (lf 1777873))) (node (node (lf 5033287691) (lf 3506553) (lf 1108000964973576212) (lf 5033287691)) (node (lf 61026184060967) (lf 9297915704756752678942) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679501) (lf 9372026971011221946454) (lf 1679501) (lf 1679501)) (node (lf 16577880275) (lf 630578715964833800) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 8043564121643404345360) (lf 111062083518506) (lf 26939175854093)) (node (lf 12416622757) (lf 7379535391378320605224) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731860) (lf 88520082178060) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204578791611) (lf 9076563770976462258184) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7969822190145161576584) (lf 7527028270378879615000) (lf 1098969576328986662) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 9371783754641110941742) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 945844442500841494) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 9002758782482003574796) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 945838390622994452) (lf 4764917767)) (node (lf 101716168319113) (lf 7600815248872875294748) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035941177416278150) (lf 9372026955618059157562) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135255433986214) (lf 1098971778372239402) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 24740957921293) (lf 3441023) (lf 10067230742) (lf 24740957921293)) (node (lf 105015105872015) (lf 7822239229252087496734) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 17247830049) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863572) (lf 6124958618387998687240) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1204243) (lf 9298059812248247402512) (lf 134153975529546) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 8855364989270316662824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 909815644944941070) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245757) (lf 9076743914961557405704) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551816850933027094542) (lf 7527055291976643887128) (lf 945864780781600838) (lf 10551816850933027094542)) (node (lf 16980091053) (lf 9371900848231422787630) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 11141390374) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 9224317869750525509644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134925950983) (lf 3424599) (lf 747687700647411732) (lf 40134925950983)) (node (lf 129204361732267) (lf 9371729701549977747484) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1157562556476244038) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 7600761199080276983824) (lf 909809595483504662) (lf 918828891648401546)) (node (lf 7583703081) (lf 9371873817837565493278) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1157536164036034568) (lf 5436416017) (lf 5436416017)) (node (lf 136905775440055) (lf 74774172827656) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 30238650343447) (lf 9372062961325334003728) (lf 7305658340891777351716) (lf 30238650343447)) (node (lf 3825655861) (lf 9298239969427482083368) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 2105364) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118423230) (lf 9395404812) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319071) (lf 7600878297068635340824) (lf 1126015363751673938) (lf 1319071)) (node (lf 12819292319) (lf 9371927873127721943092) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 16510099574) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 7305586271203111387150) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 1125993373518610452) (lf 110510650499207)) (node (lf 11068316686594672459788) (lf 9371900838335818137628) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1053962173263995018) (lf 9298140911126400680014) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826572574767) (lf 1157560358258262098) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113809185431691) (lf 9371657637358869921808) (lf 108862657576996) (lf 113809185431691)) (node (lf 16308986037) (lf 7600842277067709333544) (lf 16308986037) (lf 16308986037)) (node (lf 1522266157712302098) (lf 725162012774154252) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 113643749955257345633878072) (lf 134149546344456) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6715326495144419672198) (lf 7379409281792660979736) (lf 909817291662245924) (lf 6715326495144419672198)) (node (lf 16711622825) (lf 9371927868729675431980) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 134151224066068) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 90169349013516) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 9298059816646293913624) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 8855401025763917086774) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 141298250924068) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 137448483930126) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1409392645) (lf 3342663) (lf 945833994053369870) (lf 1409392645)) (node (lf 1384489) (lf 9372062965723380514840) (lf 1384489) (lf 1384489)) (node (lf 1468220762757849094) (lf 9371873833230728282170) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1712289) (lf 1157560355305472038) (lf 1712289) (lf 1712289))) (node (node (lf 11476770955) (lf 3309947) (lf 134148204118036) (lf 11476770955)) (node (lf 61027123585067) (lf 9371720695450234617886) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523106831) (lf 9150666044325327929434) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990867) (lf 6272523563778688778248) (lf 1990867) (lf 1990867))) (node (node (lf 44531361882121) (lf 8043591143241168617488) (lf 134151828045866) (lf 44531361882121)) (node (lf 16443154597) (lf 9297996775047603634216) (lf 16443154597) (lf 16443154597)) (node (lf 14832804051) (lf 141296773791758) (lf 14832804051) (lf 14832804051)) (node (lf 9372081034555501134010) (lf 891787499989942280) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 51131384569877) (lf 8043537104443686584344) (lf 909820590197129258) (lf 51131384569877)) (node (lf 8389107765) (lf 9150485876150976970798) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 88520753266710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 9002776796880513089548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 1107967979624251412) (lf 11208302727)) (node (lf 828755251310133384) (lf 6862963500321660567580) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 8855365006862502707272) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 1157562554597195818) (lf 8121032777) (lf 8121032777))) (node (node (lf 42334217805837) (lf 6198790635077291409424) (lf 7305649325995941199894) (lf 42334217805837)) (node (lf 855780697969082510) (lf 9297978755151535980574) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8191291231262545068174) (lf 1157503178686709768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982617780) (lf 7748272096877392019464) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1237139) (lf 7896134284241535614992) (lf 134154512400466) (lf 1237139)) (node (lf 135802102669479) (lf 7896161319033439420456) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 88520216346638) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345000124) (lf 1125974681821495304) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550765582) (lf 8043564126041450856472) (lf 1098987168515080262) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 9371909855430677545006) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 13288874054) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 9529622542) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 90167335747604) (lf 22541666164741)) (node (lf 102816082649227) (lf 7527109337371195686940) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486237360156401674) (lf 9371927886321861476428) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16980467885) (lf 111061479833674) (lf 16980467885) (lf 16980467885))) (node (node (lf 17043571204107) (lf 6198817656675055681552) (lf 945838392502534166) (lf 17043571204107)) (node (lf 11879702673) (lf 9298122870339612098590) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 141296371826696) (lf 16174948559) (lf 16174948559)) (node (lf 135805189939383) (lf 7305586267904576503816) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 6420169582758764707864) (lf 747687705479266340) (lf 47832447049751)) (node (lf 8120639541) (lf 6862972516317008347180) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 141298384551956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056893) (lf 891789696731086860) (lf 1056893) (lf 1056893))) (node (node (lf 1351717) (lf 8855256894083166552088) (lf 1126034055449444462) (lf 1351717)) (node (lf 17114325151) (lf 9297996782744185028662) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 747687708901818404) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 675618016813301774) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 108859033698324) (lf 110512261177481)) (node (lf 95119232770189) (lf 9371927859933582409756) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495245659191222284) (lf 9372026966613175435342) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1648379043718479918) (lf 141303619682408) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 96217938911371) (lf 8043537100045640073232) (lf 11006754852) (lf 96217938911371)) (node (lf 16308953235) (lf 8855220874082240544808) (lf 16308953235) (lf 16308953235)) (node (lf 133605361361107) (lf 738678858970333196) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153058410180837560) (lf 7748371176069194350600) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7896026205551489900678) (lf 7895918115857467949080) (lf 90167336304676) (lf 7896026205551489900678)) (node (lf 67624193450027) (lf 7600869301964008489006) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368585) (lf 141304022384660) (lf 14564368585) (lf 14564368585)) (node (lf 3416479) (lf 111060070252556) (lf 3416479) (lf 3416479))) (node (node (lf 1324083581899038726) (lf 7896134288639582126104) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 2105529) (lf 9371927874227233570870) (lf 2105529) (lf 2105529)) (node (lf 1056861) (lf 1157562554194542628) (lf 1056861) (lf 1056861)) (node (lf 3506487) (lf 9002749776382260445198) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 747675610448707598) (lf 90119)) (node (lf 127005338443943) (lf 9371873814539030609944) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295867593) (lf 8043681238323460374586) (lf 14295867593) (lf 14295867593)) (node (lf 1827025) (lf 909818394999078950) (lf 1827025) (lf 1827025))) (node (node (lf 900812294652502150) (lf 3277175) (lf 111058056986644) (lf 900812294652502150)) (node (lf 11879686285) (lf 6715371534432717832222) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 9371909876321398472788) (lf 13758980237) (lf 13758980237)) (node (lf 13577380161131920359472) (lf 135250735710318) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7600770206283894702214) (lf 9371720687753653223440) (lf 108862791794726) (lf 7600770206283894702214)) (node (lf 133053390684306) (lf 7379517376979811090472) (lf 133053390684306) (lf 133053390684306)) (node (lf 1089988771796639890) (lf 1157518572118163468) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827243499579) (lf 747672311913824264) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210772) (lf 9371657641756916432920) (lf 7748398214159633039398) (lf 84628054252200188107210772)) (node (lf 16845889723) (lf 7896026214343152943150) (lf 16845889723) (lf 16845889723)) (node (lf 16711884953) (lf 1157516373765963798) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 137448349712396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3539273) (lf 1098956382189502478) (lf 1543577607)) (node (lf 57727112224777) (lf 7526983236581629083676) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 9371909862027747311674) (lf 118210990497927) (lf 118210990497927)) (node (lf 16242262246) (lf 1157536166317735978) (lf 16242262246) (lf 16242262246))) (node (node (lf 909820592747806859) (lf 3441021) (lf 90170020102166) (lf 909820592747806859)) (node (lf 91277957943850287122137102) (lf 7822203200455068467230) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 9372081016405773746266) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 630578722004631560) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 8043618164838932889616) (lf 13288456262) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 8855337967672552390696) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 1157515273717448718) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732084797) (lf 7748542312855034740744) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736230924) (lf 6420241640352802766872) (lf 93465871188010) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 8855364992568851546158) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 1157560354231730198) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277077) (lf 891789699415851020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 13556596756) (lf 11208417415)) (node (lf 10994520702001000833034) (lf 6862972507520915324956) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027399367) (lf 9150548940839411433544) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 141300532576326) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093899) (lf 7895891089861657165840) (lf 765694407004733462) (lf 112710479093899)) (node (lf 3288719401) (lf 7600959365160463040542) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 17248092168) (lf 5436465229) (lf 5436465229)) (node (lf 69826975031351) (lf 738665108095533064) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 8043735258429244735504) (lf 16778215528) (lf 29139004497941)) (node (lf 16577388711) (lf 9298122875837170237480) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068499) (lf 1157559254183215118) (lf 135804653068499) (lf 135804653068499)) (node (lf 115457138711704186634616894) (lf 6051171644292049518604) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609742) (lf 6715425574329711493144) (lf 9002956974950468698186) (lf 999903581619609742)) (node (lf 8523341871) (lf 9372062977818008420398) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 17248698450) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 945833992576466958) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 91266847391764) (lf 40134926082057)) (node (lf 1053937981860438154) (lf 9371846795140289593372) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410282221707) (lf 8043744299713359953998) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980222125) (lf 1157560357721391178) (lf 16980222125) (lf 16980222125))) (node (node (lf 43433863536651) (lf 7600770206279531741200) (lf 1098960780236013590) (lf 43433863536651)) (node (lf 11879653521) (lf 9372026940224896368670) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 1107974028146950152) (lf 16174948553) (lf 16174948553)) (node (lf 9372063017957162926262) (lf 9002686722688942260232) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100615985504407) (lf 9371648634557661675544) (lf 765702103586127908) (lf 100615985504407)) (node (lf 12416639145) (lf 8043708252224643252268) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 141300800765972) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 1098955282677137420) (lf 2105593) (lf 2105593))) (node (node (lf 10773132750418941878276) (lf 7600896311467144855576) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564861) (lf 7822347328837284118582) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 909817295487451172) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 108861181181966) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 7748398200965493506062) (lf 1138823)) (node (lf 127005875364007) (lf 8855401009271242670104) (lf 127005875364007) (lf 127005875364007)) (node (lf 1736908) (lf 9371846811632964010042) (lf 1736908) (lf 1736908)) (node (lf 1810641) (lf 91270270484518) (lf 1810641) (lf 1810641))) (node (node (lf 2885787659) (lf 3424633) (lf 115455700910100) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 7822176178857304195102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432077) (lf 9298140915524447191126) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 1157562559563251828) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842271574514024582) (lf 7600842263873569800208) (lf 11140972582) (lf 7600842271574514024582)) (node (lf 11363464596172608667668) (lf 9150404808059149271080) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48933972369429) (lf 1157540562351046668) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067163867) (lf 7748398197666958622728) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 828750302635278472) (lf 6715371531134182948888) (lf 945847188192903206) (lf 828750302635278472)) (node (lf 1548349) (lf 8043618181331607306286) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 1157533965952270358) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391755) (lf 9224110704167666089996) (lf 3391755) (lf 3391755)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 765694402843820052) (lf 2617368583)) (node (lf 97318121824393) (lf 9371657643955939688476) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 9371927876426256826426) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 141298653528106) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3359103) (lf 111060741341206) (lf 42333143932939)) (node (lf 105015105904807) (lf 9371729702649489375262) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 9372081032898448162936) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028021) (lf 639585915219591176) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 7600959357463881646096) (lf 115462277578826) (lf 7674638256168252850316)) (node (lf 11437260579666835849238) (lf 9371864816135868874792) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 52232641470487) (lf 1157518572252381198) (lf 52232641470487) (lf 52232641470487)) (node (lf 14020102025499227422780) (lf 9224281838754483224584) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1302559) (lf 6715398552731947221016) (lf 909835983359918150) (lf 1302559)) (node (lf 12685058205) (lf 7896161322331974303790) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 11007172644) (lf 8389369947) (lf 8389369947)) (node (lf 3293463) (lf 945832894541742092) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3490133) (lf 16375513108) (lf 1122313)) (node (lf 1342104577880973322) (lf 7895990175650529263644) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027399305) (lf 9298140907827865796680) (lf 14027399305) (lf 14027399305)) (node (lf 1925291) (lf 1157559257941311558) (lf 1925291) (lf 1925291))) (node (node (lf 112711552966797) (lf 6198808649475800924176) (lf 9224263832052555104278) (lf 112711552966797)) (node (lf 3288702993) (lf 8043708244528061857822) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 891801246032773128) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672231) (lf 909801896485748744) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 83418980840614172431630340) (lf 9298140877041540218896) (lf 135256305746036) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 9298140890235679752232) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 88520752545812) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578889919) (lf 7748272099076415275020) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270365) (lf 6863008534118911098904) (lf 115456103743570) (lf 270365)) (node (lf 12819325087) (lf 9371873829932193398836) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 2105454) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 1125977980355641358) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 93465468026900) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 9298086840443081441308) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 9371909873022863589454) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 138554170245292) (lf 141301337931858) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 81605370723245044522893318) (lf 8855148803294062952464) (lf 9224480004834669281302) (lf 81605370723245044522893318)) (node (lf 12282405011) (lf 8043555127638289121320) (lf 12282405011) (lf 12282405011)) (node (lf 50033618231379) (lf 1157503178955145228) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 111059801817096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118209782145171) (lf 6641539518842936737816) (lf 891802893152731172) (lf 118209782145171)) (node (lf 12416622745) (lf 9298122878036193493036) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 17247830036) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 6272568601973985820684) (lf 3227907) (lf 3227907))) (node (node (lf 11544101029) (lf 7822320290746845429784) (lf 11544101029) (lf 11544101029)) (node (lf 2105535) (lf 7896161326730020814902) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 90168611373092) (lf 17114587351) (lf 17114587351)) (node (lf 3506477) (lf 9530359822) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 872488965) (lf 3227975) (lf 7748542316153569624078) (lf 872488965)) (node (lf 1035923583082487942) (lf 9298140881439586730008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12027664488512367419398) (lf 8043708259921224646714) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105561) (lf 1098969579348983846) (lf 2105561) (lf 2105561))) (node (node (lf 5033517067) (lf 3187075) (lf 7382827028) (lf 5033517067)) (node (lf 34637770743847) (lf 9371702681051725103134) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 9298276023513268551766) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 5534653800828964536328) (lf 2023667) (lf 2023667))) (node (node (lf 44531361898509) (lf 8855220860888101011472) (lf 115460130095146) (lf 44531361898509)) (node (lf 16443187381) (lf 8043618178033072422952) (lf 16443187381) (lf 16443187381)) (node (lf 102762974726248130400632852) (lf 1157559254048997388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578660539) (lf 9224137723566407106568) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454280) (lf 7600815246673852039192) (lf 891806191687614506) (lf 972878685320454280)) (node (lf 8389107771) (lf 7600959373956556062766) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 1157540563022135318) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293455) (lf 7305676342096147333132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 82470351585300) (lf 4765048839)) (node (lf 6789194545579406164104) (lf 7895963154052764991516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575462789254) (lf 9298276008120105762874) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121098345) (lf 1157559256062263338) (lf 8121098345) (lf 8121098345))) (node (node (lf 42333143965709) (lf 3506559) (lf 134150485868566) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 7896026205547059920926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 725156514947497992) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461982863540) (lf 6272532570977943535624) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1543675923) (lf 9371846788543219826704) (lf 135253487173706) (lf 1543675923)) (node (lf 12416639143) (lf 9150512894450206359592) (lf 12416639143) (lf 12416639143)) (node (lf 65427317907479) (lf 1157536164438687758) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980599005) (lf 1125974681821446152) (lf 16980599005) (lf 16980599005))) (node (node (lf 10551960966121102950414) (lf 7600842268271616311320) (lf 9076743949046417866822) (lf 10551960966121102950414)) (node (lf 16980091037) (lf 8855401021365870575662) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 17248337958) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 76973196771340) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 891802890870751252) (lf 13745036271621)) (node (lf 102815948431499) (lf 7896026204447548293148) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033081294923) (lf 9372062992111659581512) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175161549) (lf 1157540566511796298) (lf 16175161549) (lf 16175161549))) (node (node (lf 918828892453707914) (lf 7822122127965194256400) (lf 9002920917566147346454) (lf 918828892453707914)) (node (lf 7583703057) (lf 7896161313535881281566) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 945844441561317384) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 1098953083653881864) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836387863) (lf 9372080975723843518480) (lf 7453232293481722200100) (lf 47830836387863)) (node (lf 3825655849) (lf 9372026945722454507560) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 90170758299668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061708849987774) (lf 738667307118788620) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1319069) (lf 7822239225953552613400) (lf 1098993765584846930) (lf 1319069)) (node (lf 17114325175) (lf 9372026952319524274228) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 17248993398) (lf 8523604059) (lf 8523604059)) (node (lf 3227943) (lf 7453160223793056235534) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110512261111943) (lf 3441009) (lf 909835981346619412) (lf 110512261111943)) (node (lf 97318390292645) (lf 9298122869240100470812) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173398212746) (lf 9371927887421373104206) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856700463) (lf 1157562557281550418) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387271) (lf 6346436645261274316816) (lf 111061680865316) (lf 96216999387271)) (node (lf 16308936851) (lf 7822203205952626606120) (lf 16308936851) (lf 16308936851)) (node (lf 1522266157846519826) (lf 1157507577001721868) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905775554777) (lf 135249057988616) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7895918115861830975622) (lf 7526983234382605828120) (lf 9002920925262728740900) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 141303619682324) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 91268860657676) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 9371846792941266337816) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 9150548930943806783542) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 1157559255659610148) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 6125057700878335901710) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 2483134469) (lf 3408201) (lf 945833994456023054) (lf 2483134469)) (node (lf 22542605918217) (lf 9372080980121890029592) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 8043735281518988918842) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 1157562554328760358) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 13624254603) (lf 3342715) (lf 135247849963540) (lf 13624254603)) (node (lf 61026049810447) (lf 6715398556030482104350) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 9298239996915272777818) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 7305541231908302716936) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 7822239221555506102288) (lf 135251339690026) (lf 82208726765350394861289480)) (node (lf 134702591025317) (lf 9371783751342576058408) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 725162012908371982) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372081034555501002938) (lf 891787500392595464) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10478020867438799912972) (lf 8855193843688383250456) (lf 9002920928561263624234) (lf 10478020867438799912972)) (node (lf 4094009373) (lf 9371846805035894243374) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 141297311399958) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457297) (lf 9224137725765430362124) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3195219) (lf 11006148628) (lf 13355786375)) (node (lf 828759099802173576) (lf 7895981168451274506268) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 48933166964745) (lf 9150512912042392404040) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032745) (lf 909835987185123398) (lf 8121032745) (lf 8121032745))) (node (node (lf 81000834017446539126980612) (lf 6420151563962208682000) (lf 7748371183765775745046) (lf 81000834017446539126980612)) (node (lf 855780697969049742) (lf 9371765731446508404766) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 936862535504150670) (lf 88519813005320) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 639585920856735752) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 8043708236831480463376) (lf 135254024044626) (lf 14161207443)) (node (lf 12819292327) (lf 9371900844932887904296) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415315) (lf 141296774479886) (lf 135804250415315) (lf 135804250415315)) (node (lf 2089087) (lf 9224479997138087886856) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 8855220865286147522584) (lf 1126008766681956422) (lf 122606218043535)) (node (lf 4228309039) (lf 9298140893534214635566) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 17248600134) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 738668406630416398) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 1125990074983677972) (lf 40133852209157)) (node (lf 129205167055019) (lf 8043618171436002656284) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486237360290619402) (lf 9372026965513663807564) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15772262573) (lf 141300801060938) (lf 15772262573) (lf 15772262573))) (node (node (lf 25840603766799) (lf 6346391609265000529936) (lf 9002956946363166375958) (lf 25840603766799)) (node (lf 16174686383) (lf 9371909846634584522782) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 88519813742600) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363734) (lf 7453160220494521352200) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 84023517438318590189256710) (lf 6715317487938654404632) (lf 9002758795676143108132) (lf 84023517438318590189256710)) (node (lf 3825541145) (lf 7527055302971760164908) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 93469293232148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056889) (lf 909804095509004300) (lf 1056889) (lf 1056889))) (node (node (lf 24741763391493) (lf 9150404799263056248856) (lf 24741763391493) (lf 24741763391493)) (node (lf 516145) (lf 9371783759039157452854) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 1157516374705487908) (lf 8523604047) (lf 8523604047)) (node (lf 3162411) (lf 9002686725987477143566) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 1107994367903711252) (lf 110512261243017)) (node (lf 11611234469) (lf 9372026939125384740892) (lf 11611234469) (lf 11611234469)) (node (lf 14027432139) (lf 9372062995410194464846) (lf 14027432139) (lf 14027432139)) (node (lf 1648386740299874350) (lf 135250735710312) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113810124955787) (lf 9150341744470226436112) (lf 134151425392676) (lf 113810124955787)) (node (lf 16308986003) (lf 9150368779262130241576) (lf 16308986003) (lf 16308986003)) (node (lf 120410819158163) (lf 1157515273583230988) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 9224110701968642834440) (lf 2056315) (lf 2056315))) (node (node (lf 7896026205551422750854) (lf 8043492068447412797464) (lf 1125990074984235044) (lf 7896026205551422750854)) (node (lf 1414197357364871227) (lf 7822230230848925761582) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711885013) (lf 10805755926) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 115458116829196) (lf 3449251) (lf 3449251))) (node (node (lf 1324087979945549830) (lf 8043708241229526974488) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1450145) (lf 9150666024534118629430) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 765703206922960934) (lf 729169) (lf 729169)) (node (lf 3522871) (lf 9224110705267177717774) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p34353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fc7aa81e925314b5600c8017003640fc94d8f54a59f05744ea52b989b64cdc30f480192e2037c4d743dd8a0a141c34c85a2833f054406d9329033d070e3a381c1a61a0f920cfc19f03820f9c0ea81c30c0606a20e1c1d502a2036c0e1437f8dc64ae43708695002a109c2ac419f83824c8c0ea815100ae036c00c8017009e067c2fa81c2833f0f741ec83cf077205440e99303259e4bfc1ca92d5033e1c1c3e0837f0f0620024fbd32b13ed4ce60ea81c2a66f112425e533588460052373c4db08a6108410d823e8383054406d81c08dc71b8c31186e6a6671bf422986fb0d524cc631786e8a65f1d6c3af8a1ca65b1e14432532b8eb627964e889c9061e2792991c15101b6013c991932987d20702993c77f111d4c960d086010f7a229442d532383aa054495d8605038513be2d584eea59b4b340cf53218b5217142e5897f12f613be2ea84ee861f0eec187432b8ebe0c4c3fa877d100e22341f2832b0de14c7e2e585cf081d4c7624384bc8a2b075c2e780cf819e06aa277c56509de180428a931b90b64c66452884a90c31e0c4308600a62f0f344b983b907a60f6c4b88987262b1d6c18747eb89b6108c22942758eca1d9c4c289830b6a0e84351856d0a3209d442688910fd54c4e9729311819e103a974c3b325d120e62b185770b0615f44be898312f60d7435385b525f11fbe2dc827508fa1fbc4318838a61f0f94950930d900a4c2e45888aea61311842cf47a991321ea2983c7590ec61d943b38987130a260c1e39305873a0d7497ec6a525f94bee36186c714210c3e1c8835507ca4bec1875303938a038c5035301847e012c22952ff92ba038c4b152fd86260f9497dc7f5114a201a97cc75f0a32212c3be885b111a180429b86f0a5ef160c37d52f595164bce2c28190a5e30e1c34d833f06054bbe325866ea5db0e1c19f92eb8d360c22974c1f304814b9e325866ca5cb0b841d681e919fe33f420252e385c20eb40f4828e9bf737ec6fe8404a5c3076495d861708094b7e0f48240a5bb1a4c31352db8ca6189a968c58125a14b663198626a5af07640c752d587da036c0e183d90c0a17ac2fa92bb137a038c4ff41c183aa0702969c64b0c4d4b462c2840ca59f279c07189b095132a241b98972a59b1f041f292cb8f0620326aecd5b1aba1012964c5eb0b3d2cae4d192bd16554b1e0ea81d912d14b166ff8e0108094b0e0258014a58308ac0f84aa395464af44b652bf88f2117290fc45b243e093295ec1d90b0a065295dc1d903294ae6318862f256f013400a525ba4b61f5295ac82d10814ace2428472a563497427b52af8caa189a956c0ef0fae4aae4428794a553195423b452f8a5e14ac300476d902a1db4415845aa54b194c95252a78a92142a952c38b04d54a8e24a80d28e971d6c2ef874aa5431d6c3a5529f914a1ef294ec3e510f221ec405529b851607ca44dc841110a226a94cc49501b14a5e04e827d01a14a5634b862690a722c44295293a43e4892948c09f090e034a947c7e104954a3693e928ba4521f82944c3e5100e1df43f48274a50f1f643d6c86f0f594a163b487650ec6320433a8c7a9a5f0a6c1518d2e9637184430481410b412c6630d8403080203340974b158ed21d9c58d8b150c822c62934d26908314a0e42b881aa503117c93fd21f049d1dee3ee84f70ef6211a93ec0930532093a93dc039020d378e3158de2a4f3005401c823ea4bf1da43b3925ea4ef1dec3f352758c5239c2939c7e50eef00343bac7770ee9488e911845ea427484c20c52718ef61f72937c7dd083a49b63bd881ca4d710640fe92699036215c3ed52678832499621d840a97ff1da43b386450c8e2ffa931c4f724c3497420e525f8c8a191c649525d902a496e44c883e905b221441652098eca1d8c32592090d361c6a92ccdd324af18a46e552558d36189a929c487081d48fe3b48765247d1e9644b87a4a4a318dc600524f88a6493601d8014a49700ec11f524990ae2112923c461081d4916128866aa48721bc421523f84fe19aa904d2090c9648fa920c6291cd948fe30886092472167a91ec03703fd48ee14d824aa4731da43b284850cd148de01782a3040148d674484a31ca5482632587650ec61a6438e859b07164822919c4ff002948c603b823ea45f005412b81f28fa3225c3e8522d801a20b4442876ea45701d40985209a412373a094c1290072026c0845229a3d607f2911c8310eee1f94126921984da19aa904c7690eca19a41bc92230b1211e490c87e50eee20c491287670eca396c3149208a44f1b1c5e35225812e1172911c7670eca38bc31492071c6d48863b38765063a1ada90fc7e5243b215c418521b808a005290cc29b049e025c6e14b538ed21d9c3b18b5916a619d457f521788be485620e9213a3ee20aa908c7670ec6152436f520f84da092a906c61b0c1204fc024854b087205fc26080ff0029482e2a58438a413398c903c5210d69481609e920380820052900c09b007200528ffc09b002947f610091fba3da093a8fcc7e5049d47de44c88148fc722143f14b7d8ece1d945be8ba90d4a2eaa8facc770cea31c28f9c6df069215628f8c54b0a1547be01980371b1d47b63f091eb91321f528f4c4a30839362e6cf829b1b15479e21d840ca3cb00dc10051e38ece1d943b186e305da1ada8f0c6310dc1477e737829b1c19) (ReplayFast.packedGroup 6 0x15b42d589ff0b8a179430f84e113f216cc300885b0efa20d423e4313875e075c16d840507b60f341e986a9265e0c4c26d8771107222bc4ec8a11142a27a45048a0d0ada4bec2d548af82ba275c27789da8d531bf435886a90df61a7c35786d10d7e281450389e713f61d744d645df8366037c0a881d3261a1b444dd8839137215942ef87590eca1d9c4e189c10d4616d4300931b0a31177e26d8771137a13bc3ae875f1386270435786fc84eb074c13a85df0dcf18344b045df92b625c42ef89790da21b9c4be45df92b625c416d89730eb21d8c3b287670ed2261c4c289831302177c1e1835b0d8619cc95088af0f0e20141f283a125be25aa4b9c95b12e20b6c1d781d7080a0ee41ed83cd130e25cc2ef89a71362260c361883912f615b44bb85ab12fe171499b45ab8eb616ac38387ab8c021eac3a349b18eb61bf435886fb0d3e1abc4bd86bf130a26b61cb87030b6a4a624d3c3af03ae0b6c20283db130e1d6c4be883912f613bc4bf85c512c125de2ef875b09c2139c4bb89810b6619cc30092a10f574c2c42c46a985b61bf435486fb047e081c374427583a6036c98682750c2e15dc2c1857d12fa260c4bd875f09de1eac4bf4961875e28ca3d5c1d7267909d626d86d112fa1eac4c1875f107225ec277897f0ee20fbc13a931312d520e61d7879583ae1e523d5c4db0ece1bf435887710d5e25ec4bf89850eba13ba373c6e713061b143d587630dc6375a3d5c6d112fa1b9c4c1875f09b60ebc0eb877112fe13bc4bd87958b9606a23b8c1d710711b9e26d81d70ece1bf499986b10be61ab620785cf0c3d070e027801b002e006408d811900ae016c0cf81a1031e074c06d86e7036206cc07086ad0386158c30b85770b0615f43d5831312b60b6c0eb877113b2284450483550ebe1a9c187832b13d20e3c9a2477182ba277c4eb875f06ba1a9c27792f913b616cc99489d2862727f44ad92ce83870b6c4b0879509b61dc4368895b03ae070c4ec8a110ebe0c3c4f483a9079a10143b186e3142a1b0c6eb41c382ba277c18981c30ec6278c37186c11bad070e0eb840507b60f344f189cf0d82070c4ed88398b8a4d02189c35d0ebe0e3c1db83e513c2201c352877d0fea0c4a3cac2db03ae256c4ea8355134e20e4501875f061e279c1d484050eca1e5450249a787b60f34503931513cd25864e586d10f5727340ae895b138d1dc626d82db0ece1bf441c83dd0df6114c34583db07a64cc2356c0df03ae05440e980db261a26b435685630c0a183430b85770b0615f44dd89c113721d7c1ae86a709de4be44de85b3136a1d2e23092b88d5b136c06f81b30362074c35689c10ebe0d7436889bb02ba20043b8874b0eca270c3cac39d25f91d2e0eb874b0c3d1dc62e285cb137a13bc4dc474b86ba1d7c2f385f3137a271436081c31362258417089a707324a220e1c35d0ebe070a368c4db083e114a356c0df036606c40eb81d301b61d9c37e83dd0df61a7c4dd86bf02ba4cf440089bd0da227143ad84ef13721ab495e89c28dcf013c00d80190236046402b805b033e06840c781d312de1b9c14882db262e256c4b8874b1072260a3a5c1a103ae067c02b811903a6006400d8005000600043af835d061e1d2c4b980ef07521e5420287710eca1eac4c2815f073a1a942b3832a92b70b6c101823e8e970d743af81d7061e25cc1d484050ec61d943b48987130a26041e186c3073a19cc0e0874a9073075c3b392e908091b9e4b781d702a2074c06d930d15461b9c3068839130a0edc0d446e792de4c1c26d81d707ba25f437392cd13061d7c4ad52cd8dfa1bec34f86bf0da24cf44c3897f0eb6175c1e384ef12f61ab44c292bd873a16bc38092998e8e1cb445788b111412c161d48a3383ae06a2373c4db08a6108c21086e704360b840f9823c932316cc28a897692b7256c990861e92b70d743af85d30bce17cc4bf89870d820f1c4ad896112e6070e1c88707038525860eb83a9079610124adc3c706ba1d7c17082e912d626041cc8675261d0f7626d81d70bda4c7c30f418f83ae05440c7439587ba167a0d0c19f00b6015c02c811903a6006400b81a106a60e544ad8993151628cc1b7837703622c1495e8b2892b70d4c1b6837306ea27244ba8961264a27ca1cac1a107f20fa41a9819f00ae016408c81d301b6006400b804f25324d244b4895b01be06c4070898b132e4d2c9668395073e26444c4825105794d2e26d83fd07f21d84344899ea6930fec979c15125e54d1e34d8304a64b06c495ec39b0ebe4b32591c0e301c225b20d0c19f02a2016c02b80590236074c00c8017009e4a640d08993151628cc95d81b30ac616042c38b23165216dc3af932483434a640cf815100ae01640e980db0032005c00d804f257a25a44ad80df036206cc070898b0342265a9a2c3cd0809354e3468626834305446a8903f1aaa354c0f881ef267a0b641d6899d080a16c41ed83cd07a606844d28991131e1eec383815d0f0e266c45785770bda107c2af86bf0e8d4d0e40a841aa683179c30f533f8afa149a986d30d25fd4a3614c928ca67b136c2f393032572187c230933b8afa103a99bc5e50c3d4cae304860b08094ca62f384db26471184260530d81c6038455153038b7e170420749f787b60f341e989f6a5ff25e406f89b6a5ab201c1f252998222006400b801b25aa)) (q (ReplayFast.packedGroup 6 0x3de3b2876901ee19c247ac7690ece1d9435b86250cd1208605487650ed219c414588f50ec6184420183f7104206a4534497387fa0fdc19148f58ece1d8c630876518c60ff41fb869f0d4a0c8c5e548798f7a22943d948218ec61d946318759039e16f41d1873111561e0c3e081a485a31e0443c40fb8dfe1d8c3b28c630c2218241fb83ef071a168c609870518b903de20083f7061e0a3a065c151019e055407d83590ed21d9c3b287630eb2184420183f701ee1a7c4108aeb15ce2ba432088af0dea28bc44781ad0efe21dc34382d105ae2a7406588f491271bd4411c445112621ec41140f782a2033c0aa80fb02b203dc41087690ece1d943b18aeb15ce2ba456c86410d4639f2410c15112e503ee3b487630c12100c1f784d309aa1324573895318fa03ec0e440f78c2e184429387690ec6186c304840308020fbc41080f703922b7c57384fb05a20b5416b8a9d152e23d4098812f018201cc00a40f78c2e184429387690ec625cc56f8ae709f60b2c16b8aaf11ea03dc0798014904325cc3b487670ec61d645738ae90c8211143438821112221da4b9c60908060fbc0e24971808600524b7c40107fa49e24b5c61708060ff40c985b312c304f400a4801827a49323c4c1e9064517460248014819f17443b1876718061da43b286691002033a353c2d709ae1a1a1f1c39d0e61033e3c487690eca1744334866b0ec6184420183f712c20f8c0678a5a87c71a9c3b1876718061da46008765180a1d6430b840307fa16f41d18731115e228c1f1836106c61df458989e310ea065c343807f09a62f924b0c7630ece300c3b28c050c2e184434f86a30a4e2fc2457c3a30b7a1bd4398888d1087229445148018ada15c45f8840717c91f4e30d84030802033409947898eca1d9c3c487958d1e481a3c4c7630ece300c3b286a7180a1dc63508e7c8e971a9473e46e78ece1d9420083fd0c4e1adc31986d183d208e2353c7630ece300c3b492508ba31d8c3b38c030ed23004308840308020ff41fb83ef0c42193c35386d10ba2190c3208b1317ca090411c807d00ee086c15e809b03524a8a2e8c6a70c9e192c32687670c4a1d942e886b50a42396c74187630c2218242ce8e6d0b1e2ff2368c7670c4a1d94327864b0d4e174435a864d0ec6300c3b48c010c22182420083f7051e19c4203852117ca16743208bfd0d5b3a0c72d858f1cd91a9e3b1876718061d9460286a10d4d1aa66bd86ed1add1a9e1ee8dd28bbf1c146ed45d5871a0c222e8c3fd07ee0fbc191838d060516ce30b840307fa064c01d81968b57028400a45a9812a116a277ce5509463a2a1eec69124410ede27b83af801a210c43787728733167c38d439780da0e4e3e98391912e1e221a9c7dd24da106a195c04908710c4e2c784f4861f1da43b2864f0cd109d63b185f30c3d07ae1e781c68387070c1cb83931481070e51e83a114c106863af85670baa18020cfc6090985063e1f78609038d016602d805700b2046408d81d301b6006400d804f033e06840eb818f06a60ff40e181eb12d2264c070899726960edc4cc83130ac6181430685770b06266c4d0815d09de263c4ce8365131a1a9c97c85b30e9626520f5c1c306a6074c06d836d06ce0dd40f585df01c209d44e889c913e60edc4f7856d0d4e0cac1ce89f50ba20fc4519427586ea0d9c1b683fd06a60edc2d4830f04ea0ebc4ec89cd142215b4353832b073226ac1ee839104a227a21eec3f907e20fa41ee430f86ea0d9c1b683f907e20fa41a989cb13aa280c4fd875f0ada1a9c187832b13ce0e642d589a88b53075c294815d075e27544e389df0ada1a9c97c875f0b5216cc45789d30bce1d2a2efc0db06ea0d9c1b683f907e20fa41a981d312de25c44c1875f061e2a241db897b0ada1a9c195839912d616ae12883dd856e08ac988828e876f0fc43ca41eb86ce070c591880125fe07ac06f815d136626ec13ac5770da107ae0e18b2325fe0d9c400837506da0ff41f8835303a625d44b789830ebe0c3c54481eb12f615b4353832b073225ac13a857712fa264497c427589b60f743b8897d09de25fa0f5c5cb1609070e0eb815106e60da40f581c3160e0574592857b032107ae1b981d702a24bd20e1c1d725e5063e0d0819f00b6015c02c81190236074c06d8019002e006c02781c3031e25a44c980df036203844c5899703d609d46798d59071f0a2c0f7427584ea20e4373831283d705444c681eb0eb21d943b38b2b260a26820f5c98d1326136c13a81eb13320c4c2b186050aee160c4cd89a109de0d74353899d25f216cc99189948627266426d877106262674277899a83d7264c2be81ea8627136c0eb85ed0d5909d626d8761133e0b7c34441eb9326136c0eb81510b96187c2f6899b02ba263c1e98275080a0b640f5903e84eb264c1c783b3076e262459587ef080e26520e1c1a1033e016c02b811903a6036c00c801b009e063c0e1897501be06c44d9831304e90ea62ba840c862720e4206427585b6075c4e489f704ea10143ac87650ece27d498289f284eb27dc16d83a9076e27d43ae89e504060afa0e1c04f0036005c00c811b0232015c02d819f0342063c0a881c304ea1b9c07081b30362074c2ef83130c2225821d7c9d702ba2822189c2db075e075c20283db079a0f4c354932f06261b4450389e713aa280c361883913f6) (ReplayFast.packedGroup 6 0x1b1406744438eca1d9c35e840307fa185c0cb804f0d7e216c40f87630ed232b42de81cf19561d6430485211ad6217c2038c55136a01e44a984d50c02110c29684110aae325242fc7630ed203ec20580b700f6254a2dcc07319e503161ae81cf0ae6051c0c340738eca1d8c3b48cad0ece32ac05480c5143607442b9836313062f5c03989db018f184420183f7035101ce3b48763018a286c42f8ae702ae32540a8876513062f5c2dc80730c2e182450e855b0282005406381471aa9260e3b1876910be2b9c2dc80730ece32ac0628a1b06c615cc0548765195a185c308860908060fdc50e8a6907ba1a444c18015013628440d48a7f0b7a0e8c4e48149191226a40a8815702aa3254067855b09f20bb4650871f0bbe30d24d4c7630ed20fdc308840300e6031450d85b9143a29a44c18015035229fc04f869f10be2b9c0548a0d019e0d146c04983827a050417789831352033a534cdd30b7228743b187690ece32ac51ecdcb0dda375a354c6a91aed28763b387630c620d1c34b86e094231da43b1861b080610041fe804f048204c45ab806112a527260e889c893531d8c3b387691956185c3048da70ab626a23cac7670eca1e523dac8910f69217e039885f002a27fe304840307de04f40e249db94fe16f40a389ef10f2061a404c80907c9217e20189da8b7301cc2dc89610ed21d943b1840308020fbc04e809b10be0adc0c78bc515ce037c4a980c3018219c22dcc7630ed2031450d8d810b72217c03980150eca32b43b38cab0c22100c1fb898317ae1a944ff8d77028e06a453f49ff818a36043b18769143616e442f8073002a260c3b387650d6e1da43b186170c120ff41f7868b0d1e0d442ad8a1093071da43b1860908060fbc17780cf038a0554573485f8eca1d8c3b48cad0c2218241fb83ef013a026c04f8d2b24120e342d18d4d0fff30d43bfc705194116e66c080730ec61da40628a1b0c12100c1f780db03922b9c0aa80cf0b72005404e8dbb023e36da2dcc7690ec6184420183f705de2f5c0d48d55028e29fa08fc7690ec610041f780db05320adc5e24073823e031451e87630ece1da4655861b08061004098807500e627e208fc7690ec61dfc01c8953023e01dc62a84d5007e186c2dc477f823e1d8c3b489530c361dfc3ff8c5509aa217c2dcc19f0b71217e008800f008625ba3ffc98b023d16e608f87630ed2254c3b38cab018a286c2b981d101521d94656875918fa1ffc5e280e30592350c69981230952128c3cf8d370f02121c42f80fb0b7218023ffc40107de081415f477f88020ff44c1411f8ec61da44a98011001e031450d81d101522d5c03082d30ffe266450e877f0f3a049c08f84cd01b631f499a89fe943b01843b187670ed232ac1b1857303a2186c30b87b5031205442298011001e1da43b1860908060fbc99a804518fa32f40e480e115cd1ffe3b1876912a62d5c16980c514360184007876719560d8c2b981d101521d9465687590c22100c1fb8039007600fc01e80890ffe049c3ce877f0f6a223c0c48a1d0d7e1bc43518c89080e06a406947ff8ec61da430d87fe948307440c581270f6a22443ce4a3d808a00e4021861b0c2e10041fe823f08a6266250ec7690ec6185c30483fd07de157c1a88a11992a0564067484f8f06213a4ffc7630ed2186c20084030262254c3ffc609099a134463e931d01f503162d989f7027a0312396c7850ffd03164fb815101521da43b18403002a027404d809f018a063c53f8ae713fe2834067816d192a17743964787853e3852396c7650ec61da465683a30b7a073c3ac83f707de06943dd87c10f0e1e0c3e288ab03721cb41de86ff071a30d2506c7650ec61da465683a30b7a073c3ac86110c120f040d287bb0f821e1c3c187c5115606e439685d90dfe280e2d18ca08fef22c43fb49ff8ec61da4201818f0eca32b43b38cab0c2e1844304869f0d463224293869d13fe05fc28583450b4648246db49ff8ec61da430d86090a9612f463e8d2313f7370c2528dbe818b1d943b480c493f326d46e549f788060ff430b8192818f29fc062c0c7018a19c24fac2cb0d0d25c60518970936719144d949f39c8e396c2518e7a8bf71a941ae83e30bf61bd24f7c3a3034d131e3b48763099e131c63e43e38d4a0f8a4dec7690ece1d9435a86250cd526d63b48763136a19044de49b58ed21d8c4da8c5493d310041fe92de932b190c4ca49e78ed21d943354859939e21624f2c7b5112221724edc09b031d274e3c0879e939f22c43e249cd802a00e422949cb8b1e370a4e4c18b10f2069a440c8991101271e11681f093871d9c3b185550dbd27060998952937b191c5ab49b58c862cb24d9c06519b926c650e86c5142926b60318cdc93531b1464a49a78ece1d943b18caf0d8a326a4d0c40107fa0fdc1f7803d008e4b824cfc363115d26663b487670ec632ac50d8b5718aa191c0338cdc932b018466e4991808204c24c6c61b0806100406c80d7013604c24c5c61b0c2e10041fe80772601260e025823e92ff186c201840100fa04ca410c71d1d0503ee3b4876508020fdc338882101f60c3c4bbc3dd051d03ee3b287630ece318463186a101f620843b287690ce21d8c3b38c6118be03dc0f48b2f0c8639f207dc8210eca1da433887630ece31846318bcb11ea1a9407b827f0cd2192c32680fb1d1d))) (q (q (ReplayFast.packedGroup 6 0x100423c840b089607ac05b8953025e01d425d801518fa131c07886010bc22b9a0f5c61b0c1211f425d84c682331f043c188ab0ec61da408c4165839e05920dbc1a3036b1f043c188ab0e6105a63b187670ed232ac3b28cad00f205441d185bd0c2e100c1fe81690ada073c1b1814902cb062c43c81a282430d6c1df83e4818b01e40a880730ed21d943b1860908060fbc0e28ae7018a32842ec8cfb02d6286c0aa80cf0242051c5eb81651bb61944176872082cb1d943b18769195a1c140b241218ec61d9c3b48cab06c615cc3b28cad074616f40e780730eb2186c201840103461ef43be87b310b6062c300804f023a2702062c07902a21d8c3b4861708060ff40b487630ed20fbc304807902a2100c0e28ae70eca185c308815702aa325406780c5036a322427c85a10ab6194436c871c818b1d8c3b48121018a32240dac1491aa905ae03c815113ed05a60c98a1a818b1d8c3b483ef0c1201e40a88403038a2b9c30b815702aa325406784f90ab61b74062412187ee0fbc32a86510719031636c862680f31d943b18769195a0e8c2de876719561d641fe83f700f21df445180c507c61cc45eb869f0645045e01c85aa818b01e43be88a3106a1d943b18769195a0e8c2de87590c36184430480c5022e1cbc37f812101f619a4326844b097631f4263847b08ae280a0b3c1410029052e61a85a30efd04863b487630eca32b43b38cab074601e43be88a30b7a1d6439886a31912101c08b411f814a005208bc40d03ba01e43be87f50eca1d8c3b48cad07461d9c655811f022e2f5c352835d0621047e3b487630ece27e46554117818a077403c877d11461fa43b287630ed232b41d185bd0eb207a41168b77023e045c34f8730822f185c30885270282045c4b7411f8eca1d8c3b48cad074601cc30d8403080204bc4a980b5059e340c1388cef0486047a08bc7650ec61da465683a30b7a1d64308860907ee0fbc05080a30cd61cbc32585a3071a1ffa08ac7690ec6044405a8b7703d202142d98088818b01e43be87630ed20454062811718a9031603987630ed2186c20084030266254c3b28cad0b7a073c03c877d0f7a04544f780b701f603142038c88822b1da43b180c51912186c200840300e604cc4a988350eca32b42de8115080e03ec05b84d108f904663b28cad074616f43ac8730822b1d8c3b4840307fa185c0cb8a1b028e2f5c30d840100e604cc4a98c55133204540f480b516ed045e3b187690c36100420180730266254c30b83fd032e33040318a1a818b1d8c3b4884b0eca32b42de876719561a8c2b685190ed21d8c30b840307fa052406241158ec61da430d8401080601cc09989530c2e0ff465c8063018b065c50d40798eca1d8c3b48cad0746073c03987671956186c20184010f6603145eb8079143615cc1b18189030e013c0a481331912254c030806316ae315408a81dd03d22ddc05a82cf080e03ec26887ee822b10041fe824080f3185c20183fd0326223403987630ece1da465587590c36100c2008115192a159c08c89530266207c03c8b5706c2344c08b86f282331d8c3b387691956045464a80c517ae04640a5836102422d5a0a5c7630ed203145eb8115029632520b2c2ed1869052e40381cf0eca1d8c3b48cad07461d6408c83e510b604842d9840307fa185c0cb8111010a25ac3b187670ed232ac2b38765195a16f40e787590c3618240a58ae70bba0f143008bc509a2133407d8c7d0202118c22584bc82971da43b186090806059c06783bb077e30d45e280fd03d5048620183fd0c2e065c02787630ece1da4655856710b61e6c3b28cad0b7a073c3ac807f18aa135430081250bba036c0c78ae6823301cc3b4876305a60b3c1648b5716ee2f14971825312d504563b18769100e1d9465683a3039e1d9c655875902d205940b6816b15ce033c1ad83c107ca1d8c3b480c517ae1f1c0e780730c36100c200811512a604bc06d81b4822b01cc3b4876305a60b3c1648b5716ee2f1497182530029031640387c70f661d943b18769195a0e8c0e780730ece32ac3ac861b080610041ae80c5143604842fc85670ae2325462a89f702d205b457380cf07820f940de80db025e254c08c87690ec6185c1fe83df05a604545ab81bd00fe2b9c0b492ba82331d8c3b48767195604842b88c550ace32542fc87b3018a286c1ae88070f8e1d9465683a3039e01cc3ac8cf702d205b457380cf07820f940de82d302322d5c03f8cb882431d8c3b4876719561ecc0628a1b06ba1d9465686a5061622343cd81cf0eb2185c20183fd0de21bd4221814b032e16cc0c98c89009e16e400a81b7103e254c42f8121024d217e3b4876309a2135407d840718a9048602780730ed21d8c20083f707de0b4c16782c916ae2ddc5e2807f04a6315414784d5138e048406d82b6903f01e403d89b4836f100c1fe87630ed21d9c65587b3018a286c30b819306ba1d9465686a50eb2223437888070f8e0e8c0e780730c36100408b8c9502d205b457380cf078206d41f280db022a207a08bc85b0f8e1d943b18769195a16f40e780730ece32ac3ac861b0806100436280cf02ce2b9c2ee8601036e036c08b881f825e254a2dcc7630ece1da440f8caa88871d8c3b3876919560d743b28cad0d4a1d6444686f10dea1ecc0628a1b061616e42218d76903f05940b18c950a5b) (ReplayFast.packedGroup 6 0x35bc031818312ae26446cd435d8ec61d941ae844398b201cc3b287630ece32bc1f1c6411b950d763b1876506ba2f645418767195e01cc201861b0c2e0ff41b0819708a6287c03a83bd131a27a45ad86431b950ef63ca87670eca1d8c3088609080e121c64586b502921a346b58d7d1ace16742c78ca686c31d943b18767195e0ef41b0836316b601fc50f43bd8896013c3ca869f0eca1d8c3b38caf00e61d6430b860907c6287c2b984430c862d6c03e895705ae135c22b86f10d7e155c64d846918c6101c64581491ad60ef46b14469839e16ec05b81270f461e7c408887b10ca1edc30085370311115e03984d705ae1d943b18767195e15cc0e7888f112a2244431879d0f72049c0c580b70292318c2038c8a88871d943b18767195e0f8c50f85730896013c3ca81cf0d3e01cc3ac86170c1235bc73686f50292223c44a8c8b1122218c203885d0f72318c0c484cf0b760544297855919350f8e225804f0f2a073c34f87650ec61d9c65780730eb201ec03f895716b60b5c26b86431cda391c1de8e810dde1a2c44786b51122101c3ce8c63016e049a1dec7650ec6185c30486bf0a62155c64d435d8eca1d8c541869f0ece32bc03987590806185c1fe830b06ba1af41de8a1f032e013c1ef8c59080e23d21efc4d30c8215c444943bd8ece1d943b18caf00e6051c31b8d6e87772d6c4d98c5886b7112c12041b5839e0e8c2de81b513dd0c462a5817684e7112c205414b8eca1d8c4d3814b193506de2de83a3036d09c6455825b90c61f020f5c68b0c4d070e225808682d71d9c3b189b0829705646d341218ed21d94310866a818b18cc969407580ea1a4406287670eca1adc07ac2f3002901d606280f500ea1894134827f1b6618ac6e5407581ea193c07a80c50ece1d9413486b50dce09fc201861b080203dc203896b010e04cc4fc807481eb03d430880c50ece1d943b186090d22048438e86510d6a48cc2cf41218c2218243ca85a081eb03d41ee83f708020a3c3b2876319f636ec6ed8db304de2dec5ba870516c903d63b287630d1a1c7a062c40107ee0314050897701e901e63b2876300f104763c287ce81eb031405180a101b618441fb840303561a7c3b487670eca18241f789e70c42189435a86710c96101c2d1838d086a10dc07a80ff0202045408e814b19f601cc3b387650ec61d6430b840307fa04840cb80b512aa255c49b88cb0c8215c44cf414b8eca1d8c5bd8b750bbe2d92090c1cf00e60b2c3b387650ec61d6430b840307fa013c041819302da033c0a584d7016a04945bd8b790f420e8c9658120829701cc3b387650ec61d644aa8957126e0d6c3208571115d04763b18a43023a091453140c58ed21d94062814b02d211a433541698ed21d94338414b814e1da43b2864f0cd5047603987670eca1d8c3ac840107fa2a0446d8a4314c628bc0e181d309ae0b5c1de811d1472052c45188a90efa1e0440388750fda0f94343827306c619040ee8967048201fc533414b8eca1d8c54187590c221824398872b0b5e1bfc2d18a7c823b190c1b0929d0d0d0316201861b080204bc30887650ec618241fe811d014a096c12b814b04fe1e5411c859f0e4205ac062816900e61d9c3b189550c8624020b5c44b010905a667d8d230226331a0b2c0730ece1d8c61c8643163d052e08e80a50c12186c12984c108020ff43198435042e112c13f8240823b029c08cc64d247104563b2876317922f042ef8b9481e303c446d80bd120d03c605b80b91485031630486110b3a186c2008403025e1d8c6898e5b19ba34fc7368e830226163c4a8407580e61d9c3b18c5712aa26cc5ac40738ed21d8c308840307ee01cc03a81ab14fd01e6325872080eb01cc3b187690c36100c20083fd07ee0fbc03c815100ea04cc97089531436031407d80b71972060c67940cb861e4b8a062c7630ece1da4655840107de0fdc1fe807902a201d49708a1b0c36100c039813312a61d9465680c501961a8c3528c8917ae101c62a899900c632e405a878916ed032e06287630ed210041f783f707fa01e40a8807525c2286c67281831aed031630d80730ec61d9c3b48cab08020fbc1fb83fd00f2054403a92e114360d8c2b984030266254c3b28cad074616f40e787590c2e182434f87950e62228c3be885b111a1bc435f855b192a14d429b8d0f19b20474300407580f205443b287630ed232b41d185bd0ece32ac3ac86170c120ff41f7804f02d232240b58a1b0ae60d8c03a869f018a03ec2038c550a42032c39888af114626d43be888d0de21afc2ad8351192a00f410485350a7210dc72240c580e611e403a83dd01ed01d63b18769018a186c30480750816112c25d8c7d1b8636fc2518dce80eb1d943b18769195a16f41d1804f02d232240b58a1b0ece32ac2b9836302ca185c3088527028e2f5c1fe83f702820c8c0e78075034a01e4039861b080610042038c55022a032c4a982ed025e30d401c8015010e028407981e91b762f141228b7680eb1d8c3b4804f02d232240b58a1b0eca32b42de83a30ece32ac2b9836302ca051c5eb80c500f21d6430886090f821e0c455807501f6101c62a80cb0e5e0bb437f814a80eb1d943b18769195a16f40278169191205ac50d8767195615cc30b861102321a7c29381410f7e1e0441b87bd0efa216c06281cf00e61d6430d86090806)) (q (ReplayFast.packedGroup 6 0xb2c4a941ab85ae0b245e241a7839e0e7c05a81a6835318044f281868343027c23841959cf60a6c708416986a607fa038c07101b61d943b18767195e01cc201861b0c2e18441fb81b10342322c2b681690c82190c62c8b5b08a601f403f804f032a255c50f81d309ae04941b1879f10f61edc0c5814903522a0a0b4cd6f0ec61d940d08c8b06ba39f40b481b100e2186c30b85131cda10340a089cc834305a403887650ec606840d58d6f002a00e402085b319ba366c0c18a1e83570d7430b86110282149a0d0c169036201c406d835d0eca1d8c3b38caf00e6186c30b86110c82190c62c8b5b08a6101c03b807d009e0654631801512ae133c0e981250f462044432852709f613fc64d8ca70b5a06820b4c1b100e2036c3b287630ece32bc03984030c36185c30883f7013606ac54181cf1b9619043218c5916b6114c03e804f032a01fc4ab8a1f09ae0d8c2b981250f3e21ec3db818b0292051c1bf8c8b17b2101c0f4816883631d943b18767195e01cc0d883e2861b149c20641b3856209aa0d8c7630eca1d9c65780730362190c5ad844b06ba100c30b861107ee0c34009814112d6149c0d981a9143e322c0a48a82861b112c1fe87630eca1d9c65780730362190c5ad8071008a100c30b861107ee47fc0d58a83032e06cc50f8149028e322c1dd8bd8836301c4022844b0eca1d8c20083fd03622d6c11f863319ba01c43b287630806185c1fe8d6f032e287c0c18d9b027a0d1400a817501fa086a0d8c1b100e20d743b287630ece32bc03984030c361844200821d03de0c3450f899512ae04cc06691ff081e050499f430d8806185c1fe819683631d943b18767195e01cc20083fd04822d6c321830c829718bc0d84071888601c40a587650ec61d9c657807308020ff4186864306b62d6a221c0710eca1d8c3b38caf00e63164320830d86ba39f46f887650ec60ff41fb830c87bf351c69f86ed1a950eee20389e902d1031e327923e80e3052c038835d0eca1d8c201861b0c2e184420080c712ae04c4097844b081a102c29380c302cd031e0a580c708961d943b18442818f1d943b184030c2e0ff40cb8a1f0776031c660806116b606ce1ae87650ec61d9c657840107fa1aa450e823e83631a5490840c78eca1d8c05481b318b2100c1fe8617032e287c0888767195e01cc06381b108ad06ce3b1876508060ff430b8197143e1d9c65781b300e50eee3b1876508060ff430b8197143e0774039861107ee06b423d8a830292051c6458bd907be02d405b8b7b18c607a420383ba87bf1d943b18767195e01cc1fe83ef197206cc0308c5916b6101c97281688297186c0a5861708a60f7c3b187650c361004201814b0262255c3b38caf00e631643208d3f19ba044c689447b99e633040898d1c87bf1d943b180a90c361004201814b0262255c3b38caf00e6185c1fe8197143e06cc2298c58836715cc26b82d703a619040318127088a1e8c4088826833b100c0c7414b8eca1d8c3b38caf00e6100c30883f7009e372c320864318b22d6c0ca807f00fa287c4ab81d106c615cc26b814b024e29043d087a30f3e218c408887b101a21943db8189033a06a40d8c35d0eca1d8c1fe83f7150605240a38c8b17b2101c19181e901b106763b287630c120fbc201815103922bac3ac861107ee33bc0d681b103662a0c1f2819d0c01052e3b1876500e61d9c6578dcb0c8231643218b5b00fa255c1ef822d02950f7e05480730ec61d943b38caf1b96190462c864316b601fc50f840107fa08e41bf835d0eca1d8c3b38caf143a1aa21bfc35d0eca1d8c201861107fa0fdc0d683231506051c5ec430d9ade0c8c1868bd8832b01cc3b2876305aa0b5c5ad807d12ad052e30d860908020fbc1bf40718eca1d8c3b38caf00e6100c30d860907de052c62c8641032a013c01f803b03922bac69f8d9b07be287c038895701c2130c64043df8eca1d8c3b38caf0ae201cc32084d30eb2185c304836302ae326c2af86bf10461bca1bfc4c3057e0f7a0cac0730eca1d8c3b38caf0296316432084030c36185c20083fd0262255c1bf8049032a26b450f437f80e61d943b18767195e052c62c86410c36182469f8e4706fe396c25e84a519010f7e3b28763190201cc5e4867708f50dfe3b187650c361004201813112ae01cc3b38caf029631643208d3f19ba044c20584871a25052e1ef87630eca186c30b8c8102960dfc024845288f71d943b18c811792038c6a1437f8eca1d8c640814b06fe255c20186170c120ff41f781950392287c57580e1197a01844c58b5a8297052c03984cb0ec61d941bf895705ae074c3b38caf0eb2100c30483ef009e00ec03b81c916b62bac32180e10d0a0494234c87d0847218c3d0437f8806186c200922a8297004400787650ec601cc3b386170c1210041f7867717920afc4d0820d008e00f40258a1f180a0dfc0a543df8c36182421184c2877b0b5c26b81228297157c0a5435d880618441fb81a906b90d866cd85331cd90d763b287630ece32bc03984030c3610041ae85b3143e0d841ef83bd18b204cc4c5895708af26545ad43618eca1d8c3b38caf150601cc1b083e387c631621dec7630eca0d742d98a1f001e2a0c201861b0c2e10041ef8c5908a60ef4022813101a50f7e3b187650b66287c3b38caf06c61a7c03987590806186c200864107be) (q (ReplayFast.packedGroup 6 0x39d4251858f135126d62988dc6936719145a649b1a45a117a41ac6370c7620d24d6c64718f126a68fa8ba48f731d943b187b91841206e01b841d102e206c442885710d61f6c33e863b03f9269e3b48767189a32743238b4a911b1da43b3888c8eeb00343ba87da934303243b3896f0f3e2c5445886450c86302a4cfd23f04711f0601b87c09333205c49cc741110a21ac33f48af915e24e472948af922e22ba4cacd3f0c5648fc6934991819218842c4858f08ee34da3f4c7690ec61fa45d1498da40615624c5c26f0499260e5f486c318d525de3b4876719261b0c5fa49558c2e184429387671cf6392c7378d731d0a245c28986ed1905254e30b86110a4e100c1fe81930c12155c7298e751af6369c74685130a662b5c5f78155141124e672285351b1d24de40f88690cea228a48bc5310a72365a451c769114524561a2817e921b010c3fa49078a6600d442c4901808a1fd2476c3dd1bbd232e31487951c3122c640f87690ece1e843818b151862191c60447a18ed21d9c3b287a0915f39d42998da691472d0c92f8c44903f1d9c3b18073136a207c3228c5691371c2444d84f6913f1d9c7258e7b1d1239bc418853110f21b0c5a2925f188d225e3208b9e912b361c2998e0c912747bc10087db0fba215c401881b10e6106433e86410c8a2d4a434c7690ece21a240ac6430c8a2e72124c6210ed21d947238e11006e107440a88990fc24864124488f8eca1d8c5818b010e022bea446cbc315fa191c5cd48798ece1d8c0398c990c862d22434cbb915f2190c5db48658a72216242ec62f0c461d9c3b186170c121b8c42e83088fcf1f9c3848803113d217e192830890bb04f40a0855890b31074425c00d102a22643b5484591324d0a418c7690ece20c45ff8be10c862f8a41bc7db0faa215c44c88450fc213dc005824e8ef71dec10048358c722ca2418c7690ece2c345878641160d20a6064840107fa200411f4827812e1d943b18bad17561c0c380928090472cd459b86411641207e3b38763136a2d62403c29b1c3d1ffe3a0867e8feb032400a452f8ece1d8c29747ef8ed21d9c5d48ba70c822e5a3f6c765168e497c62447e998de19d4634452f8a5e1fa436186c1170d1fa63b187670a5e033c3628bbc8f9f226443447c58e821e623e0d26f04011ef63158dfa8f73323c3818c908f6f1f5444c87e12432092a3d1c6291cc618ac1ee8de88f4332a45aa864718a51e7e064861b0c2e27323cec7070e0a01c23ccc7670ec601cc31d863716b11e463bf8c770f131c0c63a47858c763272342cdc30c421da43b280970cd219ac23c826d0d091e0e747878187ba37ea2d9c5b3051d1dfe3b28763182e30743808c1a84bb16cc12e472f913210ec40a84188e43025c90f425d88020fdc31087690eca1c8433540c98c4618843b487650ec6032438d872f04b91df63b1807117821c145ca46ef8ece1d8c03886a1178d118e339891701c22ab2064c0c901b618843b487650efa118c377477d8efa188412e848508dd097612e8dc28efb18843b487650c2218242d1872f88ce19a22efc6291d090976064825d0e5e36ec04586230c421da43b287630bbe482438e871b06f2162491184a7094a38543198e4a8bbf100406d83ef057a0fdc1c6877d0bbe2e3414f8dce8efb1d943b18dcf053e129c5d68bab0e06376a395c633097503263be80a30e5603223bec0c90e5e18843b487651a6e118e23186688e5f1154395c6ef013618843b487650cd6097420083f70e430a3c1ee92588e3f3a0c37ac6291d1d1bbe30d86090981032631087690eca0324377866b0146026c12e840107ee0a3c1ee8e5b0de718a473146f1864a0802377c0c91a6e1aa63109238819318843b48765019219aa08acb630e062dca064c6210ed21d9408a80c90cd10456136825d1b76022c31186210ed21d943b1866908f21aa408a871d0e360de42c486aba526093208ac7690eca188412e866908f209b46dd808b022a0a44342c24b0fca215c41886852449045630483f704ba0fbc1c684030ed21d94310866908f209b46dd808b001e0454418882910ae225c3f287910d56071408681111aaa33ec00e80be822b115430886090b46489422d8dcf022a1af633c867700e504563b481150ce62e443838dda8d570fdc12e83ef071a36ec04580130c46092c18483451b6e0a6c6e746a984ba115405346a39cee18a43ca8e8e8d0b376c6e5858f0c52371c3ca8dd284bb09743b186230c421d9438e8257024117e6486893901d2239212ec0a51b86028412e8d230bbf129c6e745bb8b7223b407489148b7303840718aaa84bb029430480a10c3613046e780a50c2218242d18ddb0c421d9c3b183fd07ee16e42c78dc70f2a374c12e807118fe1a945e7923f064509763b287070e024a1460d825d175516e63b487650ec631c463a8c770cea1c0c5d2825d182d16ce31087690eca125433445af972e310433a8c3c8b5b1aac313456d85c604ba2b3c67d08b6487443845378bd21d5a297cb89244e2ee2268d1ed0491133e1a08309079e05d21f0c1bb0f8a22c43cc87bb02460f840d244c789c2170430f447d89d204ba23dc6b30b921cf20d6c1d70359115e0bf817900760dbc0cb44438d2e0f8e0a0850a87770e8c397437f8aee17b426d861e86bb18cc15f4353808204120d8c60110b206f20d5c1ab1236) (ReplayFast.packedGroup 6 0x182430885a10c2e155c3b487670ec60a4444a825d116231cc6388c770d8219d474448958fd221ec74548158ece205242ec6751359208e3b4876710451fc63f88e3a84bb395412e8e908ff71fec70e4837850609a2342ce471d0214c4736432f8192186c30b924e8493048430b86090c6a0cbc3c386850a521b742ac885d10520de412488371c0a12ac70a48378c42182430d812101b6130c06489fb08ee162401788951c46391c722883703fa08944008cd0912b048401780c9095638cc7378e7b106e07f43c4c22510023382124c1210f0e036c1f78401057e182430d84c30ed21d9c5d38ba915ea190c1248e2e8d0b048431a832f0f0e036c1f78401057e182430d84c30ece1d8c20186e3064a0d240e4888d112a00bc10087dd0faa200c44c88730fc2245c3b186230c421d9438e86090c36048406d84c3019218442d084770d0a27ec71987891c79245e09086090c36036c261840307de1d8c3b386e306920724446862306f2478c176891716fa25dc93e8e2292ef12ac4e64917a4fa38da480c3f707de48241c64895912a3812446c0db0ed21d9c3b184030c3610045d18bb7177a2ee4554867301c239ec48988690c8204c403e8b98865f048406d83ef08020afc304861b0986032430b8611054a168495489fb065e1564414888d11450cbe09086350c12186c06d84c301921844152862107de100415f826b0b424aa44fd86230ece1d8c37191e3065e0d241768901174a2df4486c8b11d1d24064808e4b05463812480c89505462732451c6090c2216843b48767174e2ea45d28af51162190c741488d8c1218442d0861b01b6130c3b48763111a381470a8e0d1c3e12ac4e591f4911b0a8c6e7432f8c12186c06d84c31b9e0cbc3f44815911a205457f864115e521ee30886090b4227923c3c78705320a8c71947878f0e3802405c2990126483a3fdce050a6238323f8ce2b0a62388a354c3ef07ee0e321dfc41d073b47dc3f0432f894e12ac72042a58c4618843b287630f4109762988e7682d7392c2988e6e8243188c31087650ec609743d0825d0c4226540b58141121a04820b5c6110c12168409086310c66185c30485570ec6186c0b58d4d1a66350c2618d4b1a7626443a08531192105ae090825d0562010c3fa80c90c42097413581210c6218cc30b86090aae07d412186230ece1d9417c82f313fe04f435b896b12a614bc4aa816b0cea1d044bb89171ca905ae3b1875900e201cc067816b05960efc0e88359054a1fc443d880b0ff60f94197839d02b22f42090c6230c421d943b181210e36482470888cb0c2218241b0c6a90b3d048609083610192240445189a092030d84090862f0192486c6a548a3914609741b081210c4210041fe8741120234fc91f82390f31269e3a080cf103e38441968d9a9343486c6a649998c523a324c6c3dd12e718ac6fc48b19396371a451c12106c2032490d8d4291270f7440dc62b1be91fb63b3876300e632943218b508dcf184430485a282430d8412e8d231b6e04846e5862f163604f40a0862307fa0fbc1a883030c12185c2ad86e70fda3a446d589c11ced1fb6311862f07fa0fbc09e83510606188420087d3247e08e44b987670c461d9435a86210ed219a420388348fa71da43b28073193e1c0c61446e78c5e373c064862104d2188c3e986e71bb61e740b287411bad1f4e91f89728243050431187650ece0bcc35b86170c22149c4ff801101920484128810f084210321b0c25d0c4618843b2876306c21e861c5871c86c3097469186110c120d8435485a28f3f1da43b292448e971d9c41a88a286c31aa41b0863508861b7442e86210ed21d94922861b0c6a182425d83ef08060d84221854d038a05043cf87d286c30d846df44ef8c52393a1b0c6090c22168431a80c90ece1d8c277896f06c2387c73b874b0a5214cc37183491b551d2e7458e830f3e032430b8609131a207c3b387630dc6228c19286750ce61f021b0c0c90c2e18244c6879f019225bc31087670ec61b8c19283490fda4aa424b874b04d61ee4148889506c2206c4d088b10f3a19044d9474b8ec61d9c3718349064a188c17691e3133222544e683610e960a4440d91e50fba200c43986390cf91d2e44987670ec61e844d3867500e2207c652874b17a9269e3b487670eca327c4d38bd30e9632723d0c7a1103e372a3d0c6750e021e846e549998c421da43b28dcf248a24de49b8dca8fdb0fbc3048403038a186c25d87ed112a27344cc829113b647943ee880310e61d9c40d8dcb0cfa19043228b369333186c30484bb0fa516be3b487630b5d1fb630d8609097626644f289f30fda207c92f8701168127963b2876318da31bc3808c668fa703243108267021e042c01c87d3081526663b287631896310c3808c4889df182430885a10c6a032431186210ece1d943b18617027a1564371832505f20bbc13586b70522149c27792a9092e479c40d8e1f112a1ee240dc03724d247923dcc7650ec61ee43ce8c270e023092277c6170c12156430885a10c3612ec4cc8e1f1d0639dc7458dab1cd214cc277881a9333266444a91e50fba200c43989cd0f12276e2518e570a66364a3c4c7650cfe1dfc3ce8788939b39bc2998d9e93331da43b187b91b9e1e746138c230ce63052442c999083921ae442886a93830cb429a8bf293531da43b18e891cce))))) (q (q (q (ReplayFast.packedGroup 6 0xf400a419d8242036c1f78401057e06722efc6ed0d9509263b488230492191c3218c3c84931da43b38c790c8a30fa0cec12101b6032431087690ece1d8c2018267033a09243178e1d1d023a24151881508421fd42538e6708e62c640c784630ddd092612485d18c12186c09080db098610b43fa8dca885b0484310923913f509260b1824911963842197c22503fd092609082a31cf6058c3ca85de833b0674124842d0a5e0cbc2129209102a3842216c6bf07fa0fbc1a88163009203240b3432f82c614bc212854b102a39ec4d38e82854b10a400a419d84921afc09082a5033a38547088e1f065e1d04210881e833b03240b1814104921afc1fe83ef033a17441a8419d8192188413381630282100c09080db031e0a8c73d842d054a188c3b386110c121edc28587890b4611cc58c819c8f6f058c212854b10620cb46cf47898806048406d80c90c42063c0b18141054a188c30886090a16225423985a2885b032421680148b67058c31186210eca1d8c2cd871a8a5b21bc443425d8c56377a124c6bf0c6906760ce86c10a5906760ce81f71576037c491419d9526037c47f41638242036c31087690eca10041f781630c6618bc15f819d0a5209243c3825d043a16cc2978e1d1c7600bc04987b703f916ce12e81630c5e18cc1fe83ef10520d4212ec12102c618cc1248787033a036c1f78401057e18bc12e85b30f1248243ee47898ece1d8c7088e1d0fea1e2437747dd8b66097409081630c6609243c380db07de100415f862f019218843ee8e81102a10a43fa84a71cce11dc58d80148feb1da43b38af51752190c5d347dd8242058c31982490f0e067429480db07de100415f862f01920ff429783510fab01244b047898ed21d9c360867317851bbe0398bc70c862c0a2d9c25d0242058c31982490f0e067429480db07de100415f862f0c4618843b28763092e108440a8e111d0238bc017852f064a08043ee87d51006226443987e10cfe49f43a083791041097609081630c6609243c3819d0a52036c1f78401057e18bc06483fd1d1239ec297881506a210a44b04249833a14a40b1863308020ff412e8249047e00fc1b0c44b08650cbe3b387630d7a0a8c7088e1d1c3e1d040398c7f0c862cea124c24904ba032409080db02c618cc1f78401057e18bc3088609054a1684954832f0546228c2538e5b1cd2399c3a088b10fd90cbe7088e1d1c1a382470f858f0e821fb2124c163049210a40b1819d0c5e3a247378535065e367a12ec0c90c42048406d81630c660fbc20082bf04ce100c30d83fd084210b41248239047e09f4097825d0105092606486210242036c0b1863307de100415f826b033a14a431786230ece1d946e7824905462054740852f05da0a9435b8e831cfa1d0437742499c22387440f8741254a387a0cec12101b6058c319862f0c2e182412485b3033a0d84414855a86c30484319878701b60fbc20082bf111a048406d863307de100415f87630f0e2ef43b38bb90ed22edc3178421173219041b045b38242058c31982490f0e036c1f78401057e032431186210eca1d8c30886090b6610ac21288151c2239ec3c484a71cb611dc480885c8f1318bc7408e7b0c66384409080db07de100415f87630f1116ce09080db0c660fbc20082bf0c5e1d8c5de886906c3384473d85b31d01092612481630c5e182430b855b085e0cbe06489608493092409080db02c618cc1f78401057e1da43b18dcf0d7a2edc3398bbc849318840b1863308020ff44cf824884bb03244b542498242036c0b1863307de100415f862f0ec6185c304824904ba10942ad8361065e384474082a30f132eb42d9c74124123a0a197c5af0ed21d9c197881e86c318cc0648e151cf61e24411425d8ed21d9c5998c6918d61fa43218e7a8493048406d863307de100415f862f0ec61084215874b1c2239ec74082a3177a1d041528e8282c7048406d80c90c42100c30d86170c1210041f782490c62130c2ab825d057a0d8434287f1115e05ac14f80470b6627ec25584731ca614bc104881502c6121c09745b382420924318836102d609743f8829f0d0a10041f780db057a182430d84c30c421da43b387650c2e0fdc5d38ba90fde190c2298af5045a16cc33543618c121844310861b0242036c12484c30192185c318855708020fbc12e82bd06c227ec23b87630c461d943fa885d8e3a16823fac1210492182430d80db0986185c318855708020fbc12e82bd06c2188c3b3876510ba082c10487f513fe04f4179888d0d6e1af44aa895290bb0324304861b0242036c26183611306185c3a58453007a005417c821286c318c43b487670ec631a46378c6b0fd23a2473d86c30c862fa41048b3284bb188430487630c461d9412e861106c21c6a197c82310ba1fba0b1c61b0c2e114c19781630101260e72384ab1cf5225609080db01921884133888d163225dc56680df1279097612486311306097444a86090c36048406d84c301921d943b186110b424aa44fd88b10f21260e12480c90c422254135820f0c2e182431885570c221684304861b0242036c26180c90ece1d8c95487b913f63a444c18c6e82d705ac744497781c603a447548958c120924318861b0242036c26180c90c421da43b286110b424aa44fd8917248a185c30485570eca1d8c44a8bad17562e94380825c922f) (ReplayFast.packedGroup 6 0x129490a845a8f5b060c00c802702c21eb40c7487980320032437c383060d0c7e18f92c090d30de412644938926103a433c0190eed218e01a841a90bb14c429a90bc90130b2c404485b8d3604f41a2830890af09b40f9485588b6213621d847908152116422876a904b00c44124837889600fc04148318d3620a609e8308904b129420e43e1839e0f823afc5c10b41118e33c8462836f073c0db45fb8ebe17ea411cb2325fd1fc60b187f0899f04f426743bb8eba0eea408c76113e906960e781a48347073c0d147478eb61d1a3a4c75b0e91049e0e981268247074c09146878ec21a1a0c5c1d10315061e0e88186831307440c447318eba1cc2394c75d0e511a0e3b086828fe720443f947c390221f0a401c86310491f3643187cc801b200c006478d90061e323d7c8570f5d1e4e42b8792901b224442a47f9912221323d3c8910ff1026645280988f1f21bc3d3478b9132219a3bcc8990f15180642d860087cb20341f240998f1e0262006c77900191dae3b5800c837307340dc41bb839a06ea092c1d3024906f60e681bc8a6f1d8c29b447b8eca11ea410c76725ed15b60ed856c88fb076c23e43bd83a60ef2353c7610d4d207e024920a902b01dc4e1480f8d7a4a12099c1db026504b60ed812c8263076c098412f83b604ba0e4c1d5039107160ea81c48d131da4344419783b2065a0c8c1d90321064e0ec81928dfb1d9c37e47578ec61d5a37dc7670df51be63b386f8838f07540e347558ec61d523a9c7630ea51d463b187508e7b1d9439e43df813a0f7a28ac3b30a29201605292a88fbb0f94300932d101d1ee640283e48f6f0f94408880e8f43011421c44c58a62163c26280070012117c377d2b509ed1316298858f098a002c93144c58a62163c90b44bf85460a7c8c242c1898a181c25f42bb85760fac1604169806e05a20b1c64f02c6391c31586ee82c7193c0b1416b81420ac4021810e82c701dc0b581630d2a189a0d9c0a10365058e0b580770ece1d8c30b860902c505ae0b58ddb0243194c09047918d32189a27ec4fd08191e2602389148ee71d9c3b1807318fe1904620476f8062485a1efc64f106d067e4fd84a31a6d05ae3c4816a831f1dcc006416b8c9e01dc313816b033e063c05286170c12155c37f861b0d221e8413582b109860f7c23b88af16361dba1efc6ff0f220f7c255887a8f43029403b861b0c22182417d85a12552130c201c2b10086086a0c7c6170c12155c03b84030c3612ec3d088af008e0d1409e821b02fe0ac40c747a18c22182437f859d0ec627942518e6711621d04648419f8c2e18242ab819f08020ff47088e1d0ff61d043c888790dda08e41ee8e1882d7185c30485571cf63a240b587910dda224c74247918dfe1d9c3b287630c22182464b8c990e021684646477f8efe1e743c8419f833e01dc34b852e8f2f01cc3b487650f2d1e463b287630f211e5e60c870318f5067e0cf878980ee174634e852f8c9e189a0cfc64f1b7e04840cf81f508020fbc29782bf0ba21a1605082688ba307d41f78401033e048429782bf04a6182430885a10c2e155c6ed87b9240a22ba297c6090c22168430b85570c3609ac05080a50986376c4d489b50f71067e6df87690eca19ac03b862705f60bfc12b82510c12184409085a100ee189c348861b0a5e11dc0cf81f50ba216cc34245d192de185c30485570c36005401c8453126e227a297c6090c22168430b85570c3612ec6ed89a90a5e174448b4787822603b2377d23f1bc916ce314862b247e37da216c9991d010a9610e81fc84fb01dc313420ba55a08020cec8570f2d058e34b91f30dc104863b287630d361e82064cab701c2248203bc19d02c603240a080770416005203bc16302820674064840107fa01dc11f803f002901de21687650c421da4335827d02421e1c304861b01b601da13ec42d04fa048406d80c90c420fbc20082bf04ce182430d80778986048406d83ef08020afc0b18141033a03241fe8239047e0f740f48b7d002a39f403b87ee84fb100c09080db019218841f78401057e063c13386090c36130c0ce87670eca0ff413e89fb01c603a435e8473163223cc478823907ba07a474286a511c109f6201812101b6032431083ef08020afc0c782670c12186c2618163028206743b4876707fa08e411f827d025e005415280770b6638441518e7a8b6716cc06f892f0c8225022d9cad10c822b1a152cad301be250a0cec2a50c66182430d812101b6130c0b181410dde06742d989fb0492372a0cec2a502c605043778401033a0fbc09080db057a18cc304861b098618c43b18789102a39ec4c18e811d061d045d64789833a04843c48e2f053e39ea3c4c2a502c6050437786330c12186c09080db098609242e8c6bd1b9d0a966e5840107de067409080db056e058c06481410ba21e1c15245d188020fbc0ce812101b60adc3c385d0854b0a9440a476f808e0052363c76f001908462438472833b067431986090c36048406d84c30c62058c0a086ef04223a047298e8909560922108cdcb033a058c0a086ef0c66182409080db0c620324201861707fa207c0c78789041e084441886c70e96157c0ba924d032d1e26201812101b61884064819d0c66182430d84c3049227ec0c784730ed2099c40a8b1901c603a447788e30c8a2372377c6330192186c30b84530c8f)) (q (ReplayFast.packedGroup 6 0x5c0638e3704961f943c9921d017e116c08984971a8e0f9421c45718d2e1d943b486250cd204a403b842d15b2012c22287670c2e182434d869d05e20d14362855b086e101c2b885130eb11a9635282f1170110b63b287690c4a19a4094842d0d361e5c0a581290ec6184430484850b3a2f0435686418ece1d8c5e3807308020ff432047978ece1d8c2168bc700e604a420083fd0f2e190474047978d3610b43b287690c4a19a424287968c83190c3208b0313f62e7a3cbc7630c221824348869d0b3a2f0448687670ec62f1c03886a50dda2e0474182f50ef910b634d842c8e3f18a4708442d8d221c7c22286970d221d04216478d971e1c0c5df477193ba055c55c475997622ecc3528b7e8d8b39d43a08e7686c710041fe83f707de34bc1b192c48bf73a3c3a08e8c8b5f38f43a08e3a8ae335f43a08d7a89df031c71744d38c2e182434e855a888b39ec211c4230c520f747424423903639ea1f2c60907de04340b881c486c70a7c14d8d2a835b1e3440e419f873a092a094c1190c36182425d816300ee1da43b3876508020fdc0d68e5b1c82389c72f81291a1a023c0cf866b04da0a3c1b182931c120a6c01b824b0fc247ac0fe863f0c762f0a1b1ce411cb6186c30b8cd508a611042d7419f823206b472f8e5b0c36182425d819f163216ba0cfc119035a067c32f8e5b080e26f4379419f8232058c0d686251c4e04a4686808f1cbe396c720861b0c1212ec03b87690ece1d943b186170ce209b4205843b08a6067c5878e09053600dc3fa824b16361f848fb91eb0836080429486c50dbe399a0cfc7690eca19c497188f50de504a608c8163035a397c7138e410c36182425d87690eca185c24a86690816192c2298e69025234dc0cf829f0ae106b66e781ad094636fa14ec0770c96354c27741ad8c36185c3048119097611142d7845302c601dc3b4876508020fdc26981ad0c9619a43358495051e189c34c86930aae1fa43f8829b0ff60a4e1168b0e835b134c30d8609023212ec0b181ad1c7a38bc3b3876307ca01cc31b8c7e835b186c30481190976134c4078617088a16bc229804f02c61d9c3b1829d05260a7c1b1807d00fe17ec1f2807318fe06b431b81291a7d0f961fb83ef0cea0e343cb43638536203c03b87690c22182458781951c3e18a43cc8e190cea1c043ca859d18e106b63b387630eb218441fb807318fe251450381d309ae04941b1842307ca0e8c0d68a708bf70a6c14f804f0ec610041fb8b2b1a9a387c33a8129045a34641478dfd04de2daa269c61b0c12046425d87690ece2e9c5d4863709a515c63b28bab0ec62eb41fb83ef0e060e345c644d38ece186c304811909762ea43b28bab02c601dc26944458232186c30484bb02c601dc3b3876508762c8c25184450fde2eac5d484d39c5e209c741864b1aa61dc2222cb230946186c30481190976058c03b880f163e38bc0ca829f1a7e010c10b844500e62ca4597444582c638bc149829d196a203c3b387630eb2185c1fe84d30cea204463f887d10fe21d443b85711006210c99384450bf6013c5e789e9032e2dac50383a106c61eda597ce8300e61d0450e8e8096571da420083f71c7a33ac14f829b1a9a387c094822d1a320a3c6fe826f16d12ca63b3876918f2058c03b87650c2e182432586690cd6354c31384950d321a4c9718557179a31a435286c11d192c8e7238b1f8c36182408c84bb16312c6e35e87690ece1d8c5e18673178d2c663b487670c7218f45e186bd18f12c563258d5296271934108c09f04212c3e01e82168b5f1da43b185af0d7a2e6c3398b9e961b023c1254b0780562ada57fc64d08e52bf61b586fa95f3003c097812d05ce021a1cac60d0c0a16042bd839495e716fc2d14ae98146005256cc04b04352b4e15d82bd00960b6c10c4ad187b2071a563c07f06e6065a55bc84b08312ab6087810715570b740994aa380523c6a54ec02900663b7254bc2ef03d92a4e09e83069513128c22d4a818946216253fcd9b1b321012534c5350f59299e34689c294c715ec0cb4a4390864b52520d2730499219e0138866910f09b4443485790ae0932508c1c5021d28361d682d90809280e6e38dc5080927fe939824a93f7112c11f486f8d360c6443749f98b02064a4fbc30b03e127d629687d893df0c740f84855806221524f2c03303fd276e09c904a939b14c4451474982721d2243cc4dd08691d260148878838307043a4486983e60c1c136886893970db411f49c3863a0c12480c901106527060a08308936b49dc43949b388b6487444449ad8d321424283853d12dd1eb609b87ac935310ec20d49a78e461c741eb8536934305041834855894a21524cfc479081d2656206843b1145215642a8418932314842064867826e219a4c1c239010125be2c985970c3d25ae290840e92ab1a642854953804e00640c74943887610224a0c45f256a13d249bc02b08352386470845a9247144c2794921833a1f9248bc3af09e5245619680330401240693b824a91ff112c20648f386c61f72478c44708692386470882e91df0a7c12548e1a48613ca465c4d908151056251841491631f341f248af892e485a452c299005e0802451c0370835227e206840b0aea171c30f489988762256286840c91271f8c125485f86f2217a448c29904952236220841a910f08740f7487b8062) (q (ReplayFast.packedGroup 6 0x159a1ccc1190c36182425d435b82c613f2102c64f0845052e3ff8e8080eb372c314807480f3031c0b1811900e201dc30d860908020ff411c824105620814225863e80eb0e64234864f023201d40a5807902c6031c03b840107fa189c3458e8f07ba0d6c0b2446988d20e620a5c16302961844304859e8bf7080c37045af812e4a02216c4970f810e6603a80bf80e210041f78a1d057101d608c87650ec6184430485af09da01d432580bf0d1a0e6205fc0bf00ea17ec3258629085918fe26084348bf7025c325807105221da43b287630c5219ac334826d08f2092c3f2921d244a162438d868d1ba5134e04b84d280eb01d437a807508020ff41fb83ef0c561e022d7c0750d4602fc2d792750c9601c414887690eca1d8c34689e70cd21c7438d826d04a211e42c48e2b244a025c48045af8c9601dc3c840bf80ea0464734864b017e1bca2b8c21d13ed134e480845a80eb01d412186ff02321b9c35484d30b5e1f4c31b85708b5f1da43b387650f3a1c046198637186d134e37f807504861aa408c86e709a601ca0b2c5af02c913f6038840107de0ae203ac07109fa058c327807513ce094c12e801482cb05943ce87ec88d3193c3cf807080eb13f432780710ed21d9492281190dfe1b9c00884fd02c60f7c03a84691b9d16be3b487670eca16bc3ce8701186630dc3218b1c8b5f1d943e985710c862d3c3818b168ae31d9c3b28ca30e0630aa234c4fd018e1d044b9407580ea11a451e8dd289fb1bfc08c8e330b5e01cc37386a909a718dc234c7670ec632943ce8c38888b185c3048141027a156a211c6910c4d0f9603b840107de0af415c804304310f7603887690eca193c1f2866b04a20f721f2c6ff023201c403b87690eca1844304864f0c4e19ac12883e509fa16721eec79d0eca1d8c1ee43e58eca1d8c6038c510e06313a1eecc0f0e0230321b1c119246a399a17ccdf51bf21ffc6fe427d8fce093a12ec40107de011402582be817f01dc6a9407980e21da43b2924500f101c6038864d017e09f20cac2a3005e07f20b7c03f086d01c605f80770a5e01c2094c64f0506027413340f790861802067c6a708d20ef2038c129017e01dc313864b0ece1d8c308860908020ff41fb83ef00e22b6437080f71cf6396c7178e811d0638440ca8741019e0cb453f920d0b3a39b42c78bc081ef04a403b807115b21d9c3b180bf0dc2189c325842301ee38ec70e829b1332387474886110c1210041fe879507ba16741f28df881ef108c094807700e22b6405f86270c9610041fe862901ee19043a08e8f1c3e0f746fe823904422d4c3618af081ef01c421186290ece01dc3b180bf0dc204a456c86270c960d8c07b80cf02de38641ee825c82df0114196829b1b1638dc09e91ff00e903de2d78741100d01c609480bf00ee189c32587670ec61844304832500e2052c40a86df068e1674294816f01ee111472f82f91d15111619280f702de1844304859d01960c9417c8e8f1c7a39dc6d58e1f07ba025c14d813b006637f46be820100421dd217cc2f908020ff47388e0d1c560f748ef8deb07cb08e4110888e85f30c943b387650b1e0be46c38da31b161adc3208bbf05da1c0c5c742f9827613dc41f91eb0c560be44f288ed1c310be63b487670c7e1e120b7c62901ef396c7178e831cda366c70881950b1e04ec019877a80e3111409480bf00ee189c32580cb00e2495c06587670eca184430485fb01ee39f47178e830d6a1adc3ca80970e821434176859d1cda35bc3be858f02721af44a040f781960c943b3876301ee38dc74780970e8201cc26986370c72222458d8c57243a31fc22f93350f3a0be461c40f78c561d9c3b287630c22182435b879507ba0bb42ce8deb1bfa163c3a087d30c6e3292065c7a31cb501c60078325025202fc03b86270c9603dc24b8b1b094e10d422580710bf605bc06586370cbe101c03989bd07c905be0078e7d1d0634fc3a0809b00e901c631486a11d023a0c3a0807081ef022c1928129017e01dc313864b0ed21d942b884790ce209b407b862909de05bc7418889110648743f1845f0f3a093207bc12904e6004c0078325017e01dc313864b0ece1d9430d86110c1217ec0658e7d1d061adc3ca83dd01ee0bb42ce91ff09821dfa065c7690eca19c404580130c561a9471b8e8f1bee1d04145879909a6032c44187e310d11a9631587670eca1adc1ee89e90f8a37f22b8c08b001e116c415888102de15c42fdce8d131a3a022b8c40107fa0fdc1f780fb0c56134c3a0878289a701cc31b86c881f739f4741874101f6125403a416f8c523a04741874100e21a8436440bf825201dc3b4876508020fdc31286690cd615c405f804b15b2085c192849502de0a3c11686970d3a0bf41a28015011618a49208cdd1d02366c5348d6e82df04a43b287690c4a19a42428077017e012c10b8ad90cd6186c304840107fa09fc120844b086a10dc26086d909a605bc08b45b3812e116a05fc5710e3e15c422280bf053613be316862909de37c22b8c6911ba510b62d98e36817f1da43b286250cd204a403b87670ec610b40258ad9092a15c40398071178e01d43528e7d017e225a2b8c4450ae21a5c34d86910bf50f963a08e8e817f1d943b486250cd2121473184951a2e02440948077085a012c10b8ad90cd609b423c840107fa112c4bf8ce50482) (ReplayFast.packedGroup 6 0x2be38a8754815b076c0eb80ad015e234a587c369043120461b6836504310f763108235080a09ec4088268821b16fc2f283dc8217042c007810c9607020404384e90ad92bfe4758155118d2bc6703832d1b212b6601884a510b12ae61b281f08ac3021c040857709d218222aec5610c0a157251ec5770aad256e1b3895a944b00ec0bf4a1d890e102a506c6250c42086c10c830506120f3416d836d063610124fbc57d0aea10da17bc2f703e527ce301860f098127a614482850809279e1d8847a937b028c25a847290f321d443c8688935b0b7c3bf88750ef5266631892dc931b14cc279497f85c607ba4b9c4e9026125be40b841880e700f4039836f03e101ce040847d00e5257e1578404928309fc33649218bd21c5c3a9490d8b0615fc20649018caa0f4c1e580be911f029432a887d03e607bc13483a5111d0ea62f286090aee0ea247dc40f08ea102c2be85e70b7e136c30448f58caa2054402843508721f9e2f287e691db139409948e184fe19ba44fc5f115a1225e2c78940910709a413381ef03e621f41d28882911f1954063826711070f3416d840490fb07cc1b681ee90ef08d40f8477b80961dea43ac4e70d1121b61d8877290d308b441dc1ef075a07c2413c55502f5206e02584388ed3193c13d83f303e60ec43b44815814a11ca408c3a503e5203e2c784f6900f136426048038dc21ba43fec5790df91fee2f987548feb18cc56c47f1830601ba3f7c3b508091fb62cd89548fd309ac1d382668fcf15dc26347d3894e117a3e2c52d10d91efe141816c8f7b120c22486088f57029432a8633009602fc10b8267079607261b387a282e30b0402583d50bea0b0426081c90c66136c0b88436818f195406347a385c20e9c202479f842e084c31083cb04d51e5e02187968f3b360c661879983b6076401e879884bb07540ec825c8f3308b40404797856204120bec62f02f90a76049800c819307540ec91f723d610744f2815902ba25a202ec1db127a075447580e912261e4c0aa80c901ca04ec0a8802507f60fb41a88203041a083c14e843900ba019c3cac00d103a106c6de479383b607540ec89fd118e03844be47858d3a141a3c1c66b0cda0ec43c0c5cd0e791dfe26e877d85be1a223bdc63308691dce31087698cde19ac3b3c4e30d111d962ba85ed0c111d8e38b83088eb3166c23a474b8d360c1a38fc31d06051bd63ba81fe87670ecc5194165826604b416e81648de7028c32884748dcf15e437d46d98aea13e42ad46c9875a0e9c4d0855a8d8b04fc2a686950a0d1af61ba86fc8d5b121457f46a98b0e0ddc0cb46a78b0e15ec37146a58aee16140bd46a38d220c6c18146418b0e064a0bec0490aaa10e20bcc179002205f231fc495081518f604e8267079a09a231cc5c10b8e142206bc0d701a60b8c098407180e2283230fc071113d186e03889ac8c2f01c44b744c780e2131a1bfc07106fd1846038933c8c1301c430f440580e210122fdc68905be140613c826689fb01c41338217043609e41b3840489f700c420c44ef85362e52234c7cd0ff911165c98b950e022e3a211c4ad082706ec08e883a880312d423b43fd8bc60f243d543f7945605544b243ef944a055c4af43e58a5213da1eec4f90b3d0ef607080df09a50e660d283bd06c7274c3df435b883221342d9430f8a720cb40b442f9950e2c2c0ab898e853b2a4459980e111f509761a2817482db027406a41658142099a0b1c04b0431048692184f482331d0444d40ef924203ba065c7011589031e0528268817f02941354079887601de2528031242616a203ac04b086d01ce01e822d010d01c608c80cb024201e40388de31c5d01c603c84fd143a01cc05f849700ea10ec20584790b6620ac3e780710522134c0908077018e189c325849505f209bc234412180ea10ec03c840b00e201cc03b80c70c4e197c27e825d086e02fc30d81190c12130408087670ec607bc00a82030dc2111207dc09724fe16ca063c075087601e4205849508f201c4039807704ba10dc29480bf0c36046430484c10202125c14887690eca1894335826d09a6103468380150a1a13ec048813511c238aa03cc07300ee01d421d807104ba10dc08c86090ed21d94308864f018e01e4313866b04a204840b180fb1be20594280859c81f701cc038825d00ee04843278627061e11e4121862b09de39ec73e80fb0d163a020b1c40107fa0fdc1f787bd1d05052e11081fc817f01d421d807100ee097421a40738296391c039829d1ca901ce0a58e470732392c0b180750ed21d9c31e863900e631e405f874106c5052e1ad8075087604640a589f30826128c2208ce1081612540b6865f1036092611681ee82db01c420083ef02c60af40218075087601dc3b487650c2e18241fb866b0c4e0a3c11683e5010e1d2c36c816d0abd052e03882910ed21d941ee814b0cd619a4136847909a5052e03a843b0296197c205414b8c9618941ee809706b60e6403a8071052201dc3b487670eca1d8c338847909a6116c41587cf092a0924137842303de08b410186e10bf639ec0a58e828bf710ec220877319d633843a08ce8849301d421d8d1308d211041248cff045a32e2234c62b1a25108e325862500ea10ec038829100ee1d9c3b18df105f217ec12443dd82c601d421d8071052238bc205849508f2341c0488e330c72)))) (q (q (ReplayFast.packedGroup 6 0x6dc398814711562f5412d831d034a02a405a828f16e913be0eb81db0cb6197462e80d901e233e21f2cdcd07c21c0c3a08dd50c4e373427783e5048a19d45b8865d193d13be12181d70c9a2ca46e081db244a117c23c8673193e29ec32e80b7173d0f96121864d16520fec1fa83ff07da20bc419924324ee092c27782b9068e270418486e9140604d41f244ef84da075c0ed8bbf14a2196c05a8b9e87c330bc61486270c9a37046e686750ce616ba0d5c47b048637641fd83f507fe0fb43488bc31b6a06ac27785d70e02162c2b983e10c4e19346e08dcd0572163c14d858d172515ce6da824307fe0fb46e682b9053615ca1f0c62103aa075c6da847b04863764305861d07fe0fb46e682b905361d143a08b9115422e4c5238dd509ae19cc3178b8d0976130c06d80a307c211d405a866716b9162e0eb8dd907f60fd41ff83ed0b62162c530858d9256280a2b9cb930cc6198448e8b5c89df36d412183ff07da373415c84ee83572f0c6da8dd908f61a441218cb107f60fd41ff83ed06fa0dec3838705179a280c2c5858f0b1a370432686271b9a0ae45e5829b03b2271430c83fb03b6072c30e83ff0d122f140d584d70ae62f1c35786fb0daa0c0a5e6cdd90e0a1c1c5e18db50d220fec1fa83ff134224ac18e8daf1b9208e41108b5a979736d412183ff07da373415c829b17912f0e6ec847b0d222f0c1be837b0e0e2f2c479ccb10c32182c1fd81cb07ea18741ff83ed03b2280c2c5858f0b1a370432686270c6218cc6ea86fb0d1236f42ab8531192a326450a82d709ae15ce2b988f297871a441fd83f507fe0fb45e1864d1b82163c5018bcb828214842844bc38c32182c1fd83f507fe0fb45d88a030c4e18c43198dd51b9a36f42ab87410a62309a5d8c1411382189c28583451631297612183fb07ea0ffc1f6864d1b822ca46e6858f049a280c3f08141138222042858325068e14a46ea894f8e821b324a3c64d013e122c23a491d84da076c0eb80d919f202e405a8a5c88f737640ed83f50c2611ec494873d0d220fd46ec81db08f624a41fd83ff07da247449583071406004c2c78dc1124f19345ac491d87ea184c6ec81db08f624a439e831d11b336bc464c62b1b9111ee0eb8dd903b60fd40ec88d91192249c4a88703129e247423d8bb1128d24760ec81db1192075c46c891d028e3542495c141134211ec284492992521c14380892a925324a4383895686c70d8c09346ef8146076c0ea8291020a010c6e6829b1b691176377845c977311046e44bb7894e0a7c26940cb81961c143818ae28197032c5604b9d8522076c0ea849717392ec60a48d50973f036467c4b9d8216038c6904b9b8dda37225ccc15506b222c40de4b978c16187405080a509812e56243821108ea26f4308840a97130d941a84b818a62248a3b6cb55006e207420c441589461034207843b08f21db420a4b7f93ee18222e2c5c514652df62e283b29123024c4484b7b86de2de62c0819696ef0ac410b4b73853e19f240ac65510292dae1b886b10df92da6171813296cb148c292860896b3121423a4b55806e00325a9c43709b610e25a7c3b505b20a3a5a6c6930c961c92077c0ef049d2d2e23a84d908ed2d16325868d0e661c8a5a1c4dd0d1105be225816e9667009425389b0965f170420684e107510ace18e86910d750aae15982ab08092c86243847083930f2c0f981c903e11d9626c86990c721a644aa87650a1113fe1c383431381048635685e708e902b60228106800f184c30580ad09da167c59080ad0b1213fc24b8b2f0a1a11840058007081610ec20c812110312cbe92384fe965b0bec3134b219b7a13fc230846b137a2c84592cd21011a33e2590c1db03ae022c06944ff81164acc0ed81d7011619542328adb01a613fa56dc1db03aa0ffc1f6810b020e010c15c44ff89fe34140498cec951707540ec8bf515b605545074a6583aa07645fc8adf02aa28524c9c17502f201242ab492d8a6214cc6d244ff811e023469640c983b6075493d40ad9666032459786190c160fec0ed81d50c3a0ffc0ec808b19f202346908b370f2e13fc11f84531b7a24b40568461020e01045328e0b19ae39ac2ac8d95044a2c944c98157151529961ff83fb047e1874344860b07da166c3aa8dc91b6a37346628225164124b66e48441198902b60ed81d7015a24b40558a6489ff022c0ed81d5165e03245998cf9011a34843cb8b3703b2001c01c8b27020a041c10e8291092e118408b80830876103c27f8e4324d6382a593c1db03b20202590cb2d164219cc5934b3783b6075402284b5020d2cd621d8082966711640644b2f8192076c0eb8db9011e4a4467c4b2b83b6075c068445983b6075c94840c981921164591cb23012e02546964b239c4a024c69a44598192076c5918d35011a11646854b238192024404a8ced0f7f076c22cc4950f7d032606481db03ae022c06984591b812c7e5918b1e819303246e2808b02cd11660488cf8862307540ec813f0621032623c8589008600e40228041165237041fd81db03ae0ffc00380911afe33e46da8cc51b7a373494b84a3046e36bc22c821f019220aa594cdc1012e36e2591c097011e342a58fcd05012238923ddc1a30372273c3dd4b1d87f60ffc120803d04712c6e1128dec9633186430586310c66157a469c1db03b208740308089196d) (ReplayFast.packedGroup 6 0x17de05284748baf121413945b989b6102a2d3c4ab05461f02155c3810555169609e83048b1b169c30185a48b1714e420d45738c620d3c10d44ef8d2e0d2418244d78d221ae223dc3b106e21cf430686fc888b170c39e444387561c3439e43e585d22d0a1f0d0152042128c80c43df83ee062419a87f70f610e66310847f0816136c23943318e2e17a43aa42718c320fec30e83ff047e206c229418b8292062c28c93190f65096e34992d2848b0ffc1f6826904ca028415f411584fe0992078c09f08e9032e3188626815b02b45a28dd10c523722056c0cb015a36d2065c0cb1b72193c08a80cb1b72193c0d981d71a42182c1f680f10ea637540658db907be33e46ec81db0c3a37343a0825b0ffe21c490e82451b8213042d48945016e29c212dc497094e06de4028dc0815b182c1f680f10ea607540658db91bb218641fd81db07ea0ffc12d8d21014237340db8497100a02b40838dc10b1e0044020804514061a742af850a836f032c6dc864f014209a413f8daf1bb203c46ea8dcd04d60a441ef8cf9036e1ffc438921d07f60fd41ff83ed0122117c22d858f0c5a11e4501896b1ba10456148811484b7036c0658db903ea0fb432783ff119236bc13f82bf04c909160658db9024b193c0528b5881e3032c6dc864f0c160fb46e6875501e202b45cb8125036f2d646e04125819636e43278dcd0c160fb43aa80f1015a2e5c134827f1b5e187422a84bb0c5e07ac3168dd0815b07540658db907be33e46ec81db100a370409284a7094634846de80a1015904960ed81d7127e31dc60b8a6d0e0602d405b8c7516ce199c62d40f187da07546e681250522032c6dc864f1bb20fec0ed83f507fe07640788d21014206cc1348db504fe36bc0db8dc10b1e280c34a8245020e03240088041008a331411b850b1afe36f410f85290946265c54681550f810916305861d0976152422141b7819636e432780a116b103c66ec860b07da1d5409280cb1b720f7c67c864f03b60fd430983ff01b60afc31881eb0e7a37444948113198a1e6407841ab83b60754567893f01be2e920a3c02d136104960658db90c9e0456132827f11b103c63168dae8197032c6ec860b07ea184c1f6875508f6049439e811501e206ac2228707028d06ae6e6860b07f6076c0ea83f50c3a0ffc1f6829f053634846da810b0dde010c6e084bb020a163c0098a0303471a5495340f19b9a37543a080f1028f11143828bc881e307540eb8dcd1baa1d0412183fb03b60fd41ff83ed173a0a7c14d8d211b6a042c377804304e23704594821b020a085c2c783250026026c5018cf90d3a142c183852925c61b3407889b2822b37446e6861907f604546ea86f90e8232943508ca6822b37440ea8dcd0d2e04545e08ae3053606dc1a38db4822b373408a829f0f1904560ea8dcd0e861d1465881cb03b204542228ac113d630b4164829b0e4e2e646da834717b504566e6825b0e062efc1228675022a327c32c92948197090c6ec83f50c260ffc1f681ab08f6049439e814701961c1c6e682bd0e82036c0d18dd481970dec1be8dd1048618641fd80cb0df20cc438286a119490cc66ea8b9b195d032e34b80cb194e0cc41a389c111e50cc61ff83ed0571032e34b81d507fe0fb438280cb036e0d1c15c41b783b228641848bfd027a05546bf414783aa37640d581251ba20fd4309873d08f6090c1ff83ed028e30bc5628c3b0e4e06dc34b82b9068e27045ef83c111e506de6e8861907f61be419841479bb206ac0928dd107ea184c39e861907f606dc6ea86f907321c040a34399973630da0dbc1d503ae37640d5812507ea184c39e847b048632c40e583ff07da076434b83990bae1c0453089ed15860f246e682bd057206dc06d9295068e29745ee82cf073e2e621ccc24307fe0fb40d180db05790cc63508c388357182c1f6875483471afc12181d51bb20fd430983ff07da076439f847b024a1cf40d1837d0e06285c57085e303761f243d382b903ea0d1c5fd83590661068e0ea81d71ba2186430983ff07da07645608a5f13d630b41e485e30b7a1c9c0dd87c7253e068c0d28149016a02dc60f8b6318220ae4293865f0d2e2ec20a3cc2d0d4230aa092c691035611ec6ec814707320a44092439983aa182c30e825b01b616e46e6829f17822e943a084c30c5e375212dc1db03aa3484085827104b62f02138cdcd0c16187414d86ef0e5636d212dc1d51b9a076c690810b0c42182c30e87411baa18bc25d80a316b104960eb8dd9048611ec34f81ab028e04941bd837d05a2096c16b80db04e217dc2f185e114fa32841cc80b51b9a2c344da867e85af0ffc1f682bc84b707546ec825b15c509c613882d18c3a0ffc34442719962072c1ff83ed03b209c450c8ca105ae2e645fe820f057109c66ec825b9b9a06de1ff83ed0e820ae43188dd4824b0fec0ea83ff03b22b044f58c2f0bc60f240db8c2905ae135c12d81bb0f96274c16881250d06013c0308675162e2e3c103823e84b7075456083ff07da036c06f82bd171d06de0eb8a5f04b62d8c3318665185a30442de83a3016e06da12dc1d714be24741cf80b50cc230b42de81b78e6209c40d24147835611ec0a383e10c4e195c32c891d16c5051e0d5847b1bb2090c1bd81470c3a0ffc34483e4828f1a7c0eb8cb107ea0ffc0ec8a1914fa189c2778ca70b7a)) (q (ReplayFast.packedGroup 6 0x205262ec6730e961632629c22918a52cde0828b37021123ee34e88fa98b7193c1354c598086084a62bc697061122e634b869b0ea11cb639688b898ab011c1a282128fe71fcc45c4c5384ee07ba628c0110d220c741828c4f83920c1a626c68f00221f9c2834c4b8d1e1422623c68d0d761ad42c183710df503e606984df01f2035a0a7c1830032053a622c0490a86065c0ba4c438cda19a4620c3b5187f172439e4c3d8d1e14842834b0788822c1a61dc5bf0aea179430447e798761032241c7e709060dfc23b4c3b881e1f9c2844c398bce182261bc299053e464261ac08d18111e1e9558786867b18c419e43dd84660f7213dc62304f52dde00c8b768edf02543b7418b8b6e062a1fec75b07f90a4e01e829290af028c42b465b8032196a3b2c6510ec901ce1fc8072965f2cbc20741b58eba06d25ccc0451731248634a89208cb3194c32c41218c9a0482438c62f10e10976023825c986701145744c31808616aa617c651133130b6302859e98571ccc38d4c29892e11ba221c0a504fe09a4336866b0912110a3d0c4b50f4123d602288f4984f1ccc9774c25805e3f52611c7330cd5308601b84f324ba106a603c68d180d191614d81fd0c8a19f260fc1cf03a20532268c1f103e6087413684d103f930760488f9693db163c25189ec81971a2c0654c1b827a42ca60cc7330cd1305629a8c14982f0c740f94c15865a300a29bc6230e662d1438e877307d614da13ec74104f9304e18e929a980b1adc43b8c0498230a6480f4c0f8d1a4b6a606c2e70471302e136866c98131dd491b47f18e661fc45a24c078e661aea14ec02f053930162bf86fa9807163c4a78b8f09ed2ffe013818302c10cbe014832e97fb167c05641eb8c9e07aa5fdc27f03dd2fe60478f4c97eb184c2d048838c9e220a5f9c29f049d2fa689a80951fe12f9604b845e9107004c13f8882820718bc00881029667025459948938536224a5f1c5ef0ea92f8609e90aa97bf04f48174bdd864a05e2563c093158d1fee3fd86de97b704f485c4bd9827a42d22e5c5cb01ad0a4e3cc829297af02540488f48823b4a840de811d11712f3e14d87770fb61f945e748578e1a12d442b89bc97ab04f48574bd3864a19825e8c29b179f092c44381fc979b194492a4bcb8d364b6a149c869052608b4124821903e20b641e9881108092f1e19681fe978720440384ba5804e00cc78147f18e360f443ab465b804e1fc217ec097012a403a17bc6bb0d6a0dc4373427b80220bf417b827b0cb5040e5d28573020605f42fa8ad08f2319443c842a5854a07ba5dfc13d2159040e0be8ba5020615ca5cdc221005e2e6a563c02f158d2ec609e90a6974b0d3c2aa887104321a840bc4b9f82823faa5cec54908712e6e3ba8194897312e425886089733153c25c8438867b0aa419e4b95811e3df219ec2af06792e4e0138eb297231f6c4f24ac78eee2b1a4ffc02d053e27fa5c7d24911112e360138ebe91eb12d438688f4970311dc5c084728ff71b941eb87fa970311843bd87e70e0915062a0843696ef00d42208183044a01ba5b8c22503f92dae28984f486d70dac37e4b67879e07123b7c4a50edd2d8e0a0912e96bb00d442585ce88b7484c22d4b5990662a2259bc5f503892c860a08f7e962f02347f04ae38b9e49744944ae18a2624a256cc08d0eed2b3e11f81ec958f1f944484ac5a4c213ca561c5332562173a560c53108352ae610e80809543085c10d836704812a3611187b894fb15ec0c84a5f806a297a32cc38b04d1021632c80848b0b16140404a7b805600d47704a6180662982538c3470dc929b629980350839298614d89fe94bf14cc930892890c70f640e245cf8a66218a2c2d2d70326161404240d181a203542e78a3294bb101499586190ab1294629487048ebf11dc23985e50ebd291e1b886fc94330e943414a17827627b6299803524c527ae1a38214938b0f4c34149c186460e2c1b2868293670f4c03849a1879610121d9c3b301a9265e1e583cd0fe9257e1e6821a867b101419e895e931b00f44afc2310431254e7f48fef09463f9a4a2c73d0ce124fe1b4819292570f6c3aa428d897a179c2f6823c850f0a34143840492430504490492982762632490c347060924761a285a491f7050418248f38b7e171c23a4181830201ba464c38b0ce51d962cd873f0eca11da43dc589047921c62aa8049086d215e3f3847689fb193c27e4855812a21520c5c56f031520be04a8ad881df024c07743fd839a0ff240dc09f17291ef609c8b8080e708b403947b3888e1ef23d5c8fb08e51e7e09b89528f2f025443d45b989b216e23c6c3671571048624281208d57025c3554785855e1e7a0b2cb6902c91abe3d587f4822b193c08a447b8d5e11ea3acc04316ed08f634e83e2847708f41fc823a8e8b04fc8f84743813e2c8227fc69509fd1b662f286d88e7f19443ac425d827a0972398c0a10f2d1c7e348871e8e5700dc0fe41c3807e070a1ddc5bd077517de32a85f68ae7011c2b944ef827a13ba198c3d106611c9e2bf8b6a86230124188470d81462cda382c633103501d631980748e03160c35e464182821e121bbc3770c811bbe1e88920817f195405f46a18b0a2b1a341c69d138119ce34e89a08cc31a4418e871f06f2215a32fc27f03e5196e10c821b045608a44af465986e6064a32bc4df025d) (q (ReplayFast.packedGroup 6 0x192253fc74b03b607541ff83ed0572042c1fa86190c16184c2cf80ad071a1a6c32586270c5e10843f8830c94cf0fec1fa83ff07da29fc3148da09387182c0ea83f50c260fb40ec831102ee05d42cf842b015a0bec440d2d307191d2e37c808b002609b4138820908c6182c0ea861d03b213046968d291a360a6c2dd824b1a3e1f843f2831102fa05dc0ba8881249234e46a48529064a04e427986cb0a1a144c37584d71a891be6136827108c60ffc1f682b903b607540828b231a5a34a468d85bb12c2347a2ddc29b04961f848f587e503b607640198867191e2ae465d4463807e01240228cbb1a3e2c8c6968d291a3604dc00c8a6084e3082413686190c16187430980db0982118c31786970b7609c437c80ad06f21d2c19286270e2a1b843808435081a00444e185268e030fec1ff89fb13de1c02138c6970c5e08242a48431087208f401f862704e21c4c4f787010dbd16ee231860b0c2616ec2a485a3047916ee1f6860b07ea184c69344638c3a0ffc2dd868908c51b0e2d180ac8b7709b40ea81d900920c4409e8175064a16ec36183790e972e2c06d8b231b6a00bc10087d70fc6091c6dc46f98c16184c2cf46c38c16184c056874b0b3916ee1928b8b01b62c8c104826d03b607640f4808115e2092c3f087e523d648741769237015a381c2c487d288c70fb430587571716187406d84c107fe0ae4104826d0c320fec0ed81d503ae07641a88463136e243c5258aa5175a2e0c0aa8d911a5e369423c80b70d861d0467a8ba91b5216ec53386f897170fec1fa83ff07da35ea57ac1d503b21094214813d02ed2bc6305861d01b613041ff83ed05720fec1fa8e25199a4b1425382a318d50826136860b07f6076c0ea81d707ea18741ff83ed03b20a3c6b985bb0c7e034c007809b1a7e34ac325862705ae082458c82371afa1094317842102ee1a243ab8caf0e66359c6c08d7b0c320fec37d846318d62e9c57a8ba90c86336a231c3fb07da0d440ed81d5094e118c7328af1171536066f9862b1cf135f630c861d08a5359e6b38d249af70a7c15192c498d7076c0ec89b7121e018457a4b198c32187496c84528413076c0eb80d3013634fc32585bb1a56189c045800f0c7e10ec30c83fb03aa18741ff81d90896020411c863104121bec3448cbd195e1ccc6e48dcd163218c4305861d097a0b5c6358d7b095635dc71f4d7b8c6235ec27d8e211c9a394414f86ed175135ee40b87e31af623bc7124d7b902e20b43f1845f0b1202b41bc824d0c5238d2635c60b0c3a12f469a8d311a92347c6a28d770dda14e463545bb83b6075c00980d28357076c0ea85bb035535de25184a71a6134ce699845e9a7f182c30985a31a7d35ce1ff83f51adf12541474bfd8c16184c12b8bfc9ad700bc0168d849acf18b46a24d639a8635426acc4ab083935561fd83ff04722c9a688c227044a377267eccfd0c5634426a6c60b0c26189c5e6869d0b41352e5c4862f2529351e14c872a9a8704dc6bf4d3f815a0fd41f6838c9a7734ec69b8d4e9a7734dc09c8d949a6f04ec09b8d689a6709342c48379015934be6ce8d89176e347a695c60b07ea184c1f6869b0d3a349e2ce838d0159348e082810b008a12ea3cbc7971c9234c45db8e208f2f0fec0ea83f507fe0fb40ec84d31c624b146968d89094e0a8c3cb89b702ae2a92269cd231a8234a414d84a309a5348e2528bb709a60a6470948278092209a68ec69706093466170823e8e0324343808a4703e12ba601c8ae89a2f0f441c64d138d22270a0c8c5810321343e2e385269a1b08ac18a81f09a0f183c22947ef83e207cc11487ee9a0717b42ad4cff921a1bea67dc62304120c124bfccef04360f6420244d7863a135a119c23312fe0222674cce9032533de0f887a303e528661a38a19124127ae31889ea99e708f463c85750bda157a3fec631068e33ba10acc55042a085c1a3804b0abd1b9e34e81410dce2484393831d0ffa1902373c6fb0dce15fc2834cef84320b6c10d4ceb86de23ea674c57b0b02141a672c69723c231dc2bc8a4698ff011c63f4ce185ce04ca66ec1e90d750dfe981837e99b315d42e4860899ab027c2d14cd187a60f341f483e706461a4418443d587aa05ec99c4cc787621cf262fcc5f038a071c660c04102f532f601d817499730e0c3a54cb5a242448c2c7912c9963027c00a4caf8c4219a2655c2e3051d316e1e983cb18b532a6272866c994f13942054ca385ba099a64fc4e5081109de13b8c9d846607ba627c691063a313a56cc02f15b13266246840a992f14d427949298c660a4a44ac8951251325649488990b9d324e28f8c4a9923023c00e876a93430d944d04c8f853607f2152c023054926ce1b2865913664a925a2c7330c962d1438e85e90b7e167a646c34f008e0862641c691060d31fe48e83450c460862568c1410d3a1eb43cf83250f1e0c14185814e8583440c87c858f21ed05c616081710bea2b443fa4b7f96fe130a2aec6310c66157263ec33f042531ee17481ee98f31a740a0850891c3193c4704b7b8b8211842d146c582821b142a6834909de28945bd8178902b20542c64c778d2e0d1c31886e88f1304f43c44b898d062e243394c75905631ce3e787fe98e344043a090fc98d3125c3564c67a6061682631c33906de05d2630c55d0ab615dc21a4c5f827a071240ac5a10b82) (ReplayFast.packedGroup 6 0x20ac41991eb24ee229493e892d864a0de43414913800e1624252845f0e9620aa487ce030f2f1e5c93e49059a12333c14c81131225118e2318e0691bf379c3158e588f7b32fc00b8cf08f3b076c0ea81d9007632f40bb8081064a14a403b478b801e1ab20a9c1db03b2054a38dd1f7126d12f625e8cba8b77121420544d3921e32ea25ec4ab19bd0b5e0ed81d900ee0202104c019003a32da0cfc1d503b2067a05ec01d001902e60ed81d5041202e416b80bd11be03a448142d783b607540eb88d101d2233205cc1d503ae02e407080b71441082610480b709a508260ed81d7120a02f446a40638e4e1b7a02ec06300ba18c412d8d3e80bb34fc16b806300ba08243cc826d0c32182c0ed81d50c3a1a6412e8d63018a2ca42af8641047a4b4c325850d0b1212ec58c810b0816083c23c868306f236e43558d9119a639946b28e3f0a722b4216bc60b0c26167c69f806304121a6c3cc860b07da192c3ab8b190b761c6a02ec0630c32182c30e825d00ba0b5c2ad84c10e090b5e031805d0c66012c1ff83ed15721a740a082d700c608243cc878b047a1424294850d0a4212f46b686291ae912f6591813715a2336c3148ce285af018c02e8633009609741048b2303ba09b43ce8d1f1b2236246a7802500320b5c25e87e51a861dda3c9c4a7053e1ffa25ec26d049609341488379042e07a433942d78c32182c2ad8d3b0e0a00343bb849710661f94699405d80c609741048b2303ba0b5c69d805d0f3a347c6c88d4f1b1a365401584a5003224b442c405d8412018c12e82d71a761864305855f0c3a12f43cc81d7127a00d44e1805d19a632ec66b8cbf094a1e4c5358149158901764e1803516461ef46b28d1b1ad2129402e47bd93862c8c0c188670f3e1f9492187930f5a34b46a48d39064a1ef43308d44938714cc29c8e72927b333c6988e511ac2390c0c185350f250b5e30c806304ba182c2af82090f3208f42c482d7199e38fc6c68d61026e00644ff42d784121864031825d0c16157c11e8b23154a16243cc82d7004624f44e185391cca339c6a48d79094a04dc00c89b09387018c12e8a66927b1864031825d0c16157c11e8589127a347c3b78d90927b082430c806304ba182c2af8641047a2c8c30e84bd0b1214343cc893d0f261dbc66981831ac924f665d8d1b026e2b4216bc2090c32018c12e860b0abe08f4591861d097a1a743cc826d03b607543c58af10c420b5c58c821308160c9423c8a7f13862ccc59a8539159a24f406f8ba2966b34bc6c84b339cca38e45db8e8695e30ffc1f68ab9857a085a3c5c69d0282018c10481e919f61e2c3394aa58d3a0504031820913de0c746418cfb0f171e2c3134a7f9a3e352429c8d1f19761eb468d49ff999e34c45998e4880bb017402c8858921f110469e48d393be276436089e2906b00643bc876a897f12ec15c810a88c71294694427187f60ffc11f419f869205d203bc3fb03b60ffc0ec821d047e2cd40b4406380ee09c41368062828b0a647184063801e022c231801303aa07640318177106a14a47038dff1c26380c4128b8b033d018e0ed81d50c16187425d83ff07da0ae4085800f0116118c4e18d6b11a605140318299053e384a031c08b001e076c0ea81d9049626dc4878aa50fc247dc27d841d0876018c0ab8083198505161ff83ed0572075c0ec8e49097e35846c68a4b136e04dc0a289fe9387242471f8d771c91242625284ab1cb9234e1ff83ed0572182c30e84bb03aa075c0ec8e251c6238846c48d5f094a2e2c09b8a4b136e2a940a2815710b120d60ea81d902ea05dc1928529106a38c42d38e20906b22443cbd1ed1149118e0ed81d50c16187425d83ff07da0ae40858d311a8234b469a8d291aee0a6c231874b251d1e2e38c8d3e88c7350469684631a351be6305861307da1be4056430d93de0c32216c29108591d2e01b81d503b247dc8f5841d23ca14a45ee46f99712167a376c15902ba25b2269c1d503ae292c06f8a2882a700ec041407784e20824136860b07f6076c0eb83f50c3a0ffc1f681d909760ae456d828b02a6389471892c51c4234b46828d770546292c4878113016e333437c8b3500ed054e104828b0c16187413884bb15b62c8c1ff83ed057209b40ed81d702a6134c3768e491c26350468a84a505321d2a376c4d307fe0fb415c81db03ae35dc3768d2919da0a6c3a5ca4b016e243a376c3ff07da0ae40ed81d703b22e2c1258a4b136e243c3f080b723ee47ac6808d090e56234c21d84fa82a7182c30e84bb03b607540ec8d0b1c7e381c72e8d3509560a8c4db890f154a1bb40898153026a334c9268d9089a7134c6988bb71c911be61ff83ed0572182c30e84bb07f6076c1fa81d91c4a38c49628e211a5a35dc3cb82a300ee00ec4db890f00c63332376c1d703b238fc7038d3509560a8c5638a4b136e05146b241f98fc247ac0fc427184e23732324cb831212038454f4645847e07c22ddc6670815118e2dd8d1e84e3182c1fa861307da29fc34e82710c4e192c1c686c284e329fc104826d04e2118c37c80130e96076c0ea83ff07da0ae408583f51386125c045861907f60764310862f084210ac5a18d4b0df60d44041823d06f20e3438888fb047e1624334831d08f236e412686ab0fc239647328cd31c0e39848f5878b0f9e1bb411286491b222e943224649906a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc59287c10ed902e609e81d503b20d2465e8cc503aa1b141fd83f507fe0fb4501813d0172244c40987d123ee067c0208023001e13bc185814302e62c943e0876a82e7050c03b81db03ae4a5c5958daf04da19220a1c07703b6075c00b801b19f24a5c6d740b98c16184c03b81d50d8a04f41a4869706120e2c2d081d902f214a40cf80410046097420b88a3092e201423140b7806e1dd4395407784ba36d405b8077013602e40ea813d015a07640078175064a0de46dc87971a4102de05b8cf880ef097405b807700ba04f405c80ad06f21f545958d091a02342c6828467240633b205bc14304ba02dc0ec804106a60fec0ed83ff130502de0ea81d900ee04f40a1804102ea0c940548b1f06a602e40568379016e0a446dc81731996332412787e123d607ec1108cda82e70d4c0b98ddd0c56383a0b9cdb9016e0a441a981d503b201dc09e8143008205d419280a9163e02e405683791b5e00a4137821f03f2091a05bc07702860d4c02e80b91b72076c0ea810b092e0ffc1fd82371b5e09bc05b8cc5043e36d205bc0ad06f2076c0eb8a3111ee02dc3908dc0828701dc0548b1f06a6017405c80ad06f205441fd81d503ae0ffc1f681d908da05cc65d8d251a5a097400b826f056e08dc694824d043e00a43f287df15de2a14518898915da1ddc3e885d90b620a5c0a181e707361eea0b9c46d06a601dc02e80b902a20fec0ed81d50396075c1fa83ff07da076412e82b7046e05cc65992c5199a378410f811311fa233c45e88dd11f223dc2d8839f0bb20b1415087bb03720614458417387fe0d4c1fd846d04ba08dc1f682b708d201dc02e81db077a37746648299022605cc47c43bd83b607540eb826f08b2332c14c8903153228ec05b83bc88b3076c22c862b0532383a236c35307f6076c1ff81d90076020412e823888d30d4c03b88de88cf129414c927d0e961f821a9c07700ba07cc0f7813d017202b40ea81d906a60bb40ba435387f60ffc023924a80ef01dc00780b9124d03ae0b98d111c1d01de09e825d017202b40ea81d902ea0bb44b0809f090a01dc07583ff07ea0a3c05683ed071a19442378b430cd903ae1fd83ff0c8901de05c80ad07da0fd41c68651090a11bc24b81d503b204f40ba832502ee14a40cf825d01d60de430c860b03b6054c040843b083e155c63c852106a601dc4878e2080ef01dc27d8e1b1c1e385c40c852d0bbd0d4e694879d1a610cce0ed81d9106d0a365808b3901d22a520a2cb8b028905ce10f8b1a81d7076c0ea83ff07da028c1a9825d057102e60ed81d507fe0fb412e828d0172028c15c835281730a3409e825d03aa0fd41f680eb0d8a1a742cd838d0612244c05c800f007605cc19940b99a4203ac09e891304ba0a342cd869d07da0fd41c68309064a0ffc15b8015013e119c2368db9114a1f5c3f18cf9101602e2199c3ed07ea166c1c686730c82279c305875307fe0adc6dc869d07da0fd42cd838d06120c94690859b000e0a6445287d70fc611a493e8cf91bb2076c662811312321c0c48d40eb81d60ccc0ec81d5027a14a40bb804902f20d246ea85311b7911a69078b2a88b3044c137890286670fec1fa83ff07da280a075c25d051a04f400386190c1607540ec85f9064a05e44c98175197a1554011845901d6382c6808ccb002e0ccc40e800d0272356a199ce03004611642698d591c2503ae14681d90c32182c0ea813d0bf20c944c98cbd02f215540ba802308b2134c34b830906f203ac6668ccf066612f420e4333902e1f8c93e40eb84ba0a340ec86190c16075409e85f9064a264c65e81790aaa05d401183ff07da0adc22c84d303b618740758e211a120a64089833308a6242a199c1db07fe0fb415b81d9117e0fec033823f11f103ae14681d90c32182c0ea813d0bf20c944c98cbd02f215540ba802308b2134c075841d114612ac2208e7881d704f419281d90c32182c0ea89930d2e0c241bc828d07fe0fb412e82b702ea116401186bf000e076c40e92710666044c07584411c5a0a643958067117d0cce40b87e324fa3412075c8172556204c1c88151002e044c035806d06be07dc07580ed0bc20f040dc84690665134e0038d3919da32ec698801709a6211409c8d1a8c93087c0f345f984ba0a3409e800703aa07642fc8349033e1a5c4138cbd0612008c1bc86491a5234b46a0829b23f9192630c861d08a60ffc1f682b7081611843248b8b028a384a324c1db03aa19222fcc28d03b6075c94883ff07da097415b828d000e162432685f91a7234a46768d1b027200741db8029006e32ec6988d4d15ea054a2fcc28d0c9a04f430c860b03aa07642fc878b02ee00542ab8d4d08ce2bd420547c1827235422fcc1d90c32182c0ea813d13260a3412e8589092e11b400a8801004601240b985f9120a1f0414c88af1c5124160ed89051c4122be3e09263053204e46af45f987f60fd41ff83ed1c163574701813924c502e60ed81d503ae02e42fc88af16be02d452448af81be038c564428d8c16184c2cf8dc11b720c446de891303aa076409e828d008205d4192817709f214a4003858903b600dc49b88af021524de14891e50fb64a0c4ca442d8082076c0ea8353085a041a489c25d1b690a36188805d04ba18741ff83ed051a0adc6908db5062216240ed81d70532244c49b922508f202e406c8d08926f) (ReplayFast.packedGroup 6 0x9c14b829104ba36d41a387f4817718bc5e6404d8d2e182c1fa861d07da01340ff838d022e4a54957825f04c202ec2608dd91b8a37040d58d20822f0fb41fa804d03fe0e3430586130b42044c69b80570c6218bc1388dc51b9a36f4299811710b2125c25181b6822f0fb41fa838d0c16184c2d0808b124e0e4405d8dc104a202445958cf880c70fec1ff922f03e248c4206404d8d2e015c028860b07f6076c0eb83f50c3a0fb40a08d63009a02b463c823d071a148429485490eaa018c13882010dba0c1419192970286045c2618b251b7a201442c890912a5050e1f683f5015a050c1c64201815a31e42908063047a1524294805102821a5c94a92af04b2097c13080bb04020bb40f992b704e201446b18057082e2cac21d8b250f29080634b86e10e4e0c12031c34719ca2482026c1410d2e182c1fa861307da168c0268631068e4abc2ea404d8c16184c2d181410d2e0b5c03192af061a18bc6be804d05221a5c00380511ac6050402b87770fb636d41008325060a0c24128811f07f60fd4152840d0a420c8a026d2af0c5e01441a9804d023d018e1f6860b0c26168c3aa81d703b64a4400380511ac6015c08983f507fe0e3415c8683064a36d401980631b7a1ddc3ed83530499018e33986970c5e1524031864085af182c30985a303ae076c948800700a2358c0a0805707ea0fb40ec883715d209c416b838d0d060c946de87770fb636d4126d1e500ae0934452829b1a811066242864d0cd10b5e0ec81db106e0504574860b0c3a029416b43919b820254690435383b6075408580a3072211846be840a85af130c35642099c42489471f40bb8c16076c0ea861d1a4502e636b86b481630fec1ff862f0a9227ec21b405783ae076c02b929100bf12541a9405780a20fec0ed83f507fe0fb40ec80b900be015c52e88370161017e05c8cf900be082202bccf9003a015c05d8418817333e400e80030002076c0ec80b11ada20dc31480b91aea14844b5840d08f2121421d8d6508b6128c6b8420999fa007400f8d56816308243de405f803a005c65f87991ab607640ed88371ac2044c02886190c1635a42ac853300be0b5c01c8d1b0b4e35c202fc11303b607540eb81d902ba0fdc0588afe80b71434571405780ae33c465f81db03b220dc04180391ac2346c02d84ab1ae1016e305861d0986076c0ea81d7145202c4473405783aa076402f805700b625d220dc60b07da0c2437187170ea902ee00e80170176101c294811303b607643208cbf1ad220dc2998d608177076c0ea81d7017623340598a268177076c0ea80bb0162239220cc1db03aa075c47580b11455105e0ed81d901122c7404143bd8e822992186c11303b607540198027061a1cc4665430d861a044a1c8c1db03aa00e4082435d955205544dd435383b6075c06c80d3013a0172199c6f106110cbe3498c77068e1d8a188c6fd0dbd0c36013802d19750bee29983b6858b14d41db42b78b12285a150c38d03fd0a5e3bb91f884e3044c01980351c0509766dc829b1b99093608980331a0a34b461a8e30848f36e44528d2083ff02b43058bf48357182c30984ed0b1e16740d541fb8f0e1b1a0fcc64d0cdd079e27a84190a1a250a0e5c0310eed06e62908c4a833f07bc5fd805c830b182c1fd81db03aa18741ff83ed03b208fc41b8117097d05ce1c6867280a70284029415393be055c5fb40c980a60ffc1f692a506ba2f2a02fc1db03aa0764471805f1175014e0ed81d902a600e4064817300a61084041405383b607540a980390c3a0ffc34487310ca60fec5938053047209fc242866c82e705cc0ed81d502a600e430e83ff0d121cc432983fb164e014c11c8d5308864aba0b9c33302a505a6191830482a7076c0ea873111b2050e1ff83fb047e2fea089c0511afd01de34d838b061101b61c5868280ab01446bf85391ba9014e30581db03aa187425d810680a301b421d8153198a01b40ed81d9009e01dc029805500a2044c45e407784ba36d40a18077043a087c6d7806d08761864309830c828701b4188814280ef01b403b8143977236f203bc07700da10ec09e81d503b20124438817702ea3754294832503fe1f6c3ec92490a5a1b340a18589015a0e2c6ec87411b99050e6e287c109ed044e12e827080db044c690806d009204f42d58076822707540ec813d00da01240ba832502ee14a40cf831102d2044c12e80db004a2c946da8dc51baa35440a187c10e920edc423888b0b1213cc36580ad0a1a144c37582fb05da1ae46e8406d80da36f20b4c7bf00ed044e0368dbd03b2075409e804902ea0c4403b860b0c26047c00a859f17fa02b41768cc503e6012412e8d548173342400e8d6080db097409e81d503b236d40368cc5007632f40bb83250a520b5a036c25d1b6a00dc09e81d503b201b4294817902ee0c9400780411a4202e43ed92830832125c25286ad1b8102e612e80b91b6901b609e81d503b2044c192806d001e05d2089c25d1b6a00dc20d881d24e202e61978dc880db09746da81691a4200dc20d88130fa20e440a180b91b8a0c9447d830b02e633e4089806d044a37220b4c13d00ee07540ec8041014210b41928174817302e4208813d04ba01dc30c860b03b607540eb81d909da155c4c98177064a010401d8db5198a34840a18dd50a6227340b4881d043e49c46d791e5252e)) (q (ReplayFast.packedGroup 6 0x1d4c30c8051009a157c08983fb03aa37646de8cf900aa015c592808f1b721cc41a883bd1b99015e003804d1b7a0154089803500a2015c6b18845087616ea029c007009a36f4089803503ae076c02f929100a61864028860b0abe015c0318d371b8a01740c7843b24862252031c1410fd9017e02f804d000e015c089805100a6358c6ea8dbd1b8214e401a88590946373202ec057022600d44e18844809b182c309805d00c6189c02680ad0176103c23280b08177001c02680ad07f60fb4028805d01920d4403186270c16184c36c870508d602c696985a2809b013402e80630c4e07640ed883707f60ffc08b81ef047e013402e80630c4e045c0f983ed05da0fd407587f480c7013430c86130d221a6c34e852703fe02c417a82ff245e012c031405d80ba07640ed8837000e014430c860b07f618741ff83ed0c660d4411f868901761be4341870d0ab60afc07a40bb809a0fec0ec81db106e18cc1ff823f033e01341fd81d903b620dc31983ff047e07c4179861d0d120fb4003805106a2017438682bf0176047c21780f582a6051205dc1db07f6076441b863307fe08fc00381b7090a1094205405d809a07640ed8837000e014430c860b07f60ffc19280bb0ab61a740a0868301ea0614313823f085e10940f780150816095c242805c830b03d41fd8619000e0134192860b00a202ec2ad868303b2076c41b83ff022e08fc0f741178c420fd41f68259071a2f3402e40f5864a182c0288619000e02ec2ad86830d3a0fd41f686330fea4b64075c25f110102ee192804d07ea0fb405d863300961c143fa80c901d60e34128825f03e60bd431340eb87da0e2c5e68ad300ba040407a81f28193182c30980ad0d06167c5e681fe817701341fd81d903b620dc1ff8325047e07bc003860b0c3a184c1f687570d1206140d581450cea045c15c82bf04a60324128870d0d8501360ec81db106e001c02886190c160fec1ff804d0ab602ec11b820901d6080408940bb8176182c0288619000e01342ad81d903b620dc1fd81d50c3a0ffc398863300961c14120821909822e5c32a80c9165a07fa104c60b00a218642ad81d903b620dc1fd83ff07da0d4411b820901d703ac66d8cc90442332a05dc60b00a21864003804d0ab607640ed883707f60ffc05d8237036d082608981d503b20be2100c20102ba05649634201822607540ec899b02aa2a420dbc3fb07da01441a8860b07fe1d5c15c82d1028a054c0d581850cea045a0a9c61907f61bec1f6860b0eae044c0a98a65170e2fdc58586750c8639e20a9c61907f61bec1f6860b0eae07540a98a9f157e2aec33a86c11d0d054e30c83fb0df6044c0ec815702a6234c4c786431cfd051608981d503b205143b88a8a822f044c0ea81d9022e0d720c2c113030a384a0d5c11303aa0764532815d02b2261a0c2c32d1d0d051608981d503b22a2c0ae81591301045e08981d503b21bb205dc04d016202e634d80c481630fd41f682a0809b07640ed8837000e01441fa83ff07da0134058862101720e3469f8b890e1a012c15e8aa0817302c4310804d03b2076c41b800700a2186430583fb07ea184c1ff83ed0caa168c0568c79047a097c290832311f6090410a8350816301340a0869d00a2182c1fd83f50c260fb40588323187a148431392d91a961424215838d0b46029435640b18d3a001c02883fb07da23ec96c8350809b1a74003805107f60fd41f6804d18f2148419188fb018a0d42026c1410d3a001c30c83fb07ea166c02687190e1e317419185210df61ad2026c69d000e189c30c83fb0d3a1bec02883f507da18cc6a583510e2223ec9038322800f18641fd83f50d2e013405d8141000e18bc2a4823d187a02c419186730e2e0c42058c549028208f4197862f022e1a5c305861d252a2f2c389805d0dbe07bc38080b1086201142604007809a02ec08b80511ac6015c08983fb07ea001c3298b2900ba061405c8323028a07bc38c821d0d060c941a382711b6a1ddc5c840b982821a5c61e85210a121c6438780b90d050616305804d0176045c30e80070976194c59480511ac6015c0ed81d507fe0fb447d89210401051605d8c79000e01340568715022e194c02e86210d2e07cc17687270dc1001e02680bb022e01446b1814100ae0fec1fa861d07fe1a2400380ad18f20e2c2908b2900ba091c191899903de09c46da821d030a1ddc00687db106607f4336814508f234d46a08a891a61001e02880bb1ac6015c003804d0282082419782710eee1f6c34b861907f630f437e841b064a06ac1fa81b707160914464827f138106de0ed81d507fe0fb415c810b036d082602680bb022e01446b1852909f210342078999252a10ec23c86dd00da09c4003858900ae003441988450411091e02680bb00a2358c0d5805703b607541ff83ed11f624844648201864a09c415c877702161f6c0dbc2471b6906ae08b860b0c3a12ea08bc1410c1618742cd86510fda1524242846f0de6130a05dc04d022634dc6e28117035602ec6de41ab83ae076c948805300ae044c01a853303562162029ccf9164a023c0298db88357373424b84ab1a42014c0518ada822f37140898d37009a015c30586130b3e3704056838b1b9a2ca408b8dbd028700d42998a80822f013430586130b3e02b41c58db916520de40898d3700ae076c0ec8837198a) (q (ReplayFast.packedGroup 6 0x4c216480b843e089c832480993c605744c3480582ae056455a41d383a6073c46b47f38e9a1bec1fc8688878b0f1408e47ef8b06103225eced3097a3b1a0e0c75b038119e63f987ed01c619e43f790211d82089454747f3967e07dc5f847ef878a19e408e90211d8208942ec47ed929223a4462891f078e055408e41878292061a234c4690e790a9e0fb82a687930f243a347e7827e011c34e83450fbf12bc18244f98c0e18542ac427589f209d23eac4b1008a111c21947d388f2499a3e8c01d1d391f0623f81da8f7f15fc3938afd06090cc634183310dc51ef6346864b18551eee2558a5e8f6704ec4f647ab91f612be3ce86828193032405182f5095e1ab22c5c0350b151e8e37286e107a22f8a3ceccef043620442d547998a1614243cbc54506c714740ed42cf859e0d8a069c0d316fa03523cac6230d71046629a81188f17136c27481068f0f1a4c313862f08a51dc621b8d0308691db61e783688ecb01048ff444380ea110c3bd47638a6213ca106c623043207c410b820d03dd1d5e2f285a28ea718c468683470cc2086c38c88028e970504003474386a208a40ec472187d60cfc11f47198e421c6410381ee8e331c841ed88b91a1a1c643aa8be30ea218145388c170df91c663a183db0e321c843a5474387b6343445c87210e860c640ec874b85b607ba3a1c303060e080c54b4731812e2e52390c3db1a1a0a9238cc3830716076468682b88e1f0c54038470da506487442a4703826e21922abc43911e2155a380c0950fa502fe34d80be8803028c20046f98c5e1524379c50b06b3141c21c8b530bce16fc4fb81da815f189431784390dd217cc1e880ae830f0d640ac81868de30764152886d03e51406327850087230e941c846ed8bce13640ed46eb82761daa36ec5ed048d1b5e2a884b308651b1615682128d8733a42c0893f19d51b060498bf2817f0e2c18380bf061113ee09b81f303de0c2c10e814f1132196a245c01302a615821cec8ef09560e7427d43fb928e2c4c2f3848b0b7616e4207857d2606076a063c29b161902fe1b280bf018e240403842f185da0bc44d3420f810e27e4206420d841a083c1fd41638c66058a134c64f04fe2fec134826703e621f416d85aa8d5f18a486f406f835a01ba337d121013e3dea324c13b120d19161a287f48c730b744b9461f838e11ba1b1c1a7016a0d8a2f1c2e90d110cd61ab81f7066906a60e885b7029206a2186c03d061904762f180e90cf20472153d2a10fe60a9a1ebc3870e4a0f5c184461d878217840de461b87ce0fcc15e461987b61d420a3c4a7012a051a30bc51d081d184e3348b4f0cd918462bb81da800f001c68945bd8b66025c91640f7839e16f407b83ba8c170ba443a41c78bd6071a304ca9306a106c62f081b08bf3139408945d98bb217e44cd815d131d17e60aa815716151766548896902b22a1a2eac761101116c61e187468b5f401461b918687b3086c1ec83e719de20442d583090d2208640ba817f0af60c8c11681968b570e941e681d88b4f07cc0f8830119f609864af82608b3f04ec85a459d809618cc10b816303e207bc1fdc3d307f515863568927040216ea2adc51b03b5155e92983a90e8513f6251829b0b5d13de196853902c10f7629083dc89a7136c0ed44c789d2102a25fd055044a416a25ec2211d9112e63b082d50f71120e24a840e816f087c00d80b688db09bc00f927316190f561ea81c688d31724207412780ca049a233c36f25ad1196319870516a6179c0ed44638bce16fc28d82ff03b6080446544618026003c21c86230a0d018e0bb817f0b02018a22ec097011e3e4222dc5eb0be208f222cc6530ea9115e2538c7508bd08c6117823103b1110e2f6840b09b2091a216c68f0a420ffa20dc5750aad0ffe1ff850680f3103c206847900f1105e937872a800f001c6274405800e31421ffc0070fcd0fee0038bc287eb001c3f743ed800e33621eec00718990dfe003837e877b001c4d943a9800e30ea1c8c00713410da60038cf686bb001c2414353800e2dfa19ec00712fd09ee003827a865f001c4414311800e2e02186c00706790bfe00384b885f3001c3b24287800e0a1a17ac00716c90b5e003881a8557001c15542d1800e0f72152c00713d10a86003856084eb001c59741c9800e0722138c0071419098600387a284bb001c1d44259800e223a12bc0070f65094e00386ae84a3001c3d5424d800e13f2038c00700e1091e003861e848b001c30d4237800e185a10ac007098d082600384568403001c30841ff800e09d20edc0070c110766003840483af111c23f840a83ab001c02280a3086630ec23b41ab800e12cc30485c9035506de242800f00221ab499a840a835719a40cfc66f030b0b9443a4153896a1ab20a2c58f08b9046609d891524b613ca08bc34918ad044e0668b6881eb0a1463d40eb90d61f8c255829f16e6092c3408c0a8193028c09040bb8062212c27d40b1825e15b465140ad82ee018e1b4819680bf001c09f844b0a9610cc21b8623009a10343a2863909b2146c61c405d892e29b202ac6312529014e325899880a31214207404d8842102a003c04d1b7a044c305861300a601542d180070c320144026855f015a08f469b8379138637646ea8dc11b8a163c08c8dcc80af0fdc52b4055800e37540eb81db2522182c1f6800700a6) (ReplayFast.packedGroup 6 0x15c3de85c10dda16ac1c4869f01be35bc66e85d9081a114c02780e081bf301c34687330d6a0dc4325871d0b5602d41d681d9079e14543de858907220e2423c810b02f20de413680df1f8a1aac7e140e3890212240ed85990e9a1ef2044c0b505b20b8c1708279050a1a3439986b50dee192c06586bf0cd2301c34f8491091a076c3a6871d0f7a0de42c486ed023617ac28a810b05da0bcc94a8209078e18bc0448453009e037c1cf85d900ae03847e08fbf04423f22070c1b5059e0d7c0c540df8216089c0d381b5059e037c0a480e301c1089e085805707860fba044c10b01120e8411380df034e015c1f7c3ef13fa4b3c4bc43ef8992052463240df836a0b3c0a48a2911aa037c52542278216089c1f781a7036a0b3c0a480e19446038446843ef8216015c1e1c953036a052416742278216038c0d382270bb1038e0da82cf01d2038c0a488cc844f042c02b82271de6060c0da8fec844f042c11383c30cf208840a481b51d650f0e75a8f0909563c02113c10b0306089c11281b51fed0e861cf85d9097a202c25f42eb8aca055a159c5b50e51055e3ae85b502ad061e1b8868d03b20e441e887bd0dd21bec3068c2c82b30b9434441578c02210c39441278aca061a08dc5c10bca076a05acc2702ae1ef42e08589180e1ccc325868d0e3a0e941bc81270cd6138c35a83710d3e1bfc58a82b30df61bb40ed86bf01961a242f1862f0daa1b4c2e985eb0b320b0c16f82eb02160bcc1c58b05078e082405a8159034e06d416781d10a1e14440a4811d0eba1ca445088a711564c2c3da8861023623341e488da8237046c266818906be28d2167c1d3059e2b2c06f8ba0859f03840718aa683a724ec3f68910836b208c46188bb01d222fa0d3cfd71fba3f447ea84fd1fa505660e9850f0a22015c0a481a7142a284c4fe88c70eb605620d3c8090eb6069c0ae83fd118213344ea41a7917626144bc8159899a03da02bc05707de05740ac8958816b138c0ed85d306e21bec35f86ff073e074c05a80570a56069a05ac3710df61afc27186ff0b6e0e842ff85650ad615bc16789ab118e02d40da43a183b6174c0d341d383a620144bd815d13ad0e7e81c902f205a40c427e9032823b29bc5418a2d14a629641e1811c834f069c37785b70b6a28b40ae8a58834f14644248851109e4c2c3e188ab0e520e7c1d083f7034e2a0c2d88a5887ef255c2d8892487432d840ae8a9a873f2dbc4a681a714ed0ace34687330fde1ad20abcc270c961ccc33584e30d1a1ad415985c102ad0ace613864b0e6619ac271868d056622bc3f841278c961a340938626856718143f941578bd21fbc0ed41278c961ccc34686b5024e1c8c38e86cf0a6d049e60383a506f21a3439986b50c9619ac0938529184e138c1b886ff1162170438b8b050c820bb415982f307160e1c0ec82e905be0bac1e3888b02f20fdc085839f02ae42fc0fbc62b21b5055e29485d902ae05740ac86fb12da032c0fb439f8a52222c32085890d1a1ccc35a8c0706e2192c37f83a107de055c0ed86fb0ba61664065862f073e132440489d7118227544f0875b099a159407b44c9829220120abc5630b06055a1fbc5c10bce4c221e3c6a90b0e0ddc51285eb03b50e86320888b021605e47ec903521ba431414f89af170a0524522415782ae05740ac897912ea25641d0898482af0fbc1e385dd02ae20244e889d513c21d6c26480f6878f2acc5588abd0743176c264875d01ed049e613864b0e6619ac271868d0d6a301c1b888b10b12170409386ed046e076c2f485eb0bca166438e8b05162a1bec35f80cb0d12178c31786d505860b7c175810b06f21bfc179838b0412064c0e9839f0742052453c8a4f14d6295c51583c707ee04721d0c9bb13b2266c0fbc1f70b5d0e7e831906d212241e427e9082824f301c34687330d6a192c45886270d1a1ccc35a86f70af2160c2c38563184e1704325866b09c61a7c37f85370e3a2c1434482c305d20b7c17581d30dde049c6248b6f14262d1c4a68a7706be019c05a839f02922722093c75d0e52229c45488ad0ff2274c28b812712ca28fc51b8a4f03a20e841af87b7078e29e2093c14913e226ac463899b016a135409341d3990a074c6438b6d167a2ebc5048a730eba0e841af83c714860eea458c3710c961a343de86270d9e1bec30287f0915f1b3c31342cf86e231245b78a1310421e1c519807b009e29dc167894c83830d5c0e046ef8b6e16d453b45378c961bbc29b44318c5e1524218454d88a210342c0808286630d242a68330895f24841a38631095d0cc647d823d0c821c9c198455f8bca157c30685a2815f01241a48697022e18bc0578626912b01245a9488f862e0c6c0ec488b8bd6317a441c0450c5e2e72440c6510b3611ba41cc485267616ea162c13b05890d4e00886dd086d06de360829f18e61f8206cc8f5014a06dc0eb892702421ab402885bf06a501f631f849525360a2c1c7840f00fa20e406c400b8016002414d91fb191d21c63278bfb0c162502436c299112200bc94548658bf2131c670486385b60f4c10182b890970dcc96b4827809618cc10b43d9868a33bc1ec81d890371a6c1c592a500260c1a383cc8f23da031a075c4ab0062022c32685bb090a10ec075896e830b1ccc2058c27030a19a233fc7070cfd042608388630211206629892629027)))) (q (q (ReplayFast.packedGroup 6 0x102c31f850d029a053c1aa839b00ca086410e80690222037404c4065839a47dc015888d0ef20044009855d083a03942f081bb139e01940348111013302ac0838f5080cb013c10e80650972084c04c8aab0efa252a04cc4e309ca252a02ec83f23ee0172035d071012e421a033c83f23ee29b40158847026a05740068533107e1ea43bc84970132019c0488095093212840739067030605840af83c103761f1c3e589cf253e274c0b2843b0cb601ac169812282cb060c41e87a5002204d4009840d081614340a6814f183e0d541cd81a50bfa1ee40b281071fc50596161804f030d039e41f91f7005604d4451843b02f2103419383290a1a413441e87a5107e47ac3d48779030605340a78c1f02be0e6c0dd87c7139e4a7c0d285fd0f72088c0fe82c900d1019e04c84970056211c09a815d001a14cc41f87a923ee0594451843d02f20ca4033818b0306057c2f0842280cf47ac3d480e501ce057c03381fc831720fc29991f7114610ec0c54179a3d61ea40b0806713c905960158847026a05740068533208220fc3d48779005604d40c1816102be17840728165095a10f4266806a82cb0f042094099892e00ac423813502ba003441f91f70a6622348f484ab0952126c2e7843b081a14340b280990b76442204cc83f23d6004409a8013043e323c0fe8291052a043c7e4883d0f4a20fc3bc8183029a01a4055812301321e6a0b2c83f23ee173c21d840d0a1a14cc01591e9108e04d40ae800d111a20f43d291eb0f5205e40b2818b030605340a78c1f02c2057c1aa839b065206ec3e389cf253e02640d28c8f0bfa2a320c5c04f081600440098fbd208e043c0838a1d08fe2aaa0b2c83f23ee173c21d840d0a1a102c21f802b108e04d40ae800d0a66013c00880130152023c0c5903f1f7a410c0878107208e11fc12c825502c9062e41f91f70056223441e87a50f521de40c1814d029e307c0b080ab0332066c1858355065201a410e822303e237bc3ee4179881a143441e87a5107e1de409a818b1f8205e47fb8183029a053c055857100d1062e205883d0f4a20fc3bc804f0022004c087810705ba13942fc8133143a418427d915683130044009840b02f2043c08382ad09ca04cc50e9084830f139431f813282f3406450e8f5082bb20fc299801923ee00ac446904a82af00a45b8415585760b7431e82be8293090411d83670fe904b62f38b7a824f0fcc51940e381c6020a08ec4eb1951044e2bb84e903b503de316919881d300dc20b40e383b615ec097812d05ce0a82070c62b1d49037e2278c98816b08dc4aa4057816a015c332840e819b0f6c1e6871c81130b543434061879a01c202bc73300ae311c20640578e66192c3348c07016a0eb434686b506e21bdc071808903b21d3c3de8057042a103202bcc070d1a1ccc35a8371016a192c06586690dee038c04486d1075a07643a7871d0a2a1ef42e086ed079e16ac1c883b90d7e1a7c37f85d30bca015c06680e101ee018406f8565023a073c2db8113024e2bac5e48cad01d21d8426581b0824f1d6c3a388b5116e20343e688610a76127426581bd15c9044e5f58c8117561d1c396833480c3159415988a12616273c3fb88530e8e044c03081cd02ba06f40ab853b066a12745d640618eba28bc573806115a9044e3ae8bed14b6018460040f7875a0dc40ec83b90d3e0ddc0a880f70566228498589cf0e8e31bc56f8bbd01d206f207bcbbb15ba326c1e28c6c81c30eb41b881d90772037c070835701ee1d1c53a8bb5191632241d183350f4e073c2ea40f7916622d442187a7066a29341dd8bb281c32fc455a8b85078a2f9a06fc15106ed033606f8b3d16122a3c0ae80cc81bf037c3a388b3116e210c3e682b3168e2c4454a828d1672057430e40df96922d6c59d8b57147215943ae8061899603da02bcc070d1a1ccc35a80b5075a0dc432586690dee038c04481d90e9e1ef438e85e50ba6181c06586d10a2a170437683cf0b560e441dc86bf0d3e1bfc02b8061019a037c3a38b49134a2d6c59d8b570ad207440aa40df916622d442187b505662d1c08e89a3024e2c42066cb3f151e2bdc1e28b3080c31afc37f80cd03a2037c027806700c21e1c2fc8931125e24d449981a703a5037e1af80df01c206243d8930b0e8e2afc1ef8aae81c315a42b78ad681bf0d7c06f80e1079222d43da81890ad215bc63240e186be31bc5d68bed0ad20f7a06fc35f01be038407481bd0f921ed43d38189066a15a42b78bee81c329545e48bb5178a1d742b784cb0351037e1e483c5116a1ed40c485690ade2eba066c0cd12b225744b183c512cd033608980cd1372282c1e2897a819b073c2db80cd01c2037c2b28a15078a26ea089c1cf140a281c4db89d514020e8c33a82c7038103862658a1b078a26fa06fc15707fa287a066c22712f9015e603868d0e661ad405a83ad06e2192c33486f701c602240ec874f0f7a165c38e85e5030e18bc2e986070b5614542e086ed079e0e441c483b901961afc34f86ff00ae073c06f8113019a04bc02792e301b617640708149031605e4113c985130225e40d3c4cb05d5062e50a8a0f13b226ec4fe82cb0cee0a9a0bcc15d0aca27544f089dd02ab132c0ab414993ae28240ae897a81c30d7c0c5880515ae05545f740df816a301c1d6868d0e661ad41b881d90c961c7428a83cf0722) (ReplayFast.packedGroup 6 0x1a743ef428d8e6244520e6c8fb039219ca027c6bf1a1a013c348831d039a04d45b18bd50a6a33fc26b86b70a1a0fd4279833f00ba1c7c4cb9120839b0c743488d13051a066c1a281cd07560c1a211c6950845158e09c89228abb164c649455b82722daa2acc497056d14de94a871306d508c60508fe082d7128c14d85368103010c8ff816b0462191c0ec8c5906de0202042c43b0b15020e04280828aaf16042be80828a0b152c09f850488af115c7c943e187c2155c8e484a52371155e25584a7235d15462f286108a8314f417f453f8c56451a29dc4a3020d0f561ea81768a6f00dc220926902ad14ae14f82968a331ef42f9814c8a2f09fc342451584de21b2288c097049d043608685bf259205fa287c27f01b90dae36f836b0dd110f64e2870e86c7012409f854b103e10cc21e8623088e17ac1b185068a07152c09f8049015914067828f3104423bf227dc55502fd067e0cf8cae89cf139c2dd43b58c9a106449383b50cd907fe26d81fe89ef1934621446b8816103c149857d08a50ed61da84448893112423541898d3a05040c444eb813e1582266c6030c0a149a25cc51d052a076c23a846d0026142a259c13f0092018c2fa85eb0879112628d8449081111ae26681d7097212cc23544cd897a1884312840f0a3614742058447099a076c28584b3002210e2265c4cb137902b6056817e89b31a5431784d90346140c203835289d304fc020806289c7171c2ad44d5808a10ca269c03f0865133628d8294899313342f584c8899b1004265c6210f4113260358c32897f14843478502897b151429e83f70952151429e83f70f2e103a25cc1d7052a11ba256c09f009a00542138a1c8953111c20544a1809a32c2089c0a3008a04240898434893b1a3c17b85cd12d5126e247840a893322243d78bfe8913111c206444f8ca2075c02280a3080212d44de885703621794108844f11fe04ca240c3f70a3a2204269840a88fb0a6c1ed435d902625ac1ae8990826704240998aab07d628420dacf0f20da403c86281830369107e2c48c2887531934028848503ae0ea4237841f0b7511b62f285ed08dd11ae30b81da88cb26f42e08400889f012425a816508fe113c21941bf888e112402481db05fe15440df806b02ed115e3148f94889f150c0ed443f8a42015a21ec7450a96188c19541898c66141c0c4850a884718c40d185490312141a20ec5330edd105e9389277045d104e00e801f002e3b1a1fec309074a0c1214ac59505290fde24487c087b70cb41ed891487df3d4c00f902a87bf415400f8f5887b727d436643d78272410a1e4c139027640a21e3c0931fc10f16114822b03b109c609e834504e10f0e05184851072249c20793030192149a1e0c68d0e6a1ada1ddc62922610d9e314911885a31034687840a84730d9c4ad82db07a6218c11c82bf01420b421dcc817108232521d6c13d017d0e8e22d8b6687430aa41cfc38103b106260258188873b0c1c1848b8906ca0f9c191439b8702028428081d8834302543bb40f3a492325a043c88f034102060078087010203cc16e847c845f49f442f88a482d708bc0b54397806212ac1df86c08713144c48b4279894a1312132c27904c90dde021879c86e3123c204428b85160c121b6c36706da23ea1afc5770ab10b561f582d485af024c14c92290ed5068665c9347066e0762026c0110026121c9298a1d05ae0684139804d13ee111c25a84b30b96076a16bc01105ae1884235855686ab1434028433591e615f425b81da865314fc2814327803a245a175c4490a7a10da171c7790cb50b561738b3685a711242a042cf971a3f6a165c373161d0b2630d8aa0858f0fa412042c38066052c15dd1eb0dd50ace15781d8854f1e7c3c7814e854308940ca42958b22076a146c6b70d7615fc57e428b8f3a0c2212cc049188a05fa12ac00f002605ea0c4c5bf13ee0622113c30703923472111c04b0c6608560b7844b03aa1b7421a41d58b7223c20e9c08f08d907465a2805680df00ac03741cf806a1c0a0e6c3670e85070634e86c2837b025422b41bb806613da0d8c4b503a906a61a38ce481f3003c07c414d8c9605320d3c13b16b9069609d8ac281bb03740f940af827a02ba0cdc3e90e41066634d83d68317024c1ce4189809611920c3cd0d0dcd053e09b814e82f300cc5e3416b80861b120b2c0490dad058604988ee82a7028c0a9405f807e017a0afc5c10dd9045e09e811682bb18bc5cc414d8d1a1fc2091c6e50bde1b82083c0971361039e31f849505160e3c94d860b25ce0372072c9ad104d03760f7840f0816279c305867080df1104112806f111902ae01583970e550266438840a80d70044009810f020e01946538aaa80bb00ac09a883f23ee14cc44687a900ba06bc0af8183209501a621d863e80cf1954108405d805614cc41f91f713520172032c01100261e2c556405d881a1434033805d00ca00ac423813502ba003441f91f70a6622340348a1d00d6026404a87bb210d02667e591e91f8901ae50e80a900ce0174032802b108e04d40ae800d107e47dc299888d009e036c0b5806b23d20622034c40b009e00440098069021e041c2728aaa80d310342868fc9011a1eec7b240658056211c09a815d001a20fc8fb8533111a054441e87a50f521de427680110026060c0b0815f064a0f0438d843b081a)) (q (ReplayFast.packedGroup 6 0xeac057803b0d22189c13883c9034a440488f912b22a6414485c8097006a16ba0d2c691015e189c138803b034a1a443138271091318ac05b41a589da0f2401d90f521e6440c160885d214e025c0a2c145109a06920bec3ab09f602bc26c9101227e05f424444d989b213e42e384d9875600ec27d80af0d22189c138817d21f2445c89190492162025c01081cf094644ea0bec52102f90eae01d84fb015e1364880911f012e0eac29d85b1a29e18b4880453ba2a644fc2c7911f012e1a4410a92d91dee09c400d90b90792009c03e43ab80961f9c0a08189075642e410a90510a520c943d68ef689b3174c27d84d9042a00ec057869125b209c42d885d5012e18ac29d45d98a6a203a29dd14720963bcc859858f004214ea2eac62b223116c6276803b21e60b04775903f214e025c00c853b804e0b1226cc21509b202bc025803b21f243cc77587e70282062404b90a7075640fc29483250f59050e01080970285119e25181ce8807412c314904e876f42cc31490b6849b193c02182b10142100c3f48c5b049901f64d8807d076d0bee1a384af14321a0c01e838d07d20fac1e6824113d505f63f3817c847745043149148832344640c1c6292239041e01a82fa815f032c05785d2816f44948a391410f6642ca057c0af020e16dc01d825b016e18ac276803b21ea440c160820521fa43cc3d985b109f902de87d9125228e00dc2c7904b0272008410291410a764462057c215020e16dc01d823b015e0644315912509f23bcc10f84ed0076412c09c80b70b1a451c2c78467216614cc0c18b4114fa2672233c11706f208148a084fd223102de60791192282025c14d80b6832343ec87a8eeb0c5243fc10290fd02d643ca057c4670c5613b401d8ef3043e096c2c691470b1e13e47798697015e42cc0c8904a88cf13b487d8eeb044a0eec2c682c108fa3bac34b80af214e40fc0c8c183133a1aa423381910d71174e27c85c788fa43ea26cc4d9093117061de85490d2a068c283851b0b8e2bca26cc5c1077a13e20ffc3bd0a921a54175843716a610e41b5823709b2185c0ff45c1a1f243ec1de847c8b6f16dc2e084f88b8f17a41b545c187ba12622abc557010516de87c85b5a1f60504216847c82030404412445f912e117c286882b0e5e10322d8c379022e429a2d7c0210b1e0bea0d6c1ad0cb516ae34b87a30611162e019813b0dd629848f581e1191d0ebe04b83af06250cce1bc83328aff2d545ac4573a23245048598097053604ec14b456f80ae43fa2afc033006e42b2083c0cb020e1534880410789f6157c276858d020e00ec27c862b228e163c102914122321d04262829b224a085411d8ef3043e2bec30c8b508ad304ec64b4565812e15c22afc10709f213ec08384990a9f05042a7455584de1c1a083c4fb0076440c2aa90fb08fa163c08390f50657131487e4107a1f608547758029044a40fc2bb81390032429c083820521e5041e04b8107076e125c294832a898b128c262455589f643e487d814108fa153e2908c3d037212743ab454d8c56451227dc3bb162a13e6315862d2285085601f8214893318ac89c44898c5a453a23ec62921fd0eee1dd90fa877b12240af43bb8c522c5487f435f8e8211f2110c2211f0105f663c855f0c8105c649c87d682031624080410387160ef418341018a5208f2065d10d0c5643c2027c175113e05ea01dc3bb009e0404890803b0ad218c41498eef2262110401d804f019615a431882931dde0404890856f03d6039c88a8f7d0e62005c0d38271215d04068988565007615a4027863105263bbc3458101215e009c2b7813b009607ac07391151efa1cc400b87770fca1d4a080c04b02060d3c2b9817d09f600540808170809f0eec89b856900760d7c116804f1ddd0d7e4f78568830305ec10e818084e3011c13840f3868e1a5c318804b02c61ff4111805504820fc4408837501e60c0a091c6310dc21b94091892b0ae613e41af8246851b12644a74087a5da021a0cac697068e0a2a03ec49714a100ee2a69109007615a414681d5224200dc823807d032915361dd8569043a27ba146ceef0a9a411c00c9109005206562b79047027215a4884913301ce0a343b591eb032a323c7f49115014209a22a6d109044a44c2146c56901160a320eac62f089600fc0ea418d831a0b42037c53300dd1166317801103ab10dc0ea854f048d03ce0918458815f1554057403b8ad215fc89b91090ade00ec8578535065a411c89880f3226a177c5c7856281e704ec18e89ef10ee087467f817909ae1f6c28680f2807715a42bf856f226e4424276813d00762004003808b226a411c09c85130b0e448429880371842245c21d801d08160b447be80c30a99161e01d844b11fe09cc16885430a9a160426980c3046605dc07f86568aff44dc2b4857f07750a36134828c8aff3bbc884856f000e27bc8238bd5043a15da2bcc50d184115de09c8535065a2ffc1cdd28702f10aae1558385073515c648b8899108901f600e807d1ef915be1dd85690e9644ba1ddc3bb226915ae116803d0492018410943dd87ba204c0b3406f8032060c0374569a26218ac87b41bb830606ea22cc6e107a21c5422c8d1682bf0f7425f896b05d6057c21c44898a92151429e8521093a12240ed45658c5244d21fac02f18110d660a0869d0a9601241ac87448757) (q (ReplayFast.packedGroup 6 0x33c20885b70076020403f81f50c6a06343158411228e02dc2c780fb223200dc25184f9022e13bc18b904b0556008409c8fed012a26c20c6c07f019e10440fa8635007616dc04082d522060b040c680fb21e600dc25190fb08fa045c2778317207e0aac09c8fe1012a117a07dc4fd06f2045a067c07f019e03ec3158103a1ea18cc87840cf8b6e00ec16a80810b1a01fc08180cf0d7e08c2067c0cf046318ac08c40cf8c4618ac8a3858f209604e460a90b3019e08c412d8fec84630a8c0de40cfa166451c3a081f52232025c14d827d037a0de460d8309060e0ce41a0875117820ae403882dd05be2dd44a88ca104de033a081c5b700760b54040858d00fe188c31082c121ea040c317824121e6440c87d81f5207e04e431490ff182a429c5d891030e8208c41bc870911362274294921d04be1c047f0423184620c241838291068209944474241a2061d0487d8097053609f41bc903f027218a487f8231176214d41ed4231a20643ec3a08309060e0c941b2831b180614d485383410ea207645e082d905b60b7c3358b51194211ec3218ca4810f021c8a541b3a29618bc89341a5a21a18c48a2414da20218c48784143a43a2f9208cd1250c5e4512081d0f50c5e440207dd10d0c664492065d10f0c66449a040c2d500fe00ec07d80cb023202040f5862102060e2c3158135227244948258c1b221a008429981b30561040e3158135227244948258c1b02864462040c08100fe188c03b810301420274045838b0232032c07d862b05aa44e4892910d1f020f8442d801f0c9242ca040c119007601fc16a80fb019618ac04040878c62443a040c6232272449488691190c62025c27c91450a624bb4043814d0e66015c1f98031005600d43df8fed1de642cc35b83450101046606582d5007643e487d90f521fa128c08c8bb114be18a4286856e823300ec03f80fb21e243f406590f505aa43e431891010a6243ec311862108fa021c08c82a9071601dc952881b134e022c3598414823343cc01d807f01f643c43189101019643d487e92ed09460b5487c85310c46021c0e8873300ae0fcc1bc850d0f7e40fc1cb86b702723f841768ac501020692065c0fb00fe18cc065410d892a061207dc1190c5603ec01d807f05aa043408c82310716188c0e8847c846318ac09e855f026a43e487a8bb121e614cc04b85b08233043407d813d0abe04d416a807f0c4600ec87d9139224a412c60d8021023244641c582f0823314cc2b240fb81f604640f5c62b2281053602b850d0482412a08cc0fb0c56043403f81f50c6a0b543118621007644e489284a302320e2c03b81170db642cc15b8724823303ec27c803b22320434892829b012e00dc16a913900fe188c0e8837909fa14440f587e3209613c401086c681f743f408690f505aa43e40fa807f0c4600ec251863501f608c41c587db022e4a0c53690a681f700ec87d82d500fe11f487a84a30c461884879829b03a20de407d84790309043608c862b023201fc16a8623007644e4086813d2096306c0108033029a0bc60e884f8829b0de41c58572821b046427c811900fe18bc01d862305aa44e48a0904b004204e431081d10e66015c1bc838b0f7e446435b80970536162c14b82f12166008c014802f021a3bcc7f687bd029a146422585ef09a9046603f862f05aa43e487d9101023204d45d8903f0a6a00cc31490ff05aa43e403f86230c4200ec0c281d100ae12541c5850d1eea05f41934119807601fc87e862f220243ec16a90f90c46188431490ff03a21ccc02b903f06f20e2c28687bf027243cc35b829b05e2144408c87e10fca429c8f592490092055c279810d1dd614a428c836085ab0b5431585b4861b050401f805f11fe112c28d81c10106070c1b68c0c85ab43ec1ee84f8859718a488842b1905e3fb2135c52111fd097e050825f18b60ce415586090d0a01c4135425f80820c240bd85a506de0aaa12dc0a1240908c603b8325020648dc118424d8c5a10fc89442418272008448b41eb8536128c04b803703d5086610f855483d747a4074881703c2224a0bec091012e3de203fc17d00fe09340f584f880ab1a5c1a38241007a086c10c805502460abc186825f0d460c0c35e81a90c0a1d52120c3470d2e096c00887fd0432048c1ba824084b70d1c68e85ab0e4e103420784e10b06114a126c07f02fa43ec31481eb21fd063688190f909f6429a057c77b0ee217b430a84c080ff0ac412d817d015e00ec16a824d00fe06348959153217244fc7f9858f08390636244832a80ff011c1a2813d0436086467782af009e0b2c1d0824103b21a8c03f818c8657440c87a832b21f10ac610a80af02fa0b5415883ab0776122610284f88777096c01d91011dd63f8485390f90582009c04a82c5003240fa1d5c04b0c8a0d1409e82a9009e058c17dc2cb04810b562e8817c8563012c3ac82b101420854550864505a9096e1dd817d0ca6354c27c417d8ba6096c29d83ab02fa122401d417d84b614ec0be80af05f612622e9c17d01e602ba2e3c62b2165096e12d817c8a770eac0be80af007614ec85345b1a1fa16be2518ac50a1a105229dc3bb22060bec87c80f309f743d43d990fc875705f40578271808e04f40ca41a580563baa0bec4fb075605f40d282710b61136602191fe84e313e401d90f50656440a0d2c4fb02fa) (ReplayFast.packedGroup 6 0x14bc1ac80a702cd0d661c7929b02930c641e2411b88c618cc22a84dd042a012c34e863302820a2c19f81890a8a14f41ac842302921dec2b788f10f3215e40ed83ed0236124c33886c90ab20a3a26ec4630c6617420a4c4c1100e27cc26e81488703314c0ec8319070219ca164c3f30591173e0488095012e3d2a2e3c7990af2046c207446388c610fc2e1c2cb2219153e2468408893b152c320869d0e8a2bcc02f849c88c7050422a84630c5e1702231c455221a18a42a79110815b118c28d8363015916de2f984c08b6318a43158ffc8b5718a477345a98c5218ac8b445a78c5218ac8c045a584fe197c5fd89cb0c9e0ba43c1459b9fee16663159006838f04fc02f81c68b1b18a4315915e837b42a409b9040836f06dc14f852910f606f2146c137051912e628d84b8841700bc10543d9827a0f622c5cd0d0b4d0aee01982ba8967121427b449d8a9612ca23fc52109390ed624283b4844f1a5c11341078276041a1f6c60307d910f621e8672847311fc2074203840608e21d0c2af074115e628d87968ae721d42dd41c1828207022b3c6950df1065631881948a2f193c28b41f9890a07e2169c62f05a509c6318827089b718c4646447d83ba11f20d5c4db03550f6602383d8830b192c0c2453f8a7e456a195c32b22cd06de2538567125a06da0a4c1490c360af416c89448293209c0a483f305c225122b7c60b01c90fb62e183ed18f1159e4a787c50f2515968728f370f5a426a2acc2e105b2085a29fc62d232914ee0168b928a231e4c4da816084ab09549024257892a18fc207843b0a1a095a258c4b111e113f628884fc86bb00841ae40d5892a0352295c6292075146604d92048a231d9474f410d8c960432284c38b03a1140609c903689fb3dc49008edc83c31dac3bb91eb03c113ee25187d3151113d60a0813d219913ce010801b1d9d13c609d85330ae112f67998ee109c212f2271d09110ce4372270ced1026e3b8225ec033052f1dd414b41ad835a173a25bc01f00423d82244c0291d7912063258c27184611e4340856685770aec48a447d819a020223dc68116e50f5625385a8838f1a6402487450a96165c28383d500c62de41f481c688ef18ac7ed446d8eea05e2232cfdb0c523f7a22fc62b1da5112631691ca87ef00841d541ff8c5e07fa1d5c62b20f50ce692d817886531c3411743078c52471a17cc62b21a5078e0f281e310d9050e0a1822e85db18ac77142ab8c563eb214cc44b0c7d05560aa816c84b707d410f8500829718b40a5424d8c563f22120c6930c5e4b4a0e8c68d03a1052e31591d0819b03340a580cd0d32166c328850b0a1215d424288810972136c2dd414b8b360902066c0cd029643e2110c017160d033612680cd0f22028c328859b08ee12dc2008b4b0e7e1a640fa863509c60ca41fb40cd8556052c11080cc849b052c24c42218ca212642cd822104b60b5a110c6990b36115414c824d1642142c17c84850a5212f43378881092e0884074424d8d32166c137862b049a0c1c09a850b0a520bb48a0424d849a04962428448819b07d40a580cd0b3604942ea40cd819a445a12bc5311841052e1fd814a8403080450e414b8672052c7ba814b0756095c00e903e8757052c23d425788be052c7f0829d103a211c0a58fe108be095c1d580eb21f90eae01b81e684af052c12b846502963f8487a814b1eea1a6c1d5846d08f704e481f43ab87563dd2236cad9091608ba232c14b08be095e12b90f488bf07d40a580cd21e5052e19c814a875b18ac82542d78c5a3fc2161c62b232d052e1d6845f083a10540a5813b0b8d052e049829902960b0c16b8f8088bf07d41e48465003e117a232c0cd1ef1117e0fa8465011a07d4066845e875b05441d68415083a052c227c62b13b510763158fec882b007c0108f5482970a64049802f0eee1f6c0a58c1b089d0eb620e83ad003e02342368135027210521d6c3ad1ef111b620e83ad08bd11960668fe488bf446c5cd9118889f1a6c0178777045d107e049852a883b0eb47f24415817e410a1f0c08f1e890f6e42381e687330e648b743bf9f1a007482e433388263a6c00c8f56852f0a6c19982968777103c21d85788757175c20943998c5245c21b6cf89003a415a143c02f1d6508be3ed87e5045d03c624382110ab203c2098c4970b122062093c0d7024e04c206ac28701a90d9601b9265156d0d860108f6883cf121449386ad0b12125c0f3435d8c56423a19cc4ed07850c1e14c8306866b18ac808432b8c5a46a2193c41f09e90c1e01b81d285e303ac2b042ed806e12ac1df80c684cf18ac8d1415582aa099a16fc03f0941095e32884010b32119425a89bd008a113c12b843281c3006c07042dd8c5a18ac8dd40cd8d360332160c01f05810b5e1378ac6858b00cc16242c18c563e9202bc0c900ad0ade0528560819b0294328838b0cb24a9416c82bf07ce0fa448080cd06061ccc19141e18fca323c0f0923a84fb00bc56381e105ad0996132827c856300bc16b42ab8ca209f650e8487042208040784265813e2874929821107320cd212fc62b239d096e1ae84be8483004c49342318c5640520d2c62d237906362cd823d18f215d4328848508da12020a6c62b203903ee31691d6819f02dc0f590fc816f020403f803b0b6e033c05b80fb0a7e131431581a481f7440c262814c816f))))) (q (q (q (ReplayFast.packedGroup 6 0x324207411f890a25aa007c177001e45f42d388130a421ab409082390985003e87d8141001e05dc0b3811f07ba16c407585a883ff1de45bb41c38c6a189a0bbc177001f003c2b08039033b003c35688390fd616ea0c4c02b088221120bbc0a302cd05ce189815d8b1e143495f840e827f0a7c01281d2825f18a4864411d80b2042605b913a81db18ac7c94083889600fc291808309ca04bc1fc82e713f2070a071c44b007e01640b780e30869032e03f80b70195038e2f687710c2a038a03ec58f00f9038e2bd860d01c5034e31d867a815b48741054065a2b218ac8c7405980ca04fc2a58059008a02b425a87a1099610cc31184070a0d02b602c804500ca04fc05680d3002a01942a5805901fe0d8c28d846081a7019409f854b00b201140bb850309d20e54282406580b20114032862f0a9210dc441815d0d2a03b43fd8583077a034a076c059008a07fa069c36b01da1bf2032c059008a067434e814100ca0ffc06981cd0a36016428e82ff008a04243cc8579046e10cc4f3840702390496314904a823b32bc0ac80dc8213111c64c40d380b2011409285790de501960a08059008a47fc34e8189044a0194084837107460e1c1c180d307f20a3c15c811d0b2e164c0b981db0a3609120b9c05904ea1f5208ec62100b231e411e857908560472032c06502e5047608e810a8213050402c8045102614842ae8c3d048a15042a28425193e0422112c1410d3a016402282eb077a04941b88799046e0e720c4c14100b2011434e863303120bac09285c68383343419f8380836f0c5c182419d8142059a0b9c1410d3a0e741b841699886103a089c0970075019602c826b077a044c03241338b1a14fa056c059089623fc139851d0a36123417f857909a501960568991084210944b584bf092212542d185eb00c9044e089862100b2011405184b5080211cc2ca810909ca0a5429e8433089a2c4c09941138d1e016405184b50f42151408985910a3e11c42e682f682bf451c3149150824b0114258411b8b520caa02cc12500b103b61f48754818702340498f7880b3016401d40b3a33e18a48ce40ad877a148461e847f0a7a1514212854f03b50256315844880ef33bc0b182c715a5017e86b862921a5016604a83dd00be050434e8003000211540b480ad07fe07340e0831901861194169807702be06dc08d8173065a0684253923705461f6c3eb819d243a21ac07683d50ffe01640598eac83430ccc00c801d1d4d046e319804b0516167419f83c480ef05a40e6831908aa02b40a08225023601dc22a81a102d10b4e217842882e70b4c00e845682374bb408d4169812a017c07082230619017e073805e81a70d440b4405f80be11540b9869d07ba034c0af8141093a0cdc11e86410b7e2bcc3038371160a0e7404e849501ad0e760e383cb06a20fc41c6437182821a741ce4337866e109c31f43378a8a14f422a869d01a6057c24e814102ce10c436c849319a9071e18283fd03470c8c1f4838c82e70f74069805f0c66012c0b3809d01ce1a740a0828b066e0cfc164832302e5034e0a081c70a92159c0d18641001e034a0e3c1c702821a741b8823d0c82165c2c9851b0826076a1b8c53d06e210c63cc8413888e126a1b8c6d9046e111c1b8405f8282017c47f81c10185034e2cb85930a36076c223848f0862137c06943339eca005c76a42d39eb2005c76440e18666104c070415f8d2a1524317815f0b8200441698b53087216dc1b5446588ca3a4c00c8f4088cb007400b8eae88c7118c75980211d5d118e00d80191f7d10be00c801d1d2d10a676180171ea50fb677a86291de506de0db8eab003a3b620dbc01700323da204cc09902a2007475286291d51054676986291dad026600b80190131031684d8629214502667b386291ec5025622a80ad012a0b540a08099000e119204cc45505aa02641128151018a07d40db409982820b54003809508aa02645f483598c523fb204cc09502821a74062803305aa0f741ff81cd13ce02641ac83ed0c52408414b901087db409c14b901286b304dc7e686291f91082e3ed87e517a1025616a8095041608962a4862f0d32050411e8641000e146c29b420b812a0b5406281f508aa071c0dbc07703431a64969814101ce0ffc053851b02ce10bc2148c99016901de0a088c900ee0e2c18a835107a604520a3c1f11a3207ca04ac45507da050416a8007018a0b540a0869d08aa02b41ff81c101861a740a083ff039a279c04a8099028e118c8754147828e068431490e5036e431a0d0d0ed036e43220adc52b206d0266327827f01322fec33582e90ecd051e873862921c102560e6830b0d3a0504017815b012a04dc8508629213102561ff850d0a360254006818f10661e3c0a3909f029e3cea0adc095065a068409b8225094e0a8c91b820b0fae1f640ad886b0a5a253c365867d0c6e1592112d09d0c52425a0d0c32d012a00bc0d083f50fb608bc0bc821d17f63c4411291a6828f051c1ea858908f212a43cc40c3807e112c1398837002a13940618af8815b012409f854b00be0d64311850b015a0ffa231c62921c5108e563888705610fb631781410b810e3e0198137052d0d662a58895103e130430285f500be140a062c4630c660ef4062411b878a1672062c11b08c61a74062411b88c6012c34e863302820a2c19f84550236) (ReplayFast.packedGroup 6 0x3cc15482c3015e0534161847700ee0c9416180e501e618cc09d862b204a408c75f82cf062229a403e8fc4815f012c31980e3089605bc25080ae855318cc10282d6810f011c04384850c26139c3bf846f0b76187c98185510f11034e06982538c564492069c25301a5013e02586330c8a04f41a282a9009e058c11182fa84a7094c18942c38c6608541a7425384a602e416182dd0c5646bc17f91b885bb02e416e42c385ba1424161425384a601d416e41598832139c0ac432d894a0cb20b6c16d1f1d0dae7c5801d20b10cae25280310a620cac562409d81be02720c5c62b03ca46ac0c591da84eb019c13c82748507037c141436381d63e6c3dd8f6e86c314cc29890d8813b125404e4327885a0b5a141c18d023e12140ac840f0b921cf425983f30ae5027604e82830c9e17ec33642258a66089205dc031001a211c2dd864d090a10ec20780bb0a1a0c9a1afc08b0ac20202150c01b003e0014001800105423a9c17b8eaa84cb2074423826486af02347cc41278ed61b1c8fb882d10a9035e09383b301ad0d56299818884cb2b0444c8762840318841324087840232c2040c1f5010201fc01d82d5016e021c0848fef04f245321a9c02b1d610d46010801b1d990cee04b8bf8866718ac81243138c660c4a18bc12905990c4e07283118c9a121402884190b5a13da17fc64b094e0a7c049848104da05845db87e108f21f3c23d8c18842308c47fc4077809618cc03b87f48403004c1088487040211d2016c02d004e3ae2173cf210c523c72035c01f00d50b7e21682dc80af007c0108f5e801f003c05c8056859b007c00d8ea085630b741cc42a38d5e436a150c01f00363a8a14ed1a30c52469214ac8671e350a1e010801b1da109d600f836080af0ba40078081001e015c27c40f781ee458a0acc1f902b210620fdc13505cd003e0fd800f016107ee007812083d7023c0aa41b9812e0512083c021020d065600f80211ec9019e00f80211ed5003e007801300cd055e8cc8629232d055601a84f0824302dc87e406b811e49cc03541038c5a428a07cc2c322c5003e4b8800f01a707d4065400f92e2003c058c0b703d5028604782aa80d7023c4c540678c9a0482024c60f0c2a149a012c5b521f202dc012800f179a03340814025816e0124052865500d60ba40eb8025007e112c25088010162155c206402585d2122c024802503ea01ac03380e106660282033c0a50caa019a050c02503ea01ac1438fe11dd640fc15181390ed647ac0ab90fa8093012405b4089812e0a52024c2e90092194434d92d9062d009605b82e9009201ac012406780ce121c0aa402583ae029432a90f1004a03e41884025a07e43c47f08eeb02720092035c2e9009202dc0d880a0809343e4879833b207e06e4174806b062643c41e381391fc2022400e8019009218bc94a81d50c9a3bea024c0b722020654853804909423dd2044c02f05360ba4158829d158e0fd420f8357059a21cc1bd837d016e36b46d887b710fe0224317864d252902268808c710ffe19ec069849f011106e6174905f22f206e400e827505be3e3a0dcc2e900d60c4c8788fff005e417c09c83c70eee06e41178013027a01340fd90c103aa0bfa0dcc1391ffe43c41e386230d2e085417f90a703723bfa143c2a1050d0c4e1748153016d0bfe8b0918305360aea0cac53506bd01ae05b82e9091643cc174806b06a2012c0ca800f05fe012c31984a101c60c4c85391010a760f1c29a8355122d0d4631983450c8a2b4c4cb8cd106010d3e0258633068a01dc322406b85d20d3c05b813d009618cc3d084b501e631842f884b503621284035434f986602da174c00f21e9094e242818483574cfc20740e5809618cc07282e910f101d6328804b0c660ea424280510e0a01d44fb81aa81f318cc22583530c8d00960128655014a012c129831109420a4424b80f91ee90a8601280291fed02860508655096a10044de875f102a13542039253099106e602484a122fe3e3c15081b90fb50c4e1a7804b062506c6225821511fe075c0d8434f81c21284189d05700323be20fdd16b1ffe3bfc7c78313053e009463481fa836318840d8427584ea3bfa19dc455016d0cde0a08c3086672c5c7ba428182ee02da0b6c01d20bd04a624a863f050604a431c816c80cf019c65840f9811a07ea033c48700ce0a042fb85c501f10cb644b832b8a1a01e2080c417028620740804317819a43c2189c093011e3d1a0c0c047069e060426d400f801e43f20a2c5330276163c0a241db8a8e076a186c81d106621520d7c1af0a521e2217fc139027640aa17bc5310b5d003e00780b685d712ac14f888485cf003440e883309f507ee00b81fa858f14cc2d742b9812e16f44268ab6852b023c7c542758032417a135c40d10421e52122c5310ae1071e0e3830880b72874929843b00b5003e2088455001d05de0098176847b1bf44018605125508e62b982e507e611140fc4237a4ba1d8a090c485124e04842d088f3081d04c649381310d59089609c801d0ae106e600e8ad8836f0cec0db400f807643f487a800f037213b41e1856101d63f820dcc00f09da0f0c15b90f282ef0f0c2b0400f801e45cc8ba862907ba45da007c00f22da05048b7862922e2193424288130a4206e461e840906fe11ca007c00f22f60f0c7fd8561014a03ac8b24167890a)) (q (ReplayFast.packedGroup 6 0x1a4411f829501ce27bc18e81f304da0874003813d024240c47ae80330e0e41f2090c9ef047e08d48968007027a157c18e81f3054a09b40038135024233fc26b850d053e0eba090c007026a0c741a1871f06f22904268829b04e9042618e81eb028d02fe01d80bf02860424036813d1002161c0d741098556042482781250213057c06283ec817f039c05f40c58052042205fc03b057a0aac0368097017e0754225827311fe0b4423c850d0aea134c24b85b3079208ec41988970536000485d82bb22a502fe05f80c5012e0544161802902410b0e09d815a82430b0c31481211ecd0b0e0908f62817f057c05f82c1805200cc13840bf8272025c08482c11d52007405f42c18272144c31483af003a3a9215ec143035d0aae0a182ab03150ade1ba89fb08b233fa155c31d03e61a44036823f22460a560ea827311fe199c602423f93de0c740f982e103ea08fc0f5c3e90f1a07ac38f4203a0f20a54866414381ce050a0c6cec30a323aba084c139012e00643a48108829b3af43b28ee0828700ec0368143000e053488b8123027a0634101801d20ea05145ef420380da050c003814d222e048c09e8155215506367cf81451edd053601d81430246001c09e8203029a414c0dc9028829b080c4f7821d000e04f409a818d029a3db2101c06d209227bc10e8007026a01b47bf818d806e0074648877723d61f945e9923c8287064401d818b0806050c1018139012e06344238b55003a18a47db418b80da44f4036818a84a3007415b418d84a245320a6c1451f0d01de153908880db01b43a58059225201b402c814c80db1a7403b806d055601de3a58077031a0af203bc69d0e9601dc3a582bd8076080c1b3803b0e96050c11d4203a23a050c8a4406d8716080c03640b5839a0c5418c869d02820ffc28d851d09fe076415280f525ce123405a42b780323a82155c1cd0e9609fc327850f0f0603d43b3423d8342050c11e8eca840714bc5fd820302290aa60ec82a5193907ae1c683f1071a0c640f54109875e20cc286899f02110a86844814321390a2e150828b003a3eac0a18fb08517420c0a1828a85433e8c00e907882cb059417a41bfa0d200747cb4001800600040df429f803a3dea146d077003a3e82145cfb1003a424213acfa7003a41f2138c5ab1dc5099e00c80171ec10246048825f894615fc23c836484a3163c2ad423d8032005c7ad42378c9a121412841eb87e60e9c56741e5870a0e7a0edc6890ece183c66388e081730ce405c40b583b602d2017c02f0911043615281ee81d703ac08641bfa4e249dc5e841b78c5244a20dac29b182106be0a69128833b025c0478faa832b44f40c5c629227105f6314914e82e700a4792416f806e00cc6124161816e446a0a6c6292249050e04b80370416128c941921d06b504a618391c2824705f401d4121802e02fa086c5cf06ae4032084c58f2449040600b81ea8187030c7f2405780ae0daa032c00f00c903ce0ca83be81e30b041b640ef80b233ca075c093067500b601a802c81cb1a2c0db407380e6021a027c1dd009d003e007808681c7042c0da40d9889606fa012c02522b9034e01290fc817f0034419884702e5014602884b30ae605641f98c3e815f163c0a1409d894a050434e8100810f013c174804f024203943198075062102061e683a1071901f60c6869d00f3047c03bc64d090a103c27b84e70971013e16a804e80ab46f431491b880a704dc822404f809e02fc03b835d0042014c7de4005800a000411b8ac080a701f401e8411010218c434b83470ffa0154029898d0436048c15e823d079a0c0c358840f00f2125402b408180fa0204043809d0c7e10ec010862b03ca062c84c9097210a14448374087803e09d4155408180fa1a6c969864b082a043431f849508a2103c0cf85c90a4d01de05f8021003e01dc2758f6080ef02fc010801f00ee13ac7a04077809e02fc03e801f090a16ec207843b0a1a2b8c28684eb02ee12142b082b7007a05642e4808100ee0364348933e81030d8c7b9407d850e118c03e82710d2e18c400d800500060204029852f010e0794186832d24ee3cf40b08f16810f006c1668f291dbe120c28687ba810301f43188411185e0154057407d80360014001800100fa034c0718081010e3cb41968f3e810f14c41958f29010e3cba071c12905420c5a069c01b003e0adc06984eb0ac203ac75340d38036007c2758e9c81033c4478a82f71e1901f600f80210036020403e8ecb01c63b5406982ec81c719440788e9881b30d1409e828b123a0c241fe89e7071a32bc1f58874817f013c05f808081a70a7c255803110b60de407781af072d02fe05f814d017e034c027825f05e2099a069c0bf056e042205fc04f010210741af844f0175021e01882ea80ef0d1427584850c9a4bb442d9347010e1c4403b8c54815f0674326848502b2189c164869108d101de23783e525c619b2027c077009e0fda02ac63117960152027c07701e6006c010804f058602ba027c0f30036008402780af815e117a03bc0d300ee08c205cc13b0bb101f60bb80be80ef03cc06980b9009601f406c82c3015e01dc80782fd011e405c2508f4e80ef012c16180e300ee18cc19280f301ca18ac81290212046404475f83110a6a025c1468fc481c73f4c04b808f1fae12847a140d98c6607d406c80ca80fb) (q (ReplayFast.packedGroup 6 0x1ee57480a300f63a547b4821f0a621ab424b8f65053603a203dc03715d2028c09c807b053604c401b8eab043e07f43ed92832492079a03dc03702623ee2035cae9028601ac0a1913b0aaa087c778406b814611f47d98fb51d46087c35684971f620a6c0b88c8e80cf126412983ad006e044c010813916aa09942a6405780d6087c78e401f8b1e00ea005c001019d000e001816701460004066892704720ed2001c089003e0294001809b0eca47fc9008023001618fc21d8057012e01ec8d890cb20ee019c78c407b892a103c286863f08762b8c04b82f880af11f434b8057013e0d4414b91b120fa46fc0628f1e80af11f434b8057034e01ec81c90331d860b0c14b407b82720a5c86a90e9018a3b9202bc01b004213cc76181451db5002e0728697050e18fc21d807b012e12f4005821f013e015a03dd1c51e4e434484180678536087c32d839303f9002e31f843b050e1a5c25e821f00ae44ec14d800b01560de408883090686035202bc2970ed6424417190dc800711f407286970486000400184ef0692045c020831b1a2e0e3466884cf079e1a9c10481970aa6015c15d810a80af04ac03d82468007000400180b7224d000e23e8697000200dc08980030142015c14b84f12169015e02b802100ce05141f740a18006044c34b84b7052e44ea035c06b10be1bd200fc089003e480424a863f0356103c2be8d06803f090c00080a508fa007c2778117074a068a00fc1130d2e0004001801f01e2157c050401f800200dc0508057003e00840798f61058e0fba001c3c90005029600082e881430a5c07d81a508fa18b487391dd028a473204fc09f027204ec818409fa0f204dc8664091873606ea044c00105a9020e0008089012e0282033c06702d901be04f848724a6075c29280d680db075c13988ff089606c40b2808280c7029411b403f86e607b2019c0590402054200bc019003a3a7a000c1f500da02fc0068001071609fc1978517022a4bac0f783d305b60afa006c1eb0d360c7439986b703a20e1c0f8837506d1000e16e9048800302fc325869b00da000424281770356000c981873703320a940fc40018322000405f869b25a601b40fa800d0242037c0738635024609cc47f844b099a343c2c0824704661bc4166801700660eda00bc44b007e10cc24b803b04e611e42d980ad04750036006813d0582005a006c0e7000202fc34d8003002e008c0148033002a029c0fa80e7017e1a6c969806d0c6a0adc138801510de192c16681d9054a03d433587370019005e0c5801700c6044c5e7823a80c7039c04c40178272100a006c0d905a210342a1806301fe10ca001c3150f1a0c12000c0bf00da090407381db0002085414e81570006410c0918135057a1dac00691f7108e32545f04003817e0b841138315054a21bc0ec80f525ce11e4036824101ce076c000829d07ae000c83590711eb608f404840038246085415e800d1066446c54480b2800302fc0ed80e7048206740ff816b0006048c0008017179e449a00bc28d002e00641644001827a05ac05f824103b607fc0008bcf00de425c31482a080df0034423806f0c522b84859400181ce0684000827505a505ae05f82410272411409c80bf03b6412c762803b02d641320ffc03700520b9a001c0bf10de0b84113831503b203d415281ef043a192c335869b046a076c0ce80e70482000c09182970dea0c94975870b0dc614a42b88054800702fc43782e1044e0c540ec80f5054a4b9c23c81ef043a039c34d824125a6000c0d080010536323c41987d70fc6093c1bc811725d61b6c5a68589244a0a34128823f210a110476741db8242037c0ed81ff063208d417782f305521d3c5a686e3260609720ffc1f3059e0a920edc12110de0b84154419d81ce01b40ce80bf04820a2c0a18203026a04f45e7876b21ba076c8e791b503fe4242101c0bf048201b4073828b10de0b84113831503b20a9407a81ef25ce087423c825f0406045c1bc800b2275080e0368143033a02fc34d913b04ce12f4101820a84bf02fc1708227062a0a940f7821d01ce0adc03682410286067414584230dea2f3c3b5901f064a473c8e28f33236a42443bc818904be14a466042bd80321f42037d1d921ce01bc79c425f84be0af48e74215806e085200bc0171d9908fe14682d3047e14cc40e88a285c30e1c1a192ea85bb04dc85842cf8d360e1c1a18302859b0e1c1a088308593007474c42c38276167c818816b206d005e00b823d1eb90af65bb90dc840748741018a8909c509de314909284cf466c84191c521a206741c741db828e3c3c2708f33033a2f3a0a3c267028e3b4205fc1db063a197c05f41db817e0af4327827f04ee07cc0ed8782857b02fc0fa85a4832718540c942bb8b7212ea15bd2d1032d075651e841b081902fe0ea8159017d08560148f0a82a308540a84159890a05642078c4101b90aae04983e082e700dc0b9429f9d9a005c7ae4295806e2a7213ac81d108e325211fc001034106ae0d5840a846b243452341eb82ee001a0eac0bf000e057e009823682a3027c92981d7095a08042438a1d267e1e842e5414784ce00747514143806e2a8a090c31510ed02fe0fa8143017e0484889810993de0c740f982e10d2204240034121832202fe0a182ab017e044c090803a82130adc35b866704e60422090c31d03e6) (ReplayFast.packedGroup 6 0x6a438c821a815700f4116820d1a1a04f41a28c7f0ad60c2203fc0ab018a01fc7f340c586b23fc40438057015f265c056c33f0e3d01fe03f83591fe2021c02b834d0c6202b4008821b079a1c7a056c3591fe2001c043407f810e027c04380e7018a021c1ac8ff1063e10440578691000e0c742028135027a07cc05080ad067e1c7c1e6821b00ce07ac67f807f04d61adc2868667081610ec5718fdd05a607ea062c08701ce0252057c3591fe2021c11689ee80ff3d3475d9017201a04047eb407381ce022c0574069938e0924039828500d20a9401e8087045a083419f882900fd02ce19e8258815f09a40754009a00e02bc0738008815f0334801900717ae0024062900b015e033480180b3200a031c0039001027a05147e840c5818a02ba066c0af016616640f580d2818f03142cd831d0cbe0422062c0b3001a166a061c3c5021902ae05583591fe102ae04381410156070468940ab8156030c0598001003e0cd406940c382821a3c0438d13063a061c19f8c830d6e1cec1c64061839a343403f8249045a3154030843c80ff3434116803d00fe092205fc71907a20f144f540b9888206b2059c3dd015f40243149006815b00b41a98fd481570d6421f8ff080f7343403d810c813f343404f8c5303c9029600c8388814307c40f982890789027e62981150ed20aca04ec02b048900fe0ba817f14c60dbc01f40958556030a048c08f220902360078337010d020e14183c280ff161458181930ad901ee11482a5078a1ce43b940798f1a0d2c152406f8526003a035cd0d054a0922034c3910ad5019e18f831d13de019c97883c506d20f0438f834719fd019e18e81f304da271c4f7884b000e004c2028691063e019c67f84d70d6e039c0bb80570cbe148c32e86670246051c432819b25b2189c205871f040e114c1bc876d0b72038c0878a41005a29ec27a4067880a0d1c318871f04360e9c0404057863e0a940f781f306420f12029c08d017501168c5862b22a900de3159064805f462c314918c8043077401083de8053436c09b908e803f007c001802f00520a6401b844f008a09f4315847d05ae3afc8128fc900de031480c40458002078c2314037808a128400080b0805300bc00f8003005218ac2eb8001016e4502014c00101c218ac01b8029043e014c02b85550a2a408202bcf6300d63d42029c037005218ac00080e100a6087c0148555011e11f484b91db02a604e43a491c91066019a029c00101c23edc7b1813902a6020c0f040378c563bca017c01f000600dc14c8003003e00dc00f862b00060164034802f00a60fec02c81b5043e11f402b81fd0fae21ac3ed921d23aa40748e1928d094e19fc380406980020114250811c806f00dc0008273090a047201bc62b00b2000412d806900ae155401b406980b200a4798405780b2473a029c0591e6100de02c8fae803f0004069401b80a642b2004c62b01a5000e00480030036007c00080d300f618ac82581392271007e34e800101a611f403c401b8002034c118801b006e0004069862b203a3f2481083fb02720a6c0e98f5080370004069811f05ad0026000800301a611f40048141027a044c0b7801b022604f40a081350002034c23e805700f6406c80b8fd71f8a007c0834057826a000406980570e1a12943ed87e50572351c0ef889080af04f40a0800101a611f402b80211f8e3f3c0a28fba80af04d4363882d173e019c7fa400980060024034805680d704e413e405780ae000406983ab0002034c010827d0272448a034c00105be034a02bc00104210026001800900ae024c00080d30c56025c80c40578002034c034805700f618ac23e806b027242341948691020501ae23e91d480d30004069806900f601ac34b8691029604e431690a104f2422203dc1e304f901ae0f1862b045e072c035807b210a1294057407b8652420a035c1390652470a034c00101a6093401b800101a60084315901d02722d54419901900cf05741d740578002034c23e8332801300040698009013a10b404a400980020c9c0694003814a000c044817708fa044c004801b996a448c0008bbf208a01fc05b8021058a06ca004c11308fa000424c803b016e45340a28bd88007022400180a50012015c1fd92010eca0a54054847d01b6006c1a88067043e01a40359077210202e4818406b8aee432c06290ce80d347048d980c520fd019e78c84fd1e463c9404b858f0589006e23e8067043e006c034862b206e04ec0bc927104c901a684590a5037240f200dc01b08fa04e412b813900d20d8424a83bb0c7d01a604b80c502aa43ba033c47d00ce063476781b91db5019e23e80670272095a033cee91e5a06e479f4057a4021d9406d83fb052a019c02b8ed1212a40d410f8069061d019e1438295236e46b478d809f219a025c10f846c80af015c033813703ed019e10f862b23a6024486d4057850e3cd40a68f2709c214e404b8069108900260338ae900d601ec0508057001204e4766821920f9015e574806b00f60284137800101c2028c23e8057005205cc78f8f230536031c3f087cf18d21ffa02bc62b011e078431680570d2246f2050c1f50c5a3ea4348864d038501ee57480a308fa00dc03d80a101560a6c2aa821f1db23b6c2988c69110902ae3159096814301ec047803715d2000407080a3027232445aa91f707b5)))) (q (q (ReplayFast.packedGroup 6 0xc0ee8064808b000c02a8069001e0112034c007035d00e601c806880cf34340338081018501862c280c10491016e18c80ae80b3000c32684850b7620e422986070b72033c633846e80ab007c02a800101f10156046800101a6023400081f500aa18ac04680010d7e0ac408c820480ab18d410282b08073000c0078121007208b4434806b01ca31f2027c0010077001c1654035811a4622019c003001e1674221821d087600ca013c003001e0d1c05f80c6804b000c0374023800e0a7200dc10b021e026c6704017809e0022001c3dd004e007c00d80d9222218b4001801b01b2009c00f80e70049000e00b801b01b2000a00bc01b0662009c00f80d9037a443c00d802301b2009c00f807d08ba442400b869d01c602ca011c01b01b2009c00f8331002e00d4854401b8d3a01ec044805500360d14023891d016e1a0c03083150ad60e3415b84ce80370154011807d002e022402d850d05aa006c01d8123061601dc02c8125002e01f4011805500b6143416a803b0112048c00d830b00ee016431490b3054e3bca02cc059209e45248a78467216d01de02a802305aa00ec04c40618d3a01ec04480d080b71a7405640599e5601dc86b4055804e007c2e1402381ce008c001402781120f74013911c807701ac030822d007a0ad463e40278c52022488c401787ba005c00080590112007c07b4023810e035402d4017802e039c01380d5010e016c00bc0270076115400b80cb003719cc03d808911f60cfc1c683a703e5005e02c801706360c641584017804e0f7406c807b0112035c02a92e3002e021c655828f01d20ab41f582e518aa0384657810b025a03ba00bc08925c609b402c803b012e1a7468682a5067e037c1bc856b079a005c62a8c7d0036008c52080b480ab01ec06b805901121a740758249002e03c43f3801b03de0f1419f80df0f560de41bb802300fe055c20f805481e318843b980f50cd503ae07580d510220c8a075c07b01ae1dcc1fc832281d3035404382171022039206cc4af068e248405f80d4807701f401d40418082029205ac08900b2055a001c08900b2046c001813280f70b5405a807b0d324b4c02c863480f71a6403c92d2808308b4020407980ce01ea020c04103de20ec0f880790426039407e80d8812b022c00a80430129039615682b503b1038e1ee91110c52039c7c9801d20c9038622d81c48113022404640df867e015a04fc39103910236046809f01bd023604680df8b86001c03180128167128c4d888590a5216241f14005800a02ca06cc00518c500fe002803e817f001405f40d1800a071a062c005030102e600284d8816f00141fe40b1800a4b0a057c0050b1502b600283fe814b00143234091800a25c2042c0050d490206002886e80cf0014976405d800a05ea02dc00523fd0056002801480af0014184404d82760d52019c137012100be0028300805b18840cf4007800a001a013c059005d004e05b910e802318a4886400d88a60b42002c011000a00340a08281221d004600080d302be02c2002c32f0009003600281410022004c0078c531a1a09ec3b481d9070a0cfc1578785060607a41314005828204d4033800d001e036404289c7015e14d4016911920963bcc0028027228602942b18113011e01747c08033224900b603380af02820034007808503e208744e38135000a00b4286840d087618a477a911d209e02e404891290226023c0268f82805b019c06c80af000a00340a0800f010a271c2b492430c520fb488e904f0f3e05dc08940058022003402b833f0282003c68683e7010a4bc4056808104360f3c02d8691015e07c40f989c701b203140338135002633fc13586b702ee304c2868667024621942b4840b020a2104921843b005a1f8c0c780050cc206fa057c141001a021406c8067027a42cc31490b700ae016c9788bd9177e05dc85d84c5007502160a0800d001e04f418e83b702820034007831d06160364686801100ce04f429a80af2286412c2898563107e20f48fb87a5029e3bcc494822d041e021489240af82820034007831d030600340a0800f1a1a0bbc18c80af063a019c00880d103de1674109826d05220ad403f809304961f8c1dc81b681a300340a0800f1a1a0bbc18c80af063a019c09a8013043a08b40f486291dea413c05c912908861fd421d82b50c72034404840d9802200340a0800f018a019c88f914517b6414406c831d02f9034606882aa81b3451409a89c703e23bdc10e80b92256110c21d80910226023c0268f84815f00441e281d903de0b641094091804e20d432d405b8282003400780af00ad003606c9105001a019c06c813d208242a4883803500b602441128f7680b704f406c90a9001a019c02d91090226037a02dc05b220d037e00680d9220e04f4854803500ce04d4163910e801b036488681410c5618a4878800d2221019e06c80670282442a02bc14100ae003a033c135027a0504007806702820652062c0c7068e031206cc01f0002057c0b0402f87ba00ba06bc9e7088a31e2048c0911eed03560218086816701640078289044618cc025807902c608ac05940cf8c1e12340c281aa802f005c14f4049809211aa04bc0971839033639b8667035500360068108818f34343188697068e34740f88303002209840f940bf86320c7434b81a9017e0c22062c31d0c62) (ReplayFast.packedGroup 4 0x234031800a8027000c2ea801300464592009d1190042000400c803b0042004c00e8629000e05648cf401d80ce0082009c013000e0082009c4550042004c022862900fe41cc073807300620c3409c80bd1f3900660108001220a446401083d70032036c0098045017202443188095208600947cc91a1003a02740aa804b0082430a012c013008a0084318904301720f5c88d8f79223e128c00e8221039e3bb402090aa803344640108019005e00943148036805f013c010402b800e444200cc0210002410c00c91052232004c0228441005602e40488095009a2c1c04e81890ed614a43bc802f218603148d0402f8946446a010c5d501a5004e2ea80d3000e000416580330c661674010822b000e04bc009834507b200ba019c035125200ca025ceb701223c32019c04b002a022c7768033208500de0038f12806b000488240218b3a08ac114804b0c66265c04f879d06d1005e15280a1029207ba009c345063200ba004c01307f6015401b81390c563e4c3169111001218ac24280550042011402980170146032404186ad0812125c21d8065156e023c01a4065801201140158f0680430fec0104009801203b41fd8064801300dc02a862b006a04e4009862d222218ac054806d23263c1c0a9813f0011004e0ee801280cb10440ee80ca80ab)) (q (ReplayFast.packedGroup 3 0x188c02b8b670216006c47684c68053000c00b800f015e34340f78213041a01c41e68056804b1a845bc840c801b000c303860500190056001805b001d00160238017002a00140128029091a1244016840d010a114a016c003008e005c266933f0a4e091c2c0805c8053000c007840b081e00b402440258006033432e86670cc605a200ac003001e07cc43e801507620f6403c878101b90056001800b001e07bc1148047002e00fc00a81f9014e03f43b9821a8047002c0588075014d00860018019001d005e001800f067e005a00ec003005204ec28040198156343401e822d0072018405240179a1a005a009c0130017) (q (ReplayFast.packedGroup 2 0x14405340158026000c0498411006200541518059002e049c00e813704ed005e0018128802b004c018809302aa056c09c80bb024e017a006c003001e005c021800d008a058c11587f5002a0392006c003001e00640018411002e003c04880b90086003415d8d0d004e00a400a81d50452009407282550436) (ReplayFast.packedGroup 1 0x280030012034c00180010056034c00180010021001600f80128007000c00780070042000c005800d001e039c002807f0132005402280b10046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34353 : (runProg 6 (evenMask 217) (s34353,get4 s34353 0) p34353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h13 h50 h66 h74 h77 h89 h98 h116 h118 h119
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7098,(R u1 Z3 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z5032,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5704,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6404,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z188 u66 66),Z3852,(R Z7264 u74 74),(R Z188 u66 66)⟩,⟨Z1129,Z5191,Z1129,Z1129⟩,⟨(R u118 Z1953 118),Z5837,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2840,(R Z6668 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z342,Z4798,(R (R Z7409 u13 13) u77 77),Z342⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5338,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2121,Z6050,Z2121,Z2121⟩,⟨Z3108,Z6809,Z3108,Z3108⟩⟩,⟨⟨Z565,Z4933,(R Z7561 u119 119),Z565⟩,⟨(R u89 Z1497 89),Z5520,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2281 112),(R (R Z6236 u13 13) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3335,(R (R (R Z6940 u13 13) u77 77) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R (R Z7159 u116 116) u119 119),(R u1 Z43 1)⟩,⟨Z993,Z5058,Z993,Z993⟩,⟨Z1797,Z5738,Z1797,Z1797⟩,⟨(R u113 Z2511 113),Z6458,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7290 u74 74),(R u65 Z232 65)⟩,⟨Z1165,Z5224,Z1165,Z1165⟩,⟨Z1988,Z5865,Z1988,Z1988⟩,⟨(R u50 Z2957 50),Z6723,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z375,Z4843,(R (R Z7453 u13 13) u77 77),Z375⟩,⟨Z1351,Z5374,Z1351,Z1351⟩,⟨(R u98 Z2170 98),(R (R Z6110 u13 13) u77 77),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3155,Z6853,Z3155,Z3155⟩⟩,⟨⟨(R Z693 u13 13),Z4949,Z7665,(R Z693 u13 13)⟩,⟨(R u32 Z1534 32),Z5559,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),Z6282,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3397,Z7001,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3701,(R (R (R Z7189 u13 13) u74 74) u77 77),(R u65 Z125 65)⟩,⟨(R Z1041 u116 116),Z5100,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1828,Z5767,Z1828,Z1828⟩,⟨Z2645,Z6572,Z2645,Z2645⟩⟩,⟨⟨Z276,Z4739,Z7319,Z276⟩,⟨(R Z1200 u119 119),Z5263,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2027 u119 119),(R Z5964 u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3005,(R Z6744 u119 119),Z3005,Z3005⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4879,(R (R (R (R Z7475 u13 13) u77 77) u116 116) u119 119),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1398 89),Z5403,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2223,(R Z6154 u119 119),Z2223,Z2223⟩,⟨Z3222,(R Z6884 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R Z771 u77 77),Z4976,Z7796,(R Z771 u77 77)⟩,⟨(R u32 Z1578 32),Z5580,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R (R Z6318 u13 13) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,(R Z7040 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R Z7219 u74 74),Z158⟩,⟨Z1088,Z5146,Z1088,Z1088⟩,⟨Z1899,Z5815,Z1899,Z1899⟩,⟨(R u118 Z2774 118),Z6618,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z309,Z4771,(R (R Z7384 u116 116) u119 119),Z309⟩,⟨(R u96 Z1238 96),Z5305,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z6016 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3047,Z6772,Z3047,Z3047⟩⟩,⟨⟨Z536,Z4911,Z7500,Z536⟩,⟨(R u32 Z1431 32),Z5452,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2241,(R Z6198 u74 74),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6910 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u50 Z896 50),Z5000,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1633 32),Z5668,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z6354,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3519,(R (R Z7068 u13 13) u77 77),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,Z7104,(R u1 Z9 1)⟩,⟨Z971,Z5036,Z971,Z971⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5713,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),Z6420,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z193 u66 66),Z3856,(R Z7269 u74 74),(R Z193 u66 66)⟩,⟨(R u118 Z1139 118),Z5197,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1958 118),Z5849,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6696 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z349,Z4814,(R (R Z7415 u13 13) u77 77),Z349⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5356,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R Z2134 u97 97),Z6066,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6814 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z590,Z4937,(R Z7572 u116 116),Z590⟩,⟨Z1507,Z5529,Z1507,Z1507⟩,⟨Z2295,Z6246,Z2295,Z2295⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R (R (R Z7173 u13 13) u74 74) u77 77),(R u1 Z91 1)⟩,⟨Z1016,Z5065,Z1016,Z1016⟩,⟨Z1801,Z5743,Z1801,Z1801⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6466,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z247,Z3877,(R (R Z7294 u13 13) u77 77),Z247⟩,⟨Z1175,Z5229,Z1175,Z1175⟩,⟨Z1994,Z5869,Z1994,Z1994⟩,⟨Z2976,Z6728,Z2976,Z2976⟩⟩,⟨⟨Z380,Z4857,(R (R Z7458 u13 13) u77 77),Z380⟩,⟨Z1377,Z5379,Z1377,Z1377⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R Z3179 u54 54),(R Z6859 u119 119),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4958,(R Z7675 u116 116),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1548 96),Z5563,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,Z6290,Z2348,Z2348⟩,⟨Z3424,Z7006,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R (R (R Z7195 u13 13) u74 74) u77 77),(R u65 Z129 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5106,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1846 98),Z5777,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2653 u51 51),(R Z6586 u119 119),(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z283,Z4746,Z7340,Z283⟩,⟨(R u32 Z1209 32),Z5277,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z5974,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6751 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4888,(R (R (R Z7483 u13 13) u77 77) u119 119),Z472⟩,⟨(R u89 Z1402 89),Z5407,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2229,Z6162,Z2229,Z2229⟩,⟨Z3235,Z6888,Z3235,Z3235⟩⟩,⟨⟨Z775,Z4981,(R (R Z7804 u116 116) u119 119),Z775⟩,⟨(R u32 Z1582 32),Z5586,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z6326 u13 13) u77 77) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3463,(R (R Z7047 u74 74) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z162,Z3820,(R Z7229 u74 74),Z162⟩,⟨(R Z1093 u81 81),Z5164,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1907,Z5824,Z1907,Z1907⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6628,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z320,Z4777,(R Z7394 u119 119),Z320⟩,⟨(R u96 Z1245 96),Z5311,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6024,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3051,Z6777,Z3051,Z3051⟩⟩,⟨⟨Z545,Z4921,Z7509,Z545⟩,⟨(R u96 Z1445 96),Z5484,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z6206 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6915 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z920,Z5006,Z920,Z920⟩,⟨(R u96 Z1644 96),Z5681,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z6372,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3528,(R (R Z7074 u13 13) u77 77),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7112 u116 116),(R u65 Z25 65)⟩,⟨Z981,Z5044,Z981,Z981⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R Z6428 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R (R Z7274 u74 74) u119 119),(R u1 Z201 1)⟩,⟨Z1148,Z5202,Z1148,Z1148⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5856,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6712,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z353,Z4819,(R (R Z7420 u13 13) u77 77),Z353⟩,⟨(R Z1329 u25 25),Z5361,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2143,(R Z6078 u116 116),Z2143,Z2143⟩,⟨Z3141,(R Z6825 u119 119),Z3141,Z3141⟩⟩,⟨⟨(R Z613 u74 74),Z4941,(R Z7614 u119 119),(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),Z5538,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z6262,Z2326,Z2326⟩,⟨Z3372,Z6963,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R Z7179 u74 74),(R u1 Z101 1)⟩,⟨Z1023,Z5073,Z1023,Z1023⟩,⟨(R Z1812 u97 97),Z5747,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2616 113),(R Z6478 u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z258,Z3881,(R (R Z7300 u13 13) u77 77),Z258⟩,⟨Z1186,Z5248,Z1186,Z1186⟩,⟨Z2010,(R (R Z5895 u13 13) u77 77),Z2010,Z2010⟩,⟨Z2988,Z6732,Z2988,Z2988⟩⟩,⟨⟨Z404,Z4862,(R (R (R Z7462 u13 13) u77 77) u116 116),Z404⟩,⟨(R Z1382 u25 25),Z5390,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,⟨(R Z3184 u54 54),(R Z6863 u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z741,Z4968,(R Z7772 u119 119),Z741⟩,⟨(R u96 Z1558 96),Z5569,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),(R (R Z6295 u13 13) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,(R Z7018 u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z148,Z3715,(R (R (R Z7200 u13 13) u74 74) u77 77),Z148⟩,⟨Z1070,Z5110,Z1070,Z1070⟩,⟨(R u98 Z1859 98),Z5782,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2724 113),Z6594,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z294 u66 66),Z4754,Z7370,(R Z294 u66 66)⟩,⟨(R u32 Z1216 32),Z5288,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z5996,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,(R Z6757 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z512,Z4897,(R (R Z7487 u13 13) u77 77),Z512⟩,⟨Z1411,Z5411,Z1411,Z1411⟩,⟨Z2233,(R (R (R Z6174 u13 13) u74 74) u77 77),Z2233,Z2233⟩,⟨(R Z3259 u119 119),(R Z6895 u116 116),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4992,(R Z7820 u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5642,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),(R (R Z6338 u13 13) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,Z7055,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3824,(R (R Z7234 u74 74) u119 119),Z172⟩,⟨Z1116,Z5171,Z1116,Z1116⟩,⟨(R Z1919 u97 97),Z5828,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6644,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z328,Z4781,(R (R Z7398 u13 13) u77 77),Z328⟩,⟨(R u89 Z1284 89),Z5328,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2096,(R Z6034 u74 74),Z2096,Z2096⟩,⟨Z3075,(R (R Z6786 u13 13) u77 77),Z3075,Z3075⟩⟩,⟨⟨Z557,Z4925,Z7536,Z557⟩,⟨(R u96 Z1452 96),Z5499,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5015,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5692,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z6380 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3540,(R (R Z7079 u13 13) u77 77),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3647,(R Z7146 u116 116),(R u1 Z37 1)⟩,⟨(R Z986 u81 81),Z5050,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5728,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6440,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z218 u13 13),Z3868,(R (R Z7281 u74 74) u116 116),(R Z218 u13 13)⟩,⟨Z1160,Z5208,Z1160,Z1160⟩,⟨Z1978,Z5861,Z1978,Z1978⟩,⟨(R u113 Z2936 113),(R (R Z6716 u13 13) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z359,Z4824,(R (R (R Z7428 u13 13) u77 77) u116 116),Z359⟩,⟨(R u89 Z1338 89),Z5369,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2162 u34 34),Z6100,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3151,Z6848,Z3151,Z3151⟩⟩,⟨⟨Z688,Z4945,Z7657,Z688⟩,⟨(R u32 Z1530 32),Z5545,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,(R Z6270 u116 116),Z2335,Z2335⟩,⟨Z3392,Z6974,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R (R Z7184 u74 74) u119 119),(R u65 Z115 65)⟩,⟨(R Z1037 u116 116),Z5087,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1817 u97 97),Z5751,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 Z2640 50),Z6486,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z263,Z3886,(R (R Z7305 u13 13) u77 77),Z263⟩,⟨(R Z1196 u119 119),Z5254,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2021,Z5956,Z2021,Z2021⟩,⟨(R Z2996 u114 114),Z6739,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u1 Z415 1),Z4868,(R (R (R Z7468 u13 13) u77 77) u116 116),(R u1 Z415 1)⟩,⟨(R u89 Z1389 89),Z5395,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2209,Z6142,Z2209,Z2209⟩,⟨(R u118 Z3193 118),(R Z6878 u119 119),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z747 u13 13),Z4972,(R (R Z7783 u116 116) u119 119),(R Z747 u13 13)⟩,⟨Z1572,Z5574,Z1572,Z1572⟩,⟨(R u48 Z2362 48),(R (R Z6302 u13 13) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R Z7032 u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z153,Z3758,(R Z7207 u74 74),Z153⟩,⟨Z1077,Z5136,Z1077,Z1077⟩,⟨(R (R Z1892 u33 33) u53 53),Z5788,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u118 Z2764 118),(R Z6606 u116 116),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R Z299 u66 66),Z4763,Z7375,(R Z299 u66 66)⟩,⟨(R u96 Z1229 96),Z5297,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z6004,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3041,(R Z6762 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z522,Z4904,Z7494,Z522⟩,⟨(R u32 Z1419 32),Z5416,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,(R Z6180 u74 74),Z2237,Z2237⟩,⟨Z3264,(R Z6904 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4996,(R (R Z7837 u116 116) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z5652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R Z6346 u13 13) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3503,Z7061,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z184,Z3829,(R Z7258 u74 74),Z184⟩,⟨(R u118 Z1125 118),Z5182,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1924,Z5832,Z1924,Z1924⟩,⟨Z2807,(R (R Z6658 u116 116) u119 119),Z2807,Z2807⟩⟩,⟨⟨Z333,Z4785,(R (R Z7404 u13 13) u77 77),Z333⟩,⟨(R u89 Z1292 89),Z5334,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2110,(R (R Z6042 u13 13) u77 77),Z2110,Z2110⟩,⟨Z3101,Z6797,Z3101,Z3101⟩⟩,⟨⟨Z561,Z4929,Z7545,Z561⟩,⟨Z1466,Z5507,Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R Z6226 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3327,(R (R Z6934 u13 13) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R Z957 u17 17),Z5021,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1652 96),Z5697,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),Z6396,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3575,Z7086,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7099,(R u1 Z4 1)⟩,⟨Z967,Z5033,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5706,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6414,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z189 u66 66),Z3853,(R Z7265 u74 74),(R Z189 u66 66)⟩,⟨(R u118 Z1131 118),Z5192,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u98 Z1955 98),Z5840,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2864 u54 54),(R Z6672 u116 116),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z346,Z4799,(R (R Z7410 u13 13) u77 77),Z346⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5339,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2130 u97 97),Z6052,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3109,Z6810,Z3109,Z3109⟩⟩,⟨⟨Z567,Z4934,Z7566,Z567⟩,⟨(R u89 Z1499 89),Z5524,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),Z6238,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3337,(R (R Z6943 u13 13) u77 77),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7161 u116 116),Z88⟩,⟨Z995,Z5059,Z995,Z995⟩,⟨Z1798,Z5739,Z1798,Z1798⟩,⟨(R u113 Z2512 113),Z6460,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7291 u74 74),(R u65 Z233 65)⟩,⟨Z1167,Z5225,Z1167,Z1167⟩,⟨Z1989,Z5866,Z1989,Z1989⟩,⟨Z2958,Z6724,Z2958,Z2958⟩⟩,⟨⟨Z377,Z4846,(R (R Z7454 u13 13) u77 77),Z377⟩,⟨(R Z1359 u74 74),Z5375,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u98 Z2176 98),(R (R Z6112 u13 13) u77 77),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3156,Z6854,Z3156,Z3156⟩⟩,⟨⟨(R Z694 u13 13),Z4950,(R Z7667 u116 116),(R Z694 u13 13)⟩,⟨(R u32 Z1535 32),Z5560,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),Z6284,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3399,Z7002,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R (R (R Z7190 u13 13) u74 74) u77 77),(R u65 Z126 65)⟩,⟨Z1042,Z5101,Z1042,Z1042⟩,⟨(R Z1840 u34 34),Z5774,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2646,Z6574,Z2646,Z2646⟩⟩,⟨⟨Z277,Z4743,Z7335,Z277⟩,⟨Z1201,Z5266,Z1201,Z1201⟩,⟨(R Z2028 u119 119),Z5966,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3006,(R Z6748 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z460,Z4880,(R (R (R Z7476 u13 13) u77 77) u116 116),Z460⟩,⟨(R u89 Z1399 89),Z5404,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2224,(R Z6156 u119 119),Z2224,Z2224⟩,⟨Z3225,Z6885,Z3225,Z3225⟩⟩,⟨⟨(R Z772 u77 77),Z4977,(R Z7797 u116 116),(R Z772 u77 77)⟩,⟨(R u32 Z1579 32),Z5581,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),(R (R Z6320 u13 13) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,(R Z7041 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3763,(R Z7220 u74 74),Z159⟩,⟨(R Z1089 u81 81),Z5147,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1901,Z5816,Z1901,Z1901⟩,⟨(R u118 Z2775 118),Z6620,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z310,Z4774,(R Z7386 u116 116),Z310⟩,⟨(R u96 Z1241 96),Z5306,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z6018,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3048,(R Z6773 u116 116),Z3048,Z3048⟩⟩,⟨⟨Z541,Z4913,Z7503,Z541⟩,⟨(R u32 Z1432 32),Z5459,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R Z6200 u74 74),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6911 u74 74) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u50 Z899 50),Z5001,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1636 32),Z5669,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6356,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3521,(R (R Z7069 u13 13) u77 77),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,Z7106,(R u1 Z12 1)⟩,⟨Z972,Z5041,Z972,Z972⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5714,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),Z6422,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z194,Z3857,(R Z7270 u74 74),Z194⟩,⟨(R u118 Z1140 118),Z5198,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1960 118),Z5852,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2921 113),(R Z6700 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z350,Z4816,(R (R Z7416 u13 13) u77 77),Z350⟩,⟨Z1307,Z5357,Z1307,Z1307⟩,⟨(R Z2135 u97 97),Z6070,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3135,Z6820,Z3135,Z3135⟩⟩,⟨⟨Z591,Z4938,(R Z7599 u116 116),Z591⟩,⟨(R u89 Z1510 89),Z5531,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2301,Z6248,Z2301,Z2301⟩,⟨Z3352,Z6951,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R Z7174 u74 74),(R u1 Z92 1)⟩,⟨Z1017,Z5067,Z1017,Z1017⟩,⟨Z1808,Z5744,Z1808,Z1808⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6468,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z249,Z3878,(R (R Z7295 u13 13) u77 77),Z249⟩,⟨Z1177,Z5230,Z1177,Z1177⟩,⟨Z1996,Z5870,Z1996,Z1996⟩,⟨Z2978,Z6729,Z2978,Z2978⟩⟩,⟨⟨Z386,Z4858,(R (R Z7459 u13 13) u77 77),Z386⟩,⟨Z1379,Z5380,Z1379,Z1379⟩,⟨Z2193,Z6120,Z2193,Z2193⟩,⟨(R Z3180 u54 54),Z6860,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z721 u77 77),Z4960,(R Z7677 u116 116),(R Z721 u77 77)⟩,⟨(R u96 Z1549 96),Z5564,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),Z6292,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3425,Z7009,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R (R (R (R Z7196 u13 13) u74 74) u77 77) u116 116),(R u65 Z130 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5107,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u98 Z1848 98),Z5778,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6588 u119 119),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z287,Z4750,Z7362,Z287⟩,⟨(R u32 Z1210 32),Z5285,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z5978,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6752 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z4890,(R (R (R Z7484 u13 13) u77 77) u119 119),Z478⟩,⟨Z1403,Z5408,Z1403,Z1403⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨Z3236,Z6889,Z3236,Z3236⟩⟩,⟨⟨Z777,Z4983,(R Z7805 u116 116),Z777⟩,⟨(R u96 Z1599 96),Z5624,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z6328 u13 13) u77 77) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3464,(R (R Z7049 u74 74) u119 119),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z163,Z3821,(R Z7230 u74 74),Z163⟩,⟨(R Z1094 u81 81),Z5166,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1911,Z5825,Z1911,Z1911⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6630 u116 116),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z321,Z4778,Z7395,Z321⟩,⟨(R u96 Z1247 96),Z5312,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z6028,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,(R (R Z6779 u13 13) u77 77),Z3052,Z3052⟩⟩,⟨⟨Z547,Z4922,Z7511,Z547⟩,⟨(R u96 Z1446 96),Z5487,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R Z6208 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3319,(R Z6916 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5007,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5685,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z6376,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3530,(R (R Z7075 u13 13) u77 77),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,Z7115,(R u65 Z28 65)⟩,⟨(R Z983 u81 81),Z5045,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1770,Z5724,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z6434 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3862,(R Z7275 u74 74),(R u1 Z206 1)⟩,⟨Z1152,Z5205,Z1152,Z1152⟩,⟨(R u98 Z1968 98),Z5857,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2930 113),Z6713,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z354,Z4820,(R (R Z7425 u13 13) u77 77),Z354⟩,⟨Z1333,Z5362,Z1333,Z1333⟩,⟨Z2146,(R Z6080 u116 116),Z2146,Z2146⟩,⟨Z3145,Z6826,Z3145,Z3145⟩⟩,⟨⟨(R Z614 u74 74),Z4942,(R (R Z7619 u116 116) u119 119),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z5540,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,Z6264,Z2327,Z2327⟩,⟨Z3378,(R Z6965 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R Z7180 u74 74),(R u1 Z102 1)⟩,⟨Z1027,Z5078,Z1027,Z1027⟩,⟨(R Z1813 u97 97),Z5748,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2617 113),(R Z6480 u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z260,Z3882,(R (R (R Z7301 u13 13) u77 77) u116 116),Z260⟩,⟨Z1188,Z5250,Z1188,Z1188⟩,⟨Z2014,Z5907,Z2014,Z2014⟩,⟨Z2991,Z6734,Z2991,Z2991⟩⟩,⟨⟨Z405,Z4864,(R (R (R Z7464 u13 13) u77 77) u119 119),Z405⟩,⟨(R Z1383 u25 25),Z5391,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨(R u118 Z3189 118),(R Z6865 u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z742,Z4969,Z7774,Z742⟩,⟨(R u96 Z1559 96),Z5570,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),(R (R Z6296 u13 13) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,Z7020,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z150,Z3716,(R (R (R Z7201 u13 13) u74 74) u77 77),Z150⟩,⟨Z1071,Z5113,Z1071,Z1071⟩,⟨(R Z1869 u116 116),Z5784,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2725 113),Z6596,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4758,(R Z7371 u116 116),(R Z295 u66 66)⟩,⟨(R u32 Z1218 32),Z5289,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z5998,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3033,(R (R Z6758 u74 74) u116 116),Z3033,Z3033⟩⟩,⟨⟨Z513,Z4900,(R (R Z7488 u13 13) u77 77),Z513⟩,⟨Z1413,Z5412,Z1413,Z1413⟩,⟨Z2234,(R (R (R Z6175 u13 13) u74 74) u77 77),Z2234,Z2234⟩,⟨Z3260,(R Z6901 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4993,(R Z7821 u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5643,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R (R Z6340 u13 13) u77 77),Z2401,Z2401⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z173,Z3825,(R Z7235 u74 74),Z173⟩,⟨(R Z1117 u54 54),Z5172,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z1920 u97 97),Z5829,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2795,Z6646,Z2795,Z2795⟩⟩,⟨⟨Z329,Z4782,(R (R Z7399 u13 13) u77 77),Z329⟩,⟨(R u89 Z1286 89),Z5330,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6036 u74 74),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3077,(R (R (R Z6787 u13 13) u77 77) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z558,Z4926,Z7539,Z558⟩,⟨(R u96 Z1456 96),Z5501,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3323,(R Z6928 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5018,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5693,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z6386 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3543,(R (R Z7080 u13 13) u77 77),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3649,Z7151,(R u1 Z38 1)⟩,⟨(R Z988 u81 81),Z5053,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5730,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6442,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3869,(R (R Z7282 u74 74) u116 116),(R u65 Z221 65)⟩,⟨Z1161,Z5220,Z1161,Z1161⟩,⟨Z1983,Z5862,Z1983,Z1983⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6717,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z360,Z4825,(R (R (R Z7430 u13 13) u77 77) u119 119),Z360⟩,⟨(R u89 Z1340 89),Z5370,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u98 Z2164 98),(R Z6102 u74 74),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3152,Z6849,Z3152,Z3152⟩⟩,⟨⟨Z689,Z4946,Z7660,Z689⟩,⟨(R u32 Z1531 32),Z5547,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R Z6272 u116 116),Z2338,Z2338⟩,⟨Z3393,Z6975,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R Z7185 u74 74),(R u65 Z116 65)⟩,⟨(R Z1038 u116 116),Z5088,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨(R u50 Z2641 50),Z6488,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z265,Z4734,(R (R Z7306 u13 13) u77 77),Z265⟩,⟨(R Z1197 u119 119),Z5255,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2024 u119 119),Z5958,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2997 u114 114),Z6740,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u1 Z421 1),Z4876,(R (R (R Z7470 u13 13) u77 77) u119 119),(R u1 Z421 1)⟩,⟨(R u89 Z1390 89),Z5396,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2214,Z6144,Z2214,Z2214⟩,⟨(R u118 Z3202 118),(R Z6879 u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z748 u13 13),Z4973,(R Z7784 u116 116),(R Z748 u13 13)⟩,⟨(R u32 Z1573 32),Z5575,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R (R Z6304 u13 13) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3451,(R Z7037 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z154,Z3759,(R (R Z7209 u74 74) u116 116),Z154⟩,⟨Z1078,Z5137,Z1078,Z1078⟩,⟨(R (R Z1894 u33 33) u53 53),Z5791,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 Z2768 118),(R Z6608 u116 116),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z300,Z4767,(R Z7377 u116 116),Z300⟩,⟨(R u96 Z1232 96),Z5299,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R Z6006 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3043,(R Z6763 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z525,Z4905,(R Z7495 u116 116),Z525⟩,⟨(R u32 Z1420 32),Z5417,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R Z6182 u74 74),Z2238,Z2238⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6905 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4997,(R (R Z7839 u116 116) u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z5658,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R (R Z6348 u13 13) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3505,(R Z7062 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z185,Z3830,(R (R Z7259 u74 74) u116 116),Z185⟩,⟨Z1126,Z5183,Z1126,Z1126⟩,⟨(R (R Z1945 u34 34) u54 54),Z5833,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6660 u116 116) u119 119),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z335,Z4793,(R (R (R Z7405 u13 13) u77 77) u116 116),Z335⟩,⟨(R u89 Z1293 89),Z5335,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2113,(R (R Z6044 u13 13) u77 77),Z2113,Z2113⟩,⟨(R Z3103 u116 116),Z6798,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z562,Z4930,(R Z7548 u119 119),Z562⟩,⟨Z1475,Z5508,Z1475,Z1475⟩,⟨(R u112 Z2275 112),(R Z6228 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3328,(R (R Z6937 u13 13) u77 77),Z3328,Z3328⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5029,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5700,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),Z6398,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3577,Z7088,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7100,(R u1 Z5 1)⟩,⟨Z968,Z5034,Z968,Z968⟩,⟨(R u96 Z1658 96),Z5707,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z6416,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z190 u66 66),Z3854,(R (R Z7266 u74 74) u116 116),(R Z190 u66 66)⟩,⟨(R u118 Z1134 118),Z5193,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5841,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2865,(R Z6692 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z347,Z4805,(R (R Z7411 u13 13) u77 77),Z347⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5342,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2131 u97 97),Z6054,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3115,Z6811,Z3115,Z3115⟩⟩,⟨⟨Z579,Z4935,Z7569,Z579⟩,⟨(R u89 Z1503 89),Z5525,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2286 112),Z6242,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,(R (R Z6944 u13 13) u77 77),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,(R Z7162 u116 116),(R u1 Z89 1)⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6462,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R Z7292 u74 74),(R u65 Z239 65)⟩,⟨Z1169,Z5227,Z1169,Z1169⟩,⟨Z1990,Z5867,Z1990,Z1990⟩,⟨Z2959,(R Z6725 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z378,Z4847,(R (R (R Z7455 u13 13) u77 77) u116 116),Z378⟩,⟨Z1360,Z5376,Z1360,Z1360⟩,⟨(R u98 Z2179 98),Z6114,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3157,Z6855,Z3157,Z3157⟩⟩,⟨⟨(R Z695 u13 13),Z4951,Z7670,(R Z695 u13 13)⟩,⟨(R u96 Z1546 96),Z5561,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),Z6286,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3412,(R Z7003 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R (R (R Z7193 u13 13) u74 74) u77 77),(R u65 Z127 65)⟩,⟨Z1044,Z5103,Z1044,Z1044⟩,⟨(R Z1844 u34 34),Z5775,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2647,Z6576,Z2647,Z2647⟩⟩,⟨⟨Z281,Z4744,Z7336,Z281⟩,⟨(R u32 Z1203 32),Z5267,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2029 u119 119),(R (R Z5970 u13 13) u77 77),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3009,(R (R (R Z6749 u13 13) u74 74) u77 77),Z3009,Z3009⟩⟩,⟨⟨Z470,Z4882,(R (R (R Z7477 u13 13) u77 77) u116 116),Z470⟩,⟨(R u89 Z1400 89),Z5405,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2226,Z6158,Z2226,Z2226⟩,⟨Z3226,(R (R Z6886 u13 13) u77 77),Z3226,Z3226⟩⟩,⟨⟨(R Z773 u77 77),Z4978,(R Z7799 u119 119),(R Z773 u77 77)⟩,⟨(R u32 Z1580 32),Z5583,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R (R Z6322 u13 13) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R Z7045 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R (R Z7221 u74 74) u116 116),Z160⟩,⟨(R Z1090 u81 81),Z5148,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1905,Z5817,Z1905,Z1905⟩,⟨(R u118 Z2776 118),Z6622,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z315,Z4775,(R Z7387 u116 116),Z315⟩,⟨(R u96 Z1242 96),Z5308,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z6020,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3049,(R Z6775 u119 119),Z3049,Z3049⟩⟩,⟨⟨Z542,Z4915,Z7505,Z542⟩,⟨(R u96 Z1440 96),Z5463,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z6202 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6913 u74 74) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u50 Z902 50),Z5002,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1642 32),Z5671,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z6368,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3524,(R (R Z7070 u13 13) u77 77),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3618,Z7110,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z979,Z5042,Z979,Z979⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5715,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),Z6424,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R Z7271 u74 74),(R u1 Z195 1)⟩,⟨(R u118 Z1141 118),Z5200,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5854,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2924 113),Z6704,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z351,Z4817,(R (R (R Z7417 u13 13) u77 77) u116 116),Z351⟩,⟨Z1327,Z5359,Z1327,Z1327⟩,⟨Z2136,Z6072,Z2136,Z2136⟩,⟨Z3138,Z6821,Z3138,Z3138⟩⟩,⟨⟨Z600,Z4939,Z7602,Z600⟩,⟨(R Z1516 u77 77),Z5534,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2307,Z6258,Z2307,Z2307⟩,⟨Z3359,(R Z6955 u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R Z7175 u74 74),(R u1 Z99 1)⟩,⟨Z1018,Z5071,Z1018,Z1018⟩,⟨Z1810,Z5745,Z1810,Z1810⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6470 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z251,Z3879,(R (R Z7298 u13 13) u77 77),Z251⟩,⟨Z1180,Z5231,Z1180,Z1180⟩,⟨Z2001,Z5871,Z2001,Z2001⟩,⟨Z2984,Z6730,Z2984,Z2984⟩⟩,⟨⟨Z401,Z4859,(R (R Z7460 u13 13) u77 77),Z401⟩,⟨Z1380,Z5381,Z1380,Z1380⟩,⟨Z2201,Z6122,Z2201,Z2201⟩,⟨Z3181,Z6861,Z3181,Z3181⟩⟩,⟨⟨(R Z723 u74 74),Z4966,Z7769,(R Z723 u74 74)⟩,⟨(R u96 Z1556 96),Z5565,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R (R Z6293 u13 13) u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R Z7010 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z139,Z3710,(R (R (R (R Z7198 u13 13) u74 74) u77 77) u119 119),Z139⟩,⟨(R (R Z1067 u17 17) u53 53),Z5108,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1853,Z5779,Z1853,Z1853⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6590,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z289,Z4751,Z7363,Z289⟩,⟨(R u32 Z1212 32),Z5286,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z5982,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6755 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z481,Z4892,(R (R (R Z7485 u13 13) u77 77) u119 119),Z481⟩,⟨Z1404,Z5409,Z1404,Z1404⟩,⟨Z2231,Z6168,Z2231,Z2231⟩,⟨Z3249,Z6893,Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4985,(R Z7812 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z5628,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z6334 u13 13) u77 77) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,(R Z7050 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z164,Z3822,(R Z7231 u74 74),Z164⟩,⟨Z1095,Z5167,Z1095,Z1095⟩,⟨Z1912,Z5826,Z1912,Z1912⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6632 u116 116),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z323,Z4779,Z7396,Z323⟩,⟨(R u89 Z1281 89),Z5313,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3054,(R (R Z6781 u13 13) u77 77),Z3054,Z3054⟩⟩,⟨⟨Z548,Z4923,Z7532,Z548⟩,⟨(R u96 Z1450 96),Z5488,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R (R Z6210 u74 74) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3320,(R (R Z6917 u13 13) u77 77),Z3320,Z3320⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5010,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5686,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z6378 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3531,(R (R (R Z7076 u13 13) u77 77) u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3644,(R Z7139 u116 116),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z984 u81 81),Z5046,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5726,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6436 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,(R Z7276 u74 74),(R u1 Z207 1)⟩,⟨Z1155,Z5206,Z1155,Z1155⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5859,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u113 Z2933 113),(R Z6714 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z356,Z4821,(R (R Z7426 u13 13) u77 77),Z356⟩,⟨(R u89 Z1335 89),Z5363,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2158 u34 34),(R Z6086 u119 119),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3146,Z6827,Z3146,Z3146⟩⟩,⟨⟨Z616,Z4943,(R Z7620 u116 116),Z616⟩,⟨(R u32 Z1522 32),Z5541,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,Z6266,Z2332,Z2332⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R Z7181 u74 74),(R u1 Z103 1)⟩,⟨Z1029,Z5080,Z1029,Z1029⟩,⟨(R Z1814 u97 97),Z5749,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2626 u116 116) u119 119),Z6482,(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z261,Z3883,(R (R (R Z7303 u13 13) u77 77) u119 119),Z261⟩,⟨Z1191,Z5251,Z1191,Z1191⟩,⟨Z2016,(R Z5930 u116 116),Z2016,Z2016⟩,⟨(R Z2993 u114 114),Z6735,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z406,Z4866,(R (R Z7465 u13 13) u77 77),Z406⟩,⟨Z1385,Z5393,Z1385,Z1385⟩,⟨Z2205,Z6138,Z2205,Z2205⟩,⟨Z3191,Z6867,Z3191,Z3191⟩⟩,⟨⟨(R Z745 u13 13),Z4970,(R Z7778 u119 119),(R Z745 u13 13)⟩,⟨(R u96 Z1560 96),Z5571,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),(R (R Z6298 u13 13) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,Z7021,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z151,Z3719,(R Z7202 u74 74),Z151⟩,⟨Z1072,Z5114,Z1072,Z1072⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z6600,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z296 u66 66),Z4760,(R Z7373 u119 119),(R Z296 u66 66)⟩,⟨(R u32 Z1219 32),Z5291,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6000,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3034,(R (R Z6760 u74 74) u119 119),Z3034,Z3034⟩⟩,⟨⟨Z518,Z4902,Z7492,Z518⟩,⟨(R u32 Z1414 32),Z5413,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2235,(R (R (R Z6176 u13 13) u74 74) u77 77),Z2235,Z2235⟩,⟨(R Z3261 u119 119),(R (R (R Z6902 u13 13) u74 74) u77 77),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4994,(R Z7822 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z5646,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R (R Z6342 u13 13) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,Z7059,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,Z3827,(R Z7237 u74 74),Z174⟩,⟨(R Z1121 u54 54),Z5177,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1922 u97 97),Z5830,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2796,Z6648,Z2796,Z2796⟩⟩,⟨⟨Z330,Z4783,(R (R Z7402 u13 13) u77 77),Z330⟩,⟨(R u89 Z1287 89),Z5332,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6038,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3078,(R (R Z6790 u13 13) u77 77),Z3078,Z3078⟩⟩,⟨⟨Z559,Z4927,(R Z7540 u116 116),Z559⟩,⟨(R u96 Z1457 96),Z5502,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R Z6222 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3325,(R (R Z6932 u13 13) u77 77),Z3325,Z3325⟩⟩,⟨⟨Z936,Z5019,Z936,Z936⟩,⟨(R u96 Z1650 96),Z5694,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R Z6388 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,(R (R Z7081 u13 13) u77 77),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3651,(R Z7152 u116 116),(R u1 Z40 1)⟩,⟨Z989,Z5055,Z989,Z989⟩,⟨(R (R Z1791 u33 33) u51 51),Z5731,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6444,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3871,(R (R Z7287 u74 74) u119 119),(R u65 Z226 65)⟩,⟨Z1163,Z5221,Z1163,Z1163⟩,⟨Z1984,Z5863,Z1984,Z1984⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6719,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z366,Z4833,(R (R Z7431 u13 13) u77 77),Z366⟩,⟨(R u89 Z1342 89),Z5371,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u98 Z2167 98),(R Z6104 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3153,(R Z6850 u116 116),Z3153,Z3153⟩⟩,⟨⟨Z690,Z4947,(R Z7661 u116 116),Z690⟩,⟨(R u32 Z1532 32),Z5548,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R Z6278 u119 119),Z2342,Z2342⟩,⟨Z3394,Z6979,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R Z7186 u74 74),(R u65 Z117 65)⟩,⟨(R Z1039 u116 116),Z5091,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1825,Z5764,Z1825,Z1825⟩,⟨(R u50 Z2642 50),Z6492,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z267,Z4735,Z7311,Z267⟩,⟨(R Z1198 u119 119),Z5256,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2025,Z5960,Z2025,Z2025⟩,⟨(R Z2998 u114 114),Z6741,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4877,(R (R Z7471 u13 13) u77 77),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1395,Z5397,Z1395,Z1395⟩,⟨Z2217,(R Z6146 u116 116),Z2217,Z2217⟩,⟨Z3207,(R Z6880 u119 119),Z3207,Z3207⟩⟩,⟨⟨Z749,Z4974,(R Z7791 u119 119),Z749⟩,⟨(R u32 Z1575 32),Z5576,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R (R Z6314 u13 13) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,(R (R (R Z7038 u13 13) u74 74) u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z155,Z3760,(R (R Z7211 u74 74) u119 119),Z155⟩,⟨Z1082,Z5139,Z1082,Z1082⟩,⟨(R (R Z1896 u33 33) u53 53),Z5810,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u118 Z2769 118),(R Z6614 u119 119),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z302,Z4768,(R Z7379 u119 119),Z302⟩,⟨(R u96 Z1235 96),Z5301,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R Z6008 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3045,Z6770,Z3045,Z3045⟩⟩,⟨⟨Z531,Z4907,(R Z7497 u119 119),Z531⟩,⟨(R u32 Z1426 32),Z5420,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2239,(R Z6184 u74 74),Z2239,Z2239⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6908 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z883,Z4998,(R Z7850 u119 119),Z883⟩,⟨(R u96 Z1608 96),Z5661,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),Z6350,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3506,(R Z7064 u119 119),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z186,Z3831,(R (R Z7261 u74 74) u119 119),Z186⟩,⟨Z1127,Z5186,Z1127,Z1127⟩,⟨(R (R Z1950 u34 34) u54 54),Z5834,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6664 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z340,Z4794,(R (R (R Z7407 u13 13) u77 77) u119 119),Z340⟩,⟨(R u89 Z1296 89),Z5336,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2115,Z6046,Z2115,Z2115⟩,⟨(R Z3104 u116 116),Z6799,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z563,Z4931,(R (R Z7553 u116 116) u119 119),Z563⟩,⟨Z1481,Z5513,Z1481,Z1481⟩,⟨(R u112 Z2279 112),(R Z6232 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3331,(R (R Z6938 u13 13) u77 77),Z3331,Z3331⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5030,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5701,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2463 48),Z6400,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3578,Z7092,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R Z7101 u116 116),(R u1 Z8 1)⟩,⟨Z969,Z5035,Z969,Z969⟩,⟨(R u98 Z1749 98),Z5712,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2474 112),Z6418,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z191 u66 66),Z3855,(R (R Z7268 u74 74) u119 119),(R Z191 u66 66)⟩,⟨(R u118 Z1137 118),Z5196,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 Z1957 98),Z5842,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2866 u54 54),(R Z6694 u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z348,Z4812,(R (R Z7414 u13 13) u77 77),Z348⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5353,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R Z2133 u97 97),Z6056,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3121,(R Z6812 u116 116),Z3121,Z3121⟩⟩,⟨⟨Z588,Z4936,Z7571,Z588⟩,⟨(R u89 Z1505 89),Z5526,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2287 112),Z6244,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,(R (R Z6945 u13 13) u77 77),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3660,(R Z7167 u119 119),(R u1 Z90 1)⟩,⟨Z1005,Z5064,Z1005,Z1005⟩,⟨Z1800,Z5742,Z1800,Z1800⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6464,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R Z244 u77 77),Z3876,(R (R Z7293 u13 13) u77 77),(R Z244 u77 77)⟩,⟨Z1173,Z5228,Z1173,Z1173⟩,⟨Z1993,Z5868,Z1993,Z1993⟩,⟨Z2962,(R Z6727 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z379,Z4854,(R (R (R Z7457 u13 13) u77 77) u119 119),Z379⟩,⟨Z1368,Z5378,Z1368,Z1368⟩,⟨(R Z2185 u74 74),Z6116,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3165,Z6856,Z3165,Z3165⟩⟩,⟨⟨Z697,Z4952,(R (R Z7674 u116 116) u119 119),Z697⟩,⟨(R u96 Z1547 96),Z5562,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),Z6288,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3417,(R Z7005 u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R (R (R Z7194 u13 13) u74 74) u77 77),(R u65 Z128 65)⟩,⟨(R Z1063 u17 17),Z5104,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u98 Z1845 98),Z5776,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2648,(R Z6580 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z282,Z4745,(R Z7337 u116 116),Z282⟩,⟨(R u32 Z1206 32),Z5269,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),(R (R Z5972 u13 13) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,(R Z6750 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z471,Z4884,(R (R (R Z7478 u13 13) u77 77) u116 116),Z471⟩,⟨(R u89 Z1401 89),Z5406,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2227,Z6160,Z2227,Z2227⟩,⟨Z3234,Z6887,Z3234,Z3234⟩⟩,⟨⟨(R Z774 u77 77),Z4979,Z7800,(R Z774 u77 77)⟩,⟨(R u32 Z1581 32),Z5585,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),(R (R Z6324 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3462,(R Z7046 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3794,(R (R Z7223 u74 74) u119 119),Z161⟩,⟨(R Z1091 u81 81),Z5156,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1906,Z5823,Z1906,Z1906⟩,⟨(R u118 Z2780 118),Z6624,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z316,Z4776,(R Z7392 u119 119),Z316⟩,⟨(R u96 Z1244 96),Z5309,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z6022,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3050,Z6776,Z3050,Z3050⟩⟩,⟨⟨Z544,Z4920,(R Z7506 u116 116),Z544⟩,⟨(R u96 Z1444 96),Z5483,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R Z6204 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6914 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z904 u17 17),Z5004,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1643 96),Z5680,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6370,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3525,(R (R Z7073 u13 13) u77 77),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7111,(R u65 Z24 65)⟩,⟨Z980,Z5043,Z980,Z980⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5716,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),(R Z6426 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R (R Z7272 u74 74) u116 116),(R u1 Z200 1)⟩,⟨Z1142,Z5201,Z1142,Z1142⟩,⟨(R u98 Z1963 98),Z5855,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2927 113),Z6708,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z352,Z4818,(R (R (R Z7419 u13 13) u77 77) u119 119),Z352⟩,⟨(R Z1328 u25 25),Z5360,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2140,Z6076,Z2140,Z2140⟩,⟨Z3139,Z6822,Z3139,Z3139⟩⟩,⟨⟨(R Z612 u74 74),Z4940,(R Z7612 u116 116),(R Z612 u74 74)⟩,⟨Z1519,Z5537,Z1519,Z1519⟩,⟨Z2312,Z6260,Z2312,Z2312⟩,⟨Z3363,Z6958,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R Z7176 u74 74),(R u1 Z100 1)⟩,⟨Z1021,Z5072,Z1021,Z1021⟩,⟨Z1811,Z5746,Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R Z6472 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3880,(R (R Z7299 u13 13) u77 77),Z256⟩,⟨Z1185,Z5234,Z1185,Z1185⟩,⟨Z2007,Z5872,Z2007,Z2007⟩,⟨Z2985,(R Z6731 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z403,Z4860,(R (R Z7461 u13 13) u77 77),Z403⟩,⟨(R Z1381 u25 25),Z5389,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2202,Z6124,Z2202,Z2202⟩,⟨(R Z3182 u54 54),Z6862,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z724,Z4967,(R Z7770 u116 116),Z724⟩,⟨(R u96 Z1557 96),Z5566,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R (R Z6294 u13 13) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3428,(R Z7016 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R (R (R Z7199 u13 13) u74 74) u77 77),Z141⟩,⟨(R (R Z1068 u17 17) u53 53),Z5109,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1857 98),Z5781,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6592,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z293,Z4752,Z7369,Z293⟩,⟨(R u32 Z1215 32),Z5287,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5994,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3030,(R Z6756 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z483,Z4896,(R (R Z7486 u13 13) u77 77),Z483⟩,⟨Z1406,Z5410,Z1406,Z1406⟩,⟨Z2232,(R Z6170 u74 74),Z2232,Z2232⟩,⟨Z3250,Z6894,Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4991,(R (R Z7819 u116 116) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z5631,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6336 u13 13) u77 77) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,(R Z7052 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z165,Z3823,(R (R Z7232 u74 74) u116 116),Z165⟩,⟨Z1101,Z5170,Z1101,Z1101⟩,⟨(R Z1918 u97 97),Z5827,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6640 u119 119),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z326,Z4780,Z7397,Z326⟩,⟨(R u89 Z1283 89),Z5322,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2084,Z6032,Z2084,Z2084⟩,⟨Z3074,(R (R Z6785 u13 13) u77 77),Z3074,Z3074⟩⟩,⟨⟨Z554,Z4924,(R Z7533 u116 116),Z554⟩,⟨(R u96 Z1451 96),Z5497,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R (R Z6212 u74 74) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5014,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5687,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R Z6379 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3533,(R (R (R Z7078 u13 13) u77 77) u119 119),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3645,Z7145,(R u1 Z36 1)⟩,⟨(R Z985 u81 81),Z5049,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1787 u33 33),Z5727,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2482 112),Z6438,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R (R (R Z7279 u74 74) u116 116) u119 119),(R u1 Z213 1)⟩,⟨Z1159,Z5207,Z1159,Z1159⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6715,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z357,Z4822,(R (R Z7427 u13 13) u77 77),Z357⟩,⟨(R u89 Z1337 89),Z5368,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2159,Z6092,Z2159,Z2159⟩,⟨Z3147,Z6828,Z3147,Z3147⟩⟩,⟨⟨(R Z617 u74 74),Z4944,(R Z7654 u116 116),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z5543,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z6268,Z2333,Z2333⟩,⟨Z3388,Z6973,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R (R Z7182 u74 74) u116 116),(R u1 Z104 1)⟩,⟨Z1036,Z5082,Z1036,Z1036⟩,⟨(R Z1815 u97 97),Z5750,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 Z2639 50),Z6484,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z262,Z3885,(R (R Z7304 u13 13) u77 77),Z262⟩,⟨Z1195,Z5252,Z1195,Z1195⟩,⟨Z2018,Z5954,Z2018,Z2018⟩,⟨(R Z2994 u114 114),Z6736,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u1 Z408 1),Z4867,(R (R Z7466 u13 13) u77 77),(R u1 Z408 1)⟩,⟨(R u89 Z1388 89),Z5394,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2208,Z6140,Z2208,Z2208⟩,⟨(R u118 Z3192 118),(R Z6873 u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z746 u13 13),Z4971,Z7780,(R Z746 u13 13)⟩,⟨(R u96 Z1561 96),Z5573,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),(R (R Z6300 u13 13) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,(R (R Z7023 u116 116) u119 119),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z152,Z3756,(R Z7206 u74 74),Z152⟩,⟨Z1076,Z5132,Z1076,Z1076⟩,⟨Z1873,Z5787,Z1873,Z1873⟩,⟨(R u118 Z2763 118),Z6604,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z298 u66 66),Z4761,Z7374,(R Z298 u66 66)⟩,⟨(R u32 Z1221 32),Z5292,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6002,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R Z6761 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z519,Z4903,Z7493,Z519⟩,⟨(R u32 Z1418 32),Z5414,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2236,(R Z6178 u74 74),Z2236,Z2236⟩,⟨(R Z3262 u119 119),(R Z6903 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4995,(R Z7827 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5649,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R (R Z6344 u13 13) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3501,Z7060,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z177,Z3828,(R Z7257 u74 74),Z177⟩,⟨Z1122,Z5181,Z1122,Z1122⟩,⟨(R Z1923 u97 97),Z5831,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2797,Z6652,Z2797,Z2797⟩⟩,⟨⟨Z332,Z4784,(R (R Z7403 u13 13) u77 77),Z332⟩,⟨(R u89 Z1290 89),Z5333,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6040,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3081,(R (R Z6791 u13 13) u77 77),Z3081,Z3081⟩⟩,⟨⟨Z560,Z4928,Z7543,Z560⟩,⟨(R u96 Z1458 96),Z5505,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R Z6224 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3326,(R (R Z6933 u13 13) u77 77),Z3326,Z3326⟩⟩,⟨⟨Z941,Z5020,Z941,Z941⟩,⟨(R u96 Z1651 96),Z5695,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),Z6392,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,Z7082,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3653,(R Z7154 u119 119),(R u1 Z41 1)⟩,⟨Z992,Z5056,Z992,Z992⟩,⟨Z1796,Z5733,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6448,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3872,(R (R Z7288 u74 74) u119 119),(R u65 Z227 65)⟩,⟨Z1164,Z5223,Z1164,Z1164⟩,⟨Z1987,Z5864,Z1987,Z1987⟩,⟨Z2946,Z6722,Z2946,Z2946⟩⟩,⟨⟨Z374,Z4842,(R (R Z7432 u13 13) u77 77),Z374⟩,⟨Z1348,Z5372,Z1348,Z1348⟩,⟨Z2168,Z6106,Z2168,Z2168⟩,⟨Z3154,(R Z6852 u119 119),Z3154,Z3154⟩⟩,⟨⟨(R Z692 u13 13),Z4948,Z7664,(R Z692 u13 13)⟩,⟨(R u32 Z1533 32),Z5550,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),(R Z6280 u119 119),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3395,Z6981,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R (R (R Z7188 u13 13) u74 74) u77 77),(R u65 Z118 65)⟩,⟨(R Z1040 u116 116),Z5096,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1827,Z5765,Z1827,Z1827⟩,⟨(R u50 Z2643 50),Z6570,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z270,Z4737,Z7313,Z270⟩,⟨(R Z1199 u119 119),Z5257,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2026 u119 119),(R Z5962 u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2999,(R Z6742 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z4878,(R (R Z7472 u13 13) u77 77),(R u65 Z447 65)⟩,⟨(R u89 Z1397 89),Z5402,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2218,(R Z6148 u116 116),Z2218,Z2218⟩,⟨Z3211,Z6883,Z3211,Z3211⟩⟩,⟨⟨Z768,Z4975,(R Z7793 u119 119),Z768⟩,⟨(R u32 Z1577 32),Z5579,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),(R (R Z6316 u13 13) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,(R Z7039 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z156,Z3761,(R Z7214 u74 74),Z156⟩,⟨Z1083,Z5143,Z1083,Z1083⟩,⟨(R (R Z1897 u33 33) u53 53),Z5813,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 Z2770 118),(R Z6616 u119 119),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z308,Z4769,Z7380,Z308⟩,⟨(R u96 Z1236 96),Z5302,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),(R Z6014 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3046,Z6771,Z3046,Z3046⟩⟩,⟨⟨Z534,Z4909,Z7498,Z534⟩,⟨(R u32 Z1430 32),Z5422,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,(R Z6186 u74 74),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6909 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z895,Z4999,Z895,Z895⟩,⟨(R u32 Z1629 32),Z5662,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),Z6352,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3517,Z7065,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z187,Z3832,(R Z7263 u74 74),Z187⟩,⟨(R u118 Z1128 118),Z5189,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u98 Z1951 98),Z5836,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6666 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z341,Z4796,(R (R Z7408 u13 13) u77 77),Z341⟩,⟨(R u89 Z1299 89),Z5337,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2116,Z6048,Z2116,Z2116⟩,⟨Z3105,Z6805,Z3105,Z3105⟩⟩,⟨⟨Z564,Z4932,(R Z7556 u116 116),Z564⟩,⟨(R (R Z1489 u13 13) u25 25),Z5514,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2280 112),(R (R Z6234 u13 13) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3333,(R (R Z6939 u13 13) u77 77),Z3333,Z3333⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5031,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5702,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z6402,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3579,Z7094,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34353 ok34353)
