import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35852 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 3211639) (lf 13556596786) (lf 319503)) (node (lf 64324987297813) (lf 9150548930943806783542) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 1157562558757945448) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672243) (lf 15570108436) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243039680132513813) (lf 6641539521041959993372) (lf 9076843028238220197958) (lf 1243039680132513813)) (node (lf 8389107771) (lf 9298140914424935563348) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 130851279847436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 1126008766681628698) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 111061479538708) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105567) (lf 1044913185855258638) (lf 2105567) (lf 2105567)) (node (lf 3293467) (lf 111061680865316) (lf 3293467) (lf 3293467))) (node (node (lf 97318390292645) (lf 8855247897879028072492) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 141298653347882) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856700463) (lf 1107975676205760532) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342661) (lf 909820588183666730) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 1126030756914511922) (lf 42334217805837)) (node (lf 11437512784544570728486) (lf 9298086856935755857978) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 52232641470535) (lf 6124958620587021942796) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950943288) (lf 909817289648668698) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1261056277933719577) (lf 6641602571436743295004) (lf 130855440597066) (lf 1261056277933719577)) (node (lf 4228341815) (lf 9372063002007264231514) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 1098956382188765198) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 6272640672762163413028) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3691323431) (lf 8043618172535514284062) (lf 3691323431) (lf 3691323431)) (node (lf 13826064583) (lf 108862456250394) (lf 13826064583) (lf 13826064583)) (node (lf 16242262244) (lf 8560181040999756775438) (lf 16242262244) (lf 16242262244)) (node (lf 3260709) (lf 9224480012531250675748) (lf 3260709) (lf 3260709))) (node (node (lf 61026049777679) (lf 9150666019036560490540) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 909834887673495620) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788374702) (lf 891806189405683732) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359055) (lf 9224254835848416624682) (lf 3359055) (lf 3359055)))) (node (node (node (lf 25840603766799) (lf 8043483056850111528976) (lf 1044942872669470788) (lf 25840603766799)) (node (lf 12416639129) (lf 8855365006862502707272) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 6272640659568023879692) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979451) (lf 1107976775717404698) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069845) (lf 9150404801462079504412) (lf 1126034055449444434) (lf 51129237069845)) (node (lf 12819226783) (lf 1157552656979132428) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 6125057700878335901710) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 765702102109732900) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335525) (lf 9371927861033094037534) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270279) (lf 765702107411333156) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803301) (lf 127552879132686) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789))) (node (node (lf 7010555477762724118670) (lf 9298086850338686091310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 1071965573770756166) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 134148203626516) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 11409178666) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10035389081661512728588) (lf 6862900447727854010392) (lf 909835981883523142) (lf 10035389081661512728588)) (node (lf 67623924949019) (lf 9372062994310682837068) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 107761535320076) (lf 16711885001) (lf 16711885001)) (node (lf 138005018534075) (lf 135247849472026) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10551960966121102983182) (lf 9371864809538799108124) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1548465) (lf 10805690382) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 91268994875406) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 7305793448880598712356) (lf 3490065) (lf 3490065))) (node (node (lf 10994736881380318609451) (lf 9371900844932887904296) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 120410416455883) (lf 1157533967026012198) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960491) (lf 5503139860) (lf 7449960491) (lf 7449960491)) (node (lf 3359035) (lf 9002920926362240368678) (lf 3359035) (lf 3359035))) (node (node (lf 11879702673) (lf 8855392017465150701620) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 1126010968322555978) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 1098987168514752532) (lf 139104664330421) (lf 139104664330421)) (node (lf 3211625) (lf 891820483057057842) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 13490135185) (lf 3408249) (lf 1126010965704917042) (lf 13490135185)) (node (lf 103366442524836) (lf 9371927874227233570870) (lf 103366442524836) (lf 103366442524836)) (node (lf 102762974726248130400518164) (lf 17248977012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775308983) (lf 15972810772) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1761433) (lf 7526983236581629083676) (lf 137452242026566) (lf 1761433)) (node (lf 8389107757) (lf 9372062998708729348180) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051466) (lf 78067070566414) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1153060609606779068) (lf 1107996566926999578) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 160531650773029) (lf 8043564129339985739806) (lf 160531650773029) (lf 160531650773029)) (node (lf 1026937276964864197) (lf 1318932) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105565) (lf 1125977980355887118) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 9224281854147646013476) (lf 3440925) (lf 3440925))) (node (node (lf 103915460059277) (lf 8043618180232095678508) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1125993373989027882) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538449985582) (lf 882796790993436692) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375433) (lf 1071950177184923690) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1207006484530167821) (lf 3506557) (lf 8560181070686570725444) (lf 1207006484530167821)) (node (lf 135802505322663) (lf 8043744288718243676218) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996333166656897094) (lf 78074720927756) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136905775554793) (lf 1071946878649925658) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14564139161) (lf 9297933718055750565916) (lf 9076870052035007725642) (lf 14564139161)) (node (lf 4228309039) (lf 9372081032898448162936) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 747675606019424270) (lf 8389369885) (lf 8389369885)) (node (lf 1056895) (lf 7453232293481722200100) (lf 1056895) (lf 1056895))) (node (node (lf 100067236446375) (lf 9371783745845017919518) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535120453701) (lf 10805198874) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 9076689875064563744782) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 7453250308979743342630) (lf 3211559) (lf 3211559))) (node (node (lf 97318524510351) (lf 7600896323561772761134) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929432590) (lf 13154656324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 11408850964) (lf 62129856913489) (lf 62129856913489)) (node (lf 3195219) (lf 108863060230186) (lf 3195219) (lf 3195219)))) (node (node (node (lf 43433863667727) (lf 6641602564839673528336) (lf 1107993268392181828) (lf 43433863667727)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 765688905822715916) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 891806189405683738) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 7600896313666168111132) (lf 9003083092232709718120) (lf 85837127663781805736280084)) (node (lf 516145) (lf 88520215658510) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 7305649321597894688782) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9002776810074652622884) (lf 3482023) (lf 3482023))) (node (node (lf 12416524455) (lf 9371765736944066543656) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906181) (lf 11007172644) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 135249460641806) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506479) (lf 107763280150566) (lf 3506479) (lf 3506479))) (node (node (lf 3288719405) (lf 9372062977818008420398) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 1126008767151816774) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 909834881834975252) (lf 68727329169461) (lf 68727329169461)) (node (lf 3440993) (lf 1125993373518938154) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9731956877) (lf 7822194189957278826520) (lf 9002920943954426413126) (lf 9731956877)) (node (lf 138001394393259) (lf 8855401038958056620110) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 8560181039900245147660) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 107757643005978) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12819095695) (lf 8043744272225569259548) (lf 12819095695) (lf 12819095695)) (node (lf 1515681) (lf 1157559254183215118) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 7231889366900686536718) (lf 778329) (lf 778329)) (node (lf 3277077) (lf 107763145932836) (lf 3277077) (lf 3277077))) (node (node (lf 102816082665643) (lf 9372062974519473537064) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860593524939) (lf 1157552658723962918) (lf 119860593524939) (lf 119860593524939)) (node (lf 13355992209000575352874) (lf 134148203429908) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3375425) (lf 1098969576328806438) (lf 3375425) (lf 3375425))) (node (node (lf 16174686381) (lf 9372026952319524274228) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 2105426) (lf 14027432081) (lf 14027432081)) (node (lf 9150688575524852891828) (lf 1044946171204288532) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3285391) (lf 13153894450) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13423018128) (lf 3506553) (lf 137447141425202) (lf 13423018128)) (node (lf 134153036538020) (lf 9298276005921082507318) (lf 134153036538020) (lf 134153036538020)) (node (lf 120960776315076) (lf 17249026170) (lf 120960776315076) (lf 120960776315076)) (node (lf 1144050661371822262) (lf 1099009158747635732) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1499295) (lf 8043492070646436053020) (lf 1044946171204354122) (lf 1499295)) (node (lf 12685107357) (lf 9150666042126304673878) (lf 12685107357) (lf 12685107357)) (node (lf 137453719216330) (lf 78068681179150) (lf 137453719216330) (lf 137453719216330)) (node (lf 69826975227999) (lf 135247849734170) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125905692598437) (lf 6863008537417445982238) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554316997) (lf 137449758998548) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777825) (lf 8560172033800502018062) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 127554355527716) (lf 3359007) (lf 3359007))) (node (node (lf 792728653582860428) (lf 8855355984270085161004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989720716) (lf 141302814277682) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203907735759) (lf 1044926379994693652) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539273) (lf 7305793452179133595690) (lf 3539273) (lf 3539273)))) (node (node (node (lf 94568470151309) (lf 3408255) (lf 9076689904751377694788) (lf 94568470151309)) (node (lf 8120639543) (lf 9150566947541339553850) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 1098955282677137420) (lf 16577667287) (lf 16577667287)) (node (lf 136905641238745) (lf 765703198936973338) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738740763) (lf 7822203199355556839452) (lf 1126027458379579474) (lf 50031738740763)) (node (lf 8523341871) (lf 2105377) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 891790796242763790) (lf 14832853149) (lf 14832853149)) (node (lf 2105599) (lf 8781397866791225835556) (lf 2105599) (lf 2105599))) (node (node (lf 1384489) (lf 8043708244528061857822) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039095364) (lf 2105370) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1908841) (lf 8781559984283183562766) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 9224137740059081523238) (lf 3457321) (lf 3457321))) (node (node (lf 96218744414351) (lf 9371783754641110941742) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 909835981346619425) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161131920359472) (lf 1125993373518610452) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3342675) (lf 9224263843047671382058) (lf 3342675) (lf 3342675)))) (node (node (node (lf 113811198828687) (lf 8043618164838932889616) (lf 130855037943876) (lf 113811198828687)) (node (lf 33539064487963) (lf 9372026963314640552008) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 8560054939110678544396) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140467) (lf 1071950177184858138) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120957017759884) (lf 8855274910680699322396) (lf 137454926381166) (lf 120957017759884)) (node (lf 1056817) (lf 141296774037518) (lf 1056817) (lf 1056817)) (node (lf 8523603999) (lf 90169483231246) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 891802890870865956) (lf 3178765) (lf 3178765))) (node (node (lf 12416524453) (lf 9371846801737359360040) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1157559255659610148) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 9076897040647423164430) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227955) (lf 7453376409769309945894) (lf 3227955) (lf 3227955))) (node (node (lf 3288703017) (lf 7379535397975390371892) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1044946175029739594) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 1071964470836232212) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539297) (lf 130853293113386) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7674638256168252850316) (lf 8043618169236979400728) (lf 13288226886) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 9298140911126400680014) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905947) (lf 9076689873965052117004) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084829) (lf 1107993268392067098) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1318945) (lf 9298140883638609985564) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 90170758299668) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 8781415869095107444750) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 7453376408669798318116) (lf 3408153) (lf 3408153))) (node (node (lf 128655344107691) (lf 6715425585324827770924) (lf 128655344107691) (lf 128655344107691)) (node (lf 1679437) (lf 1157559255793827878) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 765702099425329172) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 130853024677926) (lf 3506497) (lf 3506497))) (node (node (lf 168228903354419) (lf 9371846809433940754486) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 141303619682386) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 1107996566926999572) (lf 69827109511255) (lf 69827109511255)) (node (lf 3457393) (lf 1126007667169984562) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1155085) (lf 3244411) (lf 16375513138) (lf 1155085)) (node (lf 34638307680295) (lf 8043681238323460374586) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716100) (lf 1108019659557224564) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2039929) (lf 747687700647411738) (lf 2039929) (lf 2039929))) (node (node (lf 117659959279768) (lf 9371657643955939688476) (lf 1107996566927065162) (lf 117659959279768)) (node (lf 16980091061) (lf 9150666044325327929434) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 78070828662798) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711701987074490430) (lf 16509747226) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125355869667493) (lf 7527109338470707314718) (lf 125355869667493) (lf 125355869667493)) (node (lf 5839118407) (lf 141298653020186) (lf 5839118407) (lf 5839118407)) (node (lf 2900074) (lf 9076680867865308987406) (lf 2900074) (lf 2900074)) (node (lf 3490079) (lf 137449960325156) (lf 3490079) (lf 3490079))) (node (node (lf 1433647) (lf 9371873825534146887724) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 141303619682354) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773485231) (lf 1107976775717404692) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342667) (lf 107763548586026) (lf 3342667) (lf 3342667)))) (node (node (node (lf 918828892453732493) (lf 3539327) (lf 111063828348996) (lf 918828892453732493)) (node (lf 8120639529) (lf 9372026955618059157562) (lf 8120639529) (lf 8120639529)) (node (lf 16577650887) (lf 9395453964) (lf 16577650887) (lf 16577650887)) (node (lf 9445854496202495295672) (lf 909818389160312858) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1270064576834289691) (lf 8043591149838238384156) (lf 16778215506) (lf 1270064576834289691)) (node (lf 12819325087) (lf 141296639819788) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 1071934784021938190) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 765702099962249252) (lf 3187075) (lf 3187075))) (node (node (lf 10920724719606218145828) (lf 8043744273325080887326) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119310502125765) (lf 135250735710234) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 1044913185855520782) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 1044926379994791974) (lf 3244331) (lf 3244331))) (node (node (lf 131403384971407) (lf 7896134300734210031662) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 141300532396102) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 5503336468) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 8781559999676346351658) (lf 3424599) (lf 3424599)))) (node (node (node (lf 927837191354318991) (lf 9372080975723843518480) (lf 9003083072441500418116) (lf 927837191354318991)) (node (lf 34638576115739) (lf 9150666036628746534988) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384921) (lf 9395650572) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163867) (lf 127550328553498) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1302559) (lf 7822320292945868685340) (lf 9224471046013926146158) (lf 1302559)) (node (lf 1564849) (lf 1157536164438687758) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 9224110705267177717774) (lf 14967070879) (lf 14967070879)) (node (lf 3326221) (lf 11006263332) (lf 3326221) (lf 3326221))) (node (node (lf 1400875) (lf 7896134297435675148328) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 1157518573862993958) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117024664621220008) (lf 3355656212) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391797) (lf 9002902911963730853926) (lf 3391797) (lf 3391797))) (node (node (lf 7583703081) (lf 7822338320538517733428) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1157555959674814538) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 108857154650132) (lf 139104933028021) (lf 139104933028021)) (node (lf 3260771) (lf 9003083058147849257002) (lf 3260771) (lf 3260771)))) (node (node (node (lf 46732801187861) (lf 9372080980121890029592) (lf 1126008766681727046) (lf 46732801187861)) (node (lf 1548349) (lf 9372062995410194464846) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 9395912716) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 13288128538) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 9372080982320913285148) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 107762944606228) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 882783596854001678) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 9002902910864219226148) (lf 3522841) (lf 3522841))) (node (node (lf 33538124898341) (lf 7600869300864496861228) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493458444) (lf 141298653085738) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574827) (lf 1044925280483049492) (lf 69826572574827) (lf 69826572574827)) (node (lf 3195205) (lf 9003083055948826001446) (lf 3195205) (lf 3195205))) (node (node (lf 31339638579237) (lf 9371873831031705026614) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823505596499) (lf 17248878696) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923154006) (lf 130849266352148) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3178869) (lf 13288128562) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 581647) (lf 3252619) (lf 1071967769371164722) (lf 581647)) (node (lf 93091568025198314593222676) (lf 9298122883533751631926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045637) (lf 15973228654) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775538391) (lf 1071984262045827092) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10182981059645553180693) (lf 6715326497336932417564) (lf 130855172161606) (lf 10182981059645553180693)) (node (lf 4094074909) (lf 9371927890719907987540) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 134149814779916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 1044946171204288538) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1351717) (lf 9371720695450234617886) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 10805198868) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 9529868302) (lf 1826977) (lf 1826977)) (node (lf 3326235) (lf 8781559996377811468324) (lf 3326235) (lf 3326235))) (node (node (lf 97318390292621) (lf 9150395803058917769260) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 11409825834) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 1125990074983677972) (lf 69826438324303) (lf 69826438324303)) (node (lf 3211591) (lf 93463991697450) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1206988891270283277) (lf 3416479) (lf 1126035154961088562) (lf 1206988891270283277)) (node (lf 12416639143) (lf 9371873833230728282170) (lf 12416639143) (lf 12416639143)) (node (lf 65427317907539) (lf 6272532573176966791180) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 90165456699418) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774804) (lf 6862963500321660567580) (lf 134153975529546) (lf 10330573028833030774804)) (node (lf 4228341807) (lf 9298276037806919712880) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 1107963581577723918) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 747687701452734500) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3691372583) (lf 8855274911780210950174) (lf 3691372583) (lf 3691372583)) (node (lf 14362935495) (lf 108860308766746) (lf 14362935495) (lf 14362935495)) (node (lf 16443580645) (lf 108861181181966) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 765703199473877030) (lf 3309861) (lf 3309861))) (node (node (lf 91277957943850287122137102) (lf 9372080991117006307372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 107762944720964) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913600174) (lf 909820588183601172) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3457359) (lf 7453376411968333201450) (lf 3457359) (lf 3457359)))) (node (node (node (lf 43432789811215) (lf 9371648630159615164432) (lf 13154009156) (lf 43432789811215)) (node (lf 16711622839) (lf 9150512912042392404040) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 747674507313201164) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002907) (lf 1125991174495322138) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 33537051025421) (lf 9371765730346996776988) (lf 130857453863016) (lf 33537051025421)) (node (lf 17114325167) (lf 17248124940) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 6272631653468280750094) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935))) (node (node (lf 11342766245) (lf 9372026940224896368670) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 882795697723179044) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 9003056021156922195982) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457325) (lf 7453367402570055188518) (lf 3457325) (lf 3457325))) (node (node (lf 8781505959783715651750) (lf 9371873826633658515502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 1157555959406379078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 135247849472020) (lf 68727597867093) (lf 68727597867093)) (node (lf 3318163) (lf 1071950177185185834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 82209907429036952849072140) (lf 7822131139562495524888) (lf 8560199086184591867974) (lf 82209907429036952849072140)) (node (lf 67623924883483) (lf 9372081008709192351820) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 8781532961585907662860) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 137447141163034) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10551960982613844549658) (lf 8043708243428550230044) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1548449) (lf 17248141326) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 9002758783581515202574) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 7453367401470543560740) (lf 3522833) (lf 3522833))) (node (node (lf 1342130966160048171) (lf 9371927866530652176424) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 129207314784459) (lf 1157536166049300518) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266891) (lf 127550328356884) (lf 8255266891) (lf 8255266891)) (node (lf 3506491) (lf 9224281855247157641254) (lf 3506491) (lf 3506491))) (node (node (lf 16174686383) (lf 9150539922645040398388) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 1157562556744679498) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 1107994367903711252) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3359083) (lf 909834881834975282) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 13490266257) (lf 3424633) (lf 671794) (lf 13490266257)) (node (lf 1098981675520925860) (lf 9150666024534118629430) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 16510099574) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421719) (lf 16375513108) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12282224793) (lf 7600770212876601507868) (lf 9076870049835984470086) (lf 12282224793)) (node (lf 8389107741) (lf 9372081013107238862932) (lf 8389107741) (lf 8389107741)) (node (lf 122060556427466) (lf 738668406630416398) (lf 122060556427466) (lf 122060556427466)) (node (lf 1153060609204125884) (lf 1126010965704917018) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160532187643941) (lf 6862999530218191224862) (lf 160532187643941) (lf 160532187643941)) (node (lf 116561924391109) (lf 2105364) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810593) (lf 7305793436785970806798) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 11006525476) (lf 3473693) (lf 3473693))) (node (node (lf 97318390243469) (lf 8855274919476792344620) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 1157562554597195818) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735787) (lf 891803990382395412) (lf 140203907735787) (lf 140203907735787)) (node (lf 3424585) (lf 1098971775351799850) (lf 3424585) (lf 3424585)))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 108864805060676) (lf 95118293082253)) (node (lf 16577388711) (lf 9298122885732774887482) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856315822150) (lf 76967558938636) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775554777) (lf 1098968476816801818) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 32437673631771) (lf 9371720694350722990108) (lf 9224444004624952574026) (lf 32437673631771)) (node (lf 4228309023) (lf 88520216551438) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 765690004797341710) (lf 14832853205) (lf 14832853205)) (node (lf 1056893) (lf 747687703600218148) (lf 1056893) (lf 1056893))) (node (node (lf 11678318759) (lf 7822320294045380313118) (lf 11678318759) (lf 11678318759)) (node (lf 57729259987013) (lf 17247649818) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 9224263827654508593166) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 765703201621360678) (lf 3260711) (lf 3260711))) (node (node (lf 131403519221931) (lf 8043618181331607306286) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912858300615) (lf 17248583748) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209264) (lf 1071950177184858132) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3227987) (lf 8781541985277836836906) (lf 3227987) (lf 3227987)))) (node (node (node (lf 96217938927759) (lf 8043555114444149587984) (lf 1126007667170099268) (lf 96217938927759)) (node (lf 16711622825) (lf 9298113886230101524552) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 7231889365801174908940) (lf 5973385241) (lf 5973385241)) (node (lf 67627146502203) (lf 909820588183601178) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 85837127663781805736280076) (lf 7822257242551085383708) (lf 9076870068527682142312) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 88520215707662) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 7453223274187839537166) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 9076563786369625047076) (lf 3514795) (lf 3514795))) (node (node (lf 128105521160359) (lf 8043618178033072422952) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270277) (lf 17248321572) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 137448483930126) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522863) (lf 8781532975879558823974) (lf 3522863) (lf 3522863))) (node (node (lf 3288719401) (lf 9372080992216517935150) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 1157562556476244038) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 107757643005972) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3473761) (lf 127554758180906) (lf 3473761) (lf 3473761)))) (node (node (node (lf 14026940559) (lf 6862999526919656341528) (lf 9076707920249398837318) (lf 14026940559)) (node (lf 138001528610987) (lf 9150548944137946316878) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398278171) (lf 108861046964236) (lf 51133398278171) (lf 51133398278171)) (node (lf 9298289549712696230074) (lf 13153894426) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14966579343) (lf 9150548916650155622428) (lf 14966579343) (lf 14966579343)) (node (lf 2105529) (lf 1157560353694859278) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 7305676343195658960910) (lf 778321) (lf 778321)) (node (lf 3293461) (lf 8781532974780047196196) (lf 3293461) (lf 3293461))) (node (node (lf 129205167038635) (lf 9372080988917983051816) (lf 129205167038635) (lf 129205167038635)) (node (lf 128656686547147) (lf 11141390374) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846282987) (lf 135247849275412) (lf 16846282987) (lf 16846282987)) (node (lf 3408193) (lf 1125991174495682598) (lf 3408193) (lf 3408193))) (node (node (lf 16174686377) (lf 9372080995515052818484) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 130852689133650) (lf 16174948553) (lf 16174948553)) (node (lf 9298262528114529304756) (lf 13556596756) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3342703) (lf 1071964470836232242) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 13423149200) (lf 3539321) (lf 15570108466) (lf 13423149200)) (node (lf 1098981675520925860) (lf 9372062982216054931510) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184308437) (lf 1157559260625666158) (lf 134155184308437) (lf 134155184308437)) (node (lf 1117028513516011702) (lf 1108016358136594452) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1761439) (lf 8855148809891132719132) (lf 13556662346) (lf 1761439)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 137453853434058) (lf 882783596853755918) (lf 137453853434058) (lf 137453853434058)) (node (lf 115457138711704186634747966) (lf 15570108442) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229469349) (lf 8043600158137004769310) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 90170758299674) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 107761669537806) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 130852890460196) (lf 3408159) (lf 3408159))) (node (node (lf 846773498580123788) (lf 9371864818334892130348) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1318962) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 11140382740) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244363) (lf 7453367404769078444074) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112160656195725) (lf 3441023) (lf 9224263857341322543172) (lf 112160656195725)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 1125976880844013580) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360888) (lf 91262820859930) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1270046982769180699) (lf 8043564128240474112028) (lf 15972810834) (lf 1270046982769180699)) (node (lf 8523341855) (lf 137449759055994) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 78070828711950) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 9002758795676143108132) (lf 2105597) (lf 2105597))) (node (node (lf 57727112241189) (lf 8855364983772758523934) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593321030) (lf 141303216979994) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 9002920913168100835342) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 891803990382493734) (lf 3506473) (lf 3506473))) (node (node (lf 131403384971431) (lf 7600959373956556062766) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 909835987185123398) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731607728) (lf 107756703334420) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3391829) (lf 909820588720734250) (lf 3391829) (lf 3391829)))) (node (node (node (lf 95668115996815) (lf 9371783738148436525072) (lf 134153572876356) (lf 95668115996815)) (node (lf 33539064422427) (lf 9372062992111659581512) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 93467883945996) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140459) (lf 107756703334426) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120958896832669) (lf 9150422815860589019164) (lf 135256305746036) (lf 120958896832669)) (node (lf 96718788214909369626001440) (lf 882783600947789838) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 8781388847497343172622) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 909817289648783396) (lf 3244301) (lf 3244301))) (node (node (lf 128105521160357) (lf 8855355982071061905448) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 1107975679092113444) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 90162369609748) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277107) (lf 891803991187963942) (lf 3277107) (lf 3277107))) (node (node (lf 3288702993) (lf 7822257255745224917044) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 13557309514) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576181) (lf 1107993268392067092) (lf 139104664576181) (lf 139104664576181)) (node (lf 3162467) (lf 134151828045866) (lf 3162467) (lf 3162467)))) (node (node (node (lf 29139004497941) (lf 8043699234030272217112) (lf 1071965570347974726) (lf 29139004497941)) (node (lf 1126004373065261226) (lf 9371927887421373104206) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626341195851) (lf 9224263826554996965388) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084797) (lf 1126007667169984538) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270367) (lf 9371927859933582409756) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 141298250317844) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 9002776797980024717326) (lf 1056861) (lf 1056861)) (node (lf 3424537) (lf 891802891676336164) (lf 3424537) (lf 3424537))) (node (node (lf 128655344124075) (lf 6862999537914772619308) (lf 128655344124075) (lf 128655344124075)) (node (lf 44535388921925) (lf 1157560355305472038) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 882795691481792532) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 134151559610406) (lf 3522881) (lf 3522881))) (node (node (lf 168229171789875) (lf 9371864823832450269238) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 141303753916498) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 1126010965704917012) (lf 69827109511223) (lf 69827109511223)) (node (lf 3482023) (lf 909835981346619442) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 24740957921293) (lf 3277179) (lf 16509747250) (lf 24740957921293)) (node (lf 65425170161715) (lf 8043699252721969889338) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 1126035157578367094) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 765702099425329178) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 6862945485923151052828) (lf 1126010965704982602) (lf 1253401)) (node (lf 12684992669) (lf 9298239996915272777818) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1044913185855012878) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889967) (lf 16778215450) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 125356406538405) (lf 7600896314765679738910) (lf 125356406538405) (lf 125356406538405)) (node (lf 1468220762757857351) (lf 17247387674) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925349) (lf 9224254820455253835790) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 9003083054849314373668) (lf 3522847) (lf 3522847))) (node (node (lf 25841409253391) (lf 8855419034664868462636) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 141303753916466) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407411798191) (lf 1125991174495322132) (lf 131407411798191) (lf 131407411798191)) (node (lf 3391821) (lf 8781532978078582079530) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1171471) (lf 5829873768000938803216) (lf 8781560013969997512772) (lf 1171471)) (node (lf 8120639513) (lf 9298276008120105762874) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101254) (lf 7305649320498383061004) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056315) (lf 91264968343578) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1099009158747635794) (lf 1286173)) (node (lf 17114325179) (lf 882782501436162060) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 1098956382188814350) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 7231889378995314442276) (lf 3219847) (lf 3219847))) (node (node (lf 10920940896786848227366) (lf 8855419026968287068190) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595147973) (lf 141303753916442) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361844068098120) (lf 9530130446) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260715) (lf 11140481062) (lf 3260715) (lf 3260715))) (node (node (lf 105015105872015) (lf 8043708253324154880046) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 1157552660871446598) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 127550328553492) (lf 16846332147) (lf 16846332147)) (node (lf 3359067) (lf 9002920928561263624234) (lf 3359067) (lf 3359067)))) (node (node (node (lf 113261375897743) (lf 5829873772398985314328) (lf 9076870048736472842308) (lf 113261375897743)) (node (lf 67624193450011) (lf 9298239989218691383372) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 1071933684510507020) (lf 14564368585) (lf 14564368585)) (node (lf 140204578857179) (lf 409626) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 34636696870927) (lf 8043681221830785957916) (lf 9224480053213180903534) (lf 34636696870927)) (node (lf 1564833) (lf 88520216166414) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 747675606824828942) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 1098968476816916516) (lf 3408145) (lf 3408145))) (node (node (lf 32438747504683) (lf 8855364989270316662824) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486246156383649867) (lf 141298384650278) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1925227) (lf 107756703137812) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 909818389697478694) (lf 3359031) (lf 3359031))) (node (node (lf 7583703057) (lf 8043699249423435006004) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 1098989370558283850) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 1044943972181000212) (lf 136905641074869) (lf 136905641074869)) (node (lf 3309923) (lf 9076870034442821681194) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1243022086335823893) (lf 6198817663272125448220) (lf 127556637229126) (lf 1243022086335823893)) (node (lf 4094124085) (lf 9372081009808703979598) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 1071933684510769164) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227422780) (lf 1071965570347876378) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319071) (lf 8043537107742221467678) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 141300398063636) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 891790796242960398) (lf 1827037) (lf 1827037)) (node (lf 3162395) (lf 9224263839749136498724) (lf 3162395) (lf 3162395))) (node (node (lf 24741897609229) (lf 7822230229749414133804) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493409292) (lf 891806195512819754) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129856929871) (lf 11006148628) (lf 62129856929871) (lf 62129856929871)) (node (lf 3227973) (lf 9224443984833743274022) (lf 3227973) (lf 3227973))) (node (node (lf 29140480991253) (lf 9150539923744552026166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1157555961688080488) (lf 1744981) (lf 1744981)) (node (lf 1684415537923153974) (lf 134148203888660) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3277173) (lf 1098987168514752562) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 581671) (lf 3277175) (lf 1098989367538040882) (lf 581671)) (node (lf 134702591025317) (lf 9150566945342316298294) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 17248927854) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672215) (lf 1108013059601661972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302681) (lf 6862900449926877265948) (lf 134153707094086) (lf 1302681)) (node (lf 8389107765) (lf 9150666041026793046100) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 135249326424076) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 13556596762) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 29140078370853) (lf 6862972508620426952734) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 17247649812) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810649) (lf 1071934784022134798) (lf 1810649) (lf 1810649)) (node (lf 3375389) (lf 9002920925262728740900) (lf 3375389) (lf 3375389))) (node (node (lf 103915460059301) (lf 9371756731943835041836) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 11409563690) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324271) (lf 765703198936973332) (lf 69826438324271) (lf 69826438324271)) (node (lf 3260743) (lf 1044928579018047530) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1207006483456327693) (lf 3441021) (lf 7453376426261984362564) (lf 1207006483456327693)) (node (lf 135802102669479) (lf 7896161328929044070458) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 639588116256112652) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 1044925280483049498) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1515673) (lf 7895981168451274506268) (lf 135253487173706) (lf 1515673)) (node (lf 4228341791) (lf 9372063014101892137072) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 1125977980355641358) (lf 8389369933) (lf 8389369933)) (node (lf 9445881518900173848766) (lf 7231871364596804927524) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1324087980348211239) (lf 9150422816960100646942) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14362984647) (lf 111059332055066) (lf 14362984647) (lf 14362984647)) (node (lf 15638241477) (lf 8781541969884674048014) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7231889380094826070054) (lf 3326245) (lf 3326245))) (node (node (lf 91277957943849737030778894) (lf 6863008546213539004462) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1044942876494856260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788145326) (lf 93463991631892) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3539279) (lf 891806190211219498) (lf 3539279) (lf 3539279)))) (node (node (node (lf 43433863553039) (lf 6862900443329807499280) (lf 1071964470836346948) (lf 43433863553039)) (node (lf 12416622761) (lf 9371873840927309676616) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 7231871351402665394188) (lf 5973401625) (lf 5973401625)) (node (lf 68727732002875) (lf 93461844148250) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 33537050976269) (lf 7379535384781250838556) (lf 134155988795496) (lf 33537050976269)) (node (lf 17114325151) (lf 1098966829160628236) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 738668407570071566) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 93469494558756) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402149) (lf 9372080983420424912926) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 90170758676516) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 130851414065166) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359023) (lf 882796791933206566) (lf 3359023) (lf 3359023))) (node (node (lf 8781505959783715651726) (lf 8855401021365870575662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1098987171535028294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 137447141163028) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375457) (lf 1098971775352061994) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10035389090458612408334) (lf 8043492068447412797464) (lf 111063962566726) (lf 10035389090458612408334)) (node (lf 94905178124558541550665754) (lf 9150539936938691559502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 9076680866765797359628) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 891820483057057818) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550798350) (lf 7896161312436369653788) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 1157555955648282638) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 9224119712466432475150) (lf 17114587295) (lf 17114587295)) (node (lf 3178773) (lf 882795692421578788) (lf 3178773) (lf 3178773))) (node (node (lf 1342130966965354539) (lf 9150666016837537234984) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 129207314800843) (lf 91270270304294) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 213012) (lf 8255266859) (lf 8255266859)) (node (lf 3522875) (lf 11140743206) (lf 3522875) (lf 3522875))) (node (node (lf 11879686313) (lf 9371900851529957670964) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 141302814277714) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513076) (lf 1126008766681628692) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3211631) (lf 107757643006002) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 13490266265) (lf 3449251) (lf 130849266352178) (lf 13490266265)) (node (lf 134153036562613) (lf 9298239977124063477814) (lf 134153036562613) (lf 134153036562613)) (node (lf 134705007206597) (lf 17248993398) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 16509747220) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429708441) (lf 7822131141761518780444) (lf 9224444002425929318470) (lf 14429708441)) (node (lf 12685107381) (lf 9298140915524447191126) (lf 12685107381) (lf 12685107381)) (node (lf 137453853442267) (lf 747675606019375118) (lf 137453853442267) (lf 137453853442267)) (node (lf 2089087) (lf 671770) (lf 2089087) (lf 2089087))) (node (node (lf 160532187676709) (lf 7822230222052832739358) (lf 160532187676709) (lf 160532187676709)) (node (lf 125358017413317) (lf 141303619682324) (lf 125358017413317) (lf 125358017413317)) (node (lf 1777873) (lf 7453367389375915655182) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 1071946878650302500) (lf 3490077) (lf 3490077))) (node (node (lf 103915460010125) (lf 9371783753541599313964) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 141300800766002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090831) (lf 909818389160312852) (lf 132507192090831) (lf 132507192090831)) (node (lf 3457353) (lf 1107978974740758570) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 8781541999571487998020) (lf 112711552868493)) (node (lf 1107989974287311014) (lf 9371909862027747311674) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 882782497342128140) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 1107975676205760538) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 50029859676187) (lf 6715398554930970476572) (lf 15570108498) (lf 50029859676187)) (node (lf 8523341879) (lf 10805583892) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 78068681228302) (lf 14832853197) (lf 14832853197)) (node (lf 1056889) (lf 8560036937906308562980) (lf 1056889) (lf 1056889))) (node (node (lf 12215189671) (lf 8043681222930297585694) (lf 12215189671) (lf 12215189671)) (node (lf 57729796874309) (lf 141302814277658) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 8560199055398266290190) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 93469628776486) (lf 3326247) (lf 3326247))) (node (node (lf 131403519221903) (lf 8855274920576303972398) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 1157555959272161348) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323012656) (lf 1098971775351734292) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3277139) (lf 9002902914162754109482) (lf 3277139) (lf 3277139)))) (node (node (node (lf 113810124972175) (lf 7822230214356251344912) (lf 127556503011396) (lf 113810124972175)) (node (lf 16711622809) (lf 9371909869724328706120) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 7305676342096147333132) (lf 8120901705) (lf 8120901705)) (node (lf 13946297033705294348346) (lf 1044928579017981978) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127663781805736230924) (lf 7896044218846057807900) (lf 134156391448686) (lf 85837127663781805736230924)) (node (lf 466993) (lf 747686058359308302) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 738668409717555214) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 9224137738959569895460) (lf 3547567) (lf 3547567))) (node (node (lf 15637749927) (lf 7600959370658021179432) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1071946882073083940) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 9076870019049658892302) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 9002893904764476096550) (lf 3162419) (lf 3162419))) (node (node (lf 3288719377) (lf 7822239241346715402292) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 111061479604298) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 1044942872669356052) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3490145) (lf 8781695107665167712298) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11879456909) (lf 9371765728147973521432) (lf 9224281872839343685702) (lf 11879456909)) (node (lf 104466222637226) (lf 9298122896727891165262) (lf 104466222637226) (lf 104466222637226)) (node (lf 51133398212635) (lf 8781541968785162420236) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372076526007534436538) (lf 1071964470836232218) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122608365592719) (lf 8855419025868775440412) (lf 122608365592719) (lf 122608365592719)) (node (lf 1450145) (lf 1157562552718147598) (lf 1450145) (lf 1450145)) (node (lf 1056863) (lf 7453250295785603809294) (lf 1056863) (lf 1056863)) (node (lf 3326229) (lf 9002893903664964468772) (lf 3326229) (lf 3326229))) (node (node (lf 102266259734699) (lf 6641611587432091074604) (lf 102266259734699) (lf 102266259734699)) (node (lf 128657491853515) (lf 17248337958) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040943819) (lf 137447140966420) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 127554489745446) (lf 3440961) (lf 3440961))) (node (node (lf 32439284441139) (lf 8043618185729653817398) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 141303216980050) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040562678857908) (lf 1071967769371164692) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3408241) (lf 1098986069003108402) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 13423149208) (lf 3187075) (lf 1071984262045827122) (lf 13423149208)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 134154915848388) (lf 1157560360137310318) (lf 134154915848388) (lf 134154915848388)) (node (lf 1144050661371592886) (lf 1126030756914511892) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1761463) (lf 9150296715071022415900) (lf 1071967769371230282) (lf 1761463)) (node (lf 12685058221) (lf 9372062999808240975958) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 891790796242714638) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 15972810778) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229502117) (lf 9150404802561591132190) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 141298384551962) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 8781532962685419290638) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927))) (node (node (lf 846771849111306380) (lf 8043708252224643252268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523139655) (lf 2105394) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507191861423) (lf 1071947978161569812) (lf 132507191861423) (lf 132507191861423)) (node (lf 3260747) (lf 882798990956462122) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112161729937549) (lf 3473791) (lf 909834882371895364) (lf 112161729937549)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 882782497342177292) (lf 14967038151) (lf 14967038151)) (node (lf 9445854497302812229816) (lf 882796790993436698) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1270064574955225115) (lf 6862999529118679597084) (lf 16375513170) (lf 1270064574955225115)) (node (lf 12819325111) (lf 88520081489932) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 1044913185855062030) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 9076545771971115532324) (lf 2105593) (lf 2105593))) (node (node (lf 57727649128485) (lf 9371873817837565493278) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098593321028) (lf 134151224066074) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642281) (lf 9076707889463073259534) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522857) (lf 909818389160411174) (lf 3522857) (lf 3522857))) (node (node (lf 105015105904783) (lf 8855337970971087274030) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 909835985037639750) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 108856349179924) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3424597) (lf 8560199070791429079082) (lf 3424597) (lf 3424597)))) (node (node (node (lf 113260302041231) (lf 9371864802941729341456) (lf 135253084520516) (lf 113260302041231)) (node (lf 67624059232283) (lf 9372081006510169096264) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 9002776796880513089548) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140443) (lf 108856349179930) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 990895282853224588) (lf 9297996768450533867548) (lf 137455329034356) (lf 990895282853224588)) (node (lf 1564861) (lf 891801246435426318) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 9002749776382260445198) (lf 14967070927) (lf 14967070927)) (node (lf 3260685) (lf 90165456814116) (lf 3260685) (lf 3260685))) (node (node (lf 15637749925) (lf 9298077839840896450600) (lf 15637749925) (lf 15637749925)) (node (lf 58829174317131) (lf 765703206922960934) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621449384) (lf 91262015455252) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3309875) (lf 108862791794726) (lf 3309875) (lf 3309875))) (node (node (lf 7583703085) (lf 8043618184630142189620) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 17248632906) (lf 5436448785) (lf 5436448785)) (node (lf 134706483601589) (lf 1126007667169984532) (lf 134706483601589) (lf 134706483601589)) (node (lf 3195235) (lf 135251339690026) (lf 3195235) (lf 3195235)))) (node (node (node (lf 46731190542357) (lf 9371864807339775852568) (lf 1098987168514850886) (lf 46731190542357)) (node (lf 137451571470506) (lf 9150666037728258162766) (lf 137451571470506) (lf 137451571470506)) (node (lf 52232909840411) (lf 111060070252556) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025499227619420) (lf 909835981346619418) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270365) (lf 9372026939125384740892) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 10804936724) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 9076563774274997141518) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 108862657576996) (lf 3473689) (lf 3473689))) (node (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1125991177113255974) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 891802890870751252) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 135251071254566) (lf 3547567) (lf 3547567))) (node (node (lf 168229171806259) (lf 7896134305132256542774) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 141304022384722) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440148023) (lf 127550328815636) (lf 66528440148023) (lf 66528440148023)) (node (lf 3506545) (lf 108857154650162) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 42333143965709) (lf 3309947) (lf 16778215474) (lf 42333143965709)) (node (lf 65424633258023) (lf 8043708259921224646714) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1157562559697469558) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393817) (lf 882795691481792538) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1261056276323049492) (lf 8043537106642709839900) (lf 127556905664586) (lf 1261056276323049492)) (node (lf 16980091053) (lf 9372026973210245202010) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 9529622542) (lf 6241869853) (lf 6241869853)) (node (lf 140204310388927) (lf 1126030756914511898) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125356406571173) (lf 7822257243650597011486) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393167559) (lf 107762944606234) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 7453376396575170412558) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 9076870031144286797860) (lf 3178789) (lf 3178789))) (node (node (lf 61026049810471) (lf 9298140892434703007788) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 141304022384690) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773255855) (lf 93461844148244) (lf 140203773255855) (lf 140203773255855)) (node (lf 3457357) (lf 9002893906963499352106) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2080514063) (lf 6862891436130552741904) (lf 9076707919149887209540) (lf 2080514063)) (node (lf 12416639157) (lf 9372080998813587701818) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 90169349013516) (lf 1777753) (lf 1777753)) (node (lf 69827377979499) (lf 11140382746) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 1108016358136594514) (lf 15944730714125)) (node (lf 12819292335) (lf 88520081948684) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1107963581577773070) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 7305676355290286866468) (lf 3252619) (lf 3252619))) (node (node (lf 10920940896786848227364) (lf 9150566932148176764958) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13490512069) (lf 137449758998554) (lf 13490512069) (lf 13490512069)) (node (lf 1621357445551554600) (lf 1098956382189273102) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309867) (lf 1098969576328544294) (lf 3309867) (lf 3309867))) (node (node (lf 131403384938639) (lf 8855364992568851546158) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 13288874054) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846348531) (lf 409620) (lf 16846348531) (lf 16846348531)) (node (lf 3391835) (lf 9076707904856236048426) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1187857) (lf 6862891440528599253016) (lf 9224444001326417690692) (lf 1187857)) (node (lf 32439015923739) (lf 9372026965513663807564) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 1125976880844259340) (lf 16711885013) (lf 16711885013)) (node (lf 140204578857147) (lf 130849266090010) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52228882915343) (lf 9371846795140289593372) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 141296774299662) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 7231871352502177021966) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 1107975676205875236) (lf 3440913) (lf 3440913))) (node (node (lf 58827831877675) (lf 9150512894450206359592) (lf 58827831877675) (lf 58827831877675)) (node (lf 1486246157188956235) (lf 891803990382395425) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255299691) (lf 108856348983316) (lf 8255299691) (lf 8255299691)) (node (lf 3506487) (lf 111061815083046) (lf 3506487) (lf 3506487))) (node (node (lf 11879702701) (lf 8855355988668131672116) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1107996569813041226) (lf 14027448525) (lf 14027448525)) (node (lf 139104664461525) (lf 13288128532) (lf 139104664461525) (lf 139104664461525)) (node (lf 3342691) (lf 9224443987032766529578) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1243039678521868309) (lf 6346391615862070296604) (lf 8781695123058330501190) (lf 1243039678521868309)) (node (lf 4094124077) (lf 9298122900026426048596) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 1125976880844521484) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025498824769596) (lf 1098987168514752538) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319069) (lf 6641602572536254922782) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 108862456250388) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 909805195020877838) (lf 1827033) (lf 1827033)) (node (lf 3244315) (lf 909817290185850916) (lf 3244315) (lf 3244315))) (node (node (lf 11068316686594672508940) (lf 7896017206044386557996) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912724082885) (lf 1157533967294447658) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 1071946878649925652) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260741) (lf 882798990016790570) (lf 3260741) (lf 3260741))) (node (node (lf 64324987412517) (lf 9371900852629469298742) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 1157559260223012968) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 135247849734164) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3309941) (lf 1126008766681628722) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 11342651537) (lf 3375481) (lf 1107996566926999602) (lf 11342651537)) (node (lf 134702859460773) (lf 9298140897932261146678) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 16375881844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672183) (lf 1126027458379579412) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1499289) (lf 7379409283991684235292) (lf 135253218738246) (lf 1499289)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 137448349712396) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153060609606975708) (lf 1071967769371164698) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1315079681447624741) (lf 7600842271570151194654) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125908377247941) (lf 141302814277652) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 1098956382189010958) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 9076707901557701165092) (lf 3391773) (lf 3391773))) (node (node (lf 95119232770189) (lf 9371765739143089799212) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 17248370730) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 91262820859924) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293511) (lf 11408916522) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1207006484530069517) (lf 3473789) (lf 891820483862380612) (lf 1207006484530069517)) (node (lf 12819292327) (lf 8043735281518988918842) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907527) (lf 7231763265011608305676) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955257345633878072) (lf 11006148634) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1777817) (lf 8043555121041219354652) (lf 137452510462026) (lf 1777817)) (node (lf 8523341883) (lf 9372081028500401651824) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 738668406630465550) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 7305658340891777351716) (lf 2105473) (lf 2105473))) (node (node (lf 100617059377319) (lf 9297996769550045495326) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 141300800765978) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9002902898769591320590) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 7305676356389798494246) (lf 3162407) (lf 3162407))) (node (node (lf 97318524510375) (lf 9150404811357684154414) (lf 97318524510375) (lf 97318524510375)) (node (lf 100948774286038799349235726) (lf 1157552660737228868) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696787118) (lf 1044928579017981972) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3162451) (lf 8560181056392919564330) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5301854223) (lf 8043492064049366286352) (lf 1098986069003223108) (lf 5301854223)) (node (lf 12416622745) (lf 8855392028460266979400) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 91268860657676) (lf 5973385289) (lf 5973385289)) (node (lf 68727731871803) (lf 882798990016725018) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85835946946058649289785356) (lf 7527109337371195686940) (lf 137454523727976) (lf 85835946946058649289785356)) (node (lf 516153) (lf 1157559254048997388) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 7231862345302922264590) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 8781415881189735350308) (lf 3449251) (lf 3449251))) (node (node (lf 11879653543) (lf 6641602578033813061672) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1157552658589745188) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899561) (lf 134149948997646) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457327) (lf 8560172046994641551398) (lf 3457327) (lf 3457327))) (node (node (lf 8781505959783715618958) (lf 9150666020136072118318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1126008769299300422) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 891820483057057812) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408225) (lf 1107978974741020714) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10035389090458612408332) (lf 6641602569237720039448) (lf 8781560015069509140550) (lf 10035389090458612408332)) (node (lf 94905178124558541550600218) (lf 8043744299713359953998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150562459341049888920) (lf 891789697536802828) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501002938) (lf 909834881834975258) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10551960982613844549646) (lf 8043735265026314502172) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515697) (lf 1098966829294845966) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 765690005334343694) (lf 778333) (lf 778333)) (node (lf 3227925) (lf 8560172045895129923620) (lf 3227925) (lf 3227925))) (node (node (lf 1342130966965370923) (lf 9372026945722454507560) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1053962173398221003) (lf 141298384912422) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7181262891) (lf 130849265893396) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 1071947978161930278) (lf 3350935) (lf 3350935))) (node (node (lf 11879686289) (lf 9298122882434240004148) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1318994) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618382004) (lf 111056177938452) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3244399) (lf 1044942872669356082) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 11275534480) (lf 3473785) (lf 135247849734194) (lf 11275534480)) (node (lf 134152768102564) (lf 9372026953419035902006) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098999269854716100) (lf 16778535034) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144050661371822294) (lf 16778215444) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14429905049) (lf 7895918118056491204636) (lf 9076897071433748742214) (lf 14429905049)) (node (lf 12685107373) (lf 9371927891819419615318) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051466) (lf 765690004797292558) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69827243729007) (lf 130849266352154) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 8043591150937750011934) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554284229) (lf 135250735710228) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105561) (lf 882783597793673230) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 1125990074984054820) (lf 3522845) (lf 3522845))) (node (node (lf 846773498580123812) (lf 8043681230626878980140) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 17247649842) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192090799) (lf 91264968343572) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490121) (lf 1125993373518676010) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 3383707) (lf 9002902928456405270596) (lf 112711552966797)) (node (lf 3825655833) (lf 8855419042361449857082) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 9395404812) (lf 14564384967) (lf 14564384967)) (node (lf 136905775456473) (lf 1125990074983677978) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738724379) (lf 6862972507520915324956) (lf 1099005860212703314) (lf 50031738724379)) (node (lf 4228243487) (lf 141302814277665) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 882783596853805070) (lf 16980353243) (lf 16980353243)) (node (lf 1056881) (lf 91270471270436) (lf 1056881) (lf 1056881))) (node (node (lf 12215238823) (lf 8043699237328807100446) (lf 12215238823) (lf 12215238823)) (node (lf 57730333745221) (lf 1318938) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099005867796758692) (lf 111060204470286) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424553) (lf 8781415882289246978086) (lf 3424553) (lf 3424553))) (node (node (lf 105015105904807) (lf 9297996778346138517550) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858267791) (lf 1098986072023400516) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 1107978974740693012) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3293523) (lf 9076689890457726533674) (lf 3293523) (lf 3293523)))) (node (node (node (lf 113811198713999) (lf 9371765723749927010320) (lf 8781695121958818873412) (lf 113811198713999)) (node (lf 1531963) (lf 9150666034429723279432) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 765688907970199564) (lf 5973286937) (lf 5973286937)) (node (lf 13946306040904549089338) (lf 11408850970) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 103364831715468) (lf 8043618171436002656284) (lf 135255903092846) (lf 103364831715468)) (node (lf 1056825) (lf 1157516373229092878) (lf 1056825) (lf 1056825)) (node (lf 6375989279) (lf 8560027918612425900046) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 882795691481907236) (lf 3383707) (lf 3383707))) (node (node (lf 11879653541) (lf 7822320299542938452008) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 1098968479837356068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 9224443971639603740686) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195187) (lf 9224254833649393369126) (lf 3195187) (lf 3195187))) (node (node (lf 7583703087) (lf 9150404814656219037748) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 141300800831562) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 13153894420) (lf 139104933028083) (lf 139104933028083)) (node (lf 3514795) (lf 9224416965435002257450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 14026940557) (lf 7822257240352062128152) (lf 1044943972181098566) (lf 14026940557)) (node (lf 1126004373065261226) (lf 9371909873022863589454) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626206978075) (lf 9002902897670079692812) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 1098986069003108378) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609742) (lf 9150566931048665137180) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105521) (lf 10804740116) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 93468018163726) (lf 761945) (lf 761945)) (node (lf 3375385) (lf 9224254832549881741348) (lf 3375385) (lf 3375385))) (node (node (lf 128654538801323) (lf 7527055302971760164908) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491869899) (lf 1157555957258895398) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943787) (lf 747687700647411732) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 9003056034351061729318) (lf 3473729) (lf 3473729))) (node (node (lf 1378133375436881971) (lf 9297996782744185028662) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948497) (lf 134151224066130) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 1098989367538040852) (lf 2023543) (lf 2023543)) (node (lf 3441009) (lf 1107993268392067122) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 109962438312080) (lf 3219847) (lf 15972810802) (lf 109962438312080)) (node (lf 65424767508531) (lf 7822320309438543102010) (lf 65424767508531) (lf 65424767508531)) (node (lf 134155184283844) (lf 1157562559160598638) (lf 134155184283844) (lf 134155184283844)) (node (lf 1144050111280234678) (lf 1108019656671526932) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14429905055) (lf 9297870667660967264284) (lf 1098989367538106442) (lf 14429905055)) (node (lf 12685058205) (lf 9372081014206750490710) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 909805195020632078) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 16375513114) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 98967590600869) (lf 7379535385880762466334) (lf 98967590600869) (lf 98967590600869)) (node (lf 5839069255) (lf 93469293232154) (lf 5839069255) (lf 5839069255)) (node (lf 9445732885817342951584) (lf 9002893891570336563214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473695) (lf 135250937036836) (lf 3473695) (lf 3473695))) (node (node (lf 846773498580074636) (lf 8855364991469339918380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028331806795) (lf 141303216980018) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485263) (lf 1098969576328445972) (lf 140203773485263) (lf 140203773485263)) (node (lf 3293515) (lf 8560172049193664806954) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112161730035853) (lf 3506559) (lf 8560199085085080240196) (lf 112161730035853)) (node (lf 3825541145) (lf 9298239979323086733370) (lf 3825541145) (lf 3825541145)) (node (lf 16577716439) (lf 891789696731136012) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302006923448) (lf 891803990382395418) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1270064576834273307) (lf 7822230220953321111580) (lf 16509747282) (lf 1270064576834273307)) (node (lf 12819325103) (lf 141296639623180) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 9529671694) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 9224119724561060380708) (lf 2105585) (lf 2105585))) (node (node (lf 57728185999397) (lf 8043735266125826129950) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 141303619682330) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 9224281842053018107918) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 91264968441894) (lf 3162411) (lf 3162411))) (node (node (lf 131404458746027) (lf 9371846805035894243374) (lf 131404458746027) (lf 131404458746027)) (node (lf 122609439694991) (lf 1157536168196784198) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011328954544) (lf 111055640870932) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3359063) (lf 111062083518506) (lf 3359063) (lf 3359063)))) (node (node (node (lf 113261375783055) (lf 9372026932528314974224) (lf 137452107808836) (lf 113261375783055)) (node (lf 34638576115755) (lf 9298140910026889052236) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 9076563773175485513740) (lf 16711885015) (lf 16711885015)) (node (lf 139105067229403) (lf 5503336474) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 990895282853224588) (lf 9371783744745506291740) (lf 137455463252086) (lf 990895282853224588)) (node (lf 1564857) (lf 1157533965415399438) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 9076536752677232869390) (lf 17114587355) (lf 17114587355)) (node (lf 3293453) (lf 1044925280483164196) (lf 3293453) (lf 3293453))) (node (node (lf 8560118009301034123428) (lf 9371864816135868874792) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829979623499) (lf 765703204775477286) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020815994978472) (lf 93461307146260) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3326259) (lf 8781541983078813581350) (lf 3326259) (lf 3326259))) (node (node (lf 3288670225) (lf 7822320306140008218676) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1071967772794011722) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 909835981346619412) (lf 139104933028053) (lf 139104933028053)) (node (lf 3228003) (lf 137450362978346) (lf 3228003) (lf 3228003)))) (node (node (node (lf 46732801155093) (lf 9372026936926361485336) (lf 1107994367903809606) (lf 46732801155093)) (node (lf 137451705688234) (lf 9372026966613175435342) (lf 137451705688234) (lf 137451705688234)) (node (lf 67626341195803) (lf 9224281840953506480140) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227619388) (lf 108857154650138) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270361) (lf 9372062967922403770396) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 17247387668) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 9224137726864941989902) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 8781541981979301953572) (lf 3490073) (lf 3490073))) (node (node (lf 26941055131685) (lf 7527082324569524437036) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458500) (lf 1157562554328760358) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1957999) (lf 909817289648668692) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 137450094542886) (lf 3178821) (lf 3178821))) (node (node (lf 1482805) (lf 9150512902146787754038) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 15570575464) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 671764) (lf 69826975031351) (lf 69826975031351)) (node (lf 3539313) (lf 1044943972181000242) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 42334217707533) (lf 3375485) (lf 1099009158747635762) (lf 42334217707533)) (node (lf 11437512784544570728498) (lf 8855364999165921312826) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 65426915254355) (lf 639588114645499916) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950943320) (lf 891802890870751258) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10330573028833030774804) (lf 9371702679952213475356) (lf 8781695125257353756746) (lf 10330573028833030774804)) (node (lf 16980091037) (lf 9298276025712291807322) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1071934784021889038) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 1126035154961088538) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 7896044219945569435678) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 107760797122586) (lf 117661570236615) (lf 117661570236615)) (node (lf 1990891) (lf 891790797048430606) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 9224443983734231646244) (lf 3227941) (lf 3227941))) (node (node (lf 61026049810447) (lf 9371927868729675431980) (lf 61026049810447) (lf 61026049810447)) (node (lf 61029271330891) (lf 891820487016497220) (lf 61029271330891) (lf 61029271330891)) (node (lf 1144046262788374734) (lf 882798990016725012) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3490125) (lf 9076680883258471776298) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5301739535) (lf 7822122127965194256400) (lf 9224281871739832057924) (lf 5301739535)) (node (lf 12416639145) (lf 9371864833728054919240) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 8781388846397831544844) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 1071947978161569818) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025429) (lf 8043600157037493141532) (lf 1126030756914511954) (lf 33537051025429)) (node (lf 17114325175) (lf 141296640081932) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 1125977980355690510) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 7453250307880231714852) (lf 3285391) (lf 3285391))) (node (node (lf 97318121824421) (lf 9298140884738121613342) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906183) (lf 141304022384666) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 1107963581578231822) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326251) (lf 1125991174495420454) (lf 3326251) (lf 3326251))) (node (node (lf 131404458745999) (lf 9150512897748741242926) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 17248600134) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 137455464251635) (lf 130849266090004) (lf 137455464251635) (lf 137455464251635)) (node (lf 3490139) (lf 9224281857446180896810) (lf 3490139) (lf 3490139)))) (node (node (node (lf 44531361898509) (lf 8043483061248158040088) (lf 9224480030123436720196) (lf 44531361898509)) (node (lf 67623924949035) (lf 9298276018015710412876) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 7305793435686459179020) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 134148203626522) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52231030431771) (lf 8043699236229295472668) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 1157552657113350158) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 747675608972312590) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 1125990074983792676) (lf 3457297) (lf 3457297))) (node (node (lf 1342104577880981547) (lf 9150539916047970631720) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486246157188972619) (lf 891803994342080550) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7449960523) (lf 111055640674324) (lf 7449960523) (lf 7449960523)) (node (lf 3522871) (lf 8781559997477323096102) (lf 3522871) (lf 3522871))) (node (node (lf 11879702697) (lf 9371864822732938641460) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1157560357721391178) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461493) (lf 1071965570347876372) (lf 139104664461493) (lf 139104664461493)) (node (lf 3178857) (lf 9224480015829785559082) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1243039680132481045) (lf 6420178592157042720796) (lf 9003056051943247773766) (lf 1243039680132481045)) (node (lf 4094124061) (lf 9371909876321398472788) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 127552744914956) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 1107994367903711258) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319065) (lf 6862963501421172195358) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 141300532297748) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827025) (lf 78070828908558) (lf 1827025) (lf 1827025)) (node (lf 3277083) (lf 8560199067492894195748) (lf 3277083) (lf 3277083))) (node (node (lf 11068316686594672459788) (lf 8043591158634331406380) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082829) (lf 93469293559850) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 1098968476816801812) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293509) (lf 891806189405749290) (lf 3293509) (lf 3293509))) (node (node (lf 64324987412501) (lf 8855401025763917086774) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 1157560359734657128) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684415537855774774) (lf 137447141425172) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3342709) (lf 111056177938482) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p35852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476e36686f8a3b3191c59f51d78192475638386c50de2028a3bbc5190eee474e40a87d2a3a32e1c561817b1695473e28482f105ca035a59bcac70d62142417882e5166e035c4614b37966e02f458651cd85ca0b742e48270a3972e1c602819d16d947265b691c7800a2efa8e2c201021922a635884e10a2d228e451828104fa22a2451c8a305122352154c4430d5a08c415485f523870b4c312919d0ed9470616e850101dd1f3627c87cd081146fe35484970c9246e627c91b90d2946f62be91bb89f245b48dcc82d0f8946de07e80d2a36703f425891b2a36b16ec29051b389aa145a8d8c45b082546961ef84d5235a469428b836108b60c422dbc6b707d616da1c6c30309660e328d7c6b70b6d46b625584ad062146ae2b785a0a3531dac16950ef8a3243bc0b151a587be469428b51a786c20e3a8cbd19705a5469619c83c0a34716f430751a188861c328cfc6cd0fa14676363880a8e1b13e438388230f8d031e38680c6a3371dac8ccc8230e811f363e387b390461eca365c6cb0f9a13e23cfc7cf0f3d1d0e3a187f3104d465e3b4882d905e20b28cac3610915464e4118758a32302e48c7c7ab0dfb200c37e518d84c23df28c5c525061d46262a88638a30f15c41c551858b7a14828c1c5730a4146060878295041545fe296838a8e1b1c3416986cb0ee12d6625c868a96ab2d545ac82f2a2fb1fa439d517b8ace36a2889d11302c945e62ff87aaa2ef1c048bac7c3103945ce2b78520a2e315d41b7516f8d36185a3b0c82f0ec11a6635484cd0d3145b63548698a2d71aac25482d3019a1dac8b4c8230e0d451e35785af05a61fc43f9876ea203208c3f64bad8f56283640188189413061c0184a058a5614823dbc82f0f6d1f563ea851893f7144c17882ef005a01c23c3c7c30f0d269e0cd81668e4f44bc39349158726443239fc0d901711b0e361873e9183159c3c9c35f2226059a396c6c30e5917262e4856b0d6e1ac42cf82dd0b9215ac35b86b30d620b943c9866904da16840dc913e8f27172488583b907662b5a3c1c56b0d831adc358859e8d7f1e0c40b87a88bff200c3c945c98d661ac488085c90cd2198c28e85bb0b7a17fc5ca85090a1e103c16e811f05d608b41278be91812303435a86b1227208743aa86c10f5e27ec5d545ff97d2093c2ff87af0d821d546069139172917fe2ff86bba28e2e522ffc24f175a0b7408f82eb045a303435f83f518122e5435b86b303ea1d3c35d88010bfe17f42e18a110af2283235fc2e5023e142417886bf06da0dbc1c180d5122a230459849158d6a1ac450285f11411230635b86b505de0b741f891690be2282c460857f015a269c48a8051038d45a6358850f0a12459e20989fc8d7f1ac48b386bf0be228245ea847b1661459e20d85130a0245941df4bad823e0b74175822d172e2fb46098c15043a07d43a787550d761b0440087af175a459c5f68c150d6e1ad4359850f0a0217f41fa861b0b862fec5018553067610ea8b3c41b084a2f0c8b2c33d06452eb65f68c130d6a1ac42878509081e2eb44fdc3fd07ea27ec2f889fc8e731ce408486bd0e3d458e1fe8b808e4b1b0c39251618ac243da8afc371060117262e48b94a2bb0e0c18846b98d721c740864737a25e1cda8adc3f722b30c048abd1090f4d1b9640a86e4a2ab02f405b515388360fe28a8c4252289453e2e285c3229b07cc8a183f6a2831f0c3d74bf185ea0ff45dcc40f151126964d28518970314641fb89a58fb21cae3f487ac8b931424280848b220245042dd85bd0cc217245958bf10e5600145dc472b97e608745f6811f05ba0bac11682ef0e560ed40e38add02e606845c0825d13491cae5f9821d023e0b74175822d06421afc30d834317c91afe35b86b50d62284c505857d13ed172660485090a02122c8a3811f05ba0bac1168c0508d2172435f87d90a321cac08f82ef05ba438c0b98199038e04940028131229a0fdc3d786c10eaa07c40fb81fd0a3a046c5a5514d87fa2efc5d583b522970cf419045c98d6a1acc3a987ad03e217241fb514984ba28428a3c21d181945062848501091611a488086b50d661ac4332824f2282085410e8611181945161fc81f522871ebc3e18754a2831ad435881f50eaa1b043d78be907f2450420d860ea28307d43aa86c10f5e0fe420d8c0d084a2efc19283b5227f0004571513d800a2eda88fc21d1423146488f81f48b93171c2e48a10a27702f40404ad78002001456b5139843a07d289bc7d90a3144d60fe912722670434898c74d225f205438e512d981244ae8939129a23e1462893c1fd03e51bee37d86d1902a1b42892d0ed0f25448e0ff91218a3207cc88fc7d9223b1fa43a9511b8ace44661b8910ea22f17d453c510da21a0d7a88ac51907361f6c888835ea2271cf4888c7c30f2d443e886835ca1cb1584872510da1e61e4a880c6b30d62147c2b891010cce442e28485010915442640a8776a20f01a402b510586060e2a881c131024944062b9824f170e30142ad90e4a1ff02f401450fd8faa43ee40b8782a1f31ce40b250f78a3243bc0b350f590061ce2879c6bd21e31f5c28c50e5a1ca1464877c73921db200c3eb4729902e1ca2875c6b70d6206cc2d050e9833a439e2b08166a1cb06740b350e38ac22e1a870c3d703b214dc2d750df85de0bac0938156a1bb144c287831d069d) (ReplayFast.packedGroup 6 0xbac172800f23e601a4104852923aa1ac435b8119030e00ac4fd88f50e821fbc2ea86b30d621adc553828b09521d6c4a187070d6a2a943af887708a2006435385090a020bbc16e812b0a4207142b6856b0b36122453b870d15392a1e8ea86b10d6e1ad4552875f10ee08ec22880190d662a9c287850905d60b9400791f3041214ac08c802b11ea12a4145898700ea1044543498781ee261a8f9c2eb05ca08328eac70705d60b940a1820897370b4c050876d0de72034379475b81221d6c2d54a3991ea12a403991d523e5213e3b682d28eb71ac435a86b7154a1d6c2fa809315251d6e383811f0d621ad435b8aa50ebe21dc11d84510d662a9c353850905e20b9416e884f01a6170447a862309520a2c40388090d9e1b143ad8821044219e4150863b04e228e2383c6b70d621ad455287071286024404985ab152618542fa8b3b16e62e6c2e491cd183a098451c47078d621adc3af88770d6a2a9411d845101ee1c1c36286f101411c1e35986b10d6e2a9c172850905e2034c47a828b09521d7c43b884f0b8203dc00c86a70a021c1c41080cb0cf202b431d848d1539213e35986b10d6e2a9c35a8aa50a1e142417882eb05ca083420980d313d22a1c42785c51619480e17582e50415466e8cd82d2a3571adc35891aaa40303dc051806723ff1bcc40686dc8ebf1adc35886b3154e1ad455286a7010a47ec0448087128623d454985ab0c2a110c2fa823105562cec5f98b9b015a02ac8a78a390c46473440982210d9a1d7a8fec82f0eb547ee28482f105ca034a386c0f5015a131438680caa3f31f3c37b51f78d6e1ac40de85a0a3eb08ac30851f38516033253bc6b70d620f4c1e48a76a3cb17148f249fd846a189a4a8c6b70d62254429989fc92a31adc358895114a147c68ef87c4a3df1bcc40687c88d931b2436f51df905e1c428eec00516d9261e05189870199473e3a79193902e20028b3c14313bd449635a86b30d6216e430786110bca106c10a81f722030fd48a181f0a1fb1ad435884390c1d43e617782e50066065a530c3f514bb0c5c17f4a3f977e2fa42128c0c94272e5460682eb05ba284a4fec53912cd277e295811a92a314d44a84741972a1d045a586b113fa277c0fd8b0a93fb0bac172820893270d341864957860223868ef810a91871adc35a814d0aa9215636686e28e831ac435a8a610d6e29743a089570a6a215408c852717f121d618d90fd0a31215635a86b114c21adc52e874112ae14d442a8bf88d7b1af487c48558d6a215408a86b70e82155242ac6b50d62298435b8a5d0e82255c29a86b314c6277c08d85c50a56149c5fe47419186006408186b10d6a29843598a630d6e29743538855147e0f5c29987411326043c08889df061a17148ee86b50d66143c28484110bcd1d060ea828902fe16c4880874090ab230c00c81030d621acc53186b714ba002c42a80f903b60f6c03386db0d8a1d0443a89df021e264c144817e90eb1ac400688750016215435a8a610d66298c2e286b10a120bc417289fd00e6034c47049fd8d6a1ac45308451046a1acc531828501f2040c8b348c382061ad43588a610d66298c35b8a5d0a120bc417289fd0a6614d451f89570016215446180f9224a043c4ef828501ae238411a800d10ea114403991678146080c8c986f0a1d715bc87551258d621ad453086b714ba27f42998a3f0a6a255c00588550a120bc417289931586006c89248c38d621ad453086b714ba27f42998a3f0a6a255c00588550d66298c28482f105ca17144ef810f1326230c892c0d711c12d464078626966f149c35b86b5028a1552509cb6d045a283e10e85aa93fb1ad45fc85270d6e05542aa49f98eee0c023e9c7d30a3127ce28c912506b527c617e91df0211261e38388230de1252636487f0918702ec0ba801b00722b0a45dc6b70d6a1554006855290db1adc35a8bfd16a205542ac478d8c4e0cd440785ed8fe61e322f3c5ed0a3a179a427c07700ea22ea2d5c5ab22ce30222d5c6b70d6a16ac42786b10d6e283c2d589f10d6a284c2998bf8909f148c2a947ef8a520c422d5c6b10d6e283c35a8a130b5614d44a491ef23e20034005886d109e03dc22883db130e27cc3f786b11586007446149878d621adc50786b5142616ac29a89490016213c006886d23e247bc289850913f20e441818305158627f44c3801b1187473c46149fd8d621adc50786b5142614d44a486b305de0b940cb8b37021e17b24fcc6b10d6e283c1ed86b51426114407b87ef80321b1e03386dd0d8e1bcc05045ab8d621ad450986b7141e1acc50a86a717f20d0c1a691ef0b561fbc363880b23e227e44fe85c30892189a4fcc6b10d6a284c8f88bf906860d3435b8a0f23de16ac3f786c70e5e2efc4fc845110da00344a48005027547c611c823b1292003443649f997f20d0c1a686b10d6e283c8f785ab0fde1b1c40586b514261a9c28785090c4e170420c45ab8d621adc50786a70a26142428085b10b560f4c1e683db0aee27cc4fc884f072201a41e251ef83b2076c4a4800b109d47b60ed83db00cd47ae23f8bcea3d303dc05151e783b60f6c2d851e5850a19f28b3c6b10d6a284c3598a150a1e14242e085c322cd478e4118820a3c3101c3d988088d73146435c87d2a3bf1c8c3bfc7c30efd47762a98bfc966f1acc3588a150d6a284c4fe85c3166d)) (q (ReplayFast.packedGroup 6 0x2044313808f0a1e1424201880b88322a2a3d0c3c5038e1acc3588a7b0056272c2c086b30d6229ec35b89cb0b4a011457246e18f9e1b82388c1db07b6018a047c08f0a6220842e086b30d621ad455486b70d4e0bc428482e50e22214c06b88f910ee21e411d84510c4e202c40686dd108603d401586b30d620bbc1728859001e076c1ed81550f4121de04788211175214e04788210d661ac442988bb10f1214e00c808f0a62170435986b10d6a2aa401586a701ee08ec22886271016203436e885323da2162429c6b5011e1c4441086b71087002c2aa46218d6a18823d0c0670036065c4d1478d8d621acc43c82f10a1e142417280d311f201d42088a8a8f1316e430747118d6a023c41086218d6e154a047c2e50a120bc4069808f0d621acc47c80f50d6a2aa401585130a1e188411d84510e2214cc29a8a5512d60d3c00580d510b200640ed83db0d8d1c4635986b10d6a2aa431084510476214c47c4621811e1acc35886b5155200ac43c8711001a25ac29a86208e231ac4359808f0d6a2aa40158a550a66188635986b10a1e142420887a11515023e35886b311f203d42e086b5155200ac35382f50c4229541eb8533089a2c1c5f2878d066a0b1c1668231047208ec3c4878f0f1628544b58879105e1f3c40680070e22204436e8859011e022c30f8067152e251405e842301c5188635886b311f21acc35886b51552188411c823b12d6003443c4621867a170435986b10d6a2aa401586a70c4221e422888770a6a25ac005885903b60f6c44c8623113e298c1818a8b00ea2c144218afe913f03d400e86c6913300ac1ed81db0d661ac435a8aa908a203d44058811101a1f3c36e86f700ce028c00e807514c60c0c54548778d661ac435a8aa90c4221e4228885381ea1704353862710221f3c37b80a08c430cf407a88210b821acc35886b5155200ac3538009001a21644b581db07b614d45f28bbb10862ffc31085b91016178c40683030dba298c00e806690871acc358850f0a0217bc212843b152d1e361eb8533089a1e32410c52b0a521acc35a850f0a120bac17284110412179a3d0cb07174e0ffc5f2476b8b721cc629185208d8b06c402d45b18b7244941fd85e2874f16e4290416b867a005206ac2e505ba0e9c13883a705ca0b742dd80d50f4209b206ac5bb0c76170417282dd01aa05ac13640d580561d041e9850905ca0bc406a86b50d661ac4353876b158623dc47c88ab0e62129433a81d51086208436287ed0b6214d4299889f001623723d0c5130a120e3c1c885750eb714a4290416b90a605ac29045d58eb623cc46b80b111310e9e1d387a10baa21da3adc75b125202b451a48778a120b9417880d50ed61acc35888f911e6235c3238c1090af0cf4186485385de0b9429581968f431acc35885bb0ae619922eac5090a0212321d3c5090a020e9c24683a70a121acc35885010b7619942b8848a874f0e9c35986b10b76199a1d3c50905ca0bc406a86b10a260bbc43b87ef146a0e9c03891c110a624a40568ab70036064c2ea43a78d621fbc51a850905ca0bc406a8877074e2cfc3d08b2708f22caa3d0c6b50d66144c28483b506d20dbc28d851f0642178c367c30307210e9e01d86b10d6628f414584a9146a1704189802b0d4e215c5fa867908f611c440f8be30d9e0ed43d08a23079a0e9a42bc47d157e02f458247ef8fde215c130826316f121de35986b111f223cc46b86470fde215e5c5825d17391c6e0588b3e8d9b1b3438d47ef96322cfc12f8b1a8bab1acc35889a31206267c2ea898c8ed72cc456180bd16151d7e19e80128eb702bc05589408eb3098c0b24731803a007c455470d867a0c3a02fc33d002100ae172802b0a120bc435886b700be035c47a470781ea475a101c44901ea08ec03a91d680bf1ac435b820300be1b1441086b3154e0a2c25486b5154a1a9c8f2867d13d2170490145f58a5a0c3a101c6b10d6e080c2fa89e900e61d7c43b42038206017c36287590d661ac435b8aa705161ad4552820313d217d62fa85c123e517d635986b10d6e2a9c145805f0d8a208425486a70cf9080e2e282350405017e35886b701ea1ad455286f100be21dc070c4510476028202fc80900561ac435a86b7154a1a9c0448a93088617d442b80e1000e00244b3855904722b045838625017a017a2fac6b10d6a1adc5528089152617d411c870712cd17d635886b70bea27a40448a9310120bac35886b50d6e2a9422186a705ca1c3410685c10c451c1e35886b50d6e2a9422187c70d662a9c25480f50d4e003452883d909f2132c04289428beb1c4c37886b10d6e03d401586b5154a144c17882ef0e0e21dc2fa84e908862a4c046808f128616ac15580e7007601c442b86b10d6e1ad455285f5089a29442218a930de21c1c43b82350ed61acc553828b01ea1a9c046808f128616ac15582d303ae00344b345f58d621adc35a8aa50de21c1c43b82350d662a9c2e288090d4e1c3431140e1800e00244a8405f8f8e1c4c35986b10d6e2a9c25480f500561ad455286a70a260bc417785f50b56022c4a184cb09f2038401d805f00e2215a386c6b10d6a1adc5528089010e2a4c2fa85aa8e0f08d407a845100e6027a015c6b30d621adc55386b5154a00643af887701ee114411d802b13d247ec51c45d5815a47622cdc7f30e6100ae54391d50ebe) (ReplayFast.packedGroup 6 0x29e44df89b98afe29d2481c6b70d62240c4dc49c382f605924e0c6b50d6200ac54a8533149926f64fa85f314d526ee35b86b5152217cc4ff49b38be645124d1c393133f06642d24951800a2d52499c6b50d6200ac4a889330a6e294a4cec64f175a0fe24c9c68f141d26362bf90f692d7161c35b86b1143e15fc5114967842a28424aec42512b726941fc494d8aca43da4a2cad7159d250e2b386b30d62270c4e089418c8218fc3c9493592b62574299894c92671ad4358895112d124a63478588920f1adc35a89bf137a14cc4d9490394de15fc53447e5902e1f9247cca8d0c822a3a3eec7dd0a3123de2fb864e8d771aec5b648f58d6616ac4f6863f13dd23ce3248647011d22ae43c8a730c8229c244fcc0507362efa43cc6b30d622874511863f14411c6e0028b7680930bbc01d82dd038a0d44284850105ca09cc247871b009226a450e819f115501261a885090a02123c178803b23820e844558921009226aa38dc3510a12140424782f10076470435986b1113e067c1d08879138627044dd86410e35237689e8b6291af0cac17e48bb931219044ce45878b0e160401548ab966611fc60b489f9666098c60b48998086011448448798d6e1ac449a89330afe241a43bc563221d1be64d98a450afe2902051c0f500ea08dc0514235846a1be2436c5d10bba148242cc1e700e1214e1f284ad0a2d16be35785ae90870fb403848218d6609242ec863490170a2c33d47f1a3be1bba3d0d1df103d1e4629289928f1b13ec27f838e8def115426d83df0a2d0dee17b83d106f51b7e27c91f101cd188607a827f015e0322213c0f9003a129c066440383fa08046da409f89f247bc04f408f8d661ac4178850905ca023c06988f881af16f4332408f81ae023c35986b10a1e142417582e508322a2c20180790f19100e04786b30d621ad455482eb05ca2c342138a8b0b8e1e3206bc0d7069a035c292862081af035c01d808f0d661ac435a8aa900560bac17284271516112437b85330a6a29544b5800b001a100c42c887901f20f6c032823b0dbe1fcc37a80a300ee1e3610689ea8def1ac4359842715161ad4554808f17fa171c8f989ea884f023c2878509082503860d8817281af03842138343084e035c070808f0d661ac435a8aa90056143c28482eb05ca084c37b89eb0a6a25ac19e800d1016106443c80771515109e06b86b30d621ad4554802b14aa14cc21386f7811e2ff45a386b30d620bac1728842884f00ac35986b114aa0f5c35a8aa9089a0384189853306661e3c3e7881101ae023c35b86a705d60b942a985250426109c4fe89ea8dc72ba456f861b15d504f611c813c81af040c070808f0d661ac435a8aa90056143c28480d710b21b8c52a853310da1fc420985f48dc7023c35986b10d6a2aa4015833d0686002c3f8896b0a6a2ff206bc0e1011e1acc35886b5155200ac178850f0a120b9437180d711f21bdc19e834308321fc45458bfd161a2b1c03c8535003627ac4b5810f13451bde35986b100560f6c07083130d6a2aa43538a550a661134199878f0f9e1fd48f346e380560f6c0ed80f901c20c4c35986b10d6a2aa400c80670dc61dd43c886f714aa14cc22683328def038404786b30d621ad4554802b0a1e142419e834308322a2c37b87f117fa14d44b5800d0f191bde5868afb07fa2c12363c383006508d63ba879081c31acc35886b5155200ac07085330a6a29544b58403001a002c43c885901ee08ec22883db0d8e1ac4359802b0d6a2aa4070853314aa14d44b5800b10b2003443c840305e214241728019046a050c3d085770dee035c47c801b00e6268c08789ea8def00ac1ed86b30d621ad4554887908a208ec07b86a701461bdc3e787f50b5908d600c802b0d621acc35a8aa901c214cc52a853512d6003443c82351017023c35986b105d60b94586821315e627ac0fe8af6846b023c35986b105e2142417582e501ae084c47c807313d5038611a80e1069a023c60487f19756202c585473580ea128c4c340e1846a100c01586b30d621a9c17885130a1e14041778adf069e2eec41080e10b5e0f6c1e683d310b229ec531807107060f02070c235011e2ff420186b30d621ad455482eb05ca1fc43fb87f30eea1cd40708879001a25ac11c813d0206210e5838213040227aa070c6f5155e1acc35886b501c22aa2201c02b0d661ac40ec81db12d6002c42c4235811e1acc35886b5155200ac3538a5507ae11342018879046a2ff456f8bbb160e202c19a878f0f9e1fd441085af21c2076c4b5800710b1208635986b10a2614042bb83a3078a29ea405c08f0d661ac4287850905ea101440542358d621acc20188790d6a2aa452a844d00560f5c04786b70d4e0bac1728559029a0554003821310b227ac0ed82350f4215dc2d785530fe214943f9842716a11e86289850105de0b743d044038d661ac435a8aa914aa113401583d70d6e1a9c07b823b01421bdc37c87cf0eea20443c88627066a0bd4201855902aa109e04786b30d621ad4554850f0a120bac1728213083227ac2e38a8a88071acc35886b515521a9c11d8a55089a03dc05086f70f9e2044312802b07ae1be43ba879106661f4420184f91042109c4a28093152d208656f80dd1659100e01586b30d6229541eb86b51552113407b823b01421be43ba8791066a0bd435386f70f9e))) (q (q (ReplayFast.packedGroup 6 0x1d12016c6b50d6215ec01685bd0b9218441158b6c805b2efc2bd8573128a144c28088ab11f225641e2836f08d200b41d180d315ba2574575402d915615ec2b985010a2625144ac83c506de11a4016887911f2143c21d85ab10022fa451f82150d6e1ad435986b1228a240c12781270cca14742aa45ab92b214042898945078a143c21d85aa92b300b44758878920f0e0c0cb48f9805a21e44a28a8711d706c4461c14d025522ae2808509091622aa2d5c5ab151922ae43c857b0ae600b435986b10cc6147446148798af6160e2e48b6c8af72efc2c186b50a3e1ac42bd860f012a18422bdc583005a146c461850f0a0210ec28485830aea12242898945077e15ea2c1c58323ba00b4115871a8dc708540fa4583928a144c28485010b060f1454e89bd128a1b8c51685090a02122428983c505ca0b7413888788e37053409646e38a121404244850f0876305451e8ae48b07293438d82dd0a1e140421d850905ca123413888f9000a299a2bdc9cb0e360b74175822d13fe15ec1cd8bdf13262e322bdd1cd10f1035e38e810881a7160c2bd802a805b2efc01691c70d6a1acc35880d30ae616f406b86630c22183c1278469042a106c1158b5b228a2d9a069c02d0d6a1ac4371851f0aea184411580d28dc71b8c3ec480180062b423ecc00315c51b8e01682f10dc600b48e38a428f5b08544f546e3805a034c178c22b14f5034e4a291c705ca0b745b788ab16ed00b64008a8f128a25642ba802d06d60dbc2348801151647244758a870a1e140421d86b70d6a0bc41d18add15d610941fc8a6f0f5a15f43f48a910fb21b8c06991b485e325144ac802d10022a2c8e488eb150e1404287843b151a15d41b5836f05e2144c28782ef0b56241c1a789f7070614840388661010e003c093817291d726e460b4801805a2a5c8e440d393ee14642c189c0805b143c280843b12b215d44a286b30a260bac1e291c9036229ec095817302de08541278a4d11d616ec8c0802d17222ffc5288be517fa07d43a78755102e1f0c40087af0bfa279c1fa402d92b215d428785010876144c4a283c5239229340d8817311d619841b685bb14f608541278a2302de04ac5f48c0d084a085435b809100a600b400580d3138228442bc8585138923ae4a289590aea140428983c5239229ec0d8816f0256148408882ef05ca02440298069032d034e17282f10a12034c35a8b9916362bdc55c861b017a23aa511c6b30d622fec60a8b971472288c23481f50cc61d3c2dd8817182620045204a4d83622a540b949b995da0e8c52649078b561adc35a8935148a049c48189070be226e24dec00315d925664a291c7137a29dc53c8a2d12b22fcc5ef8b3b0abe295623d910c92b32a2c28989450a020efc8e389bd14ee29e45168a4d0d6215cc3598509091619a4127850f087616ac10a8959084a2e3c5e7855f1421256635b86b514d6240c534812714aa2562526c50f0a0210ec35b86b5183a300452685ab14d6240c5348535024e256253cc513128a14041df8a96937b144c4a28501077e143c17582dd16de2dcc5b1839b045a10ec2d5c5ab0d6a1ac44de4a458d6a1ac40158a790a66291254bc1b114f62a4e048805a951f000c56f47978c9e45d43cb4a2d945a0e6c56c4a8b8c76143c284850108762a3c2ba8489147e2a2a547ca770c76251428985090a022a3c5498a9702e606c41e28a9d891a0dba537c6b114de0e8c5714a978c762a5617282dd04e12a4e8e38b730d1e284a547ca770c760b9416e88ab84e222aa546c00315d52a2e31d82e505ba09c447c49ff8a12140431d84890a1e10ec5338b63073627fa543c00315c929ee0d8812e94ef251460240d78d661ac406b48ab8a12140431d84890a2625141df887907362e3428485010c7612243588a1f164e283c130857d146921e643c88f30d661ac445548f58d7623d2531c55d1809279e2e385c313cd290e5ad8b67162a2da435a86b30a26143c284850105ca0b741388b77091a098423e836d141e28c45198533229e28645b8834f13ee0c0c2dc85e2820f07f40834945a1d61ac435b856f0b4206e44a2800114c527de289850f060a0d3a2d5c6b50d6227dc88b85aa93ef17c42fb89f69483186c2fe49358d6e24d452185390a6a2902521c6b70d6a29d429b8a4294e7061c1c848058fd2201240dc7e9103529c6044801094db021c00749bd937a29ba51cca39182924d635b86b5126929365e58a4d1839299e5338b7294a32eec5ff842517c928b65288a2d1785299e5b0842516cd298e0018b6094ab14d45fc4a5187420e8c5db4a4d884a2fd251ec5010a2600ec1e28c1717862f6451c839d13fd28e65e1842517d928b61ce8bd89457157c88a4a23982a2f0c5cb915117d9288689881f28e3b14648e9871c943f287c8f58b2a943f11f423c8b2692c71ad4358802b154214d44b14a078a12140424748f591ea23cc5034a1588fa28d2503c6b30b5623d43208a06941f1adc359802b153619045174a0388d20fe237cc6b70d621be24ffc6b30d6229b4537863f14cd23e635986b111f223cc516863f145527be347847d13dd27f62ae868f13dd27ee347864e93eb158c23f835e91f31acc35888f9145127be32790f3103127ae1278a1093d311f44ad49cb85ba0bac11686b3182e2dbc60a8b9717da087421285ab1406190431f9144937f) (ReplayFast.packedGroup 6 0x97c508499993321adc35a86b1137d471e23c83f892b711e44ad51c191e605924d6d12903e126a64d689a8a37f10e419249ad8d6e1ac44d689b0a33f10e4191519780ae462e0058320935b15f44d651898af214628c0c641229d45f68fc80a0a2eb1f543ed853ea2d7025c02c4a8b833a43ba4e4c17b151526de234824f0ccd1d9e3b38334936b18fc88649998b0e1adc35a86b1138e15f44e449978b0e1adc35889970afe266237cc6b70d621be42c389b50afa26da8b3c25f12b1454603491fb006545262ce86a481f303e43e487c70d921bcc03282cd23d12a3616080ee92cf0664546415b8332056c4b3513d81d2016a58cc25d1631449627083bea22f0c9c19151158cf2478c8d45101842a04b2879c199042a23da4b3c967025d43b60fb9166a1c3279c0b24e7d852a07741794abf800a41ba55ecabf157a0bca092c21d024930761fe85cc982f08740f84bdf8a5a2f7c0f5830d182b0f9c8d74c138a16145407e8101071600ca600c00520e52ffe0f485b297fb055408d4bfb87c20c825fac14502552fce8cb869697db106c18f4be588f643c428c85ff228229e25f1c82f0fc52f7e29685b703d607a408c4bcf840a277a568cad117971cf43aa89f697870fd45ddc32708360c8a5dbc37106211b8e371812e974f288c1af4b9d8332059a5ccc66d0cc60a4c3454243848618d240bc857067a0dc440b46bd8d7a1c7a5cbc1650ea71d4c0f94b9184ba44e25c7c21d22912e360028ef2971701cc8f44b7d8a520c325bcc56b16b12dce0a58b71844604b25b7c3e10b652da61af8b67a2f20fda5b1c1bd11852d862b5875a9407280c3334b5b88020fd25acc5bb0e6129be23d8a6e96ab45e41af4b51869a462a5a3c311167f0fec1fb4b3b87f61c32599c23b0ee52cb619b83208cd30cec19046678cd2147c3334b2b833e058a593c3710f212c6e1cd831a9633087447b4b1586860c82586c71905a52c1e1c980d900b52c168ce883295ff0d0c19147a38f461f2257dc33b06452bde1fd8ab895e70dc41fd831095d714948c5830d08a612cc28b4ae988ae18d2571c5250a412b7e0fe81f095bb106c8b24ad993821a5a56bc06900252b468a0911108f626e41fb837107f626ea567ce7d000632ea563c215026204b2560c61b0b952ae640a8518956f050c0964aafa1e244dc87a911d13ed2aa60a18118954f11ec8874aa5840a05044ef4aa18f9217b41994a9d83fe07c254bc52d023904fe09f812a822f050c08b4a91828604aa547c3e1151d205e40b8320951f07ac8d74a8d842a04ba545d0f121ea058c0cc87d3225e04ac543c131021129e63f1835f105f106c4174a7788f60c841918393083629be1af91790fc529ae8a0872294d306f40954a67877a0c82528c29d0d1529360fd89fe948710040ff91008e7304bc096819902621ce251ec47b0fc609743d59145147343d4516c21502ce06640974a2387260c8239cc73902c5200e1ff8802940b07f44ffd13303e11d6e2dd875a93ef09744f5c1f302ca07dc4f3c1750239272e30d87d5232617f24e2c56b0ff527063658836937714b4188482f87260c92411c61b0802172a40bc39306b520568a083f4901b26943f1480b864e0dc41864803a2b20fd23fdc5bb14091fe623d825d06be07d43f9c7570f311fa623d835e8fc711ec1fc40c781ea031a3f0c2a7237d01260ac80488f9f03d48b5473588961cd2101c4a30405028e22580a28f8726ec015437b893e0dea3dfc6ab10151dd635a91888c4f1ab431346258d5a189230fc6ad0c3d032e07a80ca819303d406440cd81ea033234ac6a90d291a5e35486968d271aa4349406181f20182311c6ad0c4519de355867680cf03e4033406381f2018a04ec0f70139028607b80a08cf31aac33c467d8d5619f233ac6ab0ce919ee355867a8b5b1abc2d647658eea1d923a5c7750e951c3e3ba870e8f1f1f3c3df47678f9e1e3a38cc7cf0e311d5e3b387568e071d9c38146ed8ece1bb236cc7670db11c063e187008dd71f0c37546d78f861b5a3d1c7f30f451e763f9879c8e8f1fcc3a347b9901a1ee23dac80d0f691e2e406878a8f7b208c3de479b90461e6a2b4c82f0ad11eee41787ba8fbf1fa43fd46ff8fd21bfa374c7e90dd11b4e40186d28fb7205c3f047d1902a1fe23e5c8150fbd15a63f185688a331f6c28c44f98fa213e23e4c7cb09f11f1e3e484f88f8b1f1c27c47718f8a13e2169c77105a51dbe3b782d281c703cc07140e581e60392032c0f900c9039e07980e690f3157443c485982022162421c10110851c4607c87108c431274310438d87ca0e324dec6b316b101c6080807081a303f406840cf81fa033a2dac6b70b6916ce35b85b29373159c1ae49938d5e4382345c6b30d1518e635a86388d4b1ac435246378d6a18da31ac6b50c6918ce35a863281df03ec07746a38d621a8a350c6b10d411a7e358869e8d131acc34446878d661a1a3b6c02d16f904ee09d82d30eda1cbe406872e92b307d43a98164928b19bc335477385a613e48cf87728ed31da4169492985a61dd43b949038002334247bc1f502ce1d4e8be8752903301a401a47d7877a0c923d7c51914221f6c3eb87c310061ebc40c88f707f123e62b185651f6d22ae034805290f315847eb4801884a11e41af917907f11f9e28c90ed0fcd1d162af8bd48b571574494457b905e)) (q (ReplayFast.packedGroup 6 0x1a3c2fd8969042a04cc0968b6c8943008428e851b0d661ac428485010916198a1bbc52300421d1428e86b50d62183c20d8be915ee2fe45d5837707fe2c2a211d11d03e10dde35b86b50d622a14544895f0afa14dc53290dd129d05a60698bab180a1adc35a852f1812156419380210e8a2372069c52d0a562eac60480d307fa2fa2069c16901a50d863478c1082d31424296850f0a56103a069cc050a5a14ac2938bf901a605a45d586b50d622a244af91890a6e21d20b4cc091756147435a86b10a1e142429a861b181a183c20d840f17d20ff440a896081a714ac60480210a5a149c6028bf917561d1428e86b50d62034c06bc61b181a183c20d91d517d1034e2968bab00422f5460287450a2614248bf852b1812149c5fc80d306ea2b0c06b85010fa61f2c29d832706422b5c1e140d797f22f54289850f0a020efc1a7889f1269034e35b86b501a629644a985c30a721dda069c6b70d6a1acc52d89550a6a297a015c17501ad0086010851b00564774602402b977e008460286b10a361adc2cf83b90fb1008628e86b50d62162460885c916da47d45f4858918222cc435886b30a3a146c3318665049e11a455883510d6a1a9c2878509181a12848718b95004200ac04780d306c21d041e984a502d2107c21186cb0f8a20a43cd867506ee17048a78bf082d3023c5f486b50d66143c28483f90f521ec48c987570bf207cc8a781f71812179c294841081a700b45f4851b064a0dac190841b06e20c145d58803161500868718b95005a034c2b0824f08d21adc35a85790b0a00841928a75083626ca010cc11172a00b42e48b6d049e11a41a886b70d6a1acc1b0896507f245143d582150be61bf43e1812f14b22a8c05b831d02d212943df8a4f1342209c1e880210f3a0de24b2cb95049e1adc35a86b30bee17c40fa8a0b138e29645518755024e05a4252870112ca268405b81d1051200843df874302f912865f48c0d166211a489b872b07f228fc25085f7131b28445ca44a1811e00ac2348ab10d4e43c489b86fd0e560fe41fb841b083e108c250832506c21d041e987c5016e1f968f187be8b132fa42bb851d0a361424280863b14c62cc4246847d131a2e1c016917121fa0e4c606868f13fa1f5412787e502e606642c44b77a28a2e524cec68f133926362b081590d62142428082e505ba18ec23e8263091a09cc51a898d141d2a660cf90f6935325ac4d44a0187060daa4ccc00f0a9200424cbc18f006125464cb90ee91e743c488790f511e6059a46ecb7717d121d63bf82fe8edb1db46048bd5005a2e1c2b38b950fba1d5c585802d170e07fc0f9878984ba2cc23b6cbd5005a2efc5c3876d172a2fa42b3800516da28f4598476d8d6a1ac420d8789147d11ce2128ab8878317c443a41d58d6e1ac4289850108e6075454c89990ad616842cf819907260f048fb88dd0d6a143c28082eb05ba1db44a885bd087628fc11686bb1401254601682ef05d60b9416e920512a11db64db876c9333075423985130a020efc6028a9917aa00b444f899923830664501c9b7170d07560ea8a03182146060c38118a23706640924ba7842a29ea5cec56b0a41280e1938bd50b060c841c987ad170e280c0cc89b78ace1acc35887dd0a321b0c8888167136e0d7a501cbd50b060c9c19087ad170e159c191841b0d661ac40978215172a2fa45089137049e1cac50147ad8a2614048758573153630141e180e1172a04bc3a287ac93471adc35a82ef05ba070c8e589c688e7075435986b108e611a460889a30cce0b9416e826c934730444d19182953f1b0c0b34a9b8a26140487581b107852a660ea8c10948b201c4168694936b050c00a447383aa2f5460889a323060c9c5c3856708e614648888ba6934716ec2de8c090c363032239c02d177e2e1c88d91c086b7038c36684f883ab075435b86b317aa0d6c23991ab153511ce31d8a0686b72f542b181d5005618fc1ad8b8708e61694602868f181a2fa43ee8757172a267e31f86410d6a1acc8c081f3181207dc2dc85e488e718ec35b86b50a1214042448a9886b718fc32085630d6e1ac44da87dd21e20e4c361858702ce267c60241d597aa0c9c54f8b9d170e2ac42b183d70d4e1464888835b06e212945228c05134607542d687f523822efc1868bab065e1b2c2398ba6a3830c9c19591c0948b158c28985010aee482444f83bf136a2912904c56314460d7c8d5c47917d10d6e2b1851922221f7436189f306b644fe1c98321113d2e7601685630646106c89b872b238e2fa22d2d1ab21d606e489f8b6c86b7158c35b86b106b626e41c988f3173a169254fc533153e2f528e0c30d17552a7e31d86b50d6614242808be9091211e454f49a38ac61f7487886c30bfe470435b86b102c6268c1af5207821e063a902c5670d661ac4331866508d2093c3c95203810a01528fdc201021547ce88889b8949305ec8e2494f8d6e1ad4524894f0a6a291a8f8c56711ed47be1e183208eef1ddc17c4b7787fa4722576cb7700022bb28f6c6b50d662a7c3208a308fcf1f9c2d551eb85ca0b7413751e785de0b7409681c2a3cb085456f51dd8d6e1ac41d9859ea3b304c48ebc1750211205640a9188a3ab0ff455c4bbba2821dfc1fe82ff17760fca8e9c37513e5161e87a85ff02ce161c1af51cda3c61f128e4c77705fd205e8888816937f) (q (ReplayFast.packedGroup 6 0x1eb413091ed14661a3c2e18c0d0b7230223e1cc1108fa2cc23d6cc11166209843bb476d81aa00843b687938aea14823b6c0d500421db42b685208edb2e1c60891eb172a097c3b687779662304435885090a022fa42468a148edb2e1c6088c0523d62e5412f80210a42159435a86b10d1e3034308821503ea1d4487a816701aa1adc359896b0afe0d9451b863f141d1d1612f894c8e8326bc4d8863f13551ce62e683f722821ff238eca6b07ed1be612f91208dc71d5c0f946bb91c20bfa353c0d50ada477233ac3830f21198e23485fd876a0dba2fdc401170117e626882b3237116c615986968b4b07fc4d645838836290a29fc5bd230514ee46f892f0156286a29cc87d120202bc47f451380d20042177c71104171b2438540d581aa2fa20eac1990dc503565ea80d503aa14ec28c91410fc62cc20eac53905de30445ea86b70d621e0c2b590eb072647042d040d58eda0bbc6088bd50042106c192839301aa16ec8c18b9d170e14fc8e589b681ab1db420d8325072607545a580d505de30445ea86b70d620bac1728c090a2615ac2d08199172a082c0fe858321d6280a2c1cc0d0d6a0bac16e822d0d76284c2f889ce8a2730241778c110b0607545a5853b226e4474289876d08360c9428083c30a7e2e1c53d91e5172914fe5ea853b05de304487885ff0eda106c19283930d661ac44db835f033211a40978667042a093c4c641d585de30445ea80210d6a1acc2878509172a075460485bb138a178c8c1853b08222e1c5688b3083ab035460682ef18221db45ea81d508360c941918393064e14e459b8bf90c361eb45c38567136e1f540cc87db025604c429f453985de160c60841d585de30442c180d5181a2f540108b3717f2075430d85390faa159c29d90eb170d14e63ed91930a7e2b1c2fe40d585de30443b68bd500421ad435880d50b7a2fa429d860f08362e5429c8c090a322ae41fe88171755162611d84510c4a16bc4a4880e8b0f1694602453980421ad435985b0894310045854361a2820fda177ca1f17aa158c5f48bd50eda43c428c85ff22820d7c1c99153064909ce20d8915064905a6131816682271f645df40d5804201262de8b9c805728cc05588f0804300845ea80490a361adc358802b0b4203540dc90eb09422bb2024c0d50c76012454a802b21d60bac16e8113045a23d2089c51d01aa43f401640d788fe098c46040d5970e159c28d86b10d6e00ac2cf83930a3a16840cc92051822023c8d58792811f097c5ca40498042281a015c0d7004200ac29c808f00920444296800b006a30143a281130a56302406a8bab06ea2b0a06ac7410b0e17e2024c02b011e14e417782e5001605a40c78049006a4742024c5130092008428083bf05ca0bbc0b4818f180a1d144a88b86809300845ea8169170e008435886b30a3a146c02486630cca093c23483611809012628e90fd0a02008416e816905ca09cc047802b0a920bbc19e852f031e14e42898b8701aa20641e181c50fde26a45ec804915c9035606a8377980a30443478c0c82d30ddc28e851b0d661ac417282dd02e205a4331827086ef023c015800b0a72142417291b721f100ae010802b17a9035e0108bd48057035c29380210a76023c0988b4b0056035c89f85251756144c0108509071614ec28d850106ee00b419083c302de013c4f98375006a2b0a1bbc0d7180a148c2928b870b122eac60480210d66143c284850106ee30442078be909120ff423c8a808b13008429d8c05170e023c09880d70a4e144c28485250716148c6048bab0d4e19d45a585fb0d6a1ac4287858914a60bdc5dc46758a3a146c2bf857d128219d2353c08f0262008429d80d70a4e2d2c2918c090b1205344d145898b8a16222fdc6b70d6a1acc3a086a714b617ec52c46a78a3a146c2bf857d11e619d69028c108bf717142e189568b0f15f44f940d7804214ec04786b70a26142417782eb01ae14a4295838b02ae19d42c38b87180a2d2c5d585fb23a22b0c39c837521be1d044b7857f132117ee5fc8c050a26140417782dd103217ec1e181c50df119d601085130a020bbc172818f0cea47bc016467585ca0bbc8a881968b131c7408540d797f2302404785890a260084284917f022214b429d81311756035c19585fb177e2b0c51191d281af147435a86b101ae45d22fdc5130a020cac5df832110320f0a2fcc6b70d6a1acc52d8a590b8a27722c4cb4b011e04c4010853b0fa644bc60491fb1615161e010851b005a0c8454d816e8b0b11ec1fb453b8e8a301229cc0210a261424182838a86ef1ac4359851b0a3a1994127866308d200841b0c7450b0e43c20b4c0212215034e8ce87c6811f008460287450a3a146c289850117aa023c01683bf113e2e1c06992051822250c8f38215137e2e52069c1990256472a047c08f09423042047cc0502d23034069802117aa1ac428785090a0218ec347808f235612244b18bf90a4a148c2078c090b862a0a0b4c02117aa1d1428e86b50d62183c308841b042a2fa40b4895b182105a65f4851d0a361acc35886630cca11a41278b7681a700845ea8c050e8a147428d86b50d661ac4069852517f244dc395816906c23034307841b17d20fe423484790cc630421b0c4a106c105a619e893281a7034c5a58021180a1d1435a86b102d2148c5fc8377181a44dc40284a11822) (ReplayFast.packedGroup 6 0xb8c31d86890f5a18fc28a82ed0aee16cc517857d0d1e142c171863b0d121eb431f8a1d0a2a140c89f83c503622ef40028b6a961b08bc58680e6a27f03ec17682db01fe0ed40e38c0b087208ac04c47ad81f603f432486410f5918fe07d80fd0c7e1a9e3538926a267067458c512d870628041b68a3b04ee0c3288ac42516b51e5e2af826108fe27d43478796a2272964137499785da0b8c07e8101132d442e0ee8196a1fb0c8419283270836293a87cd0f91afe0ffc77650f987fa10046b950ef82f60422041c0f701ea0bfc50f8082a1d706c409550e38d422de435250df8882131c27c50dd8aea0daa124c2490bb618e273ec40b081a09ba608c56f037205ca606c22b12c5302614a8208980b0db41ee836e97f702bc0f94bf985fe1df43958bac97e30ff45604be98ac214625ecc1b5035208421b4c38306d12f560fd8bbf821a07cc0ba8bb9849e05c25ccc57117312eb61ff83f6975715b41b74b9d82f644ec08686e90e412e561fb8bad0c99271e2ba82d504d6271c4df4b878386014a5bbc21522892db612781f29697040407f8010933b15744ce4b37820203ec02a4b31820203fc0074b0b820203ec57bc3b500a92bb60fd8aeba26607ca572c1fb22412b0e0fd81f2956326e42b39112954747a4379884e9537134415980e4952b0a2c33c4a8f82ea0432544c8750ea92a1603a83f493bb0f8c4ee4a83848a08f40964a8188fa0fe20cac00f002a0fb442c419183220b840ca4455802a003c22a83ed04dd29d60ed83db0b5d299611d8451014247fc0324a6380820abc0734a5f8476188a52dc47d07ed296622d84530645294e27d85070785062e0c5818d0421293e1fa8a3fa2ae0bfa51dc3b506d526c618e89b1061a12cc2fa4a378b6e2fec8d74a238ada0ee41b54227844e04ba50fc6ed0f01286e0a1852717ea285608d8aa9025a0af411e8020848309045074a13830e05c2507c00f108626d2505c2c509ca03ba503c117047a2ada120c2410259280e0b88173030a06040d7821092d3061c4b445b587c216d40b78181235d279e29583a692d305bc0b882f312d127760f0804f00e1273e26b865f0d41271e2ba82c3057605ca4e2c2c3129d26fe333866d0b761a2a4c8c52d0aea25bc08e811902e20a344c842bf89c20afc35049bb8aea26be4d7836a936f167c2d389b383c646ba4d8c2dd09b617d4229826e935f14b44dd836d061a116c26a84ab07be09ba4d4c57506d645c44c6c321064a2406269890092d3061c8c08969131a04724d1d1cd0cf126860cc816e931b0a344c6499f8ade05ba4c8c57510fa05bc15b898d83be08424b7c151023125ae0a8811a92d3061c8c08245023925960a1895e92c706f40974961896609ba4afc119052a046a4aac3dd0785254e0c28a09052e04724a8c4e10d45253e270914892870524094494186560bfa49ac1b10ade237646e80e092671094537492f82e60a3c0b749158ade169a480c45505c923fe1d0835e91eb09a40b848f387020ce413748e18aea237e0b988dd825605bc15a823f10a5227e0b9885302dd21f62ba817090a707941478210902f101417f481587ee201637687b08fdf040407f8143001d1f6608080fb0fab06c402947898f620fd23c1d15707ed16d61f0859503c616d23bbc1b3025d0e2628d833d10ae0c3c191832107120f7422984db04dd1dd62b289be8edb1a6c30746f78b42169c547812a8d8301a440c80330d6f0a6c8db46b58ae20db2359c60904851ac622b863689ef13bc27a84f70c820a9c88a45d384961dd22e4c4a923c645a48cc867b0196098c0be45c789ba0afc30686a083cf15d40b9816f051e079c0cb458f853a1a222c3c58f0b65145e8d785b30a1f1a242b5850996b21a2a250c4650c710dde2e982990a4215ac34442f382de0adc0b84021804239f2175c02115d50b96010885285bb008437b42778042469213ac021236509be010851684230084179420f84ea0b5413b411384220b7c10740d5814e144a047c425063500b61c19052804300b45a580d5172a09bc0478c0521c62e1c010913721e2284488e90f5042a07cc1bb81f713ce0582016c0d5172a09bc0478c0521c600b408985bb225903565ca826f0f122e1a047c02d0f0603542b8808e84df2fa40168021230616f4606802d0042460c2dd8c09172a1284359802d0d620b74127866708d203542b8817102ea17241fb87a70f6244bc3e8875716da09bc0f88ac1042a2fe40968b370262041c5a542dd805a00848c185bb0d6e1ac4287850905d60b942c38413041a09bc58581f3080244744f289e10af244da137c1ff1615044e06a802d0ae21acc35882e505ba09b4332402d81aa1db428f802d0d82023e1dc91dd022500b601682e505ba09bc047450188d20e4c1b74377833204bc8e5408f98220ddc016808f170d0dde3bb8be91822298c016876d0d6a1acc17282dd06ee16e41378b87172a302412f85c7005a2e1c608876d06ee2e5412f8be90b72302417282dd04de1424280863f229e12348f6475d8e321d722e3ca3b0d6a1ac450887dd042a1d5c30a81f30836171c55c47c387f62e023d6c02b127d1a9e05688d4805b2fa417282dd04e22e5401686a7180a1f0c3ea83f70f621d5c60880210d6614242808b31091a1eb413091ed14661a3c4cf8c0c8fab2e543b68c110d6614242808b31091a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c407e82e30a2a142c17685ad039a076c484893b0b0e16cc2bd85770b2a164c49689310baa26fc1ec84cd0d121a5c3d689c08cef19e449f45ad843e02ac07d8677121e1d0407883c104fe213c379892910560b8c28585ad0d16178433989368cef03c410f80ab078209fc42786f317161d02339c07523d116b610f80ab01f203ec3d687bf127d15ee28a82ed0a9e46ba2aac3d90a7747a4252c0bd00cd0f0607d86af0d5a24ec8a4893c843f1d0408080fb01e203f4171850b11222104152821f11e21a2c1e085d90bae22e4473827b046601dc2258aad08de22748a488ed03b62a8a237c1d715450f0628582e301fa087c47886890d1616ec07d8891054a1d0428a82ed11de08ec22883c1235e23b42378653094a09ec45c85df0a41129607e810110820f6c0ed845104761ab42e0850301e20b6c49488130fee297c2f786a50aee16b223bc7fb02ad11be07e810110820bb428a821f11e21d04477823b08a20f048d788ed03b61ab428582e30d121a2c2dd80fb11220a9407c80f10cda17542ad85710ae613445c18253125220e434b857d221a2f4a1e0c0fd11de1ab428582e30d121a2c2dd85c101f622441528101108203c428a82ed0a622de429186270b66204c47681db125209f413d88a711720ea43368573240e15521d4c50305b6194c3b590e2843f03ec07e8891054a040442087410a2a19bc140821f11de0f04333846f0a620ea40e981cd03b6229c45988ed0b262ffa1d4c66f0cce114411d86ab01fa040442080fb1122140c07882db12521da440987a50fee15ec31285ef0d4a15dc432914711da16442c988e31166133c02183a9000a068a237c66f047611441e086670d5603f408088410a0603c428a82ed05b646bc47681db07b624a4409846f0c4a451c2f785770d4911be41580fd05da14548d788ed0cde03e407d850b0a66236c33b867b0c36170c2528c0b11ce14ec2de8303230e19aa1e0c0f9181d087e33780f9043e09563338c0e843f19bc288850305d20b6c10f86a50d4218d42b585bb0cd5087e07d80ff04a903e628180fb05b603fc31d80f90d42087c12ac6070c0a026210fc0f90a160b8c31d868901f603f410f8255016202bc323889684ab18ec28182db0d4217bc351810101fa203c12a846f078202b441e83db079e23442c888c888df0b2c228823b0a160b8c31d86890d4e1aac23b846f020203c407e851505da18fc3658531102246bc31186730ee619c4056883d03b62342338c10101f621140ed892284ab18ec165850305b61a8c2bb86a10bde19c412a480f81f603f449280ad11a51a9e07d80fd0d4d19c608080fd078202b4157883d115e0f6c2c988d08783040407d884507b60f3c491859112350b2e07d80fd01fe2174056886084ab0b24165847708de03ec07880fd0a2a0bb4228863f0d9614c43fa91af0b5a248c05688d0843f18ec28182db01f21a8c2bb850b05c61a2408080fb01e2145417680ff043e46bc4078255124221445198871146228bc355828b047611440ed83db078221548ed892901b6096e38880bd23d1095608080fb01e2095412d8741015624f449f88470ce224ea407c10101e203f407f88cf11e223bc420885f11da095412d86718d5608ec0ed83db12520f063fb85ac843f18ec28182db01f21a842f786a30a160b8c34480fb01fa14c41e0826104aa096c338821f11de02ac49e421f8e8217bc08080f101fa1ab411d84510c4a201c407881323fa252449488bb0c7e2c3405584cf0996210447188e9043e07342ce860d11592c362bb810101f6211c53a81cd1276164c48448bb8aee040407d88650156211c53a83cf1276164449848658aee040407e884114ea0f3c476859111c519c6131850b05c618ec34480fb01fa1eb44788671180e2e0c2b7876a8f5b02ac254893e8e8303ec07e80ff10ca02ac42f463f8d5a08ec22880d30c490f062bb810101f603c407e80ff1242214451988cf10e228c435584a904761144312880f1022252453a8a2f0b22287426783cf0d9503e628582e30c761a2408080fb01e203f428a82ed01fe175435487ad0c7e24844288a33119e21c426884a9161a0f040e981db03ae073445d8a2f12961d045ff91af0a9a153c2ca8a311432287422883d900861f2407c86c9017a01821e0c0fd119e142c171863b0d1228cc254828b01f6248426882b301fe21c408088510d5203c428a82ed229e0b4c494883922da17bc8a88a2f235e0f04518854b14320f642278772878303f4467850b05c618ec3448a33095218f407d892109a203fc438810110a21aa407885f108a228a436583d9079e28641e08a1d063a2ef28a8c0f112521fdc07f88710202214428882e907b629d43b9853108a218dc518514f81f6248426882b301fe21c408088510d52144417480f1046e08bc11d8233129627b451889d5229228bc1ed914f0c6e09242f78609144e45b4514843f1381453e29885510b5e28643fa844f0d95452628a82ed227f15348d74b0d8a160b8c31d868901f603f42ea87ad0c7e233c51984a90516248426882b301fe21c408088510d52140c078851505da15dc2d98a2f0afe076c1ed857d0e822874586913f077e0f0c01d86df088a113c514831d14312c3607f88710202214407d892101e20bb416d81c3038a00ec58689ed024e252c11b876f80ca1b243b7513f8a16) (ReplayFast.packedGroup 6 0x3ec080884501fa221428a850b00320074367891881a7145417680d2848703ec08088450a2a0bb41ed83d91246245c069c54b235d030e01580fb01fa0164442849d01e21b2c27c882923b600ac07d80fd00b2221424e82cb01f20b8c28580c30b821a2c3df86a6818703ec07e888505c6142c54a89270d16175c2ec891d121608cc339405980560b2c08080fb01e203f4171850b015a131441e80590baa1aa406188d107b6090c344868b137e17042b880d3101e175c2ec88cb116a125c22580770f8a2c043d9847b080d034e28582e304861a2402c89bf0ae2146c34585c1020203f401580ad107a030c46883db01f6175435484c50596145411d84510782034c29988c5050603f401580ad0186234426280fb00b217543548101107a0f6c28582e304861a244df82cb08a215cc5c1855b01f203c436588370fba096c361857f02cd034e0788bd10c4e11b406943c18c32040407e883d11a20f6c07885150a1614c42a9862710221b2c141c499092e231c88288ca8487016407c8254843f204431340db85c6142c2b589be8187016407c851505da16cc8d780df04a9016608080fd005602b441e80fb0a2a0bb406188d10b661e942c888af00b2010457040c3805603ec07f80c301b6090c40740db820203f4056883d115e0f6c35784c5059603c422880db0ee2477c53140db81fa0b8c285849b11aa087c34440c3818600ac056850301fa0b6c06d86a50d4617bc2de8283101e0f0424d88d5043f194c10f43c180560b2c228823b020203f4056883d07b6076c35780c3098a03c4171850b05da18fc3b986cb0a6a204444d86230b821a2c353866b11460a142b9920711690a0e07d80ff0487161c23b809881b7040407e80ad107a0f6c35784c5059603c42cc859d1192010c10f80db101e11dc46684450dbd036e22880da843f03f4171850b0936125c46a88cb10da1a2a06dc10101fa20f41ed81db0d5e03c427c885500c9030e08080fd005602b441e82cb01f60b2415980db055e0aac2ea88af117a1e942c388d1101e0f6c532402b81f603f410f8921018628bc01582b3055e17543d289aa805703f410f88cf01f6248428a82ed018628bc2d991af01be00ac14584a90aee03fc43882431462114411d83c10202214407c80f1050617542688697106e20e43658929079e073450e859513550a0e28a82ed0b66040442880fb124203c43d28591135628740e684cf079e1dca12dc4d10b61037e171850b0a1d030e07f821f10e2090c518845104760f0407e88cf0202214407d892101e2076c1ed825b01be02fc061920084b703fc438810110a203ec49080db14c9037e06f83db03b61dcc16980c123f247a206fc1db01be037416986e123f2096a121c3c1043e03fc43880fd119e040442880fb124203e428882e901e20b8c2858283048608dc1178233129627b44ea91490b0e28bc2ea83db09a213d434586350ba600ac2f78a190952113c2fc44f581fe21c407e88cf01f6248407885c10bb61764513802b0946112c4d143c1843e03ec49080f901fa0b8c28a850b05da1abc35486ab156628bc2ea802b0ca614248d74243843e181c141824301fe21c407e88cf01f6248407c80f105c6142c16991a923f2478c27a894b0146289c1e0868b005619de25487be89eb087c3038283048603e427a460781f6248407e82b3055617542c389ec850703f410f88cf01f62484171850b05060a2c4ea8607005513d607f887101fa233c080885101f6248428880f105a646a48fc91e3094a28642e983c1144e112c33944a5a3f21b842278554878317042eb802b095219e2121c10110a2075c0ed894b229228ba10fc0f9020203ec07880fd0e82087c055827f108e090c27484f509de112c222844f08a224dc49c892d127a0f0423b85d5094a19dc49481d703b623ec2bd893a8cef144407d8237046623ec48785db0ba5129628882e901f620e441586950bde18d42e085d70ced11de288850305d20b6c302863708df438c31a43c181f603f415082a71226161c2ea424381f6087c0558101108e09fc3a080f905d203c407e82e3048623ec0eb82370782175423b893b0d5e0f6c23782a11226161c49e8535094a480403380730dba243c8ce872f0c4e04f42e082138206084a252c23703ae03ec07e82e305da006400d80bd0a7247a40cb86f50206166c09e446f846e075c169846f0dc2129223bc10101f6211c078851505da16cc2c887a51262016448483cf11320a8c555876e87831d0411b810101f602ac42381d704fe03c428a82ed0d520a9c237892905a602f441c86e100ce13ac1ed869712760b1e2bb85b2848703ec10f80ab0202211c3a080f901e203f4171850b078211dc163822f047608cc489893d121e452449d83db0b0e175412185ef0c1224e42648695106e1b2c3d686078bb21a2a121c0fb01fa02ac2c385d50202211c1ed827f0a220ba407888210c6e090c3d6893f0cce14c42e08c1b0cf2209c41489490d961a4453a45878a22140c17482db0c0e18dc871824288ef087c05580fb01f203f42c382a305420a9c48489130baa049c23b881310820ba416d822c90831a6c60748138a060bb416d881288ef049c17482e30a160bb4344868b0ca60ea423b48138d4a1a8c0e185bd0fef15cc33547a58a2a0bb42d6c5930b65161e10f80ab0782040407d884701f2)) (q (ReplayFast.packedGroup 6 0x91c1064285839e16ba141c5810b5d09ee11d862484b7114411d8b9a84ab2094129c6f301410926254867c848702ac45c421382f61ae2105c34f002107b633586670b7a253a0e2c561151504f63b2882a81f315743f340f187722eaa06fc25f0332253206dc4511665005e00b8b2e81a71f0436680e28187032c105806680ef00f456540638936191c24140598a4618a42a94045836604aa015c21d1359007e11d84512385005e28882e9020203ec07880fd05c6142c07f80f90056011405880af10b620ec00b88930d5e076c1ed8059003e15dc03185d501b60a9c3448697112e20c441a882d09360a048f189490ee219e42d784510b8214c431c889480c7007c2bb805901fa00ac02280b1020203ec057883b002e224c1ed86af01e20b8c285806300ee29d43fa86cb0936125c44b888d0d121a2c329886c80ef00ac02280b1015e007c02c80fd01f6005c44980f9108214c403180fd020203ec41d83db03b61abc07f885b0a220ba431b8895047614cc44380fd020203ec41d80ff10b603c428a850b01421bd437986c90f8e019c24c849700322224367888c803f03e4171850b003e1a2c12a80fd0056011405880fb015e142c171868b112e0a0424d8059020220ec00b889307b61abc07c80f100c61f148f1867a80c703f407d80ff10b61114228888f08ee225200fc05901fa00ac02280b1020203ec057883b002e224c1ed81db0d5e03fc42d80f901e2170400f889709360a0433c88290d96112c2228451111a223c44a85db08ee22042ea823309ed007e02c80fd00560114058810101f602bc41d801711260f6c0ed86af01fe216c07882e30a161a242dd801f0bb217842ef8895111a14848c1823b08a2125c32986cb0baa0a9c16982531705007e28582e30d12016407e802b008a02c408080fb015e20ec00b889303b61abc07f885b01f203c428a82ed05b6220413d823300c617544df82a70ae215cc16989290dc220e434b857f10fe071401d871100320e3c0c98889003e14e2031c0fd01f6220428582e30d1203fc42d865310da223403b8b0880b300ac02280b101fa03ec05780ff10b6140c171850b05b612fc261847508e2223c2ea80590d4a1a8c306860b179a220c2b885210cd61a2c2ee85df111a220403b81ed15e9016607e802b008a02bc05880fb05c6142c02c828104f6225c440868b0bbe0dda02cc045005602c405780fb01fa130c2ea84c11116167443f82a30aee03fc42d84bf111e11dc44a823b020220ec00b889307b6076c07c80f1228e14cc443831d055a171c5e3812f000a2dd200bc02b008a02bc05880fb01fa145417685b3002e130c26085d50b22222a00bc02b008a02c4057806300b203ec07e851505da16cc8d780df112e0a0424d86ab0a62040407f80f901e21b2c3e388290e661e2c33c80c3110e0cd417a80d3112a452400b40d38b8203ec07e85110a16170c20c888c8187170407d80fd0a2a0bb42d991af01be225c298810110760ba417180d30af6225443d85c503ae04f4109888080c703ec07f80fd10b6113c228888701a6225202cc04501f600ac05880af01fa145417685b3235e037c44b82810d5615dc080883b01fe216c07c80f109d60f3c1ec888b110e090c2ca80d30baa21fc44a82a7039a08ec5f94045805603e408080fb01e203f417185150a160bb41658059110a211414180c3101e08ec02284eb07b60f3c491891b0b66090c2ca85170aee175448286a7056207341458bf2808b00ac16580c3101e114411d828301f603f402c8885093a040442280f901e2145417680450baa130c36584f9106e018c2d985770d2e0b24142406380560b2c061880f08a203c407d80fd00b2221424e8283008a17542618406808b00ac16580c3101e114411d828301f603f402c8885093a040442280f10a2a0bb412484f9008a16cc1d44045850600ac16580c3101e114407d80fd00b2221424e80f1049213e48ed88550d96204411d8101108a145417683c1123611b48d787a50a62037c48286270d4e073402285c30aaa018c48e825b122d11b607d8059050600ac16580c3101e114407e8885093a03c4124840789f208ec08083a910890f06141802b0596030c407845101f603f402c8885093a03c412484f9047604044228243075319c4142d1db10aa14ea124c02b0186203c07d80fd00b2221424e82cb01f212fc23a84710982247c48d82431246092414283a9181e0ab634d82ac875303ec18e83b3122e14cc5e842ad8a22140c21d428588a203ec07e88850a060b8c28582db0d4a1a8c2f7860b179a15c433585210d16177c2e085dd1216297c48e807323c1092602c80fb0056130448d82430ce212fc48f82cb0186203c228823b0202211407e88850a060b8c28a850b05b614c412486a50d4617bc30586251022129448b831d224a15c43b5868b0cd50926298805901f6248c01580fd110a1274080884501f215dc06f8a750d4e1f943f642438a2a0bb42c885b281870a0c07d8059005603f41218249018612fc261891f08ee1752141c0fb00b203e407e82e30a2a142c17686af0d521aac55989230baa249c8d783a90d15092607d805901fa221401582cb0a220ba42258445089e247448f891708ee1754069867104b60a0c31b8639049218242eb890b12221a9c142807304660ab43e74283820203fc2a8800e84b7) (q (ReplayFast.packedGroup 6 0x1afe1fe85f88d3b3c4c2ae8f188c130624262c51b11e1115677485251e2109d61fe8548831300bc69140358022003c193813113e100be20b802f006a14a46878417005e00d41b88ccd0312235c3c087250eae33fc13a81fb193109d608581f1026204cc10a812d19c106262918d3880db146c5df403586e214a4689852319a200d43c08757000a340c64e83ff03f6255c0f88ac719c100d646b88d3060100be69d851b06da11a420b85290a46238c01a80a71a26146c1b5836d09aa00bc1f183c502020e4c234806d031205d401b80bb193a0ffc5d681fb100a02020c4c4690a0a244c098801508aa0c9c230854907fe11a424684c51946109404786bf07f101b664883ff108d00d620b85230a52146c1b6846906d6238c017891500da344a017c03500660a6c017406d81fe146c1b5836d09aa11a420b85230a3a0f8c036800704ea0f1413780370dba12142578175122602240528087181204b42f386370c2e1a7410881890c122e041ff8c9b0266323248ac46911c601bc13a834f006e00540ba81311a26244e084872322822eb464e48e39916331c667878387fe1e0a037c06f07be004220bc51b1226105c6648d27192a22f4685838311c6347a20bcd3b1226327448988bd082e146c48a838311c6351a48acd131227146c03488f111d2266407f8085014e01541db868a91e301a41b688f10d81105e08984170752331a488ca6b23f5243e1ff82fe9217063c4684909809e2342482c4fb0a0e0efa47dca1f060123d628d84d909ae016c4d9859e91e715847e048f1896200ca477c55d216523b62ae908291d30e0c29748e388020db423483f70f4e1b9489785d38402174a470c3ff0bf3146c2fc48df829a2b5a46dc47b0bf523562008ab891a70ffc64d402fa36e00bc258836c91a300c401a84bb236d078e58a814d025604b424881e2919f1dfc8a088cd97860bfa465c68b04de0eac1b548c986de0dac26984ad0919231e1d8868a918b0d0c00a48bd8226105a45dc0fd020200c245cca83042122ce23d87e306320d7a457cd2f1a0633bc41d8cb68ee711ec3b94295852a0a3443e44178bc2105a456c5610fb9171628d886503661714097817311030ad4108468b86fe1a2a121c37f06d60f8c01986b7006902c645680b1110202bc48740b18162090a456c8b513aa02b448548a786820c8a451c291236d227630d820113c5226e12e88998fba28443618a2c912f09748954891912234c42b08cec912b1ffc560489384ba07ca448c55f0ace33c2447ca8903e5222e10882251113052409648878f020bfa442c55d1a95220e1158612907b0e6c3cb425384a61c522acc2150e35078e18e81e30ab1165641e8ca103f6341a2acc31d0ab20f842ca85b290ff042c211c4230e41078e0f1855890f712bc3434871817600da432c1b3125d2186544912690bf05d442ec24f10f9209639287571049216e0fe8824904333f42b38ce68f070cac2a4c78305fd105e6a382f5082a105c66882f50a5e20f4681885b05fe275c3c085490eae208242dc32710a3053400a884f810e04b2423cc911a022eb41958a3e908b1d54420c77f2282176e18085db07ed20f60fe8201192120ee23d825d229920ae23d835c904f1c8c3aa8825821604c4410d10103e11f9628d836f180a1f9430548138a361e9c3d8912f101f1d5c5ea47f988f6159c5c047ed829a0052308c5190efe1fb2218c51d04561a6c275812d0c2210c42a3824b0c711fb628d86b30bf51f9e34d860a8fcb13841e245458a8a0c8a3e7c48506d91eb619f842f06451ace23486b28dbb12ac259836c882f105c2f0c6dd0bc234f236ec3fd080a326220bc41719a21b7469187ad08361f3a3f0c47b17591f3e17a8aff0a5d1efe2b3835e8f5b352467087ad1a8d1ece697856719dd1eb669d8c9d04020fd43d88757182e340a280c1fd182d0fce28083f28f4b05d44d0472f931a0dba2a2c41b1571105e36e82f50a5e334469d85e11a8e14746918d0303fa10e48cf84170a8a1cbc0f844178eaa1dfc88b82fe882b105c28284148ee72d9c1ae476f9a96158c697476d88f2158c5c0474182660cac35d4733a25e44745df472f842a184a370c6190c251b760028ce08d67457c1b6460b8a3a146c305836c8d4f06241e0469184c211f48a2468b870a09ba339c48d002d19c60fe863f84c211f48a646278766188e190832506d61836480836e8c170e145cc460999de15946a5460789fa12322fcc36b06de0dc4234915a8bc30ff41ff8ca08bbf2e044fc85db88d217661b8836c8bab101410091370fba27e4374872506e2174e04091c50b9302ec0ba80368b8b060c0d5816e81b703dc06d45c38286283a08bc187022d096e07b825a803f03dc00f45b184fe17222c7c5670ff1161e26187e0880f12cc203457b81ee18fa2aac3cb21bd09060a182408a7714b44d84337866e23ca28bc8df025d0dde1ee83768507073c141450f835e04aa284c8e1025d04fe0d3813e84f7114413d44f789522a5227ac93512c513ae2de916e898b16f43b644a583662452250c57506d9125e3f78a1a89270934250449188ae1aca15dc2bb139d11de25c858e88db15d40b9441986e20daa203c4110a1a0e421e0c57311e90ea6001852d19a10dde283850d07be0c34185852908250b4e24984fb09210b2e115812e859311342998624855b) (ReplayFast.packedGroup 6 0x5940b181fb026209740cc812b1aa927c647489cf22821dfc01689f10a4614946418c2f18c2100453049f191d2273c3bf802d13e2040c089802d0a5e320c61781fd08020c1a4f8c529185e31844878c7e82b743c487a8c3904ba00140b2816702b6311a4e7c7550e4600144e7817b21de27c4086813104ba07ec0fa8215025a364a4e7c005005a273a4f8c72302f604340fd8d64939f311c3258c2e931b24540018c269227244c6a048e9820623a44e7898d0a52044c4eb8da9060e10047e9498d800a00b44c688e9139e36a40fd800322821dfc375810313e2170420091150226105489d808107ee315c6208c23189602b416588e100a224324f8ca0718aa148c4f84a0783f644ec1ff8f9893e33144625890f8656243a4f6c31707e9275e0fe81fb1b59273e0028da9136707ec4d949bf880244ea474c10311d214a408989bf0006245c0fd8307080200144e74307a282146c1fb83f508d20db41838305062e275a4e7cd47122a3dca4dfc5290b8a06b4705494187fa2502474c005000623a44a58f49122a344a48bc003122d26ce4138f2c9347324c48a8d88931b26346b28e4f03f60d4449c85c510261ffc3ee86eb136210041fb83f500fe02042e685cb083a108424e86430476268c24149b18a523a5a4d1c7c123b602824d0c81f0f76120a43ac875035926366b28e6b1c9e252e1ff851b1272204c359c7810d662eb249ec3fd1b59245e00288e9922e3272017c1b310ca05bc09581e5032d00b601685290a5a149401748938172182638087548bc3116c22f8512805f000c2f0402d805e00b482145e1862623a430444178eaa07ca0c4c1ff112500be001802f005a105c0028cff1e6e050c096806914d900be20b8189005e149c01685e1215a23ce1958e8d04ba37dc262c4050989223e10a89628bc300b47e0402f805e00b485a4189805a410c20b81870a360e1450988a3141205bc0c4802f05e601a408bca0903c2061c0e38117140e0a5614a820c882f00bc20b4189805e062449e851b030e05bc0dc8a13049e149c01680031a72326467f85e1065613160ff888e831300b4002818884871c943f341ad83fa01b20c4cbef09d63da2017c243031200b40d690430a5600b401784c506e2235c3bf90b311e614623f3c1fb021506b60d68915005a00147b242438a4600b485641ad8a5600be189802e831314ac0d6406d8e461d54036406392721f72016c063031214ac296802d1b9e39ac7f490531f3210040ff825d229a18fc0f9846920ae1d5488e9141226e44543f287e720a900b60c4852d0a56018c189851b030e284c0b7824f070a090c4518a09006e00b46e78e6b1fd210040ff894b229a11a41b7860b009e13842ce83c492af345c48a8f4c924b000c0028cdc870b0e141b684b1006d062618989250311251623489450b99253e375894d815e020249cc51b101f1c944074189929a24e40318e6b1fd23ba40fd81890fca3e643ee825d0dc50626031831300060624484c9151211234e5d288d31e8d25360d684178626000c20b494b805a415c200863e927b000c1898189127a0c4c28d81890c120ee40dc838506de24fe02d84d9091924f628d865f877230440dc836f0cbe169a0d6c313000606240d68608927708747384939862624940318dce805f000c0174937a0a6148c826492d9f4239cc12e8ff0924b0e0c0018608921300147a447e59f321584828464b83f6209a2e2c7550e46146c5ea44eb8b8a06cc097823f02550dfe034800e80c724941ff837f06a20c4c4708393125a242419582ff0a921de43c0877d0efe000c00290fb0dda1d5c3ef85190636023c20d841d084213ac32588f503fe020403f81f303e2307411780a1015e018c3de86f08c9711a429587e5110a353c23e8cb889d70ee468181ff010207cc0f8864b015e085465e84eb197d2426496892511c20ffc1bf85270a36000c30889371a82430c2ae8561218e3f2c0c3816f0d4e242249bc527126b0ee46a0492d924a23841c983ff06fe14ac49a832b05fe1de400290fb011e434c4968f72926b0dfc498c52b0a4e4312492c92506fe1afc49349258726000c1bf89250656249c1fe800505fe1de43bf90fb0a32023c49883b91b262c2470488d30ac236a2498cc8d194624b61158ab6924f14ac705492586fe248e2938e00923b14ac74b437f8626000c1bf491b84ba059248cc12d21e604aa112c225025d201604d85e780ba00421bfc6090312146c4028417035a0dfc1b7891d123611a41b882fd0f021df43bf87250eae1cac28c83f90836109400285e71232121c490c879123f43442b28fd0923b23846de491b864e01a4901851286ff06b41db839306e20dfc17e87790f02442487d87250eae0c6c047841b000a1f4c2f3c51d11ea24644cb868b123615847ea85e71e59246e28e90cf0bce3dc248cc51b17aa245e6c989158fb2234a489cbf711a63db247ac8dd11c7405c2b08f8691bb2e4c79d88d38a36220e0d888dd14f5211e392875700d920163048189082e20144708d7a900b06b41b88393076e0dfc00282fd0ef21dfc87d831b011e106c4028be91d8a3abc1788f16900b14745a68eb11e3a1a2c2f3c62b11050dfe1db83271696035434541ad80d2148c1bf83850a360ee41b78b37220e23d44d981bd035a1a2c246859f01aa029c32a845b08c2003c2f3824502ad)))) (q (q (ReplayFast.packedGroup 6 0x12642bd807e820b041485649f1922e36a24d1ce0b0a4638024d0cf5d122a34ba4ccc02d1bd5263684e8523214516161fe858491f723ec89d4957800a3aa249ecac70fcd221e1ff8939110d24d6034814d025a021c4cc492b987a14b463044f789ee389a479c52b0a52387246ecb6d18211afe77485291e2903160ff81f2805b1afc062802d0a5a410a35fc0c520161afc46e80c511e6031447a802d805a031478548f58a4e42b2470c00319992376062802d11a742d42958f0a911f0014755425584aa19da016c0c5005a402a3edc25d15d900b635f80c5005a1e0e0bd8783021a1c8488e81f304ba3a323c1c1fb1bed1dee8098523203100b6062802d18f11de6821852921691afe0628fc1018a1aae00180051eca245469d4679a25e1f9a308c611208e149485746118a4614a482045f9996e393c48a8e3c8b373a4c2918e96820b148c85a40c58b360314082852d1db1041606281051fd1166e2cd8105018a00b47f48529203231646de820108022e7472d459b818a000c0028f8711ba340a2a4c13321dd13de2968e6a87e735ec2968dce83a73b642968fe8827338ac2968e6e820b0314082813903a6149c291829b1b7a396c76c8b9d060f080480c41d3860e03140e9829b020a2384809832b05fe1dfc1d4c00317d2340c1dc9016860f074c08280c51b76370419589410d7e1de43bf839321f600145f48003011e361c6df8c91181a370a14dc3ff07fa37020e9c0c51b7a074c06290128273031409c41d386560c1a082c0c505ea00b408285270a46105409c84f7000600142a480bd07fe044c0e9829b1d463ae448a8cc48537146c10088b7019e3e1a0e9cf8b1a0e245479e4139805a3162082c0c50a360ea427b83ff05360cac17f87790ef61e043be90fb0fb61b4c376872b000600141f9841d0a9202f489d807d175a08cc23480a106da1bd41b886c90b3600a401281d300ca0f6c29e810502710fce1f9831a8a9338cc722891519590a6e00180051f0a0a6c68044f7800600146ce8c91122a361a1d4c0c5005a000c0028c431892245461243078b820ffc17f877d0e561dfc17a80c5005a0d44189851b11c20fd45d6842108d20db46028005080e0e4428c849509f6141425c84bb069e2364525864309ee207c3dd8483015e02b450b892b057203bc1dc88f48537245479c40c585360c1c29680c5075214b42958dcf20a610040ff86791cd50ea60168c60818b146c14d8307075214b42958527005a0d4418984150a9215842b28a6d000617e41c986110d560cac3c182ff08d21de41b68c0521f60e4418d84950a0a12e425d8421069e236452580bd018a268433d46ab926a430a308ce09077232722a4c7d3221215241ff82ff062e2ae22a4ce011282382a1d4c29b060e14ac0168a1b0bf230bc64186110006158461483b919010c1e1d4829b0d56223c2a48d7b02260c1c77690f903fe387433cc25d227607cc20bc6e50e990c1e78a81ff0802389c12e8307082d15262948ee887530a6c44785490a62234c2fc800319a20ee41d48f128a930bd4297888f05361aac28d802d127a3c4419582ff0a921df43bf84690e5614641b6856506e219e46bd493d87fe35ea469c2f507fe43e42918d78875315845f48ab90efe297214dc3a90a4e28c2067c0cf05220a6c0b8484f827e050c42785c28223146c0884569801e210c00a402f8a3600ba1d4c88f0ad20ea4469852d127a3e64002852d0a5614744c6800312ae10040ff89a3227618fc37586e50eaa1ff43d381f103e62b042e685cb07ea0fdc10a824f0cde186420d84690c261fdc82f49a39c6a2454657498d8006268a49ec02d189626340028c4491a7223c2b483a9111e1aac7628005111e147449e8113145a234c4f8840103fe000c50e8307227618fc3aa87fd0dca07cc0f88ac10b9a172c3d3824f042a19bc30c83f507ee106c23486130fee3c8250ece19122a329a4f8c00314bd24f629488d380063a9448a8cc68d57223c0168c3c875327c41d4852d0006344400288d287530ea448a80051d590ea61d48ee68ad3287417a8a310a5610545328569065616a417f8fd31b521e040ff86ed2276393a2d4c3ff127915a6195852b05ea00b41a883130a3629b42fc82ff072616d43bc877f0a9243ec28c846906360db4602841d08420e4424a8505097212ec1a788d91496291c07a86ab0516190c33d881f105215a42d486ca94db0ffc1fe8e0a94cb3f2c489c0050006244a531c1ff2275297e66a89151d6528c64478ec5145f000c0028cd1122a3aba33cc5c105ea0d44189851b07fe200c5d6842108d20db460284070722125428284b909760d3c46c8a4b017a03144d08678945b35bc48a8a1f8006322a50ec02d000600146238c53122a30a20f4c1e9235d286e1ff83fd1861283e22a852d209927c6761852d1f2d04460d9816f022204aa4e7c1fd11d309740bd8aea911f23a4291888e91d323a44e789f1000a281c2b0800302f61dfc507888e94333dbc6a189632191223e081811311d2146c4e789f1000a281c2b0800302f645040ac802d0322223c0fd8a4d042a286420083f512f60c5c36e91b112e928667b990cd12c6351a447ce0b1c1232746c9888f1409283e2948a0f04ba2bb4294851b1c1238046e78c9d11ae10661dc8418941f3594749890f1cd5281e0bd87d321e244bc87a810d21de) (ReplayFast.packedGroup 6 0x42e45f389a90a2e069c0d7832f8cca2cdc10889dd02920294007432d83fe101449c81ad0bf21e043ff86eb065a0cbc18085cb227601fc04084a716ab08ec05083790f3a1bd254fc51b0f621e041fb88cb91960fd23fbc25d14221f740918a9e8ccb26a41d583b10a3a146c3fb82690d0227143324b378a36168c59b88a6960f08ac21c8b07233d2d360008c9e85fb0fe48ab82fc96970ef40dc87d70126016a08bc1871426045c0b74b37863a022421780110b462772599cb650c4e3d9a586c9970a3603ec4d4851707622a32583c12d001a0262576c3ff1199095e5a48eaf04ae3c4a570c001194d23be0008c8e9147000465d438591de42e2179c5612141045e17983851146045a45ec5c1132e22f247dc37511f52b5e2b387dc90b71c943ab885a9597101489d4ac78abe1f7255bc4051b492ace2b3889a923307ec33cc1f312321d340988678955b244c7968f7104ba2aae0cf90e690e30dc443843bba0f6148c84243af87760ebc1374aa38abe159c7e0888b9eca2f9c12b90b28fef069c28e888b085a09a4340826f090a1fda54ad093132e34ea457c1fb115d299623d855f14c9224e44981f495171e8c3254a898abe159c7e84a65945e45045f1910c94bf11ec1af91791759291e1c98e4f19de11ec1de8bad148e3f42525c393193a35941de847b1c120fdc523c55f16a928c62af8544945f157c28c4a1b8ac2151250bc3fd119a283e0fe8846940f11f45c049d19f0e2fa480b49b18ac2226a445c1af1115266614e8664932f146c0ad48cb883611a4191836d064e0dc417c45a38b46121c24288ca83c7078c57f47478e8e1c2a4c6c25f03e924f63eb83bd037a258c534918b22d5231e1a18a768b6f097487445a386de231c1b6442d885a229a0e0c5270a360ecc313893106420b6c1768b0b0b6e07042d14937a3220fda49ac51b1082209a0adcb0b02b524c63f7862692470ed458589a8919f0ecc313836b0a16145407e810114120e42466c7b10f0223323d1c3ff119d15161ff8297064e1512017c257182600ba1d2c7a30749245e1308fb092270ecc313836b0a1614544cb839091b7146c46d433f867e10b419148db8dba444a397c51b0dba2964208415b94760ed4397402d805a056c80547e18efa1cac3f0402d82b6396c0ad802d2002000c00289f11a063cec2b389151f0d17164d88e6a87e710041fb415b8b8a14b40ad83f3208517161f985c51e151aae1b8881887e717140ad802d0d5624241f9852d0d7e35ec762840103fe20ec71343f3922614ac7cc90530ace0fcc46d84f692271afc75d8e1d0ace11ec2fd8d72921340e42968f0091bb07fc41d46ab8b8a056c016851d0a361154355852d0d7e35ec780840103fe389c23d863f0bf60fdc39c914d1e32157c3d3866f049e3c4c3e8866515821a6c78b46ab88aa147428d90391dd214ac82983f309ee10040ff847b17020fdc31f8739229a157c3d390570cde093c82886e50fa21994509913b15821a6c63246438006334222ac4550a4e283a2e2c15b005a17143218e8d0ef23f042ea90928c871aac2e2c8dd03f6171448484010c86245c23d883b12260fda48bc6430b8a23740fd8e4f0ace22bc0028e3c8c87237448484010c8614a42e281fb005a3edc742863f04ba429c893912b000a1d542b08f5d2282428488a84312149242632185290b8a00b47e990a30ace27c474b46438b8a056c0168e6b1f3228b481c45c591ba07ec2e286eb12721ffc4098909080201fc04083f707ea17342e5841d04761f7432182549213237449c8103005a1f744848529180e428c2af8005219a095c7b949098006056c4848d1291bb245c0ad8d6511ba00b46f585d51b5123766e785291c1522be3ee89ad0e4a24f2121c2430fb9225e88e88dc8bab159c44b44eb926e14a429290c486530664583425789d600ba0adc3290baa0cac0ad88af080a07fc17f87810efa1dfc37687570fbe1464040807f03e607c456085cd0aca08bc12b89310ced22be6fb8d6513320ff43fc4887a21225020adc5d50656056c194802d11a6249c14b85670f073c0429590a28bab056c194802d142e159c44384bb080a23d455c8317052d12ee4918d7a852f0ffc8e442919c42149c741415b865217540fd802d02b6424c2b388af112e041435c817506561e0c12e82f518f2000c69d8069103200c446884bb052e0a441c583e513a122be0ad8e8c8e8303d407b807a8bab37dc0adc10306520bd40168a1b03f60ffc3a0898d0b8214bc4578567000a281c2ea815a915f07ec0ac802d1d0a2e74001800518ea22bc49a8f5c8e8307ec194802d06561d0417f877f0c9614642b38f5c931b263441d859a94370ca46b28159005a286a516c56713e1286e6f5917b13e311ec4f6c519221a45044d9c3190fc5249e4938d7a93433b142958fd29263207c8fe800504410ca619486ab1f8123d647a8f0a910f24c450d4875a33a09ea2fcc40510e90ca64f883ff13420ca419582ff0efa1cac5d6847b000a000c2fc4329934227c444383291f96149c7628e4f0b0a244e002914113650ca61948a2f0a4e244a443c9f107fe24c450d8a1d102627b44434a1d9f96148c7e94a1b9e2a148c788413d827a099a4d0c02d1f6e000c00289a0942f42742938f00865307fc1ff89391026221c2e287810ffe44545d683f506521bac18085cb097e)) (q (ReplayFast.packedGroup 6 0x19bc08b41c1a23e087412789ad02e607dc0d6c1992206046a09ac25d04c23b3208bc1f70bd501b613089fc805f00b4017806d1bb903760008c9480db00bc016806d1cf101be0008cb080db00b4036802f1ff101b6017802d01ba0eec037840503fe41c40368fa904ba20ec197406d83fe101403688130dd62eb42c28081015e0cba06ec02f005a146c03781fb01ba41c41ff8115126a210439187550fce07cc099825d1e4d04567d4883b20c90376017802d01ba252c4098bad08f6419206ec02f005a41c2037c02f005a41c406e835100de3bd42958fa9210a0974197406f805a00bc83880dd06a20ffc28d82f500de14ac842841503fe070463580cf017a22dc1978115177103761ff802f005a037477a852b20ca3ea446e9084822307fc77c40dd805e00b4037852b20ca42140ff88fb038231aa037c02f005a3bd2031c74d0fa22b02017c02f1b7a00bc72d806f022e0ffc0318103005e0bd43bd85c104020374089841515da1e8c37687250ffa020403f913b238a30742e580c1017e08dc0e8845101421bc48f191990b6219ec0be89d30c760564107406f822e0ffc01781ad026a1e8c87e806f076627441d98393007604442988063020600bc28d82f50a5e2e4c80b901b0a2e0cb40cc80f9203901be09a811707fe00bc0d6803b21fa0e4c800847b14ca297c5d687ab0f4e17fc884835905fe0dd41938323086a022404a812f00de159c0d98f8680df316c03783c2852346fc5838051059506b60178f3b000204d60d68135022e00bc7c382c3200106b601789971a0504d608b802f1a0640045a58a65202d045e017900a8223147421c8b07045606b206ec06323f61c945764063805e36f40178e5b005e402c1ff806321fa1e8c1c980dd2002297c5178567202e3e1c1de81111a06000479d40dd805e14ac57686ed0f460ffc87e851b132e0ecc681901717d23e1c00081171e76316409f80bd0b86026c03e40639db200be0178d65005e03740fd806307fe2bb43d18a8b0dda1c943ab89390ffa1d04040807f0fce04340f981f104fe08bc0e882a1026a166c72785cb0b9a292435685b1235104d60998e3c81bb00bc17a806307fe2bb43d190fd0dda1d5c3fe80dd0b8207fc54e8c1d082a01fc0f985cb04760a8422881350522393c161c5670a890a4630c8215005e0b0c14883b31c9e2fa474a42c38ffa00bc5f88e990a3a10e43094135849e0a0428d815902e605c409a829504ce18ec32089e5058616744a84295a2fa1d8a09ac11502250376017891d1c4d018e746802f81ba018c017829503fa04d423d8a1707fa2eec41d87230eaa209c08581f10242361214ac02f026a0ff406e85850f4e442417f83270646018c87e84bb011214c42e082f51496000429789b51b2504d60318df6805f018c06e8351026a37dc532802f1b52095e2b38be4846b159c12e847b147a106c19283930b1e259c460402f82060bd47048b4b193a00040178d92826b249c031c0dd00c609742b3912301ba018c2b3825d15ca04d20d6ca0b0c2d04d646980dd00c6159c082c3ff21fa0e4c52f406381ba00b417a8135020607ec03185c1080a14bc14a85311f8217e442381ad0f021ffc37583010b9601fc1b9845104760ccc11a80a080c704d406e80631f820ffc87e8a8b148e00047964063826a07ec08180dd108e2bb408282571546018a12bc1fb0266000403187e71a76157c3908897216504d606e8135080a07fc47d82951f823c2c63c81c18a36061c509824f03e61d54375877f010221c4180413581ba268446983ff21fa29943c183bd0e5e000412b852b02223dca06ec1350cca0ff44458a9f0eae0374427815904ba449c6bd81c11c120374444884f8cca04d406e884f1af6285c6d4484f8cca222c4cb85c101ba146c17a8da9193a233c08b8001109e364a445c0dd1bd51996332815901ba37ac49381030a360bd44898e09111315843fb889b1b25199606e8da905ea03744938103134614c42978deb132e146c64e8b09000226a43138d93072638245868517160e066470680f91c1e0cb60d381af0cca0844111c223111104d66fb80dd81ba0974197813507fe2bb43d190fd0dda1d5c3fe81f303f60cb41d98be90f073c4c29590cc865f10140ff81f30eaa1d34375877f0fa244ec03f808105fe0c042e580c1089e0f445aa4135a1262a5446981fb0206037412e81590a360bd448981f30ea243d40008aad1232158485940dd81ba0ffc57686ed0e4a1d5c14a832f134228740fd8a8b0fce1d0489d8081021a07cc0998137026a02fc12cc17d04b22d5c8cd432f852a1e8c3fe8aed0dda24e4197832c852b1e8c3fe8aed0dda0ffc14a432f87fe43f41d9899715da24e428d872f00020cbc2958117109e3dca197caed12720ffc87e83b30a363c545a48eaf0a2e06bc0d38545065e1a72397ccd10a56351a196c3ff0f060a560ff8c1d0b9618fc03f808104ab08ec228825481bb3f0484982f51116170420281ff052a23d40818a0f035a17e408987810ffe1bac19383010b961d0489d807f01020c8c39783d1094e0de43568451117a024c3cd890d01ba1f1214ac32d166e07fc20285c1132e146c17a8f0b119e045c0678f650e5e31e405e88b715060a5259bc99713bb000469d488ba1260bd408288d30a62040c54a80010a5e040c4ee888b0aba018a4eec51b1eca) (q (ReplayFast.packedGroup 6 0x12ec47d4b2f8eae1b0c12e815f83ea07cc10a81f7025e04740cc817502bd23ee01788bd1eb912ee0b18b8307fe00bc2b1855f173212ec7bb8f710cca16c47b98c471c7a07fc47d44bb8abe21c41c983ff005e156c597847b175a1eac3d385ff22120d6417f8375064e0c8c25d8c0312d23202597cb2f112e3a525ccc1630ace2e3e01788bd1e592e2e45e8d849707364c6f5855f22f63824584cb09112d23161ba8c4682c715140b1482f88f609742c7882f228909ce57f8155038302244624163852e234c3ee872d0a32450401781631aca09cc6f88d8d223e07041308573214d058e28c914116ea09cc3ee87570d86040c0178d6b0ce6355c60b800103ee322408e811b02ea07140b18d6703320ef48cb4b75805e357c5578da296db35945578da896d3122c00b42738fc611ec1394b679d32297c8524b5783f620925aacf770aba3dc259bc3b310e128e612f90f114721dd2599c75715d92c3620b807e960f2c1c7e4855d1f852c1e2b28561217d2c065808fb30ac63f22580c5650ace426a39bc17b21de1cdc48d4a15942a3f5a572c5650ac24342556cfbf0aba3ee247cca6d11f23f5a548ca910ac6157c8684a91a14e15748504a6d8aca159c8534a4999aa22f46714a3f87fa449c3ab88cc944f3c546038969190528566078f1912d2321a0eac7550e7a09740ea4a0f84c23f5a430c55f0aba3a2a427c1fd12cd1cbe23c8a4921f919ce6a988bd1aa90a5e507919f064e46fc1c982910ce60a5c0178a150a4216f42dc8a2704c22184397815b109e07ec0f987550e9a1dfc89782ff0fce10140998343215d1cbe17a84150e5e28fc0fd89670f321e044fa82ff080a425a51fcde71bf627d40fe89670f3121866c78f69080a2182513c3271ed637fc86081fb080a1aec09983432161285650782910ce60a5c0178a15217209842ad8ae51bed285628f855b23063f043fb8f64941f19cc74649f783fa252a338c3fd0ce1256e0fd8aed0e4a1d5c3f3812103e1228e0fd83ff0c7d131623c827312b50a5e017919f064e19cc14b85210b7a16e474690b904c21312427c00119311cbe1698261041e1cbc4278fb31f8a11fc2028a26909f15944fb472f9bce36942b188a2898b37dc26290b4852f19cc8df82970e5e0ed44ee472f852e46fc1c98673109e3a342ad802f0e5d27de13088a3065e425a451c9f50f321b0c50a472f9bee3c2c85c909304c211fc4fa87950f321bfc88e86c30002455405b89f71a7631e405d872f1f81213e28f855b0ce60a5c01791831d1a1fdc7e04673a33e0c9c8df8393052e00bc50785210b7a16e4339815b109e29b44518a3f14b5228e0008d4a909f056c548884f11460ffc0ff8aed05fe1d5c3be81f30e561f7c5d6864718392a460008cbe8ce729b4548867314b618fc3d585ff155a27d40ff90a28ce7429c33990d495233a1474d8b011ac9283e14b802f0ab6147c5488793141d2b360008c9c95230a5c54891bf07262b32580c47917f12b362ad85450a3244446b28aad9c1e27d46f54a918a3e156c0179183141f283c2a28a4b8fee36a250ec673064e29da427c15b109d28563ab825f03ea048c0b349398a8a359213ac47d04e919ce1fe8a3f0b090cb616d850b05c609c43394297943a00bc5258291237e467c1c98327142a14842dc82971ed6363c1968f68852f0e4c54883b3052e24e41ff82ff0efa1cac52d8f769273366c2ae8d94852f0a5c49c8d9695232a4454f83ff05fe1df43958bad14b62a8e23d8f62953f366c2b18d8c95232a441ff8a5f1ec63d8454ac1ff0c7d2a466cd8d8d1b2e11f41af91790b0928567b2855b15220a5c50a4a918ab60a5c2ad8d9b1b1a11f48864a8d8ac2159470a4a158a3e156c01787931429292e1488e3c94930e4c5b44a1d805e16f4290855b2306283c50a8545142f0a447b24a159b26226c6d44a0f9aca151474649d188ba10424dac3b5237d1e963d2810893470ffc2ef49a1800233f20b6d1d702d925363ee86ed07fe25345c049678e4a1d5c5df485f8e4a1d5c086885f03e5257e0fd90eb14f604c410a842388461f9a4a5c8250fb924e61fe85de926b0ed419249319fba16ec7ec49279bde16ec6f9491d9b5a248c0008ca085fb0c84192832708360bf2444c62900b2155c0f58b6e8cc70ffc7dc866306020dc451d88888cc71df4000872b19e2198c5d6406d88fa01b248ccacd12d2308247ac57106dd2376580866e91a700bc45ec7ef057922ee2b591b491733ad42dc8eb2912f06cc2b78516904f16e4413488b84c207d2444c00119e118361da8b0b06420c941dd860d0ab621c46d591bf1b7e2e3c709487187fe43f2427c0011911211e2b89184904f18a42f4460d96160ed43068a3a86e71eac1b987b08b6316c43134813830e04723d1c57302e51e0e23f835c8ef702540964763966615b47b3467f8bd2179433f841083ab07540b342bd92ca2a440a18aa9025a046c0ee82bd11711cbe0348a088de30ef458a459b828a166a337cbf5028a2852332c5730ff519062b689308b3704ac0d9859a8c4f15bc4b4461989720e4230bc3bb0fde2d122fcc00115b5170e4b485b1830e22ea2d1c2070239166e08d811912be04b40958a8303ba064c15e8c13031514be2b885a285232c1c1658291237e138c54644bb812a1dda1ddc56d0c4d0dce87a875713ed0cb613084c4822f) (ReplayFast.packedGroup 6 0x36f41618f8680db16941c2802f052e01b40b190b7043a04d474690b303aa01b41c281630abe277449190928b4b0e140368163169627721c2c679026a16940fd802f052e01b40b18f65216e20943ee87ff070a279485a8405038242b233cc06d02c62f9c44b8f648b4b01b4785806d11a63d920eaca110b4a07520b1c06d02c63f0230bc46922a9058e0b1806d0e4e19e42b0861721651c9e0b1813500da1ca433c855b0ace15845838f0d1d1e1fec12e87268e53058c03687290ace2f9c1dd90928e5301b433cc7f71d19058e03681631ec9185e2b3855b020601b417a8913212515160fd861682c701b40b18fc0880b10145604163826a058c0fd88250a89185e12e86788a8b01b47468be7136242cc3ee83bb0ace424a0b1c06d0a8a058c755806d1e5601b40178641155e1d8c2b38f5a82c71514036861711a6058c7604727865e42ea30bc54500da185c4698ec115663bf22a2c06d1c76234c71141d584c242d44f290b882c726c478641359bee01b609a806d03aa0a5c0b181fb0a8a2ccc60b454583f62bb4438896710be0e4c2ad8b66877b0ffc17a85c103fe2a7420a81130eaa27343759141012202045d680ad1219058e09a806d03aa058c14b8727043a00bc576875722722a7400083bd04c215144918b4b1e02299478d89e51e3d151666c89e519a90ef62a2802f077a38ac71489e50aba38ba393ce2d10e200041c98cd712462d2c7838a5f1e3904d603681d502c60a5c4ad802f1e2e087439385210e522bb43ab8b9122722a7476485bb02691ca670d83bd143638a21dec871077a2b82393c55b0a8915e62bc9139049e05c40b981750332042439381248af31d3c3a68729225e1e9409242fd8ace157c6d5406d8e8207542bc8a311aca23bc49c88cd000220bc03682fd1bda248c64f42fd96960bf464b482f92720004017852102b2249c491882f123924e62ba8dea91df00bc5328be50c1a156c466800111de2d2c70889e51c2923be650882f93ca3292306c56317c915e63a081d50af208746b2882f13c2183449c8a3f1b46056c4774a3f8ac21fda306cded0c1a2d324f0cd65005e0bf449c85211b4609743ba8a3f124d20be10e8d65105e36a249cc55b149515e60ea82971b5e35ac3fb8b6d0ace37c20eac9e10af2075414b8a6303f621c4576839312ce217c2ad856f0ae63d747b889391eea1e5c7bb4a638af2058c7574a4788f6157c5c049e58b76460a4f0c5791b2527462f585e50dba2742466c3fd03fa259c466457983aa058c14b8a4707fe2a2c2bc89e514c6098423e8a5b0f561ec4506875703ea08543bb89e11e2627ee2ae89fa93c32a2c4f08f1c94c72a2c78c49e58af22a2c0b18e2f1626225c71489e18aba15122bcc163052e00bc17a8573230616ec20a811315160ffc5a48f150a2e225c0ff81a71e2621c45b789c50a8a27842bc89e4948f07546b28b091462291c53148a7885e229a531ce0f00da3822523c74114c600bc8c185bb1c1528c614b8e0c8e83058c6bd42fba23a158489b425987fe3a8475885611702268c23d8ea883ab1d0452383ff02c62a340ea82591d5d07565468a3106a22a2c17d81d51d8907060a681c115fd0756017825d065e07542ad85610aca148478f85bb1e350bee1ff877f22822eb452d83f508d2106c191832705f60dc41b685711e312a365468e3f0a8a15847184a8d9516389a518ca8d14622dac0fd887115da0e4c3ab81f304ba3ca47978a5f8abe297a518ca8b159a3afc5188ec6959b2a2c11a8a1b1e052a365468e39146238fa546ca8b1c522a2c5188e208e83291c59b8a4707fe058c5468acd16d609660fd8aed0dda1c943ab913b0e82020403f87e7021a07cc0f880bf045e074412e825896d73a841618ea8959b2a345458ec5151608d47804a8d951a38e42a285671c612a365458e210586386a523ca471aca364c0b18da905fa00bc44d855b0ac22a342908d7d0b76298c70842fd8ada0ecc5d5836b08d20dc417e4a6387fa216c4664a479bd636a46c982351ac928560008cee8d671ec435948cfa31e455225dc3ff09760daa465c3ff076a28ec25dc36f06e211a425d46639ee23cb471e86418ac22aba0d6c5612265058e17a829702c6190401786630aea06b44678a1507fe232c37688bd16aa2dac71e866512d2291c5318c46942b00bc0b18641052e06b445e8d92835b248c2ba802f159a232c3968757142a087489c8c17049e07dc0d6846c942b00046a448cf8a8a234c6c946638aea233a320c163142a156c0ad8351052e19045c1887115da0ecc3ab8b8b0cc600042ae8cf519ee08743fd8a9d19e52e2e3ab8561000232e45c88d4c970719040b18a1516db156c0ad8acc8c83058c50a83510c8221c41d98b8f0ab615942b088d31c7e3dec12e87fb065e3de2320c02f171628540b185611b2619047044a47917a3dca50ac5451429289e2b887fa942b00bc5b648cb87fe1ec43c088cb17590bce1798fb691f7305c89c81f7049e04744b58173030a2f6225dd1591759058e0b1855b052e12ec47d8aed0eae28548528e85043a44e454e826121461fec8534a1595da1d5c43883930ab6040c01785630ace157c0008a47170611ec5d687ab0bfe0d641ba8a150cca289c0ff8c171733302c4b48c8497073a545a58cb6948f291c43848fb9bd612ec0b1855f22f638245a58acc8977)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a94287c50f042112c60f585b288330ff40fe817f92ce147a05fc17f096202fc20c8dc507fe18f42ad85610ace408480484bb0772000c6844419896202fc017864d0ce216042b38419117a3c2220cc4b104ba16042b380bf02fe1934338855b0ac2106419783ff005e12ec33e83b90e4e2cbc35947278006336233ed0d91e3e0e9c86d842507ea1ec43ab90ed03e510660178b111b0638546f9866f165e381c3c084188b031604338c64d096205fc05f802f0ce219f42ad85610ace1c9c0028f628e4f05fc05f84bb000a3dec1dc800319c919f60028aaf1d6d19c60028d9a8c9b12c412e817f0c9a0ffc0fd81f30eaa1dfc8a08a608833000c46b84191949160644d84b08a7b160429e45e5800a3dda2e9c0011a5512c62f2855b017e174c7c7802f0fba12c47988db116ae22f476645e5817e174c0bf8db107fe12c479885e51f7e1f8417f8003065633dc5238fcf029a29a47ee45e5817e174c6d8817f097617947ee83b9000633da2f2c0bf0ba636c443c89a28bb70ff442d851e8ba7176c0bf80bf0ba6156c2ba864d0bca1f745ab89f111a63c22326c0bf1c1d174e2e981c9017e000c33e88851a9d174e05f85190fba27c436b80030e4a19340d880e10e4e24bc0b782710572174c0ba850f00a601740118143017a360a326cd37134632922f2c0bf2039176e05f84b11eed174e01785d313463c245f0896918ed174e6c18b1112d230ca28fc7810f62176a258c00502fd0d5e4a681f283ab259c3d8417f817e041484440bf817e05fc2b2847d03aa36f214dc56d074d05fe1ab80bf02fe0a6c2ad85630aba12c405f817f0392000c33e8d04853702fc23e829b03aa367214dc0bf02fe11f401789a5175a0fdc540829b084a370c4f883a70aea36da258cd9d1f023e2425d83b90006339a1abc0bf02fe0aee0028f3a817f02fc3c980bf04c205fc23e85e50aba19c45d687b10eae000c0fa821505763f444b18cee857700bc05f85e50ab615740bf867107fe11f45d687a722120bfc19582610f621d5c0fa8215000618fc0ff8799074e0c041e883710f561bf48aa81f70e56158c326810505ea07242e984bb06da13541ab848d092a141425784b10876147c21282ba8ce317942ae864d017e00bc33888bd1ae119c60e48e088bcb217c2f280bf02fe00bc338479f884a2672338c26108fa1ebc3cf872f1b5d179642f847d22c602fc2f2817e8c9b02fc0bf802f114619c4326855b0aca15743d283a7105e36bc6d584250d2208540018963191d20be01780bf0c9a156c45186710aca15743d283a702fe11f40e48e13084a0fe434887a7042a44bc0018c9f036204a48ec816e8f4b36b40e48e108f33047c38d8a188c9b02fc44d817f017e11f413087af0ce2228c01785e50f3219346d7479982fe02fc45186710bca11f413087af005e1e623cfc47d04c21ebc3cccb81226e28441fd8117000608542dc8a7b194517961308dad1422000c10a8a7b194102fe3cf85c10f4a1e642b285e5105e0ffc05f482f8aca00bc5578d6e8bcb1594451847d04c217923ccc7a502fe098423e882f10c2156c2b1855d1b262eb43d586fd00064554796802f1eba3dc425d83b90f3121863d2879f04c211f42f2885f87fe281a2f2c02f0bc920be3d2817f0f3e098423e802f114636142f2855b0ac615746c68d9500063234402c1b918220ee4497913d04e117963d7872f1b31147e402851f0aea17948528629213920164028b991e2d20162dc876b13a242723cfc79f07fa18fc0ff8d930f4b00140bf479f82fe00147b94799923233023a3c74701991e4e2b2889a8e5f16e43978b808c9b16e43268b8082ff05fc3b1c1051bb907262b781c88e8316e48b9472f87f61ca689b8117a23a206c08b81f28c9b0fec89b87dd1036209408bc1170c9907263bb8865036607240b94579826615e233ec1b1125e19f2393c0e1036224bc0b7827102ea2a1c287467d81c229ec0e4c2b504e105fe23e8105175a1cac0bf91370aca3ea20bfc47d175a1cac082867d020a072423e8bad0f561bf401785b11ff205fc635467d91da44da0e4cff911463bd20bfc26122a901f6402807c818315b42d940bf88fa296c13187ab172a1bf487a9155016e05a40b280c1017e072433e874302fd19162b28a0686af12ac1ab463d8fa62ae48848a5c8c6718cc83685671f6118ce2b285631f45189e23e847b20d9181e212839b14dd174e84f88eb1a61169623e906c86af181c20842bb94fa239489b80bd06f21e7c41486770c7a191453f82bb144909d62128a810ac626920b1c8610ac63a7209ac3ff0f621e043ee8bad06ae0c02082c13500da00bc72d8dbd020a16940b19001202e09d44f2901d0aba268a13ac06d026a09d480d8e5b1b7a169480089231a060ffc01782f5203210540008f3b0382088c45e90130c663b64089889c8b4b0ffc01785d3203227942d2901c8ba711ec5d687a7221244bc37283ff172600bc50e83010abe0dc41ba901718b2189c2e98ed8820b36f472d855b0aea041480046798abe158c8104275826a01b4017853f203a36f48df919f07fe396c1c9832714b609d43d590190bfe16e44fa8793200116962b1872e870b137434f42c388f61ec43cc8a78852f000467341d5934a2eb209ac06d026a36f480b8a1b1f0d04d6036813482c72e4c1dd9000826b36f443883b32002) (ReplayFast.packedGroup 6 0xbc4238fae84b30af41ff80830ae221043aa8105005e09647aa821d153a27948424259810615c4082802f230a421a08ac25905f2045415e83ff077a106431e846b8ace3c0220cc2f9022a3b121dec25905f2045415e83ff020a3af43fc8ef08667159c3fb4259805e020c2b8918506660be408a82bd07fe12ec42082590a1e3b2c0018be919ae0ee478e4259857a0ffc041857110821d5425d8259023e0ccc17c8115005e0ef412e8be903e607fc20c84250006200c1fa83710f560db437e846922aa15e41dc88bb14910ef6041857104b20be408a82bd1d862d6476485590779096619980830ae20be408a82bd07fe00bc235850f000a09640248eb488d70af41ff80830ae221043aa833305f204541bc825d000a07cc5f48ead03fe3ac45bc8eb286f300147504357884a3b2a199c2f9022a041475e825d010615c415e83ff005e21043aa8be903e63bdc0ff88bb1df1045608a8333057a0ffc041835706f2109423887e114b90de615e81fb06f20ffc2354471805e156c8c290a486af07ec3ee875706ad11ae1fa8a4f0f4e0c9c3728670822b0af40fd833307fe041408a437987fe1c8c39086eb228244740408bfb17590cce15e81fb07fe020c2b888410a3e1c8c3aa86ed03e6020405786b285f30be415e83ff06f211c4235850f00060ccc24b8a471692334427a8f12892f3bfc4758cca86670be41bc83331d5d11c617c83790666020c2b982bd07fe11ac212800310060fd41b887ab06da1bf42348eaf08e2125a2bcccd311e230fa24bccd111e230f2238d15519a2093c070446b810615cc17c8379005e10621bcc0830ae60af41ff81fb092e259c040807f0f621e0452e8a8485f3041417c8ef5010615cc15e83ff020a07ec4b387b10f022eb41fa830105fe11c4235847b07a211045da8bb10f8a1e6c24b913b06f1125e37486eb0e4210763aa8bd48833461478b4333800a020c2b982bd020a0ccc23d8bad0f4e1ec4897875717aa3bd2199c2f9010615cc15e83ff020a2ed45d88ef103f6259c3d88781175a0fd418082ff08e211ac1e884410ee21f243db85ed085615e419942f9810615cc15e810502fe3bd215ec76301060af42b88deb0ab627c215ec76305f2161418b82bd083a125c00185d901060bf42b38d85191e29a43fd81450831125e20e83170b0a0be43b180830c7600bc6c688dd1bd2143c1fe89270a4110763b18585084a10743f187b1057a0c5c041802f13e20bf42b38d851ae222ec42d8dac883b0c5c3b18585084a0be435d42bd862e1d8c2c282f9057a19f4001841d0abe181a20ec083005e125c4f2841d07fa143c7004497892e364a33ec083005e363446e8de90a1e0ff433e42bd862e1d8c2c2842505f2020c377847b0fc627c43d487a721f6442415e8845105e06cc3d1812f049e2dda417c82f1b2121162af8e03105f0cac46b8355011d107620e8d9719421e263ec84f4857b1d8c2c282f9062e1bbc00189f10abe020c01789e50f120af46bd47899b2e38445b18ca08ddf109435dcd8d1aee020c31d802f0a42249c1fe885b0f1119f64f28dee8bb31d8c4f88b748b03157c4f842f981060be43fd85d88a1f0cac2128a4e883b1094701867d1c2110662128dad0cfa369a17cc3170ec60be42c0850f010600bc6b88d6f04ba10648da8d7e883310941fe91d507ea15843d88d7d0eae07d410a8963143d0be6041802f236a16042878763010600bc35d86ef062e107420c83fd105e01247028d99165e0cac3d8878105f20fda417c02f083a46143208e128ddf00bc8c280051b322c3c33746bb805e46146c0467d87fa0fd444387a68c9b06c40a181c9025208f408d45818ec600146c9850f1af600bc2c085d98ec616140028d930a1e35ec2128e0b07fa0fd43d384972212250470042f988d2176417c450f810600bc28791b51c15143e326850f04ba36a22c2c083005e1612326c083005e27943b18005050e020c6cb800319421f640d880e121d605bc135814910a5052e3ec81b101c243ac0b7826b0296214a2c2d1851c19143e1fe8845224d10768c28dae8833461470b4317800a1d8a15ec0830ae607f40ea8584850f020c2b88418839325943f7814315520604287413b8ac2420a09bc26b042102fe01791848107020c2ad8105017e0724740882f1ad9020e05f81c9005e020c717864d1c862cf415e40838c9a02fc0e48e631ada07ec0828e8107fe18f433e841d062e020c17f86bb0f0204dc37687250eae01fc040810d03e607c4050828705420574377876104cd020e0fd831705fe020c35d87810dda1c943ab896700fe020408681f303e208bc14381d1054205745c4813a8cfb02fc0e48d6d1cc60ffc1fa87a70dca44bc33e464d817e072408280051d0108a6420864a8393072405f8e5a839308a40e4855b0c9a20be1ff863c8f4b386c58b8e4d0cde38c20e4c7a50392097c2b2864d017e00bc3ee87af0d861d5c0f981f703f6438471047af87fe1db23d2c64d039215944d1479983ee2ff20e4c1c90c9a0ffc05f876d1d09072611481c9017e193425d89a30aba39441dc80031955072632684bb017e268c2ae8e95077207240028727800632a2359cbad0f4e19f688482ff064e19c2114c0bf020a39e20bfc3ff03f605fa0ddc229037604ba338c1fb0fce01fc098809b0029193605f8d648b031fbc0a18965027e)) (q (ReplayFast.packedGroup 6 0x12661a984990f8a1ef4241464186a6120a30ec3f10901185e23d80b48bbf07840b745db8302053e0a781188bb31b4c373459b847a22022c2c25d0ea6246a2bcc40103fe2c3454e42898802205489d417d880247ec8e2913b010217340e8828902fa1d0c33b455988022a52255c4ab09ae09ba287cbfb07ed09fe2b9866c836f06dc13f4497892e13d627a847b08fa40fa27ad04b08fe40d224bce731cd211e473344718aea280a20cc4191ed638ec23f8f5a8833106423e84791c7110665518e42880f15d40b743a987520b4a1ded1ad09190ea624684ad21b90d3e3a58838868712ac22984d304dd0cae480838105ba0dba18bc13110fd0c06187830d08a6258217fc383061906867cd81a11e490be61fe8ab6822b148c08a42f38aca459a15eca8905e5058e1a88162827323cc09c424185ce090215dc5650eb105a62b2816885070f3414142958ace419213fc1ab042107ae0f58a3684b31f6444142278b8e1bda112c37518e506ee2b088ad0d86246a082c1b10fb2089408241678686155a0afc5671479052e2b88b58828b15cc0a541378eae222a09ac25d23e1045658a83431111041687581b10376227a05fc56502cd020e08a8e5b02be0454082808307fe02fc2878e92817f045409b8e98810704540af8137020a02fc041802f1abe358c6b584250a1e08a41fe8d67117635a2082c10504b20ffc298813702be02fc08a8083005e0bd40a28b7904fe04d40028757044e2d5c2cd8e2b1c5a2a74212821515721ddc2b387a484ff3a2421283f50f62001471c8b570b3638820a2c25907fe04dc0af80bf022a020c017827f026a001415d8b57028a04dc0af81151c5a0a5471442bb826e057c08a8e3f1c820a56212822884ff3a1c744842515720fd42b087a70f62392c8978757000a2f5471c81451c41096608a8d648453157c1cd851915721e1c58d82f713e504de0178083230a041608a815f1aca0ffc2ad863c817f041408a81371caa35641ff80830ae202fc7308425149e0c9c1958e59000a2144719415d8ae2051209bc137010615c4017811502ba057c11383ff0452143c0a28e92845315c48c28e98844f045471e800502bf041408a8e7882bb0454713815d026e0ffc041857103f6147c392875702bd057601780830ae205748c2813707fe045431d82270452386c716842507ea1e9c3d886e50fa21d5c4f28e2b03fe290c2e5808100fe07cc10b821b0c3a09fc14a82668453020c2b8813707fe08a2113c137010615c408a81051c3e05fc724415d844e04dc1ff80830ae2045470c81fb0a3e05fc3928757021a07cc718815d0bbd089e002813707fe020c2b88115020a387c0fd851f02fe1c943ab8e4902bf04340f9815d134504de08a802f026e0c5c3394137810615c408a802f062e35542ed85210b7635a208ac137044e057c08a825907fe28b46db4259822a089c0af87f92001089e0af813704b20ffc0418571022a21041d484ba84271584109415f822a057c15d81051efe089c0af81151b3a0ffc0828f7f1f021f8418082ff000627c41ba83270656208462488df1f090aee09b811505760ffc5c99001000a000c79d8d03148e13d480b42bb822a2bd46db80051b0e27c42af8dbf000613d4648415f822a04dc0af8f86844f0014791415f82be09641ff802f010615c48c281152036143c809415f82be020c2b8811516e6000c5c98d03036243ac113889e84b304546de415f822a0aea09bc1051ff204560178115117a057c09b8259057a00147ae42bd822a0af4017847b0ace0be212cc15f010609642b9834e84b3020c017918502be0d3c0af8137022a0af401785c304b210940028803118a3d72197c5730b85057e08a802f02be0cbc2ad8aae865f057c12e8137022a0af40418105005e2abc2b3832f0ff641a21b9c5670ac2419a17cc3731759057e041810502be15cc7d4415f820a3d547d4802f020a045409b82bd0106057c0249087000241945de8d23026a1d5c47d415f826e0af41ff810520ca291c8414137822a0af41ff82f9026e097401780830ae2057a09bc02f01060af408a857105f205148c2813707fe0ef47ea850f1f950ef60178083057a04542b882f9028a04dc1ff85c3077a1094287800310060fd463f8d4106e21eac070836d0dfa093c30b43bd805e0454041857105f2461409b80030c9a35220a2c66f028a2dcc171811b0ff6083217cc2f9057a09740ac8137010615c408a83ff005e2104002875503e607dc08d81551eda198c28780491ee90be617c8137069f001479642f9857a020c2b8802f022a170c067813707fe041417a82f9077a0cac17f877d000a1cac5d6846906da30146238391080e02f4282834f11b10be615e80830ae200bc08a85c3026e0ffc8c282f9084a00141fa87a70dca311c3cc913a877b04dc0028f6c85f304dc12cc0051ee904de09b82bd04ba09640418571022a0ffc017815f90821cf43aa815e826f00bc041857104b2461408a82bd07fe0414843813716f619bc7d388410ffa0be41de8fac85f3020c2b887fb022904de082802f05f200bc082907b027e020c2b89185210e0ffc42087fd026e42141dec1ff080904de5528bbd140609a409b42f9977a19ba12cc0830ae20af41ff810510821d5412c82f91f522e447aa42f984b2020c08a8105005e0be432090870092420a17cc083020a) (q (ReplayFast.packedGroup 6 0x3dc22886ca88df181422b84dd08dd0f6e1ed85f48d673bd47d4817b18d51ac622383fb064e0bd4198802d061d1a2e1ee91a688df11bc358467d851a0adc0ae46718ada19a61c1827682e703a40288173125e09c217cc2f91f2a10046cf45a98b523e72330c73d0e0202da183c66103f60c1a330cdbd03fa382a311c17b188d0bee17d81f28a7315dc34b42cf89820f2424c4233887a03dc119807300ea25fc4bd8981097e117435784f91306476c11d80a0846710f407b8539097e08cc27c86af059e262c057870684671c3c8ed862123d208cc4b94539887a13f407b898912fe263c4cd82330d5e1c1c8f480ab0dea476c29c86c90aaa03bc4ca803b009a212c2fac1db00c909be016852082930cec3348afb09b609ba0a3c147029205721a2c3dd068a0c321c3c4db061a0f74180426f8a4a0c341c3826e8bbf11e488645b5800a166e0008cea836f15c40ad4017802e06da180c017060114ee00b867088e3005c23844ab802e12aa1a1c017068514be00b859a8657005c1954517802e225a28ac0170c450ebe00b83ae8a23005c46d450b802e14ba284c0170d150eee00b83ba8a07005c73e4423802e44b20c5c01703150e8e00b8bd88713005c4804337802e14ea196c017113d0c6e00b885285db005c1c442eb802e2642174c01713750b9600b833685c7005c4d442dd802e142216dc0170a2d09de00b89ae8043005c010426f802e0baa136c01705c9084600b82dc841b005c13b420b802e22a20c7c01704dd057600b8210824f01c442c85de820f157c5534101873627d207fc17b0d7a43ba07ec70122a903ee0fe887e815b0e8403bc55f0fd100d61b891f2802f005c5c9401b83f6108a00bc017003600b4377832c802f01dc00d83130a22140c07d850b01fe10ec3ac8099042a00b42098035072602b4041801718322ebc212830f064e0c6c3c2911d0e5607d433e86f6802f02b4285851108260cb428180fd03ea2a741278af9002e465418840fd8626140c08080fb05c6145416d87550e9a450489786f708d2005c13685730faa0f140d99183025605bc32e813102ea16840838bf50b6902b617182e9041a142c2888413020203ec5f78b0303fe1d0c3ea820a806b006c07d810100aa082c00d83130eb203f407f80fb0a22140c21d8099065a00b410a8077010602b40ae857106d60dbc29084690cc21bdc01a87b10eae07c42fa818f10fa1d8c12e8b35153a2bba056c01b062603fc07d85110a0610ec04c80830eb2040402a850b00ee104c196802d042a1acc2459183002e197412784a503ea1d3c3aa90fb22821bdc056830f064e1d2c0938b3908f62f72093c313011e44541d18ac881fb006c1898759020203fc07d85110a0610ec04c8077065a00b410a82e305b603f400b824f04da07d42b991710eaa1d343ab9141225e1fbc0078131024e05bc29081750cba129417681070e97306459a8bdb084a1f8a083c10715e244545a942ed979a2b1c5f5420b80062b6a07ec01b062603fc07d85110a0610ec04c832d042a1d6403b850b08d2122c2b8836b041600d412787a3024e2cc201ac10101fa0b8c0fa82ed0eaa1b1c4689141006a1bdc5d1420b8a220c4c080851501fe082c281850b091611a408080fd0d8e1fbc176874b0dee1ec43ab81f10ec6097459a81ff15dd1d8e4eb8b408e972ca412e8b7e85db0ba417182ed05b607d43aa870122821bdc5948abd22aa2c0a37bc3f907ee109460c8401161d01de03b832d003600b437b874a8eb3144428182e901f60b6c07f843b045a026237bc14b0ded1d2e288801b0626040428a80ff04151bde4f286b280372f9c00d8083065a1bdc5d445f595f207ec5a140ad963a11ec5d040778dee0cb200dcbe700362bf408080ff0106017c57c401b85c60ba4106850b0a22104c5f38503020203ec07f80ad16422cd40ff8401109a243403b801b162617d42458017049e07cc3a6912f021604c400745f5820203fc143805f1639006e080884d01fa22dc28a850b01fe282455a801b003a25ec4ec805f14e501de3598b0b00ed02b6285851108262f9c08080fb01fa0b8c16d80ff015a07ec0ff8b4f178a17d40398079017a218c56280ab141209b443745f583fe07ec5a7850b0a22104c08080fb01fa0b8c17682db0bea20fc446874b08d211ec00b8bdb04da2c2c8b88ae70766010445887ef038d1d2e07e80fb111a040441f85030a16239c2458b0b007a2b9a2fac50b0a22104c1ff8baf067a17d2056c2e305d2083428585110826040407f80ad07fe10045d7805f178902b607d80fd116e243405680ab22991d0e59480fd05c60b6c07f8b7f04da097443589d300ea22d237bc5290eb627942b886b2865b140c19646ef8a7e211c35946b786e22ac21d1c3a317661adc5e043a3873a0e8c5eb46b38a060b8c28582db0d651aee2b08b2a8d6f0e6c1d08ad48d6709b45b4418f85c60bb4483403582ea0dc428a850b05ea063c5398083006a2d122fcc21d1409063e0c782ed05c6064a0c7c18f0d66020c2fc8b648d670bd4609810101f61acc1dc80548d67040407d82ed05b62e1a0c7c7ef05c60bb40c7467d88d2093c00b4035820203fc01a46738966104a2abc5250aad19c622984b504dd184e30986a08cdf12dc35b466d88222df420945a58cc639d42d290608cc7193483c847f1ced193623d84791d01) (ReplayFast.packedGroup 6 0x10c35e897923be082c26d898512fa1aa42208770807f0f644b988a107aa13f425e84fb01ea1c1438780b1105a1eec12d88fd008625e410584db130a25f4354844109f1003613c8299053a0a4c4b9829f114200340508849043e063c1ea80e3019600744bb803f097a0b84069898509ca082c47e8979054a03941e787170d920f6c02089810b5a25b2069c27905320a741498973053e228407a800d0142212410f818f07aa038c065801d12ee00fc25e86a901a6136426a838911fa25e44be8a9b079a0f3c38b91df13061dc4364843f088a0f6c4bd88671302175c2a5849281a709e414c829d052625cc14f88a1001a0284424821f031e0f5407180cb003a25dc01f8019097a25fc32480d309060d443c640d3853a0a4c14c8973054e0b843e0878f10aa20dc1ed8697058e260201fc019031e034c47e84e3007e25e2069c18f097a0a9402189790422082c26a897d130a25fc32480d30902120c1f88351071a25ea071c9731142063c1ea84bd0e0a20b48ef87bb0162096c07188fc84b712f426c84e509c625fc4c28979054e1b3a058c7050f76477c416870f12e622841ea84bd01ea02c44be80a311fa136427284e312fe26144bc86a9054e192434a83cf0902107c27c421f85320a740508849001a0a7c450829312e609e417082d5087a118423184ef1306219c11d821f0076261c8f48019003a1bd44bb86c907b626048d783490721087e0e6870680a323f44b6805112f1028614f829d05322284149897304f20b540048867014210f423084ef130608ec35687070156073447e804b001625b44a382a30396096a050c299053a0024433800d053e2284149827905c2063c05088430076002c4a382370822087c039441192e622841ea870701921114382897d23be02c21eac0ab015e23f426c897e843f0a7414c800b128e002410f886687a71eec240421f846e00340c784bd053a0a64170841123620c0c3c885c10bae25dc8d7898313021ab429a845107a603dc10f40a1801a063c14c829d0012219c00c800b00d2251c11b829d053209e414f88a1052625cc16a81cd01961c1438491df0de60f5447e84df12fa111405043d5897a0a74149829912e6038e15280e2816312f44b984df09a623f405880a3854a0392006c29f053a0a64450829312e609e425c84b5095e25dc4bf80af071e1c2438586f30d92003400488a112f6219c00580a3128d00364508977001a25cc4bf80af0072212400e8c2a801b01cc0068009128e212400e83d503ae019a1c7c0cb019200740398009109101e6129829d053217dc1e68979052625cc152829f114202ac07a82790e261c648b48837019603243b1838f12ea13bc0c784b9096a25dc4bd801d00f22122277c45b08c601ca1c7c27904a60a74149829912e60a7c45080ab0e2645a406580190d9a17dc1e689790d5a03d4170844d09f20f641e883d7109225dc4c08071097216cc1dc838e84a70a7414c85f7079a25e41498973054a0a7c45080ab092a13bc251849d12f625fc26a818f08be219c11d825301c517de14e8293053225cc152829f114202ac16a84ff0a1a17dc253849d12ee25fc13683e907ce0f744ba8849130225e4299804301ca1c5c4a48a750aee15f44c286550d4517de1e3829d05260a644b9829f114202ac35680f508561af48ef8771089a25d41f2874312ed10ae35680f512f611243be43cd853a0a4c14c8973054a0a7c45080ab0d5a03d413c83cd12fa17dc215870522d220b48ef87bb01ca010c42486ef12f6112410187c510ce0f2c00489748ddf0a74149829912e60a9414f88a101560d0c29d897f09ba2614367c6490d2e0e8424145f785320a741e6897d053e2284251878508a625ea215c299053a0a4c4b982a5053e228405586ad01ea09e4064842b12f6112435e80790bee2122215c299053a0f344be829312e60a9414f88a1015609e425a84530eb10f3614e8293053225cc152829f114202ac35680f504f20b8422180e30e26477c36691690856032c2aa8771003225d41e683c9130225dc37784b90d9d10ae14c829d053e2284149897301560a9407187150f72110c16a84a3093a25ec4bf878509fa116c4ba8315085617bc2f889850caa1a823c2c29d05320a7c450849d12fe12540c7829d05260a644b982a5053e228405584d309ae25f44c285f10f0a1a6441b871901c51e1614e829905c215dc2be85b313011df63b891df0d791d8e25e84e109aa136c4c2897f12fa19242f886948eb3038c389916923be1ab407a80cb08221d643b8844d08a225d4433830312ee002400e88488eb30f2c1e48975060625da3a5c5d70c691d0e14e8293053225cc15280e30e2645a48ef850d078e141c14f88a101ea09e425380cb003a21241f783ed130225d43578771089a1ac64c185d70825073605580af11fa25fc26c80ee80f309e438991690196006438a878b0d9a0a7414c807907f601cc0048975088e1bdc27c86af13020fbc0e684b90d620e4237bc29d05320b841e383d107ae25dc4c086ef897230545a883908d7b25cc15280ab01c518161e887c522d2032c00c801d00e221220e6c07300f225dc8ef8009061625d41e882f7088e2c7c3b8407380e6219c03a897a80e701e40398868808301040e68064845f08bc05045f781e60f3c02184cf0dbd0936232824d0c6917d62fb869481ef)))) (q (q (ReplayFast.packedGroup 6 0xa9c2bb853112ea26041eb80f51306154c11d851b228e16840ed8849009e073410140e5887a15dc14e829912ea26041eb829f114203d4149897305aa119422c898312fa01c44c282a7099217c48dd40d3814214c414e829912fe034c071c577053a0a640068975007e26041eb802700ea0a7c450829312e609e4170818f097212d44bb897b05ee111c02689850b3a25b414287670fe9034e14e8293053225cc14f88a112fe02bc0068975007e26041eb802700ea03d413c82d50a0a10f4051897b019a119422c855312fa148c1f884bf0d0e1dc431d83d2819b25ec4b988a112fe02bc4ba898107ae219c119897d08ae080c4c140a3853a0a640068975007e26041eb8027053e2284149827905aa14ec05140a18aee14c414e8299001a25d401f898107ae009c03a829f11420a4c4b9827905aa25e4050897f00ca12d429d818f014725f422f823310cd0286257818f095e01c42cf851b0ad6154c318868680e312bc32a86a100b21a1a032c97b088e0f5c07a84c10d9613e43fa870f132629d431089471092001c039403f804e01d414e8299001a25d414f88a101ea0a4c4b982e105aa00fc4c1844d00ca2614050858b0b2225e41e58071235e14c4051897d016225fc260842b09f223f43878621011a01ca058c4af0caa1a843b5868681470f2c18a84c7154101e6819825f1f2101c614e8299001a25d40328985004e028401f898300ea0b8425a853b031e25f422f8867047646bc25a829f053a0a6445080f5052625cc13c858b0b261644436896d12f21a1c15185550ca224a429081cb0a86251a032c29d053200fc4c18027052625cc17082a700e2063c8d785b30a6215dc032853b08be25f443384c90be245b4582827a80cb0b8414e829900ca25dc2d98577235e14c40138071031e0a4c4b982a7001a25d401f8983089a01d414f88a101ea01e44be8467099217c48dd916d07b220cc424919d0c4a08e4003894680f30a7414c897b052625cc14f88a104f21164433807300f217cc4b8809711fa02ac1014079854e09ec4038809105a45a434c8621019a25e44bf80190d1501960138071031e019414e8299007e260c0068975053e2284170837100f2134426488fd12fa14ec22c897b00e60bdc04b89710be6374c1848525235d01e614e8299001a25d41e88027052625cc153803f1306113403a829f114203d43b8882d014215dc8b685f10be625f44b8853b0856025c47e404d87a203d40578649059e130c302897909f200ec38786cd0146032c47e801d009a2122038c29d05260a644b982a7001a25d401f8983089a009c03a829f114203d417084b9095e25dc2d9897f07a215dc32484c315b1019614e8299001a25d401f8983089a009c14f88a101ea0a4c4b985ef00ca063c25c84b5095e01e2032c68d007e009c14c8065014201c429188270b7214ec30740a185c216ca038c5310a0a17bc14e8293053225cc153868d130615dc343863b23461a4c22c883310ea219a01fc2e1235e0b84021802700ea0a7414c800d12ea15344a3803f130a028429085b30aee16342b58979016201c43428631031d02c6266829d05260a644b982a7004e0a7c45085ef0c5e18a434c818f10f620c425c897f0f7a25dc05786490c81028614e8299004e00fc4c2854d128e01d40068975053e228407a829312e6173c03885ef0c5e180c0c7897d097212d4257844100f325dc4bd897f07a2161a038c29d05320a7c45080f505be09e45748635049a25f421e845d10ce01cc264897b046e1cd48f480190de61bdc3e3403f85c2010c16a8071007d01d614c829d05c20b5435786a90d5a26044c28983007e010c03280718c5e1a8432886530a41019617091ae808715048d7403f85be0b540c786830d0a1a8c35086390b1618042a08520804f0a7414c800d12ea0a7c450829312e609e417084fb09fa0f540138977008600fc35786a91302261410584d712f225fc1a98b2501820d9a021c4fd053a0a6416f8447089a11044bd898312fa10dc3a5403f87a20f5425e80f50c0a13e401d86cd014623f426c84e509c625fc4c289790c921262013c299053a0a4c4b9829f11420f5427e84bd09f600344ba80f504f20b841b8803f1092009c47e82a5008620e4032807109f20f2c1eb89791302082c26a898512fe16cc324853880e30a6414e829312e60a7c45083d509fa13ec4ba86a9130a082c26e897912fa0c5418f8b2280cb13f425e829d05260a644b982df088e1134220897b130625f43a584d309ba17bc4bf89850c921a52021c27905c21c3c36680cb0146006401d8070804f0f5425e80f509b2139427184df12fe26144bc897d0c921aa415383cb0aaa110436587650e1e20dc13280cb0bea07c401380418da21d3201fc37105320a741498973053e22841ea84bd001a25d407a827907b200fc064804110ce113c03a804311fa136427284e309be25fc4c2897912fa192435482a7062a15543e387710eca1e2c3dd82670662120c2b389f8808713f425e84fb054a0194021897904162614354835a80cb039438b91df0d921dc4168806480830a7c14e829911420a4c4b9800d12ea0f6425e80f505c2028447e86bd00821c5c03c86c913060f6c032898103ae44fc4a340a1897a136427284df011625fc4c2897d12e2192435482a7088227042fa404187b213f425e84fb01ea) (ReplayFast.packedGroup 6 0x30a00fc29d053225dc1498973053e228400c897f015e1274357800d078e03d413c803f130617dc47e801f1092007402180cb234225f200fc2d505320a741498973053e228400683c709fe1434357801912fe007c4c280af093a141c07a83ed07c625d44bc844d0a661b2c16787f50c760a0c351896d0b3221b420940438d5e03d400e80cb22d21f14046845110cd00fe00685d70a1a141c209401f853a0a6400c897f001a143428386b109860a74149829912e61924153829f11421274357800d078e03d42fb88fd003e20dc36580f70886219c046897c803f1a542f885f3003e25f200cc00d0a1a141c00c80278d02104a00fc09712e1006600685070d0e003427f8507091200641b1886c80330a7414c80191306003427f8507053e228416a8977094e007c2e885dd004e122401f8985008613a422885f710ce013604688fc80870d4414f829d053222844bb84a70d5e003428684ff078e03d4021843b06260eac4bc84cd0afa0e92021c29d05260a644b982a7053e22844bb84a70d5e00341e380f50bde21b41b28979099a46f201fc6a305361a82013c29d0532260c357800d09fe0f1c149897304f20b544be8027130a1a8c30986a1074e165c2cc897912da131c15181cf0bee036c47e808b10cd009e22186af001a0f1c283829f053a0a6445080f5052625cc15385f1099203948dd85330afa25d41ef8978803f003428386868033003428385d70d0e0b7c006850d0bae18e428386590cae2b8c207400d85320a7414f88a1052625cc16f82e1001a125427384f1094612744bd897f00322614153801f130611742eb818f0e9618e426a85ef0a6225e401389810afa45b441a89490b5e076443d89470cb2151c8c24027808616cc024887a803f0a74149829912e600644c282a7053e2284006849d12fe128c4bd834312fa129c4bb84f309ce125413c82e105aa094c2f888fd09b2063c22d845f10ce007c4c08c15004e14c431d8a4504f5007e4ba897d0be225cc1538533003e076c0e7884912da012c077402790f621b428180c10715006614e8299053e2284006849d12fe129c4bb84a312f60b8416a84d70956195422d845d08be1a8c4ba898310ce00644c08c150b1602c200cc2d5053a0a6414f88a1093a25fc26b86550d461a842f78577094625ec27885330b12073c4b6859910da21ea006c29f053a0a64450829312e60b7c16a800d12ea009c03a803f130200640268985009e063c34184b50d0a12bc351863912fe15dc4c1853301c601944bc404f853a0a640268985001a25d401f898107ae009c14f88a1052609e416a8505009e115c232897d10ce08cc32a86a10c561a1a027c29d0532013c4bd843d009a261400c800d12ea00fc4c083d7004e01d414f88a101ea0b544c1853300a21b2c27c877110221fd438787bb00e225f404e86a30d4215dc2f785af059a189204ec29f053a0a64450829312e618ec32a897f015e1872038c29f053a0a64450829312e609e416a845910ce01cc31080710caa25fa028c29d053200344ba803f1302260c299804f009a261400c8027053e2284149897304f20b54028897d08b2219c03980710caa0332038c6a11c0e17bc13d88091b7645a413080c880a30a7414c8975130614cc14f88a101ea09e416a841b097e131c265846712fe25e447e86550d4616744b681cf0552022c4b8404f853a0a640268985001a25d401f898107ae009c16a853b08ba028c22f897d1306195443385330d461a842bb85ef0b1215ec0e784c712da16744bc404d853a0a6401f8981004e00344ba804d031e013c22e89830a66034a027c027009a063c14e8299001a25d401f898107ae01d414f88a100a2260c299804e80a310f407a845708ca25f4433807309921f1c379809c8033028414e8299001a25d401f898107ae009c03a829f114203d4149897304f20b5400c898300e22614153804d031e10f4318845708ca1174343897d00e618ec26486cb09f220dc3878697019215f42bf80ab00a20732026c02700ea0a7414c800d12ea0a7c450829312e609e417084b9096a12bc4bb897b12fe111c026407185aa1a8c35286830c5e063a00cc0a10a620a7414c800d12ea00fc4c083d7004e01d414f88a101ea0a4c4b9827905aa1134027898500e21a8c352897f0d06194432985ef015e063c571809f07220064065870922d246743e2827b097e219c22c897c813f25cc4bf80af05aa1a8c31d86a5089a03d44bb82cf12f21ad419f9124809f0a7414c800d12ea11340138075053e2284149897304f20b84027818f097212bc4bb804d12fd013e14e829901a60a4c4b982a7001a25d4226803f13020f5c0138075053e228407a827905aa1414072897d08b2219c039809f099a13444bc88fd012e25c42f9801f04f6076c0e78809109225b48b4804f039a032204fc23b01ea027a072c4c90be21b2c41b88110d2a187c31d85c10d0d034e14e8299001a25d401f898107ae009c25a853b031e25f422f84c90be215ec43340a18a620a7414c800d12ea00fc4c083d7004e01d416a80d3095e063c072886700e202844c2897b0a7611744be8983099217c42bd40a185320a74006802700ea00fc06984af031e0394433843d014215dc4ba898107ae0a7c45080f5052625cc13c82d500e2261415381cb0c62115c343897d0c76132456c41cb930a)) (q (ReplayFast.packedGroup 6 0x3de0b886670972294207ac431009103be17c85a91f8903961be818e80e715c450082ff22ba0f7c03940e387562cb206dc30f00b20f9c28140d3875a0daa066c0f501e6185a065c5630bbd03263bd8322818f159437c40c392a62342060c55f11fd02d6146852e8163077c17382d90ae60cb2055c4db0601028e2928aff16a2215c58a84530966136c1a2818e81430ad408e811b047e0c6a04fc55b1295025e0028fa880ff0c0c360401987f6393c7e08f8700fe3ea404b8fb708f60fdc3d487ab0f621bf42ff87570032170404f88f91fae0d7c1308399073a24dc05b81f5172a0aac07387a10039027e87d802d013e0e6c45d8fd0813f11ec01680831f321fa41ac880b014100661fd8fc11f0e393c04b8fb708f60fdc3d887570f4e1f4489786e50f5617fc3d490fb00fe3ea401680831f3236a45c28fd30ab207fc54e8fd702fa453414482151d8a09446298019061a0c9c8d88495235a12d425b80370066063404f80a106be0e740348cee814300b454483550092023c7ea409f88f60fec52b89db06b219ec1568399072a20a443980f70b9500661fd847b07ee1eac2ff86fd06e212cc1ac841307320e5421e845308be1ce400c809901b202d204bc07f1f5200b47e080831f323e1c6d48e4f07f6025c7e9855903fe3f5c2b886dd2362104c18682ff08be0dc462980bd22761b9c36985e70049025e03f8fa9012e16ec2b8826e812f3f040418f9900fe3ea40168f871b52393c1fd8fd714b618fc130847d0f5607dc0fd86fd1d8a45544ef811d18a619bc17f800b0d8d01fe7e080831f323e1c6d48e4f07f6025c03f852901363f5c52d826108fa1eac37e915518a602761c18856813715c43ad407f812e3f040418f991f0e36a47278fd30ab23f5c2b886dd236201fa04bcfc101063e647c38da91c9e0fec7db847b07ee1e9c8a086e5225e1f4404b8fd30ab207fc7eb817d05123b14629852d02923f2c5608a2f1faa01247e840979f82020c7cc840b081a459421a818f011b0ddc596408b886a0ec418f406383fe018c60b407f87f60c84191841b09b63f041bb8503066e3f4c762807584020fd43d386e5225e01fc8fd809b026205aa039c5710a060c0c243836c80e30d34428406783fa05ec4ff40658c3645d2030c5712369014677981fd20e9013e0d982270eed013634d856b0b41012e2b887ce808745b41a781a2807f09c410782b702dd00e60028e78804f10d4180401f851e05741358192803b0a2c124401981ea12a48e68676801b0a7414c8293053e0b7c13c82d512e6228407a800d078e00644bd84a3007e007442483ef07da0f8c1f4898112ea25e44bb86af05ee007c039804d000e1f244a385ed0a6e0cd200fc29d0532003400e8849003225ec1f483ef13021abc1f182d504f20b7c1498973053e228401f84a309fe0f1c28380f5003e13e4387862112fe122c246865906d5007e14e8299001a007442483e312f20fb44ba83ef13020a7c450801912f6128c27f83c701ea0a4c4b982df04f20b5426684c70982133c4c2897d12fe23f432a846f0b8e1a8c350898312e215dc2f782310a660a8416491471012073c8b4896d0192012c0e6401d8032003414c829d053e2284149897305be09e416a8027003e13b401c897507ca0f7c1f5897712f2260400e8427099a131c26081db0e1626144be897f0d92195423787110b8e260c01d89710462073415080c680730b5413c82df053e0a6414e829312e6003400c8027003e22844bd84a30072073406487090e1646743ce80431302013c4bc83dd12ee00741bd404f801a13fc14c829d05be0b5426684c70982133c4c2897d12fe23f432a846f012e1a844c189710bde08c4164404384f20a7c14e8299114200644bd84a30526003401382d512e600e40e680c90e121ed416f801f007e0f841f3897912ee133426082f7130a25fc20486550b8221ea01cc2d504f20b7c14f8299053a0a4c4b9800d0032009c00f84ff078e141c45080f5007600e44bc84cd098e13044c2897d12fe195423785c70d46260c4b8857704620a84021898107ce288c247404383b614cc8a3403987ba0f844bb8981003a0bbc213401f914200fc450897b09460f1c07a803913021abc3e484f90d921c3c1ed801f019100e602e897b11420fac1f38975061625dc01c82f7003a30b2013c05d05aa09e416f8973114200fc4bd84a3078e03d4039804313020fac1f083e712ea0c2c4bc897700720bdc026801d1576009c27c404380e60b7c16a827912e600fc4bd84a3078e03d43578043003a25dc1f283dd12ea25e402687710f92477c3db85ed0d7a23f4046897d062a0cc41ff8428809b131c267804d12f9010e0ed897b09460f1c03386db22d2032c055808511f900fe4bd84a30a1a13a42238449089610fc4ba898310ce25f41f283df07da0fac237897712f221244c08985054e15f401f838f0156013201fc7050e1620b44a4916d14ea17bc298863680330a7414c800d003226041f383eb0a1a141c33640278e1e21540658061003f00ec0e64019853a0a6400c897f001a007c1ee897909820f944ba83e910920a7c450849d0d5e143427f83c70a0e03d416a803f1306113429986cb0fea29d42bb857d130a009c351401f853a0a4c14c8973053e228400c897f015e127400683c704f225dc00f84c112f20f8c424801d03b6) (q (ReplayFast.packedGroup 6 0x2d6c2e582cd1d3107560fe814700ca149428d8f6d1c023a4c200825b213a20ec15681d51f95096e0008288828f019429280c9215a0b9c0fe8065005a04cc43f821d20e2078c85b412b823e03260328529005a051c064825b060e09e46ee90831f5201940168529210a20943d8812b035e069c4a5855d211239e4111907102ba0a3c54783c084f301942948307019209e44cb8915057a252a13cc2a500ca14a418380c90a3609e41c982a1025620940cc87b10fd60a2c191830506720db40e78291053e42e485985ab216d0a7e0328529053e433486980f921a90a2e03280e30762032418e828a8543032413c8065067a459415084db12a90a960328da92296019448a80c91c1235946fb808d14ca37ac1d88065067a4594145c28b0543019428d830b0642296433686dd14a50a7e032851b07e62d6c234841b06da0c14191412b83f604bc0958293842a0c5a145c42f0702063a12dc14704b60324704856104c9096e0328529060e032414582930ac2209486687b122ca096c85942938192151474a80650a520c1c163428b805a0b1c841428980ca1494016907b132e3502064c28905160eec14980c903f6209456b8e848193019414f81890e9a44bc3f3833d0262032214fc0650a52428c2b3854485270a4c14583bb00ca149414481fb0a2e14a441287ff05220a7c7da8fbb1f66208c7de429f8f6201942948fc1055a3f4a149c5171c9d0a2e1448517051600b47d4428b83f60a2c149856512950a4e016908885170194294802d051603d4843428b83f60194294802d210a20943ff852520f62b042009070851300b46ee80650a52382c0fe82890a2e45ec4a54289877637aa13cd14b00c9099644d8d64828f364c0168f5503f6019429485251ee63db47b281471eea01940f1c43922c9051e2008ac10ffa1ffc37591410eae0a3471e4065805e410c032802f08aa099403281470526078c15082b7056200bc0fd829f00023c9212dc41b16b5051e032814703c60adc158802f000238d20a3c065028e0a2c13c8523005e0a840f18fe90ace0adc158802f04ba0b0c3618757134e06247a64147828e00bc1548289051504b610e80fa80cb0adc158800105b209940328147005e04b2032c28b005e0194734829104b501961458065028e00bc152823520a20ecc81c42038aca159c81f41398ace44da032c147005e0194096c12d0a2e4142096c02f1f310196017802d00ca40ac09c802f064a080c7f1809504ba0a84096813112120b260fd8a210fcd04e601782c90406399a032c02f0ace0bbc1648e5306420c941938291012a0a84738812d0262090c032813885df2acc13242e7805e1de2135c18904ba09ac3a84147805e410c017828b05ce051c0f182911ca6096e1508e710b8a13dc0ff8401158220943ff414785ce078c145802f14ca40e4017814704b60a2c10182e7005e051c13289b105420a4428d85c103fe10042ac905720aa3e6456082db0ffa2714375914122760fcc49584690c15051e15082e704ca26c41458a65005e07ec41287dd0aba3e6482b90390a360b6c0d781a705220adc10189c5028e04c409680c9010e0d042858568828f07ec28e851b0fce006c3908215223a04b40f98147049e26641e042e7856e0ac401782e580023d2216cc02f1e910b460fd86e284b7096c35f42b7854a0a2c15b8292859f24441f942b7856e00bc5f28a650ace41445a58f98859b106c37042c9805e00b473242c7904a22b215bc2b705150ae623480f0856f265c01790388567175481742b1805e344a132c02f1fd108ee5f28e5283c700bc01682790a4e148c11d81e31dc108ee149826504f2148c150802f054a0aa47f4828b0776145c08f802f03f620943d8823b046a40e211dc02f1f3a08ec156c47b07e50aa6017905084cb0994149c02f1cd50996017845504ca09e401784eb042a00bc01682931fc20a9e29181e285270a841008577005e2b7c149911d0fca44da152c02f20850996150802f025a04c415282a71fca1f9c0fd8721223a1844132825d05263e52153c12d054a04c4150802f09d600bc10091fb0e4645041478fe8854b00bc22a42a38002324a150c02f1b9d0a7e01784eb0527146c4b387ff0f62056401790430ab20a3c0be841717a90a3e390911d0e461bac200828d8a1e0202145c02f005a40aa144c3bb20710a1615c805285070dc43b9427b8002344213cc02f209909ae87a8aaa84cb3f940628dca8407080c190425b8a56414a101c51b064a0dbc1c4836a8343020c746419b8336080c66e419b8342066c0cf8f4a807f0b9c16f8197007e05c2129c00119d104f6323813d0cf507860ee81e111a109463d186a70745009e8b2833d011a009a021c2b10085018e2008062831b10040c6424d8ac62002105c2b3041509262dd867e847f29c419140db915a1b0c35d4059861a036c02c862909fe12c42ab423b9e86145c7c942398372016a11bc575140108ce0de805a846333440bd8c28844f05ec677421f9e263c041cd8ef484230f842d3420b89a2039a101cd15033a33a20efc3ff08e504460888ffb08063b420edcd7b02f630ba088c11103f607f46f04111822235d20ecc0051ced075e25684d3031d073e26a84850756063a055c0ab064507362ae8e0e839711f44678a5a83270aec1318660831b1c748e2416b84d605720a4c2e50621) (ReplayFast.packedGroup 6 0x3dfc2fc8fae86ef31a44e78ff6822331bc7fd907f1f5a09742a48721223a04440f9406580ca0ddc18e406586f601940c49083073b15c432f437b86f60034423437b8ae22d6435990851ff2281410e908680cb15c45ac831d06f601942de8ae3074a40aa032c37b0ae22d6418e8083075631ac032839c87573f84032c79106e201921d2cff9050e42121ced031205e07f428087551b8e1bac4df437b8d660dea1cccc95019234a2032cff918d60d345a883fb1bba02f403283958e4610721c6c21d14990e260fd858486f707147d443778cea0d9e041902a86ab34fc0648c9886a70ec42439170868f412482281ad1f290c860008d1e863b41c400081b71a750a4e0008d248313000469141638372267a065c3fb071901d64078ac6808b000465c403980720d5402282f106f600e414880459cb601d41aa830100723a140c4804502c639fc74f8e91063a032a0b1c517068d01161ce807506aa0c0401c8e85008a058c17a8027067a45942e2832108363a341c9839883131e241498377031222bc1a98d6a8313062471643539ac235b41c48d5c868f3a6c74a8e8d049a39e20c4ce2f1c3e388c0c4824d0f1238a2149c915004d06267178e2d1c3e329c0c48e2280eb0d5403a8145801a14fa03ac075068e0c041aa80391d0a05142b982590eb62b3c149855f0ae609640fe836702ce32e2149ce85028a15cc3ad8259072905162b9875b1caa398472f8e57028a39641a9855f1cba1e241494353869208540018a7b195905160a28292864700340134075868e0c041aa80391d0a01d419183a503fa059c1a943a585ea1714013432380720d1c191807586020d542b9875b068e395c72f80751ab10d1e1aa857300720d1c0828ca70522000c70f434786020d5401c8e851c5a0e7471283a51c3e15cc3ad8e2b1c460eac2af83471c510eae1a48215000629ec65343a585ea13dc01340f596c203d21cec03900e20c021ccc519019645045ad8d6c86ab3a147138e5b00720d54191c8af1ac908a688691410632471a0f5c39b045218f41f8910c83670e84065416d93fa1f4c127912f02d9013e1cc894a808b013c2b780450eee06cc19181eb03a61682027c56f009d0e660fd8d60872b27dc5674293800632b20b3c04505261dda0a6c14d02cd0dee1bd8e7883c7203c3ee40399c7a078c01c43918a06178a185cab913e60dc41fd830a86a7157c74a41e38602078c1a94279869a09e21c7c1fd07fa453208bc72b167e045a0f8c1fb03e10e3688c831086a70d4c71e438b87f62d421c4cd67049b0e6c12643539d320d4c18080a300710dee0018cb686ef158c74d4367800639e21b2c7271c6d0d6e0008cb286b3000465743558ace393a1a9ce271d26396c09980c91ac90c0674680831cd5023619e808c84f300540538278811b0c8c0468433060102fe12f80be869f14ac2e14349884a272a1a3c003000a329c70c8c0d0f12258c7168e1b042a10942b389ca868b121c24282bf058f0d2c1634343833e458219fc36d180a186219bc45f08b60042179c17b05e50cd6270869e86631c64105432da3be082a18eccbd073a3a2218dc17b18b10b161628a0b0772254218bc0051ff90c5618a8317141e393a18bc25f04ba3a6a18acf87203a098c72d4309810601b480543078ae2018a182c26103e500be1d6802e860713ec27e841285f3437410684a085ef1a3c81e42ef88ee1a2414c8a96859b0b347bf82e7922e3922166c2e7059a098c7fe42e79caa097c74042d9817a064a166c26104ba3ec2164c261059104e62fe813915ed01ae1a3806b00210b1e1a3818e857f003418740738a5201ca072c38101c90ade09980c8856343740e784a085533fc43478fea854b00047a742a1833205a20f5c54f03d50a7e85c85651f810a76496829d04c6097c729429da31a391a147c6d90f61089e1188c23044e330a145c0011a250a267a280011a1d0926124904684f30c3c339830c84d7288c07883b9095a24fa0d4c6dd08b6063a010c1a9036a008433e8170846f000460f41d7800a31aa0eac42513d1074e2e382bf064906261ce824c82730fa40eb409d853a442a019c575046e0eb40314031806200cc0ba86b680fb003404e40658dae1bac03e802480c700348ae82ff14021b7422d802f876e063a006c00d00ca14b46bd80650a5a00340168ef500c633444cb8f01005e1afc7138f0b14ca10040e98f1303fe2d2c41d8ec480c70194006852d005a3bd401786bf08aa00ec09c8ec51e1602340e9833d03aa467c28b8f1700c63aba09cc065001a14b471380650a5a003401786bf03a600b477a818904d6447478983bb02723c0212dc3831445003612d800d005a3fe203ad165083601d212dc06522ca106c0068529203236f403a900a847f00046564075880201d20eac0650a360cf48b2832109b60f0c288830b0706049c11f4147a3f629ac5ad412b8256404423f8ffe825711ec23e9008801b04ac03285290a4a00b40068f73218a4214099833d233e382c86980c9843a006a006c14703aa03240fe813302160194016813303fa21fc10a821d04b637746b287230e42450488e87df224e093c12e82611b52383c13c83fb001a11a456e83f8801b146c0b8817500ca00b46ee85290a3a19ac00689bd067a0c2a13cc51d0a3625141fb425b83fa147420087e70e461c848a087df051e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac8a0911d01120514006906b1d122cec0224089828a40f2035c1330106375c0a28df1025a37bc6e4800d0e1a0cf4205840d00d5016606a802b00220164099800d011207ec06482430fce156c390911d03e604542b0825d1d1201247434115801a46147de40899b46357c51f830680b3035401580cd00223ed404190371d0637a412e81fb03e61d4487a80050b6e0164831406b875e0c7c044843500d6063a06ac00500223fcc04183231fc5028e19e8a671511016684f833d14cd00ae00280d500b2083413680cd022a028c146802b20e50a362b981b918222de40b7824f071a41d2015c0a31bb207ec2af80a3001a15cc8c2802b20ed08fe6ec806d1b95045606a8059041a09b40668df703f60dbc08a823f2089045606a820d00da41c206ac005041a003402c826d019a004406a80a3022a00e40fd8573230a11ec1ad828d1822093c1c5914c851b11ec8458c170eaa0d845a8411581aa028c6ee40d5841a016413680cd002200e4041823f001a15cc8c280d500ea045211fc57316960e3a08ad02d20b62d6410e8aff0b060d3203ac57300e9035604180d50abe371c378828c81ab020c4638dc680b300140088039019a09b410680d5022a028c7d285d520ea2de483981ad00b241da08ac0d5046200342ea907100da411c45d82310baa01b48238115068d08c67d2806d1f29035611f80a3001a08c45bc804905ea36847d681fb08020352118c2f5046108fe041823f16f20ddc2b385d5118e40ba11fc33b1f3608fc7c8420da0160f1c13680cd000a020c1068e550146394a106c20d01463fe2106c57302b2020c7f0820d1b650f1e00283b3014609b47bf82f51ca90ece0418fe884db00441d9826c8787012484c426d802209b4008808320720ece05183ab800a41921d2c401008909b61369034873f00147c8431d83f6159c18e4399a276176487f438f837230445bc816f049e40bc1c6c17522690dee2af908286b305d41c642f58ace0d62118c2f506b608c219dc56704ba11ec19d837b118e4394816437b871e4394866436187f60d8219dc5bb04ba439419d908286ef1bc47d4436f8abe0c721a6d02f047e416219dc8c70ab61cc2156c42510190166291834d00b1083631d8b59041a0ab410087a70dca44bc3e8817c841b3fb419d820d14ce157c80f436b800a3dfa1adc55f06b30e2c593877284a31a9c0b5825086ab00147f940cd8022033401c431d8fba0c744d6412183f6090c09089ac863b1c94090810a8563001469040cd800a0332149c00d0639041e7e68145219503360088283056200340008359019a347c69c806d0266343c0468354819b0d640068083019a0ccc08340cd801a0d64041835b026603342b9829306d6012445d859510fe259c10e87b119460ab46a8436b801a327c68a80c9011a3532149c00d052601241cc410799d6009c67440cd88f6157c5178ac7020e090c5c0910d0e02450439283710792127c1fd839f019a1f8c0858311087e07f456987cc86b734840138d1086b333fc006808319f6009c67c431d9b5601246d74307801a37b46f48049026637c445d812d1bdd0ac600689a1000234b409982b11a62012469a88bb025a34ca158cd2d026615dc64b800d04860324448853f1a690a366e880a31bbd0a0e002828280ef0e6c03b428380220a0c000828d0562028c6878cf908f62bfc463841b0ab6159c1fc8b5919d21ec44278d168563347c6858cfb08f61e445a8837107f60fdc3b987b10ab6159c675880f19290a3604189dc850709b40008d0d01463472136c083212508462b5869b0422013206ac47b10760fdc8a180d4847f157c463423786e22d1a118cfab01463e6a0ecc85703b21c32106c33b14ed07661fd828281ab3dfc7d685011f5d01160fd828c802300440228571000233340ad8b8c81a700147d2406f800a3fd2008c011008a01bc2b8815b03b101be008835b008b0114069806f000a03520e2c20d05fd035603e8e7880df0014022806f00ca034c04180d51cc901be069806e822339941dd8e6c80df00040418cae808b001402280d300de06dc70f406f81a62b84022c00501a601140db8e78808b00140698111038a08dc03783bb046205ec022423180de000465580a90f5a0ce46448cb5233e04cc0648cbc8157003405541c581a608fa088c0d306b208c4069811104d901160e2804484db15c40008cab02fe3222118c0d30106394a088c0011962307c1dd817b038a32e2069c00501a604420cdc34104d902a61a980a88223004448140d3802215c40ad8ef48153039415840658ae201941b5836f090e1422032c3b7005e1424025401383362c6468c4011800a15c4032815b0022019418e807d01060a2a008c0650ae2056c03280d306a60c74041801105620394145401180ca034c08f85710a1a0d0409381110022004c05480b102ad04461a08aff08b20042069c0650ae2056c06980650222142c18e83bb085a01f404180011a2a34640d68cf881ab0d0406a411181a601940db83bb000208c40e28d4481a701940db8a1480c70e0c069806280cb00340328111108e27947fc830720f604cc0969086860f41fc7fd908f026603246f04111863a06240888571010640ac1c180d3060d04460328189063a15c4359800d0a42211c2dd811118d60dec1bb81c50a92420c39180f1228211a41f98ddc86f7) (ReplayFast.packedGroup 6 0x11e443b8af317010d8629485b90c560e421aec47d04c21e7a106c20d06b7020c78543599d76020c760420d841a3ba210fc0111d5d08367898ed9041a087c447420d843e0de41ac820d00720e6c2b08a5486b3087c106895686774474182421f9d8a3c2c10682bd06263c0410f833b1e2e0b2c0cc8e2704ba11ec460433b9e0224cc01c420d9e260bd476c8ec50676083404d8f18869b00bc47a4347881610342818341805e121c47a433b9d8a3b6417a8f0b1e2a158428c9141041a3c642b8802d230a3c5c88a8d7a866b0984199c47d22a90ca61c18818864b075465342f5800a3aba172c0051de10a965db835c851305ec5cb42838ae6096212bc3510469017e191823500be394c0418e56846b0c8c036805f1cd507661d187a28393100444a405f86460c2402f412387fe044e13081ca80bf40e4191805f0226048c5a581c90106095c7be41238246020c0e4c1132015048e0898feb0abe2f947f2411380be044c0918b4b00da07645f2412380da0bd408940ef8e8a048c3ba405f81de020c7f4805f00da0b9468941c18ac6157c85f40ef80be34ec0008f6480bf017c03dc00d1179017e02f807b0106402a03dc06d00bf017c03d828901de183468d40ef97ca158c152407b80be13d403d80ef17ca145c0e440ef860e2f9203dcd0f1fca0a448258563209203bc822910d14720e4c03d8f9481df0e843cb405f80be020c774805f010603bc0158f4881df0a44077405f81de070402f82911d550706077802b142d03be07781c106120a0a077c31d01063fa477482f500563d2411188a70c6e08d4044905303fa059c7cf8f970c3603ba17ac2f517c90c76805811380da410a077c41501de044c4f142839dd20a0c7a443078ac6157c82e42fd84be031217cc1e31b110bd62af905081ff098c07f42ef8ac2159410183bb20b90b3e53683bb15c9030e0c3806901850ade3e98733226d0a9e7ae81ef8abe3dc203ac0751ebe15747b141e183c207ec0f74293870a0cd4192428d8ace1594804426d8ace28420a6c2a70299028e0cc83930145035e0cc80d6847708ec5568561215503e616e80f905c509262ae824881f306641c980f884a307ec182424b83f60984890424984be2a62122c5651391090e2b28a3884771594556422f8aba22ba106c55d147107be0ff8eb283c335bc0fe8d9683b3159c7cc41d384c211fc44941c98ace158c7d0418f8ace157c2b18fdc8307159c7c341718abe351209ec5670ac63e3a013c52d004d04e61c989f4826b126c09e412d85f20c32092c1391475041e17081e081ef12e417740f3801a0722073c5630f0500ae081802a819b15cc07b40c981e61b7a03dc77703a6129203ac5630abe3dea02fc02b1e1500d631685e88057017c01a802b215901ae0fe8fac80bf00d4008805f1bce00d403a805f1b4a04cc03580cd000a37645a581451bf237f42af911f0fba093c396911b0f45017e03a806b006a004402f82b71f66051484c405f802200e4035800502661f9c390911d0e4a01d401a80cd00be449c56380c9049e01ec6088145217901ee0068fa5004e08c202fc06b000a07ec09987e70e42447439187010dd61b5c3928075001a00d4066803b00be041c05e913b00f60fec2258fc10ae6039c1278c1102e205d487f837106ea2b1c188904481cf07bc05b80b3043211d407387f1045d041e6278c6716962b1c63d405f80d600140068035019a041c0348fc103060944052837f0a260914125907100da017c1a08248820f01ac01a802b019a047c03488d105c20b7c35381571f4a1d7c1184075806a37dc099806b0fce1c7c39090f5223a041c0358035002200e45c885b700e9041e03581330fce1c9456b4075801a0f0c84a406b806a402a02cc47b04ba04d42c78329112500d60028011007201ac01a857300b2020c006802b019a11ec03a8133020e07ec0f183950fce03242af91410e420fdc88e83fb03e6093c608837b028a1c3482d4107819a00ac02c803500d601d40998083001a041c0928027026615cc0068ddf03723044024816f049e378c0ba913922620422092cdc716963742083c47b010600342af8a2f158e032c3e9910d22821cb43e5839307f2106c6e38145063e374c193853d024901d623d81590106003409681fb00ea063c0ec8b4b020e305c3aa9141167e1c320ecc57320fa06e4024816f06b242020c7d0291696413a096c12d1c062d2c6ed412d8106373423d800d0abe032a035c005002200e4066802b00b200d423d806b0266020c006812d01963fa2096c47b0abe04b45a59016825b04b4167800d13ca3fea096cdb5169636fa035c00500d6157c72c847b01063f9c08ac00d019501ae7fb8b4b202900d60028035026601ac02c80cd002200e4199847b001a18ec08a8243059e1f9c2ad855f0e4645041fc841b1f521f5c4988520822b11ec041800d1b3e032c2af82fd052602240968dac806b001403580590056033401a8d63063a393201ac00d08f6045470081fb031e097441d81f307f61d5401a8310831f3e9c0ec833d0abe299c7e6411581064132035c00500d5028e39f805a80d70044066805900d600e4006847b0196159c0518f7e81ab11ec065c0cb170101ae0418f7d00d63f82044c00d117501ae2b380830475016601580cd0022035402c80050ae6020c84e813300d61f9c1ca80c90e42)) (q (ReplayFast.packedGroup 6 0x1bfc88e881b017207d432782ab04161d74110415f84fe035c021801d01be057c3c48ded06ba0bc46f8415f88fa1e24128875505e245041fc8425065a42a206bc0df04fe010c00e80d708f61e244af8a2b1c29035e1508df28193158c08a4043803a1e240b9401d81be020c01d804302be00748198f910c662e7c7f08079204a11e401c851900b219143809111228202e405b89b90f7e1f8c26582ab09460f2406440958d5626e200ec083003a3e4c7be8fa10ac60a741148d9e803b020c04a84f505a6083c14e80d70aee06f44b189ab042a00747f1808304560ddc7f7401d840627c481f801d02f1035e04181771fc63fac7f8839b01ae08ea0bbc083040627c481f801d1b9102560418e530106080c742809504be08a46ad4095810639ca021c15f031e258c53482150262010c04a8f7f027b006c6d0409581be010c319800d0072189c06582a520d9010e0c7815f01be010c01c8095027a04ac08a8f80812b00e44b18215001a025423e869104c210940fa8755222245041fb83fb06220dc40738c0d1f7902564b18fbf045607c47ef4043831e258c0af80df00720b4c1078043027a04ac0bb8263022a08ac04a9007084a28a20bbc12b022a4022021c963042a15dc01d811f04ba07d43a890f5141a06642b2847d0d220aec0b4864f084a10840bb80428333258c10a8059214d063e0af80df031e066411682ae859707ec6d042af9efe0ab64578da0845b066411680df031e09fc152c00d0c8a14641fd911106220dc40739064851300340f9914d0eaa0fec88882a48333057c06f8199066e066411680df1c96063c006836e833308b406f818f04fe28e4144838b0e7a05a40cc82cb055a406a144c0df200109fe06f8038845311e40fd81f304521d52116c0df031e00ec116908d1ffa3ec45e4906d1d02189c12e851900b21c048889141017202dc3f483f907ee132c15584a3072e032621f80c8845b037c0c7815f06f200e20afcef501be05cc4b18215045a00e40af8eb905f60d5c348415f81be258c10a822b069a0c640af8edc845b3b7c7848ecd00b238ba10fc2630576172405b40df807e0abc0d28083001a087c06f8f9b1efa3e847c8855d053a391c895847d06ba3e743978f9e81bf087c06f82af001a018c8ae855b07f60c942ad822d140e3912116c55b170222bc23e8d56843f020c10f822d04863fa2116c21f01be08b4006915d07f615945038e5a845b037c10f82af001a45741fd864504be1594895800d05fe457422d83fb1d2e359420681fb005e45342348368843f40740d282af15ca226c4578d6c81bf037c7c380df1f52069406f8fd7045a087c0d282af01be3f5c116800d13ee393c18a80191fa611f42dc8728845b157448f421f843e39440ea8fda843f393c1ae8fd481bf0cc415780df18b2396c1168dbc81bf0cc415781a5043e037c165421f84be1594144821f18da30dc4f78c70843f320410f827e8513097c2b289c305121cec0fd881b05ea0e266ae8de31bbe11f44fd42f584be159414481fb0aca0e2417a90ce871335941ae827e86630abc0d2901d190e2b940bd8e0f07123a6a157c173034b06f44b183b9152503fe534813112c608540de85770076047c1c880ff1f063ecc13081d308fe07d44d58751055e28340d2864f06621d2207fc0ff18f10e467e48c7d0e6e40421c7d00d02023ffa179d033207e4174303905e834740fc12b8ff082f3098c2b2847d0076047c28c889312b20bcc3809141055e05e40bb80b714b6068c251874682bf10940af8ed8869b0d3477841c18382426c2ae9094851b0024779413d827a0a347c0423b9fe23fbc1268fe2831f063c11d438d83620b7402f4385a1d604c43c48a9103620e144af8dd91bfe379c41e8dfc870b4044807812b02d90cb6852900106ba4192150c95f201104be54086910f56085487a82a1025d0a6612882098c12455205fc1fb04be1d4c05f401d807607ec28c855904a2275438087511506082414c80b701722834519801d0c9e0cb440f4337870a11f419b838d145636aa1c6c38b0eaa09445178f88871744448a089b313e90e167df85811fb9035e06b82ca86f327c480488af1be50bee606800884eb404412e81fb05f507c621287e30f621d5c10a82751b6207c47c743778ace0ab21add111228222ca18cc58f0632057a1a6ced31e123c1c2128690866f08ec6d188af1f010c966d888af1f1d0b660bd82d8842707ec10942f59c2a07546b3427f9d3232147ea8e0d21ae08b605e817b08fa064a10fcc3918b20d74643420da0ba15947cd414d8aee05cc106814d043e020c767421f80da3ba20a6ced500da3b920a5c14d15fe052c248871a841b0c8c0b941e7866e0afa0dacba71421065e8aa917713f505ce0048ef4820b30ec35982d8819b1cfc362405788fe28aa004c35b001100fe2ba825880133c4c7748009007e3c2a02ac0cd0b7609fa01fc0390b023c02019c34b069900263218009041a15d408282f48013002410f820d0c8600cc2ba81b1080e079c4978053032e02c404881288013083400488e10066015c44740098d3a00240018cd7064a3362004c20d0aea003400483ad076e0ef425080e504de16fc281834b057d002610685750066015c01f869d22e223241d4846909b2016c02a81b5045a026400487c3057d015e2ba81b103ce014c0b9805686df) (q (ReplayFast.packedGroup 6 0x41d4633821500cd02fe038807f8ae200348c2902700a241d483b906f104a1ffc2028dd880e3020c8178c5f03fa05ec575825d1cc9018601f80710ae200348c280be807f009411a807f077601b40218061208a158401f4061801a0184423807f077601b40a580d10ac2413c82c905b03fa20946e887ff01950346036889b13ee39ba066c5611a89032e0ff8822804b00947fc8025064602aa064ccff010633e2055c3091fd1009601280ab1d7a02ce28b8100815701b419183590a2e010a012c02501563ea2057c00d14020e0c0e2836c81570c8c11a806d001a01847ce81fd1f2a20943ff88471b3e10040a580ae80ff00342b880e30a2a0ec405581a902910096012807f006500f668f80831a1500ce8158029810641c2012c07f004a145c02785190fba4504888857312ce07ec6ae80331bb1009603f800d0ae604b41b883831a4631ac73c8ddd072a02f436b8701004a00a401e817510ba02ca05fd08520f641c484381fd104a07246ee407f846a145c006853f0ae60b6c0d783530d4a0c8c453850b00fd02be7cb8f9f15823e7203fc2dd034e06bc1718573114e088c0e7815d067e09a4333405988fe0b6200ec46901f9006600c801d036e017a00cc01d05060062027c37b20c900ce08a8dd68037103403f40198032402c00e8033011229a40988963042a006402780ff003200cc0278a690262258c10a81a500b2097400d826d1bcd01660278a690262258c10a801b1ac1013e0d28ec11dfa159c44d8e2280670064019828c807f226c02740339f823a3412e90b3115a0b446fb4019801a00740418019034a01640198f7f1fc23fcc2b3803e806729a4098800d009202240198eb91f163e3421281471b3900ce0068049011206940578033145a29a4098800d009202240d29007200a10940a38db6815f258c10a81bd1da63b6c76e85670692230c76b4059803a0064534813112c608540578059027a3af202cca690262258c10a8089034a02fc01c805901f641a205fcef100b2387a057c00d003a01240448a690262258c10a81a5015e02fc01c801b1b4636bc21287e30f621d5c56f8dac817f3b247658425148635c2057c00d003a01240448a690262258c10a81a5037a02bc01c825d145a07d43a791931186006c6f48def019237c2057c00d003a01240448963042a069405f803304ba01640fa91cf019900ce0d28038803300647c3801900663fe201fc0cb08f63952019c01901ae020c4718033007e3fac06f8fe2807f006406b88e3006600e487885190bfe450408a90008067020c7f4801d0ae2018c0c888e30ae2018c72d831b001a461480d800d084a11cc878851907f643d48a082bf062205941fc832b070202bc06888a4803300fc095801900660af487885190bfe45040978115115e368a097c8af1aad006601f80190067020c7cc4019803a003400c82bf06220e04019412b80123af208ac00d105611ec11b403f807e0af408a8172807f00fc041902b007e00742b880630d6604ec87890f5123639e201fc01d02e6020c01f87e501061f743ab830104ba07cc0fd8dce807f00342b8918500c6026c0958561007e433464081fd02f604343918e0922824452095d0f121ea04ac12e89c32256320a095c51922823a646b291151906084c8664115915e0992019c345006504060a68ef681ff03ec7e240df83d63fa206bc0091da103367838eff1e0a03262128a40817f2d8c00440a39b521584704403fa19e15847ea401d803a0e34051401d81461e2400e803f038202fc8088ff50a3244441c78e56817f00740518789007e070414680cd019202fa066c039007f00fc05140c984c206d205fc2f10f120e1485f40a3803a02fc18e80a2817f0c8c051c01d041e032401c8b0105a6033405180ff12c606f404888aa8147402c0518da51f923e947e18fb304a21fcc08040a39602097406b85190e02444406f90611bb216944fa80a3017d037e58085192222424c08090b281af37fc13a90be819b0074787828d1daa3b0477e8963042a26340e9875501b2444409c8232819300740d2828d201600ee58390b91d1a092c6fb401d803a032453d821504b2156c491803b010600e424b80d701be0bc4875813104b2156c0d8893d010603347f5816d1fdd0336491808304ae033206fc9230345035e7718ecf1dde04dc16140c98076007449e80c90106125c169829d041e0a440418293146a068c06b825705ee40ea06bc2a91fdd032600e89350836056c2ad803b0106032406f80d713d2391a06fc9e91ca5035e0978e6a8193020c82b4043829a3baa01dc323003b037c041801d0f12010c01d8fe11fd60bc411d403b8086007406f8083019200ec770895f1b8d00ee3c480830012035c01d895f1ba100ee3c480090076047c01c810102ee1e540fc833a81af1e240048083019b257c6e440c9808600743c480df010640fc183803905e20bca021c01d0f12037c00680c900863fcc7fe867906dd010e0648043003a1e244af8ddf0086007406480d7022a037c01c895f04c211e43c482f10712378c40e87970e020e4c0664115803a010c06480df12be375a06bc95f1bc9032600e878901be09fc064812b01ae057c33c811482bf0bc43c490030aba075480340d78f124084804855f073624cc1789022819309fc06b847d0192057a0bbc56304c211f412681010f2a) (ReplayFast.packedGroup 6 0x760598083160d004e00680130646001400e811f01b2158473c8ddd21060974000811100921bf484387511721047e09d80d8822331ac69190830572455206cc00501732abc73c401d803a159406f401d800a03bc5578e80802704b402f8111108e15c40b883bb002615846318dd11cda416c12e8001172234543aa801d0bf9004e02f88470ae20eec000813504ba2f2c3808013076a17f451d8469090e066c05c831f01b210bc0924013823e004a09ac1b7195d0446096805f02e20eec0288001053a04446318c27186a06b40b2411185de0eec0888bcb0e0204d40d68177237e0ed468d8c930666343a09ad05d026a0ccc6e84177a092417c1998dd282230c4c0888caf033a0ed447b91bf127505c6036812d800a05b40968c5f1b8e05c42b08567205a409402490310002342c0788e6508d209741048b9082e304b45578e64825b00140b8812d02ee05f2096c16d02fa05ec000812d0092348c078807f010605e4234907722aa182489c417d827a05ee12e8179810639da0bbc561010641ca0b8c08318cd05b60b6800501de40ca0b6c083000a03bc83c4167a0a60bf482b4165936a31920afc005205505565578cae80cf019c8284033800200ca0a5caaf1ac105260028cea828f24841dd8096827b44dc3ee911d0d8627aa09dc0050259021e47183bb010d04e60028ff8826f3f8c1dd8fea826b40d41dd9044825f007c0ec406b800201aa096c2951f5104ae27e8340809b15ac0dc804d02dd04562b88668809b15ac2de8ae3009a08440f440e781ce1fcc1824101800a03fe8328563211103f6002832081f7405c2ae901c804300840b740f9800a062207ac00520e1037e002908881b714b40aa827881af14b456840d1850204d2057c4fd06c1018e03180ae819b090401240cb8206009200cc0190049031e100817c8183334400080251d5d02fe1309138816708342b0855d1f4101862ae856320cd0096030802519a102b62358ec4813f3e642b29056804b018469d8083004a018468940899b6e158c6e24025804a018468140878306400203cc67900f101ae0668cee806722146a2402580c234ec012803300c201ac1a8803913e20d443b787b316c2059c0fe8d4680d70094019806106a200e423d817113d900ce030806b010e00cc69740879a5e0e0c00680af025a156c4578c9f191e26c4644406b80c234ec0308087196e145c1138025011209740358aea8113308c64781fb008e209467b87b116c203d4679911519e9021e0308d2f004a021c1138cb71a8a06ec67740879a8a00b464e85750c96078c8a08885013614fc6a391151a9101e6801855d201101c60ba824f15d501ae0fd8c9c80c3000c01240338ada02ba012c03300c200947688efb1c3e01ac3c98ebc80d700cc05980618066017c0a683bb1e2500ce0308ff900c200cc691404788fa098414c403380d601840198025008e18cc51c804700c200cc0128633055901ae01280610066011c31988af1bc9011e03080471bb2145c0308033008e419403580610366377a035c02500c23794023c03300c201c40fd816700f2011c1179072808f158c23c806b0c960984023407983f6059c117906680e301840129079004a0184019906d03f6059c325908d222202b401c406b83f6059c23c864b2222030473d403380e20184012803300d601fc057856d1bbe37941248da080d707ec035803b00f2020c0638fa480f307ec7c880790aca4482035c1fb013e02ba019c03300e20184012808900d63a04043807f80fe08fa043c575017e07ec0b3808720e502fe2ba817f205501ae2ba803b04c2145c00688ed074e43c43ee8a0d0eae2b0c1c4823e807741e40419032806700cc0308e788067018405f802500e200cc844800d015e45742b683fb007618fc322806a817f01840389071011202fc143902a817f020c81740898aea02ba038c02500c201c41219088810f157415b407f8106371a038c02500c24224038807f0d660b2c35c407f8aea078c6ee40718aba420c28b8fa880c301c403f802500c2021c6848cfd0aca131467f4087810e01f406440879a120914612407f80e201fc02f807d010e0c247f2407f80be01c4030807f0776091462d831b01b501fe0308071004a01fc62e80891fe2020c808408980fa017a03fc17b00be0eec06d902080c301c403f805f077601847c1900d01f20a44807408780fa0eca03fc025203a01c6038824300fe01c401282571a6e0eec6a789b1197d01fe11a8071004a01fc12183bb21a101fe036856102b2226445787dd0d861aec14e807d03b501c611a832300e20eec012807f00da3e6a03fc06d1f4215744578d9e80e30c8c012807100da0eec828407180da01c46ea80f90522374a038c57503c6019e2ae9056804b019c0128ff880cf0094805802500c30c8c1d9405186a2017a01fc3bb00bd0096012803f1de9009601f8d2300a200fc012806100ce02241b980390112097487b819f20e5019e01c808906e61464888914104ba020c1b98067022a40aa033c34320cd0186033803904ba018444c40678072020c83285670a3244448a081150565011e38091110172011c1af40618ace4182028c03f1dea15c400691b50ae200fc03080af06ce019c813805120ea20946ec87810e36205c04383270fd9019e2b880af06ce01fa030c03f004a018403880bf0e36)))) (q (q (ReplayFast.packedGroup 6 0x7c04683bb004e004c01a852b005e156c21187e4805f007c03580a3002600bc08a80aa805f028c035802e811b007c0138a270116023400e806b0146009c2958519155e000465f877f04be447c69f8d29121e328a046c027003e004c01a808d00d6028c053806b0146007c00986710155022e002808a811b156c334809e80d7007c013801300b600a61da80690052441c1608af680b7007c0138a27003e028c00980270a56006c0b64029805214ac0c585a300d50076013801f002600d4295801d011a0c244da8253003e009c00e89b50a56023418489e70ab602ac013852b003e0074423808d0612279c2ad8351026e3fc43ee819d0d8605a4729401d803e009c009803500b600742da405b803a007c009805b022a0004002803c8157009c295800102a9016e00e8139003e009c295829b00b6004a053c01f0026009c02dc035124200be013852b00022abc0778cbe803b04e400f80270a560a6c00985b900d2007402d8027003e004c01a852b0036248489b802f00cb020c069402f9c8e3e540178fa0803b004c034801f004e16e4295801d00b7019431585e10bd2081c46880a7021e0dfa00ec0270a56007c009801b027200740ce80050e8a00ea00ec01f004e14ac14d8013006a248400d8139003a020c600401d804e14ac00e401ba2ba006c17f40358aea0d3a00ecaaf1cd9004e00f80270a56004c01a805b003a01b46e7405b806a004c02d8db9010636ca01ac01302c900be13080b28027028c017806d0002007c009802f004e14ac00e89231a2500be0178005002602ac0578083004e00d407e40af8002009c01a8d0a8157028c00280ab18d605e4844812320e102ae0af802f8146009c01780130cca075c00f82e905d605d41b880051cf243fc36a911d210e02fc844402f803e004c01380f900430bac0c2818105d20e041be802101ee00a4057815d005e0392009c013014704e4055805b804e14ac00f801d81c61c3419e801c806b14ac05140218b720ba41be852b068e00841028034805f00bc07680498746016a00fc05f02ca017c1d58005004e14ac00f8049065e3ea400281390ace009c29580b88093007c09c8005009202c484480270a5616c440981f7069e156c3ee8757060a39dc65881b31cf502c602480050272174c013852b02ee166a024c01f0092001409c80270a563ea4166813c8093009c29580c2803f0eac00f81390026009c2958029004203e200fc01f000a40ac0248375000a03fc331910e809331cc2b1812518cd007e1d58005009203d4013852b1ff231ac00f804f210603e40148e79004211ec84482610226065c14483fb210e07dc18885b901ee17aa00fc00518d603d47fc8049004e14ac2b78741210e087407c81631822176c01480cf030a007c1388e790c9a0b4c15a80bd117d0086010818101620462051c5db005200862b98021012f0614097402180420472014c151179d009e0148027012e0c246e74097864600a2026c5db080e21f44b7867d023900561758181030a0ba41c0812b002a04ba014c005004e377200ac0a50029009e0268029004e15d4043c00d0b85013604b8087009a009c014857502b601b41454097810e025c014804d004e15d405180010191028e4658fe8812f00a402680270aea021c184800102b6343a043c323009b01340029084809b03d420081d7004e00a42ba813903fe0014026902b1cf2147c3768aca809b07fc2008029004e0ba4175837102ea0e6473c401582a20b1c00a402982e200a4002809700a20d9a014c0050052017c83240298052001402890848053021c0ff80270a5a00140ac809708021db40008029009a087460b85790eaa1d3437587d10102172c12a85cc809b01446919087211201341bd4029880207fc3ee9137135a17ec06a87570fbe086401481f2812f01448384087800a01447fc402981a21732013c029012e021c6ce8027022d021e0148087012e009c0368f98810f00a404b80d91f163e0c04388d5083624d414b4097812e00a600680d9005205f4002812d0296028c1dd8ddc825b00140be8013005203640b08aaf1ab60e0c08a915d0ce209dc09683030269052e041814a82c3028c3388dce805305f40b0800500da00a2045c2cf011505860be801301b200140b0811502ce40ac1dd87e482cf05f455780d902c205f400981150601058606c817d002600140b0809f02cd05861c1915d0ce209dc096830315ca04d609a8507096e0da401b8175030619c48788aaf21ea05820c1c2ed078905861da8e7b033a3a0412f816082cf44dc88e816682fb05f400283091ff105f67f4817b864604e206cc0d91f6e014404b80d981b205c602f83aa81b300340b8805f0ace03620bbc25f027b159c09e417180be04e20b2c0051bb9053e0028dd681bb001406e413b800a174a09ac363235a04b618691b1062104961ff876d044a27e208fc0051bb1022e2b2908880d705740c5814e809304e4009c0490646004a00ec08b0a05004e0248013003a01b4625401d8026012402f83bb062600742b8811f04621f9405188cb00d5047e00e80130092017c1898519228200041188cef0ae20ed42fe8a3b08d2121c0cd8bed07f10076024805f0776007400980490626045c3ee8703061208c47238fa1053a0cca08bc06d1b3d0446188830f06960392059c47d022d012600280131f51) (ReplayFast.packedGroup 6 0x8c012802d002e009c00180670646003a016c0291d61009600180fa8047157404080190006008c0148eb68047000c002855d0ab6422419190b900ce232c0e640178102248c600400f800a23b4846400380060064040800f0006005c0a08b70802f04fc02084708007003c00880810006005c7b280210a5a045417585db002a01040a8896b048e065200bc0111eca005c010c0831e91005e008855b14263d946c98c4710fa05d429682e900420dc42348487022238f41fd90ff051e0fda001c00f0022020400180290045000e001800f010200441dd81630182005c79d8f551b262494013802c802f020400783c1002e0e0c01b804b236d005e0078081013600440b180c10782101c00b81ab10fa093c79d8f7303fa449c3a6912f021604c40528568800705d4040800f002200c401283bb00aa026c039800f002202041dd83650182156c0018c8d19b616546718395226a10044a7818c80070174027855b03c2203c1ca810d0f621bac00187211eb244741d24031802200941dd8055018201cc018801100a632340138cda80a70eec008805300bb000c6c54053804e013e0018f32804b0234011401180260042011c14d1d61003e011800f004a004c0298ce080470204012800f00450106134816a80470034079832f0199003e01280810ab6003c09f891503620384197816f012e250c05a896a801f0204012804f02c630440ba81870302025c127801302a2003408d81f7048e003c02e8c471b263cec71e80bd03e60104011404f80260a9a012c025009e0064153404f809e0096040808501020094757805f1e76364c7aa81fb011500963c4802480e307ec038408d805600a2027c02b0012017c027405380be014a045c07100c902160ac802b1e0201dc76c40818102004c0428011005602b2042c8f9010a051c040408581160206040807b80f60062040cf2d0ace3d7471e8f65010a02041dd8f550ab6000c67083b90976364a042c0811eca3cb47a48f3b0aca3ddc5b083bb1eaa156c12e8085144603c41dc826f06fa11a41a2865b136e0fec06d81e1229902161dd805a81033cb42b08f7080fb0064750407786a2158c03b800500fa017c035407d802600ac2af80c11dea2d2c789407786a2095c080403586a200ac002825701fe04cc12b800500a21f74392810902ea01dc01a8da102c6037203bc00500563792028c13306a200ac0fd87e70e4244bc88e87d303e6158c1278051000a18cc608813a80e33044038816280e7337c0018f5280db004c770802b206501ae0098ebd00563ec2032c00319c101560dc839d04d500d6077817c804311b40ee91710ae20e0c1c089c700aa07b42ce89c514a2027401081c6805f00a4017803500be01f41848f24806b00a4017810300be10b401a807d0a160c2466e8f4b04923d3a017c103005200bc02dcce100a7000c7aa402f80d200d40178053220e03ac48283bf07ba1b02017c069005d00d6034800d005e014c8838093010a02441bf851300b600d42a88847058a185202dc2e103ca234201ac15705be242a017c10703860b544854029805200bc17880ca805f3cec01a8323005d00d6017805f005205142ba8b5505f201b4017c0651eba00d47aa85730c7605640178f491eca364c0fd880f072a1ec43ff86eb00b63dcc71e8401018e44c4022405b8dd614a40398c471c7a44ec00183fb19c20d1402d402f805e3d9201acb5500ca00d47ae40659ee23d54081855f06a21464888806b1ec900a608180191e7600a408180191eba040c00c81ef0052017c08180191eea00a4081801900ca3d547b88f6512ba01dc6c681fb056e15cc20c4077884a14643c3839b16360c9c18540658206006401480651eae3d2c6ca81df1ecd019628c91410fba1d5c392815900ca3d445af8b5d1e82362c0fd87e7135a07cc08681d1042e086c13e87690ec23d4c5d687af08f6099a032c51922223d94081806500d701dc01c40659b1a077c7a1405b82220edc8b840298052040c00c8f3a8053040c00c8029006b15d415b81fb1b2500a608180191e7600a408180191ec900b60018cde8053040c00c80290aea020c0318f48805300a42ba810300322d547aa8c471c7a364c1ca81fb004e02f43c386eb00063d2404083fb08020d140168311057e45c40888381064e27941c9812b011e3542018cf4100063372014c10300323cec08180191eca040c00c802900fa00c2014c575005200d40db80e30152049c19c81e6806b040c00c80319e92040c00c802f804e364a014c10300322d52013c57502fd007e034847f04c600c405d80b703261bfc0ba8795012900760df828480372e34009c01304e6006a009c01d0036009c00f8013006a19d40328027003e004c01a839f003b016c07c401b804e007c0098035005e3f2c00e855b004e1fec00d801d004e007c009803501060a7a00ec01b005201b400f8027144e00a400d802f003e00740138013006a14643ee877f0eae01ac00282e7227101ae6d78faf121e3f1a014c02f0036009c00f8013006a0c241b5401b805e007c0138013006a006c014807d04a500a6013801f002600a400dc01b0002007c0098027005e00d40a4401b805e009c00f8013006a0e7c00f8027002614ac00d402f805e028c036808c805f00bc0358013003e023403e827a811b0004017806b056100be051808d00da)) (q (ReplayFast.packedGroup 5 0x3dcc45c8b61007e09c41c980e904710056020803d005e003c00a807d018201540044015807a00bc03d8f2d007a003c03d8065001a15d42e1803d00f6311c006804d02ea15d42e1803d003e020c03d8f491b260ba400a83711eee43fc37d83348083016401ec005001d007e0078005003d008e03d8022805f003c03d80051c7a003c002807b00ba003c002808300f6003402d8f4900c645742b883fb005e361c01e8f3e805f016c03d8083001e00140208f4900c615c42b6802f1ee23ddc1ae8f7480b70104007800502b201ec0188f3b0fb6364a020c00f000a01ec757800f000a01ec71e8041000a016603d8f3a807b098c23e83f703961eac62186fd21ea0e0c10f401f80f638f2007c08300f6003c0308e7900ce016c009806b00fe3b84036902500b2000462f801f007901ae03380771cf1016e033800f00f601840418e7904ba3d447a08d8b08f6016c02781fb1d4d019e03d807500f63d540078e7900f601846ee8083205600440ac804b018205cc77d825b08fa0412025c1fb11d2012c07c8c6b02ea0ca2007c07b001e38dc7248d5d1caa004c70f806700f601ac71b400f810601ec0078fe100fe3d04009806d00e63b82007c07b00ea01ec7aa8077001e03040b980551d79003e7fc807700f6003c23e8078801f004400780671bc901e603b8ddd04c200340fd82510c7e1d541fd870122ba45540338c4c80ef01ec03b80031de23d747f98dd7005607ec016906c80ef01ec03ac0131ea900b60168304808300340204073805a0942038c055018101ae00980388007003400140678aea00ca030c17d1e6501760128f5c8007000c06a405b8006035a029c00306b5013e00182888097000c2c2404180062aba01fc003126500de00191368067000c0f140318c463cb2016c0032251009e00187dc804b000c4f840198006048200bc0030d71003e0358f268007003c00180171eba001400c40038032005c00185630bc90066001800f152200fc07f40178102000c00785171521003e040855b002e003c0438018804701540324017802e003e007808100062d541dd805500b5005e040801902860034079811b019a08f40d88128801f004c0078017077603e200bc01900062d5400780030065003e0408019001e000c00b807500be01e40ac8077000a0184836401781022d2c0078159002e008c012807700e20b92012c0811696008c00b800f003200942b180711d5100960408b4b0006008c00b801900e23ada011c00f0032000c0118f3f0ac63cd2011c00f00060c5c2b18354802f003c040801900062a7c044815900ee053a007c0810006156c40280030d3a008c70480810032) (q (ReplayFast.packedGroup 4 0x40c01c909b00e6379a001c02b0002040c01c817b0006424484d8de702660b22001c02b0646000c00c80011bb237fc02b8df88007000400180351be9000e0288abe8003000c1918003000e05f402f8083000e000c1dd800100220a740098043004e1d5c0f981fb1b3e43946e840018106000c003805f0012000449185750026002c01982a2800315d4009800b005600040648069076a17f457b84d90751002e0608b4b00850026001805f000e000c2ba80090002056c06440098106001c008801300060eec0218923000232bc6498c27008e346a003c07b0041000e041807b007a3d2401e807b000e3d74001801e800f002401e80070052008c0074009800e00f400f802f001e020c03d800d1e4a3c8c6c280251eba07ec00b803700621ba488e872b22ba0fec0224007805e00f4003807b1e59001e00f803d00f600547ae847b001e020c003800914563d2a004c01f007a01ec00a80031eb9001e01e807b001e0194004801f007a01ec00a8f5d08f601040418f4902c60604608824f0ade06e4497800d0a42013c0fb811b0142001c0ae827102a619745ef85a0800f15bc0dc892f1822003416b801d01d2002c0038049070e0262004c03d00f600547ae8041003e003c041800d1ade03040048ea500a615bc0dc8c110eaa1484497824f018a) (ReplayFast.packedGroup 3 0x6000400281a11cd100160038013000600040028fe51b963b9401581fb005a412a002c00700020c2408f8309000e00040378309000e004c0018001000a3bcc0158073007500160028006800701ec0008f650006002400083230026002c0bd800500323762005c07105190026191813900160014004400b80023a32004c00900060c8c0008dd900963e92004c013064600045c6400386460004001801b000f01ec0008f648007000403d8f6500020c8c03780030002040c01c8323000e047c004802b0646037a004c1fb164e039a003c02b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35852 : (runProg 6 (evenMask 217) (s35852,get4 s35852 0) p35852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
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
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h73 h75 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35852 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3852,(R (R (R Z7707 u54 54) u89 89) u118 118),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1327,Z5695,Z1327,Z1327⟩,⟨Z2146,Z6672,Z2146,Z2146⟩,⟨Z3026,(R (R (R Z7278 u54 54) u74 74) u118 118),Z3026,Z3026⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5060,Z7785,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5845,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,(R (R Z7027 u54 54) u118 118),Z2318,Z2318⟩,⟨Z3191,(R Z7460 u77 77),Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6202 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7122 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3447,(R (R Z7541 u54 54) u118 118),Z3447,Z3447⟩⟩,⟨⟨Z1122,Z5439,Z1122,Z1122⟩,⟨Z1955,(R Z6468 u105 105),Z1955,Z1955⟩,⟨Z2797,(R Z7213 u74 74),Z2797,Z2797⟩,⟨Z3641,(R Z7635 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z267,Z3874,(R Z7729 u89 89),Z267⟩,⟨(R Z1385 u11 11),Z5730,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2200,Z6888,Z2200,Z2200⟩,⟨Z3074,(R Z7403 u77 77),Z3074,Z3074⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5089,(R (R Z7808 u54 54) u118 118),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1573 32),Z5867,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),(R Z7050 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,Z7489,Z3260,Z3260⟩⟩,⟨⟨(R u3 Z944 3),Z5263,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6314 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7139,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3493,Z7566,Z3493,Z3493⟩⟩,⟨⟨Z1167,Z5503,Z1167,Z1167⟩,⟨Z1993,Z6538,Z1993,Z1993⟩,⟨(R Z2835 u115 115),(R Z7229 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3680,Z7651,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z308,Z4763,(R Z7748 u105 105),Z308⟩,⟨(R u96 Z1445 96),Z5764,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z6959,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,(R Z7421 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z678,Z5135,(R Z7831 u105 105),Z678⟩,⟨(R u96 Z1606 96),Z6080,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),Z7082,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R Z7505 u105 105),Z3326,Z3326⟩⟩,⟨⟨Z1017,Z5306,Z1017,Z1017⟩,⟨(R u68 Z1853 68),Z6354,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,(R (R Z7158 u54 54) u118 118),Z2665,Z2665⟩,⟨Z3528,Z7588,Z3528,Z3528⟩⟩,⟨⟨Z1195,Z5564,Z1195,Z1195⟩,⟨Z2025,Z6586,Z2025,Z2025⟩,⟨Z2946,(R (R Z7245 u74 74) u89 89),Z2946,Z2946⟩,⟨Z3741,(R (R (R Z7668 u54 54) u105 105) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4926,(R Z7769 u105 105),(R Z375 u4 4)⟩,⟨Z1485,Z5815,Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R (R Z6996 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3150,(R (R Z7442 u77 77) u89 89),Z3150,Z3150⟩⟩,⟨⟨(R Z746 u11 11),Z5164,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1649 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R Z7102 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,Z7522,Z3397,Z3397⟩⟩,⟨⟨(R Z1064 u17 17),Z5402,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1899,Z6416,Z1899,Z1899⟩,⟨(R u49 Z2694 49),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3589,Z7609,Z3589,Z3589⟩⟩,⟨⟨(R u96 Z1235 96),Z5634,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z6626,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R Z7262 u74 74),Z2991,Z2991⟩,⟨Z3794,(R Z7688 u89 89),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3859,(R Z7711 u89 89),(R u68 Z185 68)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5701,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2162,(R (R Z6680 u54 54) u118 118),Z2162,Z2162⟩,⟨Z3035,(R (R (R Z7283 u54 54) u74 74) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u75 (R u73 Z542 73) 75),Z5064,(R (R Z7790 u54 54) u118 118),(R u75 (R u73 Z542 73) 75)⟩,⟨(R u32 Z1534 32),Z5851,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2342 u105 105),(R (R Z7038 u74 74) u77 77),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R Z3208 u118 118),(R Z7466 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5230,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u97 97),(R (R (R Z6214 u54 54) u74 74) u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2479 112),(R Z7127 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,Z7545,Z3454,Z3454⟩⟩,⟨⟨Z1129,Z5459,Z1129,Z1129⟩,⟨Z1968,Z6491,Z1968,Z1968⟩,⟨(R Z2813 u51 51),(R Z7217 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3652,(R Z7639 u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3878,Z7735,(R (R Z272 u2 2) u5 5)⟩,⟨Z1404,Z5738,Z1404,Z1404⟩,⟨(R Z2211 u11 11),(R (R Z6896 u54 54) u118 118),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3080,(R Z7407 u77 77),Z3080,Z3080⟩⟩,⟨⟨(R u68 Z611 68),Z5100,Z7813,(R u68 Z611 68)⟩,⟨(R u32 Z1577 32),Z5872,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),(R Z7069 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7493,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5267,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1819,(R (R Z6322 u77 77) u105 105),Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z7143,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,Z7570,Z3500,Z3500⟩⟩,⟨⟨Z1177,Z5534,Z1177,Z1177⟩,⟨Z2002,(R (R Z6550 u54 54) u118 118),Z2002,Z2002⟩,⟨Z2846,(R (R (R Z7233 u54 54) u74 74) u118 118),Z2846,Z2846⟩,⟨Z3699,(R (R Z7655 u54 54) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z320,Z4800,(R Z7752 u105 105),Z320⟩,⟨(R u96 Z1452 96),Z5771,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6971 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z7425 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z694,Z5140,Z7837,Z694⟩,⟨(R u32 Z1629 32),(R Z6102 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z7086,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,Z7509,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z1023 68),Z5362,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1858,(R (R Z6382 u54 54) u118 118),Z1858,Z1858⟩,⟨Z2670,(R (R Z7165 u54 54) u118 118),Z2670,Z2670⟩,⟨Z3542,(R (R Z7592 u54 54) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u32 Z1203 32),Z5585,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z6599,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,(R Z7249 u74 74),Z2965,Z2965⟩,⟨Z3760,(R Z7672 u105 105),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z380 68),Z4959,Z7773,(R u68 Z380 68)⟩,⟨Z1501,Z5824,Z1501,Z1501⟩,⟨Z2295,Z7003,Z2295,Z2295⟩,⟨Z3155,(R (R Z7446 u77 77) u105 105),Z3155,Z3155⟩⟩,⟨⟨(R u75 Z767 75),Z5178,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1653 96),Z6160,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z7108,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3417,(R (R Z7526 u54 54) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z1070,Z5416,Z1070,Z1070⟩,⟨(R (R Z1919 u69 69) u97 97),Z6428,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2705 u54 54),(R (R Z7199 u74 74) u77 77),(R Z2705 u54 54),(R Z2705 u54 54)⟩,⟨Z3614,(R Z7615 u105 105),Z3614,Z3614⟩⟩,⟨⟨(R u96 Z1242 96),Z5649,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z6636 u54 54) u105 105) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2996,(R Z7266 u74 74),Z2996,Z2996⟩,⟨Z3823,(R (R (R Z7692 u54 54) u89 89) u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3863,(R (R Z7717 u89 89) u105 105),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5705,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6688 u54 54) u118 118),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R Z3047 u115 115),(R Z7287 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u75 (R u73 Z550 73) 75),Z5068,(R Z7797 u105 105),(R u75 (R u73 Z550 73) 75)⟩,⟨(R u96 Z1548 96),Z5857,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7042 u74 74) u89 89),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3228,(R (R Z7472 u77 77) u105 105),Z3228,Z3228⟩⟩,⟨⟨Z922,Z5247,Z922,Z922⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6230 u74 74),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),Z7131,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,(R (R Z7552 u54 54) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R Z1144 u118 118),Z5477,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1976 u118 118),(R Z6512 u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2821,(R Z7221 u74 74),Z2821,Z2821⟩,⟨Z3660,Z7643,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3882,Z7739,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1420 32),Z5744,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),(R Z6914 u74 74),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3092,(R Z7411 u77 77),Z3092,Z3092⟩⟩,⟨⟨Z634,Z5108,(R Z7822 u105 105),Z634⟩,⟨(R u32 Z1581 32),(R (R Z5934 u54 54) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),(R Z7073 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7497,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z989,Z5287,Z989,Z989⟩,⟨(R Z1840 u4 4),(R (R (R Z6332 u54 54) u77 77) u118 118),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2628,Z7148,Z2628,Z2628⟩,⟨Z3512,Z7577,Z3512,Z3512⟩⟩,⟨⟨Z1186,Z5541,Z1186,Z1186⟩,⟨Z2014,Z6569,Z2014,Z2014⟩,⟨(R Z2866 u54 54),(R Z7237 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3706,Z7659,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z346,Z4854,(R (R Z7759 u54 54) u118 118),Z346⟩,⟨Z1472,Z5785,Z1472,Z1472⟩,⟨(R u48 Z2261 48),Z6976,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3132,(R Z7430 u77 77),Z3132,Z3132⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5144,(R (R Z7845 u54 54) u118 118),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1640 32),(R Z6128 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2411 48),(R (R Z7090 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3372,(R Z7513 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1029 68),Z5381,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1871,Z6392,Z1871,Z1871⟩,⟨Z2674,Z7170,Z2674,Z2674⟩,⟨Z3557,Z7597,Z3557,Z3557⟩⟩,⟨⟨(R u32 Z1212 32),Z5598,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6606,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z7253 u74 74),Z2978,Z2978⟩,⟨Z3764,(R (R Z7678 u54 54) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z403,Z5007,(R (R (R Z7777 u54 54) u105 105) u118 118),Z403⟩,⟨(R (R Z1515 u77 77) u89 89),Z5830,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2308,Z7007,Z2308,Z2308⟩,⟨Z3164,(R Z7451 u77 77),Z3164,Z3164⟩⟩,⟨⟨Z777,Z5185,Z777,Z777⟩,⟨(R u96 Z1657 96),(R Z6178 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),Z7114,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z7531,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5431,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨(R u113 Z2724 113),(R Z7203 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3618,(R (R Z7623 u54 54) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5671,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R Z6644 u105 105),Z2084,Z2084⟩,⟨Z3005,(R Z7270 u74 74),Z3005,Z3005⟩,⟨Z3829,(R Z7696 u89 89),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z3869,(R (R (R Z7724 u54 54) u89 89) u118 118),Z247⟩,⟨Z1371,Z5712,Z1371,Z1371⟩,⟨(R Z2188 u74 74),Z6702,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3052,(R Z7398 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5072,(R Z7801 u105 105),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1558 96),Z5863,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R (R Z7046 u74 74) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3236,(R (R (R Z7481 u54 54) u77 77) u118 118),Z3236,Z3236⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5259,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u3 Z1783 3),(R Z6304 u77 77),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7135,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3465,(R (R Z7560 u54 54) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1148,Z5487,Z1148,Z1148⟩,⟨Z1988,(R Z6524 u89 89),Z1988,Z1988⟩,⟨Z2828,(R Z7225 u74 74),Z2828,Z2828⟩,⟨Z3670,(R (R Z7647 u54 54) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3886,(R (R Z7743 u54 54) u118 118),(R Z299 u66 66)⟩,⟨(R u32 Z1431 32),Z5749,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2235 75),(R (R (R Z6941 u54 54) u77 77) u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3104,(R Z7415 u77 77),Z3104,Z3104⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5122,(R (R (R Z7826 u54 54) u105 105) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),(R Z6060 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R Z7078 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3318,(R Z7501 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R Z1010 u4 4),Z5298,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1846,(R Z6342 u77 77),Z1846,Z1846⟩,⟨Z2648,(R Z7152 u105 105),Z2648,Z2648⟩,⟨Z3521,(R Z7582 u89 89),Z3521,Z3521⟩⟩,⟨⟨Z1190,Z5560,Z1190,Z1190⟩,⟨Z2019,(R Z6576 u105 105),Z2019,Z2019⟩,⟨(R u113 Z2921 113),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3719,Z7663,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4903,Z7763,(R Z351 u67 67)⟩,⟨Z1478,Z5811,Z1478,Z1478⟩,⟨(R u112 Z2275 112),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3139,(R (R Z7438 u77 77) u89 89),Z3139,Z3139⟩⟩,⟨⟨Z724,Z5150,Z7850,Z724⟩,⟨(R u96 Z1645 96),Z6140,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z7094,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3380,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z1042,Z5391,Z1042,Z1042⟩,⟨(R (R Z1893 u5 5) u33 33),Z6404,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2679 u115 115),(R (R (R Z7191 u74 74) u77 77) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3564,Z7602,Z3564,Z3564⟩⟩,⟨⟨(R u32 Z1219 32),Z5618,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6616,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R (R Z7258 u74 74) u105 105),Z2985,Z2985⟩,⟨Z3771,Z7682,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z478,Z5056,(R Z7781 u105 105),Z478⟩,⟨Z1519,Z5836,Z1519,Z1519⟩,⟨Z2312,(R (R (R Z7017 u54 54) u105 105) u118 118),Z2312,Z2312⟩,⟨Z3181,(R (R (R Z7456 u54 54) u77 77) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5192,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6194 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7118 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,Z7536,Z3439,Z3439⟩⟩,⟨⟨Z1100,Z5435,Z1100,Z1100⟩,⟨(R Z1948 u54 54),(R Z6452 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2789,(R Z7209 u74 74),Z2789,Z2789⟩,⟨Z3633,Z7627,Z3633,Z3633⟩⟩,⟨⟨Z1309,Z5686,Z1309,Z1309⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6656 u54 54) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7274 u74 74) u105 105),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3842,(R (R (R Z7700 u54 54) u89 89) u118 118),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3854,(R Z7708 u89 89),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1333,Z5696,Z1333,Z1333⟩,⟨Z2153,(R (R Z6674 u54 54) u118 118),Z2153,Z2153⟩,⟨Z3028,(R Z7279 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R Z485 u2 2),Z5061,(R (R Z7787 u54 54) u118 118),(R Z485 u2 2)⟩,⟨(R u32 Z1531 32),Z5846,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R (R Z7028 u54 54) u118 118),Z2319,Z2319⟩,⟨Z3194,(R Z7462 u77 77),Z3194,Z3194⟩⟩,⟨⟨Z883,Z5221,Z883,Z883⟩,⟨Z1749,(R (R Z6206 u74 74) u105 105),Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R (R (R Z7123 u54 54) u89 89) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3449,Z7542,Z3449,Z3449⟩⟩,⟨⟨Z1124,Z5440,Z1124,Z1124⟩,⟨Z1957,(R (R Z6474 u54 54) u118 118),Z1957,Z1957⟩,⟨Z2801,(R Z7214 u74 74),Z2801,Z2801⟩,⟨Z3644,(R (R Z7636 u89 89) u105 105),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3875,(R Z7732 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R u75 Z1394 75),Z5731,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2201,Z6889,Z2201,Z2201⟩,⟨Z3075,(R (R Z7404 u77 77) u105 105),Z3075,Z3075⟩⟩,⟨⟨(R Z591 u4 4),Z5091,(R (R Z7809 u54 54) u118 118),(R Z591 u4 4)⟩,⟨(R u32 Z1574 32),Z5869,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R Z7051 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3261,(R Z7490 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u3 Z953 3),Z5264,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6315 u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2550 113),(R (R Z7140 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7567 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1173,Z5508,Z1173,Z1173⟩,⟨Z1996,(R Z6542 u105 105),Z1996,Z1996⟩,⟨(R Z2836 u115 115),(R Z7230 u74 74),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3684,Z7652,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z309,Z4767,(R (R (R Z7749 u54 54) u105 105) u118 118),Z309⟩,⟨(R u96 Z1446 96),Z5765,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z6960 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3113,(R Z7422 u77 77),Z3113,Z3113⟩⟩,⟨⟨Z679,Z5137,(R (R Z7833 u54 54) u118 118),Z679⟩,⟨(R u96 Z1607 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z7083,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩,⟨⟨(R u68 Z1018 68),Z5309,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1854 68),Z6362,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z7160,Z2667,Z2667⟩,⟨Z3531,Z7589,Z3531,Z3531⟩⟩,⟨⟨Z1196,Z5565,Z1196,Z1196⟩,⟨Z2027,Z6588,Z2027,Z2027⟩,⟨Z2958,(R (R Z7246 u74 74) u89 89),Z2958,Z2958⟩,⟨Z3756,(R Z7669 u105 105),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z377,Z4930,Z7770,Z377⟩,⟨Z1486,Z5816,Z1486,Z1486⟩,⟨(R u112 Z2286 112),Z6997,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,(R (R Z7443 u77 77) u89 89),Z3152,Z3152⟩⟩,⟨⟨(R Z747 u11 11),Z5167,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1650 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),Z7104,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z7523,Z3399,Z3399⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5411,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1905,Z6420,Z1905,Z1905⟩,⟨(R u49 Z2698 49),(R (R Z7196 u74 74) u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3595,Z7611,Z3595,Z3595⟩⟩,⟨⟨(R u96 Z1236 96),Z5635,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6628,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2993,(R Z7263 u74 74),Z2993,Z2993⟩,⟨Z3801,(R Z7689 u89 89),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3860,(R (R (R (R Z7713 u54 54) u89 89) u105 105) u118 118),(R u68 Z186 68)⟩,⟨(R Z1355 u89 89),Z5702,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2176,(R (R Z6682 u54 54) u118 118),Z2176,Z2176⟩,⟨Z3037,(R (R (R Z7284 u54 54) u74 74) u118 118),Z3037,Z3037⟩⟩,⟨⟨(R u75 Z544 75),Z5065,Z7792,(R u75 Z544 75)⟩,⟨(R u32 Z1535 32),Z5852,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7039 u74 74),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨(R Z3210 u118 118),(R Z7467 u77 77),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5236,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6216 u54 54) u74 74) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),Z7128,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,(R (R (R Z7547 u54 54) u105 105) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1133,Z5460,Z1133,Z1133⟩,⟨(R Z1971 u118 118),Z6492,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2815,(R Z7218 u74 74),Z2815,Z2815⟩,⟨Z3654,(R Z7640 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z287,Z3879,(R (R Z7736 u54 54) u118 118),Z287⟩,⟨(R u75 Z1406 75),Z5741,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2214 u11 11),(R (R Z6902 u74 74) u77 77),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3081,(R Z7408 u77 77),Z3081,Z3081⟩⟩,⟨⟨Z621,Z5101,Z7814,Z621⟩,⟨(R u32 Z1578 32),Z5883,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),(R Z7070 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7494 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5270,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1821,(R (R Z6324 u77 77) u105 105),Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z7144,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,(R Z7571 u105 105),Z3503,Z3503⟩⟩,⟨⟨Z1178,Z5537,Z1178,Z1178⟩,⟨Z2004,(R (R Z6552 u54 54) u118 118),Z2004,Z2004⟩,⟨(R Z2862 u54 54),(R Z7234 u74 74),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3701,Z7656,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z334,Z4808,(R Z7753 u105 105),Z334⟩,⟨(R u96 Z1457 96),Z5772,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6972,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3125,(R Z7426 u77 77),Z3125,Z3125⟩⟩,⟨⟨Z695,Z5141,Z7838,Z695⟩,⟨(R u32 Z1631 32),(R Z6110 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),Z7087,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,Z7510,Z3337,Z3337⟩⟩,⟨⟨Z1024,Z5368,Z1024,Z1024⟩,⟨(R u68 Z1859 68),(R (R Z6384 u54 54) u118 118),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,(R (R Z7166 u54 54) u118 118),Z2671,Z2671⟩,⟨Z3543,Z7593,Z3543,Z3543⟩⟩,⟨⟨(R u32 Z1206 32),Z5586,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z6600,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7250 u74 74) u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3761,(R (R Z7673 u54 54) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z386 68),Z4980,Z7774,(R u68 Z386 68)⟩,⟨Z1507,Z5825,Z1507,Z1507⟩,⟨Z2302,(R (R Z7004 u54 54) u118 118),Z2302,Z2302⟩,⟨Z3156,(R (R (R Z7448 u54 54) u77 77) u118 118),Z3156,Z3156⟩⟩,⟨⟨(R u75 Z768 75),Z5180,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1654 96),Z6164,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),Z7109,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3418,Z7527,Z3418,Z3418⟩⟩,⟨⟨Z1077,Z5417,Z1077,Z1077⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6430 u54 54) u118 118),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2718 113),(R (R Z7200 u74 74) u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3615,(R Z7617 u105 105),Z3615,Z3615⟩⟩,⟨⟨(R u96 Z1245 96),Z5652,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R Z6638 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2997,(R (R (R Z7267 u54 54) u74 74) u118 118),Z2997,Z2997⟩,⟨Z3825,(R Z7693 u89 89),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3864,(R (R (R Z7718 u54 54) u89 89) u118 118),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R Z1359 u74 74),Z5706,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2185 u74 74) u105 105),Z6692,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨(R Z3049 u115 115),(R Z7288 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u75 (R u73 Z551 73) 75),Z5069,(R (R (R Z7798 u54 54) u105 105) u118 118),(R u75 (R u73 Z551 73) 75)⟩,⟨(R u96 Z1549 96),Z5859,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7043 u74 74),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3233,(R (R (R Z7474 u54 54) u77 77) u118 118),Z3233,Z3233⟩⟩,⟨⟨Z924,Z5253,Z924,Z924⟩,⟨Z1765,(R Z6294 u77 77),Z1765,Z1765⟩,⟨(R u112 Z2484 112),(R (R Z7132 u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R (R Z7557 u54 54) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R Z1145 u118 118),Z5480,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1977,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1977,Z1977⟩,⟨Z2822,(R (R (R Z7222 u54 54) u74 74) u118 118),Z2822,Z2822⟩,⟨Z3665,Z7644,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3883,Z7740,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1425 32),Z5745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,(R Z6916 u74 74),Z2232,Z2232⟩,⟨Z3100,(R (R Z7412 u77 77) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5110,(R (R (R Z7823 u54 54) u105 105) u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5951,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),(R (R Z7075 u77 77) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7498,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z993,Z5288,Z993,Z993⟩,⟨(R Z1843 u4 4),(R Z6336 u77 77),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2645,Z7149,Z2645,Z2645⟩,⟨Z3514,(R Z7579 u89 89),Z3514,Z3514⟩⟩,⟨⟨Z1187,Z5543,Z1187,Z1187⟩,⟨Z2015,Z6570,Z2015,Z2015⟩,⟨(R Z2890 u118 118),(R (R Z7238 u74 74) u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3708,(R Z7660 u105 105),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4858,(R (R Z7760 u54 54) u118 118),(R (R Z347 u67 67) u69 69)⟩,⟨Z1474,Z5787,Z1474,Z1474⟩,⟨(R u112 Z2269 112),(R (R Z6977 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3133,(R (R Z7434 u77 77) u89 89),Z3133,Z3133⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5145,(R (R Z7846 u54 54) u118 118),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1642 32),Z6131,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z7091,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R Z7514 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z1030,Z5386,Z1030,Z1030⟩,⟨Z1873,Z6394,Z1873,Z1873⟩,⟨(R Z2675 u115 115),(R (R Z7188 u74 74) u77 77),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3559,(R Z7598 u105 105),Z3559,Z3559⟩⟩,⟨⟨(R u32 Z1215 32),Z5601,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R (R Z6610 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2979,(R Z7255 u74 74),Z2979,Z2979⟩,⟨Z3765,(R (R Z7679 u54 54) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z471,Z5024,(R Z7778 u105 105),Z471⟩,⟨(R Z1516 u77 77),Z5831,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2309,Z7008,Z2309,Z2309⟩,⟨Z3165,(R Z7452 u77 77),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5186,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6180 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),Z7115,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3434,(R Z7532 u105 105),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5432,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1925,Z6444,Z1925,Z1925⟩,⟨(R u113 Z2725 113),(R Z7205 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3619,(R (R Z7624 u54 54) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6648 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3006,(R Z7271 u74 74),Z3006,Z3006⟩,⟨Z3830,(R Z7697 u89 89),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3870,(R (R (R Z7725 u54 54) u89 89) u118 118),Z261⟩,⟨Z1373,Z5720,Z1373,Z1373⟩,⟨Z2189,Z6710,Z2189,Z2189⟩,⟨Z3054,(R Z7399 u77 77),Z3054,Z3054⟩⟩,⟨⟨Z565,Z5077,(R Z7802 u105 105),Z565⟩,⟨(R u96 Z1559 96),Z5864,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R Z7047 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3248,(R (R (R Z7482 u54 54) u77 77) u118 118),Z3248,Z3248⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5260,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6308 u77 77) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2507 113),Z7136,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,Z7561,Z3467,Z3467⟩⟩,⟨⟨Z1160,Z5499,Z1160,Z1160⟩,⟨Z1989,(R Z6528 u89 89),Z1989,Z1989⟩,⟨Z2829,(R Z7226 u74 74),Z2829,Z2829⟩,⟨Z3672,Z7648,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z300,Z4751,Z7744,Z300⟩,⟨(R u32 Z1432 32),Z5750,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2236 u105 105),Z6950,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3105,(R (R Z7416 u77 77) u105 105),Z3105,Z3105⟩⟩,⟨⟨Z671,Z5126,(R Z7827 u105 105),Z671⟩,⟨(R u96 Z1602 96),Z6063,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),(R Z7079 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3320,Z7502,Z3320,Z3320⟩⟩,⟨⟨(R Z1014 u4 4),Z5303,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1847,(R Z6344 u77 77),Z1847,Z1847⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7153 u54 54) u105 105) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3522,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z1191,Z5561,Z1191,Z1191⟩,⟨Z2021,Z6580,Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R (R Z7242 u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3733,Z7664,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4904,Z7764,(R (R Z352 u67 67) u69 69)⟩,⟨Z1482,Z5812,Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R Z6988 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3143,(R (R (R (R Z7439 u54 54) u77 77) u89 89) u118 118),Z3143,Z3143⟩⟩,⟨⟨Z738,Z5152,Z7851,Z738⟩,⟨(R u96 Z1646 96),(R Z6142 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z7096 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,(R Z7519 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z1044,Z5393,Z1044,Z1044⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6408 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2681,(R (R Z7192 u74 74) u77 77),Z2681,Z2681⟩,⟨Z3572,(R Z7605 u105 105),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1221 32),Z5620,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6618,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R Z7259 u74 74),Z2988,Z2988⟩,⟨Z3773,Z7683,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5057,(R (R Z7782 u54 54) u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),Z5837,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,(R Z7018 u105 105),Z2313,Z2313⟩,⟨(R Z3182 u54 54),(R Z7457 u77 77),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5203,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6196 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2472 112),(R Z7119 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3441,Z7538,Z3441,Z3441⟩⟩,⟨⟨Z1101,Z5436,Z1101,Z1101⟩,⟨(R Z1950 u54 54),Z6458,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2790,(R (R (R Z7210 u54 54) u74 74) u118 118),Z2790,Z2790⟩,⟨Z3635,Z7629,Z3635,Z3635⟩⟩,⟨⟨Z1315,Z5690,Z1315,Z1315⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7275 u74 74) u105 105),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3847,(R Z7702 u89 89),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3855,(R Z7709 u89 89),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1348,Z5699,Z1348,Z1348⟩,⟨Z2156,(R (R Z6676 u54 54) u118 118),Z2156,Z2156⟩,⟨Z3031,(R Z7281 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R u75 (R u73 Z539 73) 75),Z5062,(R (R Z7788 u54 54) u118 118),(R u75 (R u73 Z539 73) 75)⟩,⟨(R u32 Z1532 32),Z5847,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R (R Z7029 u54 54) u118 118),Z2329,Z2329⟩,⟨Z3203,(R (R (R Z7463 u54 54) u77 77) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z894,Z5224,Z894,Z894⟩,⟨Z1750,(R (R Z6208 u74 74) u105 105),Z1750,Z1750⟩,⟨(R u112 Z2477 112),(R Z7124 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3451,Z7543,Z3451,Z3451⟩⟩,⟨⟨Z1126,Z5442,Z1126,Z1126⟩,⟨Z1959,(R (R Z6475 u54 54) u118 118),Z1959,Z1959⟩,⟨Z2802,(R Z7215 u74 74),Z2802,Z2802⟩,⟨Z3647,(R Z7637 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3876,Z7733,(R (R Z269 u2 2) u5 5)⟩,⟨Z1395,Z5732,Z1395,Z1395⟩,⟨Z2203,(R Z6890 u89 89),Z2203,Z2203⟩,⟨Z3077,(R Z7405 u77 77),Z3077,Z3077⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5096,(R (R Z7810 u54 54) u118 118),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1575 32),Z5870,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z7052 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3262,Z7491,Z3262,Z3262⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5265,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6319 u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2551 113),Z7141,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7568,Z3496,Z3496⟩⟩,⟨⟨Z1174,Z5521,Z1174,Z1174⟩,⟨Z1998,Z6546,Z1998,Z1998⟩,⟨(R Z2838 u115 115),(R (R Z7231 u74 74) u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3688,(R Z7653 u105 105),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z310,Z4773,(R Z7750 u105 105),Z310⟩,⟨(R u96 Z1450 96),Z5767,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6961,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3114,(R (R Z7423 u77 77) u89 89),Z3114,Z3114⟩⟩,⟨⟨Z688,Z5138,(R (R Z7834 u54 54) u118 118),Z688⟩,⟨(R u96 Z1608 96),Z6090,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R Z7084 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,(R (R Z7507 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z1019,Z5312,Z1019,Z1019⟩,⟨Z1856,(R Z6374 u105 105),Z1856,Z1856⟩,⟨Z2668,(R (R Z7163 u54 54) u118 118),Z2668,Z2668⟩,⟨Z3536,(R Z7590 u105 105),Z3536,Z3536⟩⟩,⟨⟨Z1198,Z5573,Z1198,Z1198⟩,⟨Z2028,Z6590,Z2028,Z2028⟩,⟨Z2959,(R (R Z7247 u74 74) u89 89),Z2959,Z2959⟩,⟨Z3758,(R Z7670 u105 105),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4932,(R (R Z7771 u54 54) u118 118),(R Z378 u4 4)⟩,⟨Z1489,Z5820,Z1489,Z1489⟩,⟨(R u112 Z2287 112),Z6999,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,(R Z7444 u77 77),Z3153,Z3153⟩⟩,⟨⟨Z748,Z5172,Z748,Z748⟩,⟨(R u96 Z1651 96),Z6156,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),Z7106,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3412,(R Z7524 u105 105),Z3412,Z3412⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5412,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1911,(R Z6422 u105 105),Z1911,Z1911⟩,⟨(R u49 Z2699 49),(R (R (R (R Z7197 u54 54) u74 74) u77 77) u118 118),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3596,(R (R (R Z7613 u54 54) u105 105) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u96 Z1238 96),Z5637,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z6632 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2994,(R Z7264 u74 74),Z2994,Z2994⟩,⟨Z3820,(R (R Z7690 u89 89) u105 105),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3861,(R (R Z7714 u89 89) u105 105),(R u68 Z187 68)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5703,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2179,(R (R Z6684 u54 54) u118 118),Z2179,Z2179⟩,⟨Z3044,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z545 75),Z5066,Z7793,(R u75 Z545 75)⟩,⟨(R u96 Z1546 96),Z5855,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7040 u74 74),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3211,(R (R (R (R Z7469 u54 54) u77 77) u105 105) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5240,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6224 u74 74),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),Z7129,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,(R Z7548 u105 105),Z3456,Z3456⟩⟩,⟨⟨Z1138,Z5463,Z1138,Z1138⟩,⟨Z1972,(R Z6504 u89 89),Z1972,Z1972⟩,⟨Z2816,(R Z7219 u74 74),Z2816,Z2816⟩,⟨Z3656,(R Z7641 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z289,Z3880,Z7737,Z289⟩,⟨(R Z1408 u89 89),Z5742,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2223,(R Z6907 u74 74),Z2223,Z2223⟩,⟨Z3082,(R Z7409 u77 77),Z3082,Z3082⟩⟩,⟨⟨Z622,Z5103,(R (R (R Z7818 u54 54) u105 105) u118 118),Z622⟩,⟨(R u32 Z1579 32),(R Z5887 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7495,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5272,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1830,(R Z6328 u77 77),Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z7146,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,(R (R Z7573 u54 54) u118 118),Z3506,Z3506⟩⟩,⟨⟨Z1184,Z5538,Z1184,Z1184⟩,⟨Z2007,Z6556,Z2007,Z2007⟩,⟨(R Z2864 u54 54),(R Z7235 u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3703,Z7657,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z335,Z4831,(R (R Z7754 u54 54) u118 118),Z335⟩,⟨(R u96 Z1458 96),Z5778,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z6973,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3130 u57 57),(R Z7428 u77 77),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z697,Z5142,(R (R Z7843 u54 54) u118 118),Z697⟩,⟨(R u32 Z1636 32),Z6118,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R Z7088 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,Z7511,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z1025 68),Z5374,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1860 68),Z6386,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,Z7168,Z2672,Z2672⟩,⟨Z3553,Z7594,Z3553,Z3553⟩⟩,⟨⟨(R u32 Z1209 32),Z5591,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R Z6602 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7251 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3762,Z7674,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5001,Z7775,(R u68 Z391 68)⟩,⟨(R (R Z1513 u77 77) u89 89),Z5826,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨Z2304,Z7005,Z2304,Z2304⟩,⟨Z3157,(R Z7449 u77 77),Z3157,Z3157⟩⟩,⟨⟨Z770,Z5183,Z770,Z770⟩,⟨(R u96 Z1655 96),Z6168,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2459 48),Z7110,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3420,Z7528,Z3420,Z3420⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5418,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6432 u54 54) u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2719 113),(R (R Z7201 u74 74) u77 77),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3616,(R (R Z7618 u54 54) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z1255,Z5658,Z1255,Z1255⟩,⟨(R u112 Z2074 112),(R Z6640 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2998,(R Z7268 u74 74),Z2998,Z2998⟩,⟨Z3827,(R Z7694 u89 89),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3866,(R Z7719 u89 89),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1360,Z5707,Z1360,Z1360⟩,⟨(R (R Z2186 u74 74) u105 105),Z6696,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨(R Z3050 u115 115),(R Z7289 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u75 (R u73 Z554 73) 75),Z5070,(R Z7799 u105 105),(R u75 (R u73 Z554 73) 75)⟩,⟨(R u96 Z1556 96),Z5861,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R Z7044 u74 74),Z2348,Z2348⟩,⟨Z3234,(R (R (R Z7479 u54 54) u77 77) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z927,Z5255,Z927,Z927⟩,⟨Z1770,(R Z6300 u77 77),Z1770,Z1770⟩,⟨(R u112 Z2485 112),Z7133,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,(R (R Z7558 u54 54) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R Z1146 u118 118),Z5483,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1978,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1978,Z1978⟩,⟨Z2823,(R Z7223 u74 74),Z2823,Z2823⟩,⟨Z3666,(R Z7645 u105 105),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3884,(R Z7741 u105 105),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2233 75),(R Z6936 u77 77),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3101,(R Z7413 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5116,(R (R (R Z7824 u54 54) u105 105) u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6042 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),(R Z7076 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7499,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1002,Z5291,Z1002,Z1002⟩,⟨(R Z1844 u4 4),(R Z6338 u77 77),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2646,Z7150,Z2646,Z2646⟩,⟨Z3515,(R Z7580 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z1188,Z5547,Z1188,Z1188⟩,⟨Z2016,Z6571,Z2016,Z2016⟩,⟨Z2891,(R (R Z7239 u74 74) u89 89),Z2891,Z2891⟩,⟨Z3710,Z7661,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4875,(R (R Z7761 u54 54) u118 118),(R (R Z348 u67 67) u69 69)⟩,⟨Z1476,Z5788,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6979,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3134,(R (R Z7435 u77 77) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R Z721 u77 77),Z5146,(R (R Z7847 u54 54) u118 118),(R Z721 u77 77)⟩,⟨(R u96 Z1643 96),Z6134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z7092,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3376,(R (R Z7515 u89 89) u105 105),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1031 68),Z5388,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1874,Z6402,Z1874,Z1874⟩,⟨(R Z2676 u115 115),(R (R Z7189 u74 74) u77 77),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3560,(R (R Z7600 u54 54) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u32 Z1216 32),Z5603,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),(R (R Z6612 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2982,(R Z7256 u74 74),Z2982,Z2982⟩,⟨Z3767,(R (R Z7680 u54 54) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z472,Z5028,(R Z7779 u105 105),Z472⟩,⟨(R (R Z1517 u77 77) u89 89),Z5832,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨Z2310,(R (R Z7011 u54 54) u118 118),Z2310,Z2310⟩,⟨(R Z3179 u54 54),(R Z7453 u77 77),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5189,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R (R Z6190 u74 74) u89 89),Z1712,Z1712⟩,⟨(R u48 Z2466 48),Z7116,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,(R (R Z7534 u54 54) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z1095,Z5433,Z1095,Z1095⟩,⟨Z1931,Z6446,Z1931,Z1931⟩,⟨(R u113 Z2726 113),(R Z7206 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3620,(R (R Z7625 u54 54) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5681,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6652 u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R (R Z7272 u74 74) u105 105),Z3009,Z3009⟩,⟨Z3831,(R (R Z7698 u89 89) u105 105),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3871,(R (R (R Z7726 u54 54) u89 89) u118 118),Z262⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨Z2191,Z6712,Z2191,Z2191⟩,⟨Z3055,(R Z7401 u77 77),Z3055,Z3055⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z5083,(R (R Z7803 u54 54) u118 118),(R (R Z587 u4 4) u11 11)⟩,⟨(R u96 Z1560 96),Z5865,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z7048 u54 54) u74 74) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3255,(R Z7485 u77 77),Z3255,Z3255⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5261,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1796,(R Z6310 u77 77),Z1796,Z1796⟩,⟨(R u113 Z2508 113),Z7137,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7562,Z3488,Z3488⟩⟩,⟨⟨Z1161,Z5501,Z1161,Z1161⟩,⟨Z1990,(R Z6532 u89 89),Z1990,Z1990⟩,⟨Z2833,(R (R Z7227 u74 74) u89 89),Z2833,Z2833⟩,⟨Z3675,Z7649,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4757,Z7746,(R u3 Z305 3)⟩,⟨(R u96 Z1440 96),Z5752,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R (R Z6954 u54 54) u118 118),Z2242,Z2242⟩,⟨Z3107,(R (R (R Z7418 u54 54) u77 77) u118 118),Z3107,Z3107⟩⟩,⟨⟨Z676,Z5127,(R Z7828 u105 105),Z676⟩,⟨(R u96 Z1603 96),(R Z6074 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R Z7080 u77 77),Z2401,Z2401⟩,⟨Z3322,Z7503,Z3322,Z3322⟩⟩,⟨⟨(R Z1015 u4 4),Z5304,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1848 68),(R Z6346 u77 77),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7155 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3524,(R Z7585 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z1193,Z5562,Z1193,Z1193⟩,⟨Z2022,(R (R Z6582 u54 54) u118 118),Z2022,Z2022⟩,⟨(R u113 Z2930 113),(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3735,Z7665,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z353,Z4910,Z7765,Z353⟩,⟨Z1483,Z5813,Z1483,Z1483⟩,⟨(R u112 Z2280 112),(R Z6991 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3144,(R (R Z7440 u77 77) u89 89),Z3144,Z3144⟩⟩,⟨⟨Z739,Z5156,Z739,Z739⟩,⟨(R u96 Z1647 96),(R Z6144 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z7097,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,(R Z7520 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1051,Z5394,Z1051,Z1051⟩,⟨(R (R Z1896 u5 5) u33 33),Z6413,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),(R (R Z7193 u74 74) u77 77),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3578,(R (R Z7607 u54 54) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u96 Z1229 96),Z5621,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z6622,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2989,(R (R (R Z7260 u54 54) u74 74) u118 118),Z2989,Z2989⟩,⟨Z3774,Z7684,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5058,Z7783,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z5841,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R Z7021 u105 105),Z2314,Z2314⟩,⟨(R Z3184 u54 54),(R Z7458 u77 77),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5209,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6198 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7120 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3445,(R Z7539 u105 105),Z3445,Z3445⟩⟩,⟨⟨(R Z1119 u54 54),Z5437,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1951,Z6460,Z1951,Z1951⟩,⟨Z2795,(R Z7211 u74 74),Z2795,Z2795⟩,⟨Z3637,(R Z7633 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z1316,Z5692,Z1316,Z1316⟩,⟨Z2144,Z6664,Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7276 u74 74) u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3848,(R Z7704 u89 89),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z3858,(R Z7710 u89 89),(R u68 Z184 68)⟩,⟨Z1351,Z5700,Z1351,Z1351⟩,⟨Z2159,(R (R Z6678 u54 54) u118 118),Z2159,Z2159⟩,⟨Z3032,(R Z7282 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u75 (R u73 Z541 73) 75),Z5063,(R (R Z7789 u54 54) u118 118),(R u75 (R u73 Z541 73) 75)⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,(R (R Z7030 u54 54) u118 118),Z2335,Z2335⟩,⟨(R Z3205 u118 118),(R Z7464 u77 77),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5227,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1755,(R Z6212 u74 74),Z1755,Z1755⟩,⟨(R u112 Z2478 112),(R Z7125 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,Z7544,Z3452,Z3452⟩⟩,⟨⟨Z1127,Z5453,Z1127,Z1127⟩,⟨Z1963,(R (R Z6476 u54 54) u118 118),Z1963,Z1963⟩,⟨Z2807,(R (R Z7216 u74 74) u89 89),Z2807,Z2807⟩,⟨Z3649,(R (R (R Z7638 u54 54) u89 89) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3877,(R Z7734 u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨(R u75 Z1403 75),Z5733,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2206,Z6891,Z2206,Z2206⟩,⟨Z3078,(R (R (R Z7406 u54 54) u77 77) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5097,(R (R Z7811 u54 54) u118 118),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1576 32),Z5871,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z7068 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3264,Z7492,Z3264,Z3264⟩⟩,⟨⟨Z967,Z5266,Z967,Z967⟩,⟨Z1818,(R Z6320 u77 77),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7142,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,Z7569,Z3498,Z3498⟩⟩,⟨⟨Z1175,Z5529,Z1175,Z1175⟩,⟨Z1999,Z6548,Z1999,Z1999⟩,⟨(R Z2839 u115 115),(R Z7232 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3697,Z7654,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4779,(R Z7751 u105 105),(R u3 Z318 3)⟩,⟨(R u96 Z1451 96),Z5770,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R (R Z6966 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3115,(R Z7424 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z692,Z5139,(R (R Z7836 u54 54) u118 118),Z692⟩,⟨(R u32 Z1628 32),Z6092,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z7085,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,Z7508,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1021 68),Z5314,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1857 68),Z6380,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,(R (R Z7164 u54 54) u118 118),Z2669,Z2669⟩,⟨Z3540,Z7591,Z3540,Z3540⟩⟩,⟨⟨Z1199,Z5581,Z1199,Z1199⟩,⟨Z2030,Z6598,Z2030,Z2030⟩,⟨Z2962,(R Z7248 u74 74),Z2962,Z2962⟩,⟨Z3759,(R Z7671 u105 105),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4953,Z7772,(R Z379 u4 4)⟩,⟨Z1490,Z5823,Z1490,Z1490⟩,⟨Z2292,(R Z7002 u105 105),Z2292,Z2292⟩,⟨Z3154,(R Z7445 u77 77),Z3154,Z3154⟩⟩,⟨⟨(R Z749 u11 11),Z5173,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1652 96),Z6158,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R Z7107 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3415,Z7525,Z3415,Z3415⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5414,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1918 u97 97),(R Z6424 u105 105),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2700 49),(R (R Z7198 u74 74) u77 77),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3613,(R Z7614 u105 105),Z3613,Z3613⟩⟩,⟨⟨(R u96 Z1241 96),Z5641,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6634 u54 54) u105 105) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2995,(R (R Z7265 u74 74) u105 105),Z2995,Z2995⟩,⟨Z3821,(R Z7691 u89 89),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3862,(R (R Z7716 u89 89) u105 105),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5704,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2183 u105 105),(R (R Z6686 u54 54) u118 118),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R Z3046 u115 115),(R (R (R Z7286 u54 54) u74 74) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u75 Z548 75),Z5067,Z7794,(R u75 Z548 75)⟩,⟨(R u96 Z1547 96),Z5856,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2345 u77 77),(R Z7041 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3222,(R (R Z7470 u77 77) u105 105),Z3222,Z3222⟩⟩,⟨⟨Z920,Z5242,Z920,Z920⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6226 u74 74),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R Z7130 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,(R Z7551 u105 105),Z3458,Z3458⟩⟩,⟨⟨(R Z1143 u118 118),Z5468,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1974 u118 118),(R (R Z6508 u89 89) u105 105),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2817,(R (R Z7220 u74 74) u105 105),Z2817,Z2817⟩,⟨Z3658,(R Z7642 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z3881,Z7738,Z293⟩,⟨(R u32 Z1419 32),Z5743,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2224 75),(R (R (R Z6912 u54 54) u74 74) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3086,(R Z7410 u77 77),Z3086,Z3086⟩⟩,⟨⟨Z628,Z5104,(R Z7820 u105 105),Z628⟩,⟨(R u32 Z1580 32),Z5930,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R Z7072 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7496 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5280,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1832,(R (R (R Z6330 u54 54) u77 77) u118 118),Z1832,Z1832⟩,⟨(R Z2574 u118 118),(R (R Z7147 u54 54) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3510,Z7574,Z3510,Z3510⟩⟩,⟨⟨Z1185,Z5540,Z1185,Z1185⟩,⟨Z2010,Z6558,Z2010,Z2010⟩,⟨Z2865,(R Z7236 u74 74),Z2865,Z2865⟩,⟨Z3704,Z7658,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z336,Z4848,Z7755,Z336⟩,⟨Z1466,Z5783,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6975 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3131 u57 57),(R (R (R Z7429 u54 54) u77 77) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5143,(R (R Z7844 u54 54) u118 118),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1638 32),Z6120,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2410 48),Z7089,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,(R Z7512 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1027 68),Z5375,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1865,Z6390,Z1865,Z1865⟩,⟨Z2673,Z7169,Z2673,Z2673⟩,⟨Z3555,Z7596,Z3555,Z3555⟩⟩,⟨⟨(R u32 Z1210 32),Z5595,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z6604 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2973,(R (R (R Z7252 u54 54) u74 74) u118 118),Z2973,Z2973⟩,⟨Z3763,Z7677,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5005,(R Z7776 u105 105),(R u68 Z392 68)⟩,⟨(R Z1514 u89 89),Z5827,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2305,Z7006,Z2305,Z2305⟩,⟨Z3158,(R Z7450 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z774 u77 77),Z5184,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1656 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R Z7113 u54 54) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3432,Z7530,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5422,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6436,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2720 113),(R Z7202 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3617,Z7620,Z3617,Z3617⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5661,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2076 112),(R Z6642 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R Z7269 u74 74),Z2999,Z2999⟩,⟨Z3828,(R Z7695 u89 89),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3868,(R (R (R Z7723 u54 54) u89 89) u118 118),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1364,Z5710,Z1364,Z1364⟩,⟨(R (R Z2187 u74 74) u105 105),Z6700,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨(R Z3051 u115 115),(R Z7290 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 Z557 75),Z5071,(R Z7800 u105 105),(R u75 Z557 75)⟩,⟨(R u96 Z1557 96),Z5862,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R Z7045 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,(R (R (R Z7480 u54 54) u77 77) u118 118),Z3235,Z3235⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5258,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u3 Z1774 3),(R Z6302 u77 77),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2487 112),Z7134,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3464,(R (R Z7559 u54 54) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z1147 u118 118),Z5484,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1980,(R Z6520 u89 89),Z1980,Z1980⟩,⟨Z2827,(R Z7224 u74 74),Z2827,Z2827⟩,⟨Z3668,Z7646,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3885,Z7742,(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5748,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2234 75),(R Z6937 u77 77),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3103,(R Z7414 u77 77),Z3103,Z3103⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5120,(R (R (R Z7825 u54 54) u105 105) u118 118),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6044 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z7077 u54 54) u77 77) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7500,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1004,Z5293,Z1004,Z1004⟩,⟨Z1845,(R Z6340 u77 77),Z1845,Z1845⟩,⟨Z2647,Z7151,Z2647,Z2647⟩,⟨Z3517,(R (R Z7581 u89 89) u105 105),Z3517,Z3517⟩⟩,⟨⟨Z1189,Z5550,Z1189,Z1189⟩,⟨Z2018,Z6572,Z2018,Z2018⟩,⟨(R Z2892 u118 118),(R (R Z7240 u74 74) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3716,(R (R Z7662 u54 54) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4900,(R (R Z7762 u54 54) u118 118),(R (R Z349 u67 67) u69 69)⟩,⟨Z1477,Z5809,Z1477,Z1477⟩,⟨(R u112 Z2274 112),Z6980,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3137,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3137,Z3137⟩⟩,⟨⟨(R Z723 u74 74),Z5147,(R (R Z7848 u54 54) u118 118),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),Z6136,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z7093,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3378,(R Z7516 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z1037,Z5389,Z1037,Z1037⟩,⟨Z1879,Z6403,Z1879,Z1879⟩,⟨(R Z2678 u115 115),(R (R Z7190 u74 74) u77 77),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3561,Z7601,Z3561,Z3561⟩⟩,⟨⟨(R u32 Z1218 32),Z5610,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6614,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R Z7257 u74 74),Z2984,Z2984⟩,⟨Z3769,(R (R Z7681 u54 54) u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z475,Z5053,(R Z7780 u105 105),Z475⟩,⟨(R (R Z1518 u77 77) u89 89),Z5834,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨Z2311,Z7015,Z2311,Z2311⟩,⟨(R Z3180 u54 54),(R (R Z7454 u77 77) u105 105),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5191,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,(R (R Z6192 u74 74) u89 89),Z1723,Z1723⟩,⟨(R u48 Z2467 48),Z7117,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,Z7535,Z3437,Z3437⟩⟩,⟨⟨Z1096,Z5434,Z1096,Z1096⟩,⟨(R Z1945 u54 54),Z6448,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2787,(R Z7207 u74 74),Z2787,Z2787⟩,⟨Z3632,(R (R Z7626 u54 54) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z1307,Z5684,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6654 u54 54) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R (R (R Z7273 u54 54) u74 74) u105 105) u118 118),Z3018,Z3018⟩,⟨Z3832,(R Z7699 u89 89),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3873,(R Z7727 u89 89),Z263⟩,⟨(R Z1383 u11 11),Z5728,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2192,(R Z6886 u77 77),Z2192,Z2192⟩,⟨Z3073,(R Z7402 u77 77),Z3073,Z3073⟩⟩,⟨⟨(R Z588 u11 11),Z5087,Z7804,(R Z588 u11 11)⟩,⟨(R u96 Z1561 96),Z5866,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z7049 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3258,(R Z7488 u77 77),Z3258,Z3258⟩⟩,⟨⟨Z936,Z5262,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6311 u77 77),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2515 113),(R Z7138 u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7563,Z3491,Z3491⟩⟩,⟨⟨Z1164,Z5502,Z1164,Z1164⟩,⟨Z1991,Z6535,Z1991,Z1991⟩,⟨(R Z2834 u115 115),(R Z7228 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3677,Z7650,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4761,Z7747,(R u3 Z307 3)⟩,⟨(R u96 Z1444 96),Z5760,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6955,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,(R Z7419 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z677,Z5133,(R Z7829 u105 105),Z677⟩,⟨(R u96 Z1605 96),(R Z6076 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z7081 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3324,Z7504,Z3324,Z3324⟩⟩,⟨⟨Z1016,Z5305,Z1016,Z1016⟩,⟨Z1852,(R Z6348 u77 77),Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7156 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3525,(R Z7587 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z1194,Z5563,Z1194,Z1194⟩,⟨Z2024,(R (R Z6584 u54 54) u118 118),Z2024,Z2024⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7244 u74 74) u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3739,Z7666,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z357,Z4916,Z7768,Z357⟩,⟨Z1484,Z5814,Z1484,Z1484⟩,⟨(R u112 Z2281 112),Z6992,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,(R (R Z7441 u77 77) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z740,Z5160,Z740,Z740⟩,⟨(R u96 Z1648 96),Z6148,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z7100 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R Z7521 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5400,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6415,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2693 49),(R (R Z7194 u74 74) u77 77),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3579,Z7608,Z3579,Z3579⟩⟩,⟨⟨(R u96 Z1232 96),Z5624,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6624,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2990,(R Z7261 u74 74),Z2990,Z2990⟩,⟨Z3793,Z7687,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5059,Z7784,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5842,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R (R Z7022 u54 54) u118 118),Z2315,Z2315⟩,⟨Z3190,(R Z7459 u77 77),Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5211,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6200 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3446,Z7540,Z3446,Z3446⟩⟩,⟨⟨(R Z1121 u54 54),Z5438,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1954,(R Z6466 u105 105),Z1954,Z1954⟩,⟨Z2796,(R Z7212 u74 74),Z2796,Z2796⟩,⟨Z3639,(R Z7634 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z1317,Z5694,Z1317,Z1317⟩,⟨Z2145,Z6668,Z2145,Z2145⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7277 u74 74) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3849,(R (R Z7705 u89 89) u105 105),Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35852 ok35852)
