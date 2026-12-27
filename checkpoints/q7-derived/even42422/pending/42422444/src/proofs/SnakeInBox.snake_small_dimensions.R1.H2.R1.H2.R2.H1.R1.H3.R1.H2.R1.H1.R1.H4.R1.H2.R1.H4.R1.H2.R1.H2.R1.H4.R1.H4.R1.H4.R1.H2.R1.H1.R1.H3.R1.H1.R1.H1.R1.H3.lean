import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9076707893861119770646) (lf 57349) (lf 57349)) (lf 8781442908838841073806) (lf 14832804045) (lf 127554154201138)) (node (node (lf 774704907479523466) (lf 1107976775717503014) (lf 774704907479523466) (lf 774704907479523466)) (lf 8389107757) (lf 111225898279994892218925104) (lf 6051171644292049518604)) (node (node (lf 101715094462601) (lf 127550328815666) (lf 101715094462601) (lf 101715094462601)) (lf 114912455614601) (lf 3293453) (lf 1071933684510769164)) (node (node (lf 1384489) (lf 1062977062656868434) (lf 1384489) (lf 1384489)) (lf 14027448465) (lf 3342663) (lf 9076842997451894620174))) (node (node (node (lf 1006706695) (lf 9076563780872066908186) (lf 1006706695) (lf 1006706695)) (lf 16174686381) (lf 1827037) (lf 8559919828922833928200)) (node (node (lf 927837190414786698) (lf 1107978974740758570) (lf 927837190414786698) (lf 927837190414786698)) (lf 12819325087) (lf 8523800631) (lf 666609718449569804)) (node (node (lf 8043618172539944263818) (lf 137447141703730) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 120410416439435) (lf 3375385) (lf 8559955861018387841038)) (node (lf 1400875) (lf 102762974726248130400518164) (lf 3318163) (lf 8560054943508725055508))) (node (node (node (lf 109962438312073) (lf 1107970178647998490) (lf 109962438312073) (lf 109962438312073)) (lf 101716973625493) (lf 2023623) (lf 765686706799460360)) (node (node (lf 84672462880915) (lf 1062942977796227114) (lf 84672462880915) (lf 84672462880915)) (lf 46734412161093) (lf 2089087) (lf 7231889365801174908940)) (node (node (lf 105014031999119) (lf 1107993268392460356) (lf 105014031999119) (lf 105014031999119)) (lf 112713566560397) (lf 3227943) (lf 7231889366900686536718)) (node (lf 59926403915789) (lf 5973401673) (lf 3285391) (lf 909808494092828692))) (node (node (node (lf 13624254603) (lf 891802891676336164) (lf 13624254603) (lf 13624254603)) (lf 3825655833) (lf 1639378441399271468) (lf 8707745983091911983112)) (node (node (lf 10256777031044749778950) (lf 1071964470836232242) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 47833655336967) (lf 3162371) (lf 7453367388276404027404)) (node (node (lf 29140078338053) (lf 9076870049835984470086) (lf 29140078338053) (lf 29140078338053)) (lf 131405666967755) (lf 3506487) (lf 882783597793673230)) (node (lf 8707709974640019669132) (lf 51133398212635) (lf 3359103) (lf 891795194289471510)))) (node (node (node (node (lf 1204363) (lf 82471157383190) (lf 1204363) (lf 1204363)) (lf 7583703087) (lf 6376054815) (lf 135250735710258)) (node (node (lf 1171471) (lf 8560199068592405823526) (lf 1171471) (lf 1171471)) (lf 12685107357) (lf 974965) (lf 7305550241306580729868)) (node (node (lf 119309428007049) (lf 135247849734194) (lf 119309428007049) (lf 119309428007049)) (lf 119310502109321) (lf 3293455) (lf 8781695091172493295628)) (node (node (lf 57727112241189) (lf 1071986461069115474) (lf 57727112241189) (lf 57727112241189)) (lf 16174948553) (lf 3293515) (lf 675621311321653268))) (node (node (node (lf 1543626759) (lf 84667898675226) (lf 1543626759) (lf 1543626759)) (lf 3691421747) (lf 1810641) (lf 639585917232857096)) (node (node (lf 82209907429036952849072140) (lf 8781532978078582079530) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 17114325151) (lf 1153058410315055288) (lf 7231799293808627335180)) (node (node (lf 86322065875085) (lf 909834882371895364) (lf 86322065875085) (lf 86322065875085)) (lf 1679437) (lf 3293467) (lf 675618014934253582)) (node (lf 1342097980676988938) (lf 118761551593620) (lf 3473761) (lf 891794094777843732))) (node (node (node (lf 1812045835) (lf 7231871364596804927524) (lf 1812045835) (lf 1812045835)) (lf 103366241058964) (lf 66528037642313) (lf 8781415865796572561416)) (node (node (lf 10182981059645553156100) (lf 8781695107665167712298) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1459212463857270853) (lf 140204578889919) (lf 8560054939110678544396)) (node (node (lf 8191210140627843072142) (lf 8781560015069509140550) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 130306155323589) (lf 3162411) (lf 8781415869095107444750)) (node (lf 97318390292621) (lf 8120901705) (lf 3482023) (lf 1071938082557280276))) (node (node (node (lf 11476885643) (lf 9076707901557701165092) (lf 11476885643) (lf 11476885643)) (lf 12416639145) (lf 138554573168812) (lf 909801897023062024)) (node (node (lf 118208171548823) (lf 108857154650162) (lf 118208171548823) (lf 118208171548823)) (lf 1468220762757849094) (lf 3260675) (lf 882782500563746828)) (node (node (lf 11544101029) (lf 1062960569982271562) (lf 11544101029) (lf 11544101029)) (lf 122609439694991) (lf 3522881) (lf 9076680867865308987406)) (node (lf 25841409253391) (lf 104576584825608357357961242) (lf 9150512897748741242926) (lf 1062931982679687190)))) (node (node (node (node (lf 2483101701) (lf 738675004639838234) (lf 2483101701) (lf 2483101701)) (lf 7583703081) (lf 14967070927) (lf 10805477458)) (node (node (lf 43433863667727) (lf 882798990016790570) (lf 43433863667727) (lf 43433863667727)) (lf 16980091061) (lf 974931) (lf 8781289767206029213708)) (node (node (lf 10404224882845128286218) (lf 127551134302258) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 8560262142083443769480) (lf 3178773) (lf 1071933684913651724)) (node (node (lf 128104984289445) (lf 1108016358136594514) (lf 128104984289445) (lf 128104984289445)) (lf 6107619411) (lf 3195219) (lf 693635711978651668))) (node (node (node (lf 4764917767) (lf 84670180376602) (lf 4764917767) (lf 4764917767)) (lf 1482805) (lf 9445732885817342951584) (lf 666607514997129224)) (node (node (lf 97316510998665) (lf 891806190211219498) (lf 97316510998665) (lf 97316510998665)) (lf 1564849) (lf 140204578660539) (lf 693631311784656908)) (node (node (lf 8117414157133615890572) (lf 1071964470836346948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 59928551710733) (lf 3178789) (lf 8559982882616152113166)) (node (lf 95669055742090) (lf 65426781003847) (lf 3211625) (lf 1062930883168059412))) (node (node (node (lf 2885804043) (lf 909817289648783396) (lf 2885804043) (lf 2885804043)) (lf 30239992635415) (lf 1621357445551554600) (lf 909801896485994504)) (node (node (lf 117110136316053) (lf 1071950177588068394) (lf 117110136316053) (lf 117110136316053)) (lf 117111747322053) (lf 1056895) (lf 891789696731332620)) (node (node (lf 270353) (lf 1062958370959016006) (lf 270353) (lf 270353)) (lf 8707854109071898083468) (lf 3326251) (lf 891790796242960398)) (node (lf 130303739125925) (lf 14564384921) (lf 3449251) (lf 693636811490279446))) (node (node (node (lf 1155085) (lf 882796790993535014) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 62129856700463) (lf 1062924286098554888)) (node (node (lf 963857191877664914) (lf 108859436351538) (lf 963857191877664914) (lf 963857191877664914)) (lf 48933166964805) (lf 3350935) (lf 8707754992490189996044)) (node (node (lf 30239724216359) (lf 8707908148962381332554) (lf 30239724216359) (lf 30239724216359)) (lf 8781587041621250719886) (lf 3260741) (lf 8560199055398266290190)) (node (lf 61026049777679) (lf 6241869901) (lf 82472029798422) (lf 7305793441184017317910)))) (node (node (node (node (lf 4630618117) (lf 765696604551594010) (lf 4630618117) (lf 4630618117)) (lf 11879702673) (lf 17114587343) (lf 6272523563778688778248)) (node (node (lf 87420906365067) (lf 1044928579018047530) (lf 87420906365067) (lf 87420906365067)) (lf 4228309023) (lf 679987) (lf 6051198665889813790732)) (node (node (lf 87421711769739) (lf 1108015258624950322) (lf 87421711769739) (lf 87421711769739)) (lf 1486230763086635018) (lf 3211543) (lf 6272559595874242691086)) (node (node (lf 128104984289417) (lf 9076870068527682142312) (lf 128104984289417) (lf 128104984289417)) (lf 46734814781461) (lf 3391829) (lf 747678905359712276))) (node (node (node (lf 110512261243017) (lf 909811792627712026) (lf 110512261243017) (lf 110512261243017)) (lf 64324987412501) (lf 1908903) (lf 675614716399370248)) (node (node (lf 7674638256168252833928) (lf 909820588720734250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1515697) (lf 139654822838458) (lf 7305649320498383061004)) (node (node (lf 86441664369572614550798358) (lf 1044942873474957380) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 130306155323595) (lf 3309861) (lf 8707601871202370748430)) (node (lf 33538124898341) (lf 103367511432038939215151126) (lf 3244397) (lf 882786896328556564))) (node (node (node (lf 5033517067) (lf 1071946878650040356) (lf 5033517067) (lf 5033517067)) (lf 65424633159703) (lf 1941613) (lf 74774575726600)) (node (node (lf 954862087519273109) (lf 909834881834975282) (lf 954862087519273109) (lf 954862087519273109)) (lf 14228750533) (lf 2105599) (lf 1062926485121548300)) (node (node (lf 1319057) (lf 8781695123058330501190) (lf 1319057) (lf 1319057)) (lf 43435743043599) (lf 3277107) (lf 1062927584633176078)) (node (lf 130303739076749) (lf 14564270233) (lf 3219847) (lf 7231889371298733047830))) (node (node (node (lf 86321394720907) (lf 1044926379994791974) (lf 86321394720907) (lf 86321394720907)) (lf 138001528610987) (lf 1144046262788145326) (lf 8781695088973470040072)) (node (node (lf 13745439023113) (lf 1062960569982206002) (lf 13745439023113) (lf 13745439023113)) (lf 57729259970569) (lf 3178761) (lf 8560199054298754662412)) (node (node (lf 1324087979945549830) (lf 9076861044835752968266) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 7583965261) (lf 3211591) (lf 78073110872078)) (node (lf 96218744414351) (lf 14832853205) (lf 108862456250418) (lf 8560181045397803286550))))) (node (node (node (node (node (lf 90117) (lf 1044917583902031894) (lf 90117) (lf 90117)) (lf 8781505959783715618958) (lf 16980353229) (lf 130852689133618)) (node (node (lf 918820095555379338) (lf 882796791933206566) (lf 918820095555379338) (lf 918820095555379338)) (lf 8389107741) (lf 9445818464107210014928) (lf 6272532573176966791180)) (node (node (lf 119307280507017) (lf 129749620506674) (lf 119307280507017) (lf 119307280507017)) (lf 119310502125705) (lf 3326221) (lf 76973599244300)) (node (node (lf 26940786663461) (lf 1071984262045827154) (lf 26940786663461) (lf 26940786663461)) (lf 14027432137) (lf 3162443) (lf 1071934784425279502))) (node (node (node (lf 1543577607) (lf 882790193923768346) (lf 1543577607) (lf 1543577607)) (lf 11879653521) (lf 1827033) (lf 8781280757807751200776)) (node (node (lf 927837191354310794) (lf 7305793452179133595690) (lf 927837191354310794) (lf 927837191354310794)) (lf 17114325179) (lf 7986667575) (lf 9076464693983683182604)) (node (node (lf 8043618171440365453450) (lf 891820483862380612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 113263389532298) (lf 3490073) (lf 8781316789903305113614)) (node (lf 32438747504683) (lf 119311307415701) (lf 3375457) (lf 8781415872393642328084))) (node (node (node (lf 900812294652559497) (lf 1044919783730774042) (lf 900812294652559497) (lf 900812294652559497)) (lf 103915996881045) (lf 2023591) (lf 7231889363602151653384)) (node (node (lf 1220629) (lf 1071950177185185834) (lf 1220629) (lf 1220629)) (lf 42336097181701) (lf 115457138711704186634616894) (lf 7305676342096147333132)) (node (node (lf 122606218043535) (lf 909835981883523142) (lf 122606218043535) (lf 122606218043535)) (lf 130306960629963) (lf 3260711) (lf 765690007481827342)) (node (lf 90671650296583557193433100) (lf 5973385289) (lf 3309935) (lf 9076707892761608142868))) (node (node (node (lf 10403045515) (lf 8707755005684329529380) (lf 10403045515) (lf 10403045515)) (lf 8120639543) (lf 132507057627309) (lf 8781532959386884407304)) (node (node (lf 10256777044238889312262) (lf 107759924707378) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 47834057990151) (lf 3195139) (lf 882782498282045452)) (node (node (lf 1315075283132653572) (lf 1107994367904088134) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 114912858300559) (lf 3350935) (lf 8560172033800502018062)) (node (lf 8707709976289488437388) (lf 52232909905947) (lf 3383707) (lf 909809593067388950)))) (node (node (node (node (lf 1196170) (lf 1107967979624742934) (lf 1196170) (lf 1196170)) (lf 3288703017) (lf 6375989279) (lf 1044946175029739594)) (node (node (lf 25840603750411) (lf 9076707902657212792870) (lf 25840603750411) (lf 25840603750411)) (lf 16980091067) (lf 1007733) (lf 7453124193896525578252)) (node (node (lf 7969822190145161576596) (lf 137447141425202) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 128106595131529) (lf 3375377) (lf 1044912087149379596)) (node (node (lf 57727112241161) (lf 129750157590610) (lf 57727112241161) (lf 57727112241161)) (lf 16174948497) (lf 3342667) (lf 675621313469136916))) (node (node (node (lf 2617368583) (lf 1044919782925025306) (lf 2617368583) (lf 2617368583)) (lf 3959857203) (lf 1810593) (lf 639585919380340744)) (node (node (lf 82209907429036952849055752) (lf 882798993238163498) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96718788214909369626001440) (lf 1153058409375531192) (lf 7453160222693544607756)) (node (node (lf 8117288054694580748428) (lf 9076707919149887209540) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 51132458688581) (lf 3359007) (lf 8559964868217642598414)) (node (lf 1342104577746755594) (lf 120960574849172) (lf 3514795) (lf 909808493555761172))) (node (node (node (lf 2885787659) (lf 7305676355290286866468) (lf 2885787659) (lf 2885787659)) (lf 1499191) (lf 62129453998121) (lf 9076563770976462258184)) (node (node (lf 117108257235091) (lf 1044928579823796266) (lf 117108257235091) (lf 117108257235091)) (lf 1459208065542299652) (lf 9445881521099733975230) (lf 8781415867995595816972)) (node (node (lf 270367) (lf 909835984165224518) (lf 270367) (lf 270367)) (lf 130305886822541) (lf 3195179) (lf 765690009763528718)) (node (lf 130304007577771) (lf 8120901657) (lf 3252619) (lf 81371645755412))) (node (node (node (lf 13624369291) (lf 90167738777636) (lf 13624369291) (lf 13624369291)) (lf 12416622761) (lf 131957301805228) (lf 8560199052099731406856)) (node (node (lf 100615985488019) (lf 1044943972181000242) (lf 100615985488019) (lf 100615985488019)) (lf 117661570236615) (lf 3293443) (lf 9076680866765797359628)) (node (node (lf 12080971941) (lf 1071967769371230282) (lf 12080971941) (lf 12080971941)) (lf 131405532717199) (lf 3178821) (lf 891790797048430606)) (node (lf 61026049810471) (lf 138003542139083) (lf 882783600947789838) (lf 1071939182068645910)))) (node (node (node (node (lf 4630585349) (lf 747682203894595610) (lf 4630585349) (lf 4630585349)) (lf 7583703057) (lf 17114587355) (lf 17247928402)) (node (node (lf 81605370651179753903570950) (lf 891806189405749290) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12684992669) (lf 974899) (lf 639588120685297676)) (node (node (lf 10404368998033204142090) (lf 1108013059601662002) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 50033081294923) (lf 3277077) (lf 9076870017950147264524)) (node (node (lf 101716168319113) (lf 135247850012754) (lf 101716168319113) (lf 101716168319113)) (lf 1522266157846528083) (lf 3227987) (lf 738671706104954900))) (node (node (node (lf 4765048839) (lf 1107970178647736346) (lf 4765048839) (lf 4765048839)) (lf 33538661834789) (lf 1958121) (lf 666607517144612872)) (node (node (lf 7674566190327676371080) (lf 8707755008982864412714) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548473) (lf 139654890217690) (lf 693631313932140556)) (node (node (lf 1302559) (lf 107759924822084) (lf 1302559) (lf 1302559)) (lf 59928551661581) (lf 3195173) (lf 8781343811501069385742)) (node (lf 102266125508746) (lf 47834326425623) (lf 3309929) (lf 1071938082557018132))) (node (node (node (lf 5033287691) (lf 90165456814116) (lf 5033287691) (lf 5033287691)) (lf 65424633258023) (lf 1621361843598065704) (lf 74772294025224)) (node (node (lf 810733705035423890) (lf 9076870034442821681194) (lf 810733705035423890) (lf 810733705035423890)) (lf 116561924391109) (lf 1056893) (lf 909804095509250060)) (node (node (lf 1319071) (lf 1071965570347974726) (lf 1319071) (lf 1319071)) (lf 1695823) (lf 3391789) (lf 909805195020877838)) (node (lf 103915460059277) (lf 14564368585) (lf 3473785) (lf 738672805616582678))) (node (node (node (lf 42334217674763) (lf 891803990382493734) (lf 42334217674763) (lf 42334217674763)) (lf 32439015923739) (lf 1648379043718479918) (lf 1071931485487513608)) (node (node (lf 963870386017198226) (lf 1107994367903711282) (lf 963870386017198226) (lf 963870386017198226)) (lf 57729259987013) (lf 3449251) (lf 8781541968785162420236)) (node (node (lf 30239724199943) (lf 8781695125257353756746) (lf 30239724199943) (lf 30239724199943)) (lf 8781650092566125265038) (lf 3293509) (lf 909805197839646734)) (node (lf 91277957943850287122169870) (lf 6241820749) (lf 91270270042150) (lf 882787995840184342)))) (node (node (node (node (lf 2483200005) (lf 8560054946807259938842) (lf 2483200005) (lf 2483200005)) (lf 16174686383) (lf 14966972575) (lf 630578717978099720)) (node (node (lf 113811198828687) (lf 1062942977795964970) (lf 113811198828687) (lf 113811198828687)) (lf 8523341855) (lf 66528305913909) (lf 666609714020384780)) (node (node (lf 120407060603027) (lf 130849669234738) (lf 120407060603027) (lf 120407060603027)) (lf 1486237360156401674) (lf 3277079) (lf 666610813532012558)) (node (node (lf 128105521160329) (lf 1108013059601760360) (lf 128105521160329) (lf 128105521160329)) (lf 64327135158293) (lf 3424597) (lf 765693303869227028))) (node (node (node (lf 92369178460297) (lf 909811794909413402) (lf 92369178460297) (lf 92369178460297)) (lf 31339638464533) (lf 2023663) (lf 7231862342004387381256)) (node (node (lf 10134659219) (lf 8781559999676346351658) (lf 10134659219) (lf 10134659219)) (lf 1515681) (lf 114852675792889672658288700) (lf 738667312487628812)) (node (node (lf 86441664369572614550765582) (lf 9076843027138708570180) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 114912724082829) (lf 3326245) (lf 747675606824828942)) (node (lf 24741897609229) (lf 119311441649815) (lf 3309933) (lf 882786898610257940))) (node (node (node (lf 9597722763) (lf 90167738515492) (lf 9597722763) (lf 9597722763)) (lf 93696104730989123407855638) (lf 62129722466349) (lf 1107960283043086344)) (node (node (lf 1237015) (lf 107757643006002) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 2105597) (lf 1071933684510507020)) (node (node (lf 1351717) (lf 1044943972986585158) (lf 1351717) (lf 1351717)) (lf 61028197556239) (lf 3309875) (lf 1071934784022134798)) (node (lf 8707709976289488486564) (lf 16711884953) (lf 3391869) (lf 765694405528338454))) (node (node (node (lf 112709673787531) (lf 1062940778772709414) (lf 112709673787531) (lf 112709673787531)) (lf 138001528610971) (lf 1974385) (lf 9076842994153359736840)) (node (node (lf 84628054252200188107210760) (lf 1071967769371164722) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 114912455614661) (lf 3211529) (lf 9076707888363561631756)) (node (node (lf 1324087980348203014) (lf 1071967769774112842) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 7583965201) (lf 3227975) (lf 1107963581578231822)) (node (lf 105015105904783) (lf 14832853197) (lf 111061479538738) (lf 8781541974282720559126))))) (node (node (node (node (node (lf 90119) (lf 1062931982679949334) (lf 90119) (lf 90119)) (lf 8781505959233624260750) (lf 14832738461) (lf 10805477426)) (node (node (lf 918828891648401546) (lf 8560172046994641551398) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685107381) (lf 9445818464106941382832) (lf 639588116256112652)) (node (node (lf 101715094446217) (lf 130849266352178) (lf 101715094446217) (lf 101715094446217)) (lf 114912455598217) (lf 3211535) (lf 1107962482066604044)) (node (node (lf 31338833174565) (lf 127551134302290) (lf 31338833174565) (lf 31338833174565)) (lf 16174948557) (lf 3195211) (lf 9076870019049658892302))) (node (node (node (lf 2617319431) (lf 891797393312727066) (lf 2617319431) (lf 2617319431)) (lf 16174686377) (lf 1827025) (lf 9076428662987640897544)) (node (node (lf 1187857) (lf 882798990956462122) (lf 1187857) (lf 1187857)) (lf 12819226783) (lf 69826975031351) (lf 9224038646573628030988)) (node (node (lf 8043618172539877081226) (lf 8781541999571487998020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 119860459298954) (lf 3244315) (lf 675618012786769934)) (node (lf 25841543503883) (lf 121510330671253) (lf 3408225) (lf 765693308298412052))) (node (node (node (lf 1138699) (lf 1107970178648277018) (lf 1138699) (lf 1138699)) (lf 103366442524820) (lf 1108016365787725990) (lf 765686708946944008)) (node (node (lf 46732801155093) (lf 93466273660970) (lf 46732801155093) (lf 46732801155093)) (lf 46734143692805) (lf 140204578889967) (lf 7453250294686092181516)) (node (node (lf 8191210140627843104918) (lf 8560199086184591867974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 121509793849485) (lf 3309863) (lf 8560054940210190172174)) (node (lf 90673421238059478307651596) (lf 8120901717) (lf 3342703) (lf 1044916484390404116))) (node (node (node (lf 11476787339) (lf 891802893958037540) (lf 11476787339) (lf 11476787339)) (lf 8120639529) (lf 139104127393965) (lf 882780301540491272)) (node (node (lf 10256777044239291965446) (lf 1107993268392067122) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1468216364308684806) (lf 3227907) (lf 8560172032700990390284)) (node (node (lf 1315079681179164676) (lf 1126008766682005574) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 122609439695047) (lf 3440961) (lf 8781532962685419290638)) (node (lf 1433647) (lf 52232909840411) (lf 3473791) (lf 82468875419670)))) (node (node (node (node (lf 872488965) (lf 8781695096670051434518) (lf 872488965) (lf 872488965)) (lf 3288702993) (lf 8523603999) (lf 1107996569813041226)) (node (node (lf 43432789794827) (lf 91267250405414) (lf 43432789794827) (lf 43432789794827)) (lf 12685058221) (lf 958547) (lf 639588118403596300)) (node (node (lf 1269787) (lf 1062977062656868402) (lf 1269787) (lf 1269787)) (lf 128107668906121) (lf 3440913) (lf 9076842996352382992396)) (node (node (lf 57727112224777) (lf 1108015258624950354) (lf 57727112224777) (lf 57727112224777)) (lf 5839167571) (lf 3457357) (lf 8781325800401094754324))) (node (node (node (lf 4764852231) (lf 1062934181702942746) (lf 4764852231) (lf 4764852231)) (lf 3959873587) (lf 1777873) (lf 8559928836122088685576)) (node (node (lf 79724190736521) (lf 9076680883258471776298) (lf 79724190736521) (lf 79724190736521)) (lf 1564861) (lf 2056315) (lf 675616915422625804)) (node (node (lf 8117414157133615939732) (lf 1044942872669470788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 59928551710789) (lf 3490079) (lf 693632411296284686)) (node (lf 1342104577880973322) (lf 1761367) (lf 3539297) (lf 81369363791892))) (node (node (node (lf 5033271307) (lf 765702102109732900) (lf 5033271307) (lf 5033271307)) (lf 31339772698647) (lf 1621361844068098120) (lf 882780298319118344)) (node (node (lf 99516339626131) (lf 9076843012845057409066) (lf 99516339626131) (lf 99516339626131)) (lf 1459212463588810756) (lf 9445881521099197104318) (lf 9076563773175485513740)) (node (node (lf 270365) (lf 9076707920249398837318) (lf 270365) (lf 270365)) (lf 8117504253868195217548) (lf 3244331) (lf 9076563774274997141518)) (node (lf 103915460059301) (lf 14564384981) (lf 3408249) (lf 1107966880113115156))) (node (node (node (lf 13624500363) (lf 765703199473877030) (lf 13624500363) (lf 13624500363)) (lf 16711622837) (lf 138554371571884) (lf 9076707886164538376200)) (node (node (lf 118208171532435) (lf 1062958370958917682) (lf 118208171532435) (lf 118208171532435)) (lf 1646665) (lf 3318163) (lf 7453376395475658784780)) (node (node (lf 12081004709) (lf 111058459705418) (lf 12081004709) (lf 12081004709)) (lf 8781650092566125297862) (lf 3195205) (lf 8781541969884674048014)) (node (lf 61026049810447) (lf 138003676356811) (lf 88520618557460) (lf 82471157121046)))) (node (node (node (node (lf 1409392645) (lf 765696602404110362) (lf 1409392645) (lf 1409392645)) (lf 11879702701) (lf 14967070879) (lf 5239505895649074839560)) (node (node (lf 81605370723237347941498886) (lf 909820588183666730) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 16980091053) (lf 1007699) (lf 9076437672385918910476)) (node (node (lf 10404369013426366930954) (lf 1071986461069115442) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 50032947060747) (lf 3293461) (lf 1107962482066882572)) (node (node (lf 128105521160357) (lf 137447141703762) (lf 128105521160357) (lf 128105521160357)) (lf 1744981) (lf 3277139) (lf 7231862348601457147924))) (node (node (node (lf 79791760605864921497911300) (lf 882790194863439898) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29140480991253) (lf 2023657) (lf 666607519426314248)) (node (node (lf 7674638256168252850316) (lf 8781541985277836836906) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548465) (lf 139654890217658) (lf 738667308058443788)) (node (node (lf 17044242358287) (lf 1107993268392181828) (lf 17044242358287) (lf 17044242358287)) (lf 100344827939109294114947084) (lf 3227941) (lf 6272631653468280750094)) (node (lf 102266259726474) (lf 65426781003799) (lf 3342697) (lf 81371645493268))) (node (node (node (lf 2885902347) (lf 1044925280483164196) (lf 2885902347) (lf 2885902347)) (lf 65424633258007) (lf 132506789159081) (lf 1044909887320375304)) (node (node (lf 954848893111279762) (lf 1107978974741299242) (lf 954848893111279762) (lf 954848893111279762)) (lf 13691846853) (lf 1056889) (lf 76971317280780)) (node (node (lf 1319069) (lf 108859436449862) (lf 1319069) (lf 1319069)) (lf 52232104534087) (lf 3457325) (lf 78070828908558)) (node (lf 130304812884139) (lf 16711885013) (lf 3506553) (lf 747680004871340054))) (node (node (node (lf 81000834017446539126980612) (lf 909818389160411174) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 138001394393259) (lf 1648386740299874350) (lf 74774575988744)) (node (node (lf 963870386419851410) (lf 111056177938482) (lf 963870386419851410) (lf 963870386419851410)) (lf 40136939708425) (lf 3482023) (lf 9076689873965052117004)) (node (node (lf 1324087980348211239) (lf 1044946172009840714) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8781650092016033906830) (lf 3342661) (lf 1044913185855520782)) (node (lf 97318524510351) (lf 8389369941) (lf 107756703334433) (lf 8781532967083465801750)))) (node (node (node (node (lf 4630683653) (lf 8781415875692177211418) (lf 4630683653) (lf 4630683653)) (lf 11879686313) (lf 17114587295) (lf 7231754255613330292744)) (node (node (lf 783713206245908618) (lf 1071950177184923690) (lf 783713206245908618) (lf 783713206245908618)) (lf 12819325111) (lf 2023543) (lf 7453151215494289850380)) (node (node (lf 8043492070650799079562) (lf 1108016358136594482) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1486237360290619402) (lf 3293463) (lf 7453151216593801478158)) (node (node (lf 8560118009301034123428) (lf 1108016358136643694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 64327135043605) (lf 3424599) (lf 7231889370199221420052))) (node (node (node (lf 109961364504713) (lf 1044919782925287450) (lf 109961364504713) (lf 109961364504713)) (lf 33538661720085) (lf 1958087) (lf 747672308289945608)) (node (node (lf 10403094675) (lf 9076707904856236048426) (lf 10403094675) (lf 10403094675)) (lf 9445588753034933305504) (lf 139105067180253) (lf 747674507313201164)) (node (node (lf 87421577519247) (lf 8781713136357328388164) (lf 87421577519247) (lf 87421577519247)) (lf 121509793849541) (lf 3162407) (lf 7231871352502177021966)) (node (lf 59926403964965) (lf 122609976533143) (lf 3211631) (lf 891794095583313940))) (node (node (node (lf 10403029131) (lf 1107975676205875236) (lf 10403029131) (lf 10403029131)) (lf 101717107859607) (lf 1639378441600868428) (lf 882780299258789896)) (node (node (lf 30238650343447) (lf 1044942872669356082) (lf 30238650343447) (lf 30238650343447)) (lf 47834058006599) (lf 2105593) (lf 76973598982156)) (node (node (lf 29140078370853) (lf 9076843028238220197958) (lf 29140078370853) (lf 29140078370853)) (lf 61028197523471) (lf 3359031) (lf 78073110609934)) (node (lf 8707655931444491223180) (lf 1794139) (lf 3416479) (lf 765694407810039830))) (node (node (node (lf 112711552868493) (lf 1071947978161668134) (lf 112711552868493) (lf 112711552868493)) (lf 138001260044443) (lf 62129856946281) (lf 9076870015751124008968)) (node (node (lf 84628054252200188107194376) (lf 111058459639858) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 119310502125765) (lf 3326217) (lf 1044912086343893004)) (node (node (lf 12282306727) (lf 9076870052035007725642) (lf 12282306727) (lf 12282306727)) (lf 14027448525) (lf 3260743) (lf 8781695092272004923406)) (node (lf 131403384971407) (lf 16980353243) (lf 10805198898) (lf 909809593604456470))))) (node (node (node (node (node (lf 141837671120900) (lf 1071939182068908054) (lf 141837671120900) (lf 141837671120900)) (lf 3288719405) (lf 6376087583) (lf 17247928370)) (node (node (lf 918828892453707914) (lf 8781532975879558823974) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685107373) (lf 9445818463007429755056) (lf 7231763265011608305676)) (node (node (lf 119307280490633) (lf 7785300018) (lf 119307280490633) (lf 119307280490633)) (lf 128107668906181) (lf 3244303) (lf 8707908114877520871436)) (node (node (lf 22542605918217) (lf 1108013059601662034) (lf 22542605918217) (lf 22542605918217)) (lf 14027432081) (lf 3244363) (lf 1107963581578510350))) (node (node (node (lf 4764803079) (lf 909811792090644506) (lf 4764803079) (lf 4764803079)) (lf 16174686353) (lf 1810649) (lf 6272532570977943535624)) (node (node (lf 9346855575561) (lf 8560172049193664806954) (lf 9346855575561) (lf 9346855575561)) (lf 17114325167) (lf 113643749955258445950812216) (lf 675616913275142156)) (node (node (lf 15944730714125) (lf 891820486144081988) (lf 15944730714125) (lf 15944730714125)) (lf 119860593516682) (lf 3277083) (lf 7453160223793056235534)) (node (lf 10994520702001000833034) (lf 120960776315028) (lf 3440993) (lf 882786895388885012))) (node (node (node (lf 1006739467) (lf 747687701452734500) (lf 1006739467) (lf 1006739467)) (lf 101167217803412) (lf 1908841) (lf 8560054936911655288840)) (node (node (lf 10182836931263069331460) (lf 1107978974741020714) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 46734412128261) (lf 140204578889951) (lf 765688907970199564)) (node (node (lf 8191210140627843104910) (lf 8707773038774536716358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 130305886871693) (lf 3326247) (lf 8707628892800135020558)) (node (lf 97318390292645) (lf 5973385241) (lf 3457393) (lf 1062930883168321556))) (node (node (node (lf 13624270987) (lf 8560199067492894195748) (lf 13624270987) (lf 13624270987)) (lf 8120639513) (lf 138554573168844) (lf 891787498513547272)) (node (node (lf 87421443301523) (lf 909835981346619442) (lf 87421443301523) (lf 87421443301523)) (lf 1468220762355195910) (lf 3252619) (lf 8781532961585907662860)) (node (node (lf 1315079681447600132) (lf 1044946171204354122) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 113813078204559) (lf 3473729) (lf 882783600075374606)) (node (lf 61026184060967) (lf 50033349713947) (lf 7822230230848925761582) (lf 1044917583901769750)))) (node (node (node (node (lf 1409359877) (lf 9076870023447705403414) (lf 1409359877) (lf 1409359877)) (lf 7583703085) (lf 14967070935) (lf 1107996567665557578)) (node (node (lf 43433863536651) (lf 1107976775718043686) (lf 43433863536651) (lf 43433863536651)) (lf 12685058205) (lf 958515) (lf 8707502790911056789516)) (node (node (lf 50031738740763) (lf 1071984262045827122) (lf 50031738740763) (lf 50031738740763)) (lf 8560262142083443769540) (lf 3457297) (lf 9076861010750892507148)) (node (node (lf 97318121808009) (lf 130849669234770) (lf 97318121808009) (lf 97318121808009)) (lf 6107603027) (lf 3162451) (lf 693635709831168020))) (node (node (node (lf 2617434119) (lf 1071941381091901466) (lf 2617434119) (lf 2617434119)) (lf 1378133375436881971) (lf 1712289) (lf 8781289765007005958152)) (node (node (lf 97316511015049) (lf 7453376411968333201450) (lf 97316511015049) (lf 97316511015049)) (lf 1564857) (lf 139105067032763) (lf 6272586616372495335436)) (node (node (lf 8117414157133615939724) (lf 1062957271447388228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 42336231399437) (lf 3522847) (lf 693632413443768334)) (node (lf 102816082665643) (lf 48934106587207) (lf 3178857) (lf 1044916484390141972))) (node (node (node (lf 1812062219) (lf 891802890870865956) (lf 1812062219) (lf 1812062219)) (lf 34638307680295) (lf 1621361844068098088) (lf 891787497708077064)) (node (node (lf 117108525703317) (lf 8781713122063677227050) (lf 117108525703317) (lf 117108525703317)) (lf 1459212463857246212) (lf 9445881518900173848766) (lf 882782497342373900)) (node (node (lf 270361) (lf 1044943972181098566) (lf 270361) (lf 270361)) (lf 8707854109071898132620) (lf 3309867) (lf 882783596854001678)) (node (lf 95119232770189) (lf 14564384969) (lf 3424633) (lf 693636809342795798))) (node (node (node (lf 7453250302387237781643) (lf 7231889380094826070054) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524441) (lf 1957999) (lf 1044909887320637448)) (node (node (lf 819742003801809042) (lf 1071965570347876402) (lf 819742003801809042) (lf 819742003801809042)) (lf 44535120453701) (lf 3326211) (lf 891789697536802828)) (node (node (lf 1368103) (lf 1107996566927065162) (lf 1368103) (lf 1368103)) (lf 8191291231262545068174) (lf 3227973) (lf 909805195557945358)) (node (lf 61027123585063) (lf 138003407790235) (lf 88520752775190) (lf 1107967979624480790)))) (node (node (node (node (lf 2483134469) (lf 7305676349792728727578) (lf 2483134469) (lf 2483134469)) (lf 11879702697) (lf 14967038111) (lf 5682227753418909384712)) (node (node (lf 81605370723245044522893318) (lf 93463991697450) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 4228309039) (lf 1007667) (lf 5682263784414951669772)) (node (node (lf 10404369013426501148682) (lf 129750157590578) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12175256455500821782538) (lf 3326229) (lf 1125976880844800012)) (node (node (lf 128104447385737) (lf 1126035154961088594) (lf 128104447385737) (lf 128104447385737)) (lf 64327135158341) (lf 3342675) (lf 7305649324896429572116))) (node (node (node (lf 79791760605869319544422404) (lf 891797394118197274) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 64324987412517) (lf 1908935) (lf 9076464691784659927048)) (node (node (lf 7674638256168252850312) (lf 891806192492920874) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548449) (lf 138555311210682) (lf 7231862344203410636812)) (node (node (lf 34636696870927) (lf 8781695121958818873412) (lf 34636696870927) (lf 34636696870927)) (lf 114912724082885) (lf 3260709) (lf 738668409717555214)) (node (lf 1417261) (lf 65426780905495) (lf 3178861) (lf 1107966880112853012))) (node (node (node (lf 5033385995) (lf 1062939679261081636) (lf 5033385995) (lf 5033385995)) (lf 34638307581975) (lf 1117024664621220008) (lf 1071931485487251464)) (node (node (lf 954862087250813074) (lf 891820483057057842) (lf 954862087250813074) (lf 954862087250813074)) (lf 14228717765) (lf 1056881) (lf 1044912086343630860)) (node (node (lf 1319065) (lf 1107994367903809606) (lf 1319065) (lf 1319065)) (lf 61028197556295) (lf 3457327) (lf 1044913185855258638)) (node (lf 130303739125901) (lf 14564368537) (lf 3187075) (lf 765694403380854806))) (node (node (node (lf 81000834017453136196747268) (lf 91264968441894) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 138001394393243) (lf 140203773255855) (lf 1107960283043348488)) (node (node (lf 1253401) (lf 1044946171204288562) (lf 1253401) (lf 1253401)) (lf 57729259986953) (lf 3547567) (lf 909804096046317580)) (node (node (lf 1324083581899038726) (lf 9076843030437243453514) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 5436448841) (lf 3162439) (lf 1071934784022396942)) (node (lf 131403519221931) (lf 8389369885) (lf 107760797122610) (lf 891795195094941718)))) (node (node (node (node (lf 4630814725) (lf 765696606833295386) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 106390194915959185433296928) (lf 630578720125583368)) (node (node (lf 927828394321764490) (lf 93466273398826) (lf 927828394321764490) (lf 927828394321764490)) (lf 12819325103) (lf 8121147447) (lf 666609716167868428)) (node (node (lf 8043618172539944263826) (lf 135247850012722) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 120410416455883) (lf 3326231) (lf 666610815679496206)) (node (node (lf 8560118009301034123400) (lf 1126030756914561134) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 102762974726248130400632852) (lf 3539291) (lf 765693306016710676))) (node (node (node (lf 109962438246537) (lf 84670180638746) (lf 109962438246537) (lf 109962438246537)) (lf 64324987297813) (lf 1958055) (lf 7231871349203642138632)) (node (node (lf 10403111059) (lf 1044928579018309674) (lf 10403111059) (lf 10403111059)) (lf 1613893) (lf 1153060608667254972) (lf 765688905822715916)) (node (node (lf 105014032031895) (lf 9076870048736472842308) (lf 105014032031895) (lf 105014032031895)) (lf 130305886871749) (lf 3211559) (lf 765690005334343694)) (node (lf 59926403964941) (lf 1108007568621101254) (lf 3244399) (lf 891794097865015316))) (node (node (node (lf 11476770955) (lf 8560172045895129923620) (lf 11476770955) (lf 11476770955)) (lf 3825655861) (lf 1639371844329504812) (lf 8560172030501967134728)) (node (node (lf 10256632915856673923078) (lf 1062957271447273522) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 43435608825863) (lf 2105585) (lf 1107962482066341900)) (node (node (lf 24741763391493) (lf 1071965570750857286) (lf 24741763391493) (lf 24741763391493)) (lf 114912858300615) (lf 3473719) (lf 1107963581577969678)) (node (lf 8707709976289488486540) (lf 51133398278171) (lf 3441021) (lf 882787994900512790))) (node (node (node (lf 112711552966797) (lf 91267250143270) (lf 112711552966797) (lf 112711552966797)) (lf 4094074925) (lf 111225898279995991998988336) (lf 5682236762817187397644)) (node (node (lf 84122774184073) (lf 1107996566926999602) (lf 84122774184073) (lf 84122774184073)) (lf 110514274869385) (lf 3244301) (lf 1062926485121810444)) (node (node (lf 100067236446375) (lf 1107996566927343690) (lf 100067236446375) (lf 100067236446375)) (lf 14027448521) (lf 3293511) (lf 1044913186661007374)) (node (lf 8781505959783715651750) (lf 14832853149) (lf 17247649842) (lf 8560199059796312801302))))))
set_option maxRecDepth 524288 in
private def p20016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e62038138950b271c1674883910607a43b04a83938e0b2a540c47d08a129fe008866294fb14242a74a7b86160b5a53cc259005e0392281c5030ae929de12c802f02f529d627881a894e70bfc16b45af830e16ba538c1ed035129be0f4802b02f529b64d381a894d700cc1734a6981fe01024e3c56b000d270600a84ec8bbb06f40b345d983d206a22ebc2f705cd17460c081688b9700b41ac89c70631008601084ec84f7003c26e427784ee09ec15e45c9848605b22e0c03105cd16e61968399138116c60c685af8022058a2d5c295097d08c611881b702d916a618c85a785da0ca416a45a189b626b41734563805a158a2cec05d017a04a4091458d86620c622b1c35905d1134e2e3841e8273052c09c428389a60a0a07ec4d501f9082626b82088a47017429144c389a2130a253c4d5094d02ae0a880aa8903135c24040fb829e03ea25dc4d3097514b62d5852c89bb158c26e451f8ac6147a28bc5630a2d140e2b1850289fb158c27e45298b4214a228ec5a10a3914562d085148a03168428045678b9216322abc5c90aad15562e485548a4f17442ce45218b82149a289c5c10a2513fe2e585b889f7172c27f44ef8bb216c2271c5d909f513862eb85ae883f16a420f44df8b4e107a155c5670555001e270800689bb13bc00344db89c6001a09dc14b027513660ac852081530544054448589ae177205cc159017102ce0ac80b2816f056405b412d82aa04b205ac159016904ae0aa812a825f0554097414982a605220a2c1530289120e26f848482af137c241410b82ae042a25fc4db097d12ae26e84aa899f136426744a989ba12a20a3c153028d133626c84cc8997136426545ad80be29a2066c3ff0199169614985a48ad301b419344258556107c2d6856886eb016c056808486e300040b1420586ea10941b8420184020ac4102452b809e14aa2a3c0330a8d272601689c894d3075c0d944e989d2001a533c2f314cb28ec1724a63803e0b32530ca1f02f514262d0850894bf062c0bc4a5d803e0b3a52dc2e914b326b42a54a578b7e15ea52ac03314222682526ca4d0af516fe2e585be94a714fc2b64a5182f613ae00384eb0a89293e00b816293b700cc4ed4a4d8b9616fc23a4a4b876600c45234a4980620edc523c2e90af3001c2bc85d909c516f62ec85bc93b7280c0bd452f85e60b2a295c1350052141e04b800713b6141a290c21f016911fe23983190b12170a1c1c38307f610c2104c20908fd04c60aa813089ef087c0ef43e98a5614821a7c421084a0d3a09cc13907d213dc2974a19846e08fc3d445478a8e05e22f1c34100c2020a054c21306f602a22efc2ff05a9176e50c848087ef0bfc01e428385060fdc25d85db094d1756036800a8b3f0194005406380c629022aec0bf1465148e05e800a89e713cc15542678bc6157207ec267094e03f42ea85ab0a45143e033800a89eb13d428744f789ee167a295c5e30a55166e2ef859a948b03fc05d80f294870c2c16a49b1859626c40b145c789ea171a520c0bf001528fe030800a947b01ac0054a3b859a28e62b585768bbb084c1bd84808bb717342ee85da946f007c1678a358aea14ec0b34a01941605e24d8c5390ae716842b945df8ba2177a2f0c053063113e62eb84f88a8f151c50082e68b33018c0054565847e26c2279c4f30ac90e8620f85990741168e20f84c30bc2168a066c28f02aa033408d812c94670174005412187a60e9a08fc1210012047a1b7c37f082228bc1b78431063e28c61e982d8890f137c2434a2f87f20fec16c4a2d88fa11ca1b7c37f08620bf41b745cf8d42123c34d45ad89ee16b2279c4f30b9d154e2ee85528b4b0554202807f025d16662d285dd0b3117862f185e08a33176428c45258b961492515c35905c9100e25b84db080612fa514c3591245141628285d90b09289e2c38592944b025c511ca1b0af5288629f8584943f025c50ec5411437172c28344e78a0e139c2a0817694330aac2e385c90acd285e2a485b78bae16da50ac9d90a95284e2a1851b8b82146a508c9fd05c915fe2d0857e941f277418e44e589ca001a4e8c9d10359283602881e90359282e298853c93df27bc00389db0a491546099811689e313c42a84a098a9e13b600384eb89da13aa503c9c505c9281627885469407151c1748a0189e216024ffc5d90a0927f62bf85a10a8927ee09980f493f315e42ec85908b0f172c2c349f7803e059a4fac01f0a9b15340b184e70a6914ee278853a93e70d0416c49f18a6215224dbc007136e059a288c5d70a2127be09381148b2b17042ca49ed806605e24f5c1eb035127a605d800a93cf00ac0f8817a93cb0bcc17249e3824e005406445318bae14c24f0c05f001515662e0855893bf0c6c4eec0070b0e276e2e584e493b314fc0bb49d780b20c6a4eac01f02c5274e2c4831c93a3153c2c4c5a10b11273e196831a939b015c18e49cb86ae272618e89c785d227164d6858493870c6c16785830ad7175c2b549c1803a0b3a4dfc05b015a02824dec02f04b205e24ddc1651373001c4dbc5310bae13824dac12700ed26ce02d800a9363006c0b349af82f6184c0d649ad8bb215e24d5c5cb0a9926a60f589a5134f05ec309c54b0a7f176429f460786ae0ba22ffc5ff0932123430345ff8c26123c2ff49a580aa07ac0d649a386ae0c724d0c03302f5) (ReplayFast.packedGroup 6 0x1a3b3c767091a1d825c1c12d00fe0ffc5b1408181020214202812c970307240d943cf80c22d54124835f064505661b28b5480f30f441e780d500f200f20aac15502b202025bfc03109d9033627f8534810f03340434b5b80622d6a5aac33b16a92df62ba82cc96f70a940a44b7980be074a5bbc38106e50c6e1f3831a96eb07ac5624b73842a080a200c3f908020c9258bc05709b90d86030836106760c8a4efc1b7162d0eae1f3805713bd0ea61d5842707512d6e02b85a094a7007c01982f3158a294c16642dd85ba0c7213ac2370e95074e0e9827496ab0d141244aff95fe0c9a0fbc1c903ee06c2203c053080d05f60ac817c890b135c242421382a2084a597c053165d29f60288a7c955b00bc556451f8062147a2d1c14b0b452c4e0308b5a818b007c0624b0f80da2c4a57dc2fb15f5172e5878322829f014c2e540fd829e03f2214c37d08512d4600b8b5481c300c40704b3f867e2cfa4f2c02d13c902ce5a880b281970f5c0654b3780ce2cda5b8c1bf15512bd60328af496df00cc0bb44138546104a255c3d509552d2e0328b4a82a7019c0a94adf80d22b7a265c2a309952db6194832296d7004c17c82cc96d301b41924b67867e177a56cc2f315a910a6214842d06fe2b625b2c3b705cd176e2df8540899b07640b444b1866e0b541bf8322882712c420984cc89a70064542421384260dec2ed448586f6134c242451193c614440034b6380c20c925b0c36b064d2d7e030834706492d765048aa889bf065c0b4426784ce096a155c4df0a4e0ee2085c4f50555032e065810a96b70d04564832516560af416a4b59968e00cc2c082e483c708540f14b5787fe04b256bc3ff15ad2d560dd81628bb301442ec40e1829e052c1d980e096a707b423944ab84da12aa5a8c21f01712d3e02784dc969b0cfc1924b4b83fa06d25a4c05509b92d1e01984dc8a0b0d6c0f8850481bf000409a80de94fb29f40d64b45864a0df41934b4385f206342d8845109de14ca550c01315412d062c5831c864307ec0fa8246862b0c54167431f863e0c845874b3f95da10441924acb84f22b2c25c49f9800a27e259ec1c1149d27e617489f907252cee2468604967315fc172415382b2054c59bc367013d2cd6176803c9667282c0b149b1830e26c251ac01f14692cc627c8006818b15ac29882cd018a05920f0c1d902d907760ee82b503c12cbe0168359148d27961ae89e4965b0d0416a4b2b80ce0d9c1914b2986d60c8a593c5170ae92c9636b847d0db12c8e2bd82e4963f2c7c590cb2106b60d744734b2191f60d644774b1f8eb61d441ab8752958f073c5634b1d83a211aa563c1b1036617fc56344cb882612c42654acb854e0a8c5654419854e106258dc06d161605b40b481b3050a2c4a58cc06d16022c3e16c832505aa0f4c20883f906fe092257fc40f15fd2c1e23e845e958f073c5638b07161e05b258bc1e503612c460d981b102d205b4585828516212c3e1428b0e962b09f40914b13959a06c4588c29f161f085c1234b0d880a04c2585c16d04d605a20c9c19302d52c2617c82ca960f073c563826b02d90e261c48482960b23ac17a88dc851b05a4146816a960301b41914aa185ea0b2a20cc41915410a7607c803682fb05f40d88b01053a087c1234b0385e60b32580c1b5050e06c257fc3cf06dd2bf61ad831c869b0d3423541d583aa09d613a81b295f70cf417e824895f306d457c81b08a0b0c74282809695f30874143824695ef0e74166429d82fe0a740da4af583f20272579c05109b92bc6179845105ca11a62bf85b2870b11b423483850905147e07282e90a3e1602556c25115592bbe02d80ad06ea020c56bc293025902ce05c80b304322b5a576c33f06452a561a582d48bff017c0d8829f036510c60438083043e02da1c1c5ff152909de2ff827686df17fc1c142bd8bfe0dba124c5ff0861091e2ff82bc8437092415982468397040c57041578906055c10d81cb03611296252847495d700b4172456186520d4c191452d8a5a1582574c4510ba2117a573c367064d168e206829b0b452b962778a8095c709140b64ae1815a00f256fc27d03652b760c0817695b715cc1664ad9874e0b4a561c01b15852b5e03281b095ab007c1654ad380ba04a40434ad180a20252567c4ff08bd29f653e8096959b01b40d94acb80da06d2564c06106820c8a563c1cf02d1274602c89d115612b160c48176958708fc0b24ac1859615ac2a449b1803e26c253ac05914e92afe50285b4957b09f42d64a7594ea0c6255dc135012d28d651a82ca835f06bc25a4a8f83122a3a55cc53902c52ade0f8802b02ed2ad602784ec9567075c02f81b093a7274c2a74ab180b20c62557c06904fa06d2556c4eb02f113f627e8580955701841a383229553012c0d44aa7804e2a7a552c2f305962a8e51c82e4954311dc267428f816a02cc1118040825704ac097828f01ad2a7e2bc82e4953b086405c4a9b86ae0c6254cc12700ee13ec27245d1836e174254bc14501452a561468215057916a625c84b507fa16a2549ca0903512a461eb810a880f00b42034a8f805e05e253cc3b514f109ee012827a951b161c18d4a8b870e136253aca750b152a2618c845b08e52a1e27885c4896726e40b1428b897212cc14584be8b530a4425f41db83b6020a203c3590b520b920edc29303b5)) (q (ReplayFast.packedGroup 6 0x1a4a671c48d191d338605e87b6991f323c4184cdf8032305266ec1eb102306a42e881768f27204405e879299b71f2405d880699b3124c33b4cd7989623d214ec0230539073e56381cf02a9335605f884099a72b1c36f4cd18882333e5438cc4935300bc4d44ccd918e332e24488c499931c14244870295bb015456e4cc5998a2422663c7cd09121f2a662c489120d330e220899299831e7c05e8818935309cc12889a8997f0e744c94cbd932232ee244898e99732474244891a95bb07ac0178a9309b606dc29f8add02d12946017825114a12a1e249848f132526960f589a5150e11ca65bc2cb0ada15bc27784ff15d132d63fb80bb0f7920de3fb80bf106d32ce24888f290cb08e4432494b891e252a4e1c3e700ae0cb44e14cb1891a1d72657c491195b123448f4cab89221d7a654c49111fd09ee1cc8b6b04f615d264bc1890056325a5f1c02b17c5329e02a8273005628245064c35891e30d2295c1e90a55285e244875e88bf285c22f4ca5918a123c44b4ca3891e2552650c1bd0351327e1ce879e993b015c02a8894993707b40d64c99809e325e2758ab6992b0fbc5af4c93902a02f43cd4c9183d22b12647c0bd0f6932361f7832498d712646354bad891a2eb2345c0490d15322e246889e9913012c3694c87838201de00e8333024e01dc1674c8589d62b125f1c4ed17c5320e0178a8499032b3c1674c7b852a12d21e7cc7b104905660ac83ed07d60f3a259c02f09652cce0c481eb166531fe246883098fb12344784c7b817a1ea263cc27313490566193815906492d3e0148b4e98ef09444f34c75837a2f32639c7df01761e9a638c03105ee03e40c5803698cf062c0bb49cf80ae0f9c4e74571891a245a18dc05706350b8e2b785750ae2161c2ca839900ae0f9c26e839305c60c723c7cc670f1d31b6636885298df00741ce8a8498db123442d4b4180ae0d645ec8b4098d7123447e4c698fc602ec3d54c67817a02ec3e74c65891a25d262ecc5d11f912ce0c484b298c71f7c05f882298c31f5c05f881498bf1f9c05f882a98bb123447a49c986b227222edc47d0bb5316e41380bd0f55316605f87f2988b31143ed4c578fe602ec3dc4c55900602ec3e24c03891e300a629c83d017a1f1241cc839017e1ff25e6c055179931463e080bb0ff9313e17985c0989b1f1c05d88049897123c4b64c4989322fca623c0310af21702622c0bb0f3d281e5038318988707f44c74c41805a2d3c1ac858b0bc130fe2c58a9a964f0ccc4f18b27059d20ee247883a9873013400c8c38987b15fc2e04c3b809a2a1261cc2f3150530de24c8702986b12644b64c33809601543584c31837e06aa5fec13517f9300e601883e8a071f9405d87ac80ef140c03b4c2f802e012c0dd89b68457153c11581aa985b1f9405f88288fa302ec40447918f2202f405d87d08f231e2c05f879098571ab405d869e9853036c060414588360512613ca8f031214f42988bec984b0bb40204c238f5a02f44144a9980922a62610c4c50971307e24c8c1d891a238a60dc18916a11e5600b80150f2930660c48b3396662b1260bc499182130362468c0d0fd9144611f80490a21305619980491509304e02484dc9823123436e4c0f891a1c2a606c0bf10612db65b68b588f4b0e643d24c0b87320e5c350480d846a1a82395c80d06d61caa5f3c2ed17cd30261cb8b028f4b0e5c3d24c07808e13b2602c48f118924e62478938944b00b451282e4882b002420a832684ab0edc12a851e980702f43e54c0180361e9a5ffc35d03e214aa5fec3b701c92fee247893297572eac4994bf9891e20a25fbc99517eb241c245890a932b123c24b899497e7123c3e54bf1911a123c43b4bef87de0c9a5f6c01b046a0592550c2f515412fae17681e514a92fa60138a8297cf029401f4be585e616042ba8ad985ca158456c4be38a9e17625f0c1bd0bb12f7e016835d15e617145a94b9386a62e4a55ac02d15692f760b189df1589177600d82350bb92a3e1288a8e97b709444f64a79942629e201dc0ad00752f660168b4e97af12345c14bd589322f4e24689108fa71e4c05d87d297a312343f64bcf891a1ed23c7c789017e1e3a5e6c27303552f2e246849910612f2641780bf0fd52f1e0c489ec978b06245404bc38fce02ec3d747d58faa02ec3cc4bc181761eca5dfc7b101761fa25dec4990ca92a8e24684990cb12a865518aa09777123c4804bb98ca62ede2478674976b12645d9c49111c911a6172846915012e660138b9897071ed405d87ec852712643a840cd819a117a08dc00902360214041829317052ec64aa8baf891e23a25d6c49911e12eae24788da973f0e8c5cf4ba990a62e9e247886a974b123424c885a823700245b1811b01052e8e5ce8ba18eaa1de62478778973f0c241694b9d891a12643ae43ff815a00245b183ff15dd2e6e246894a97330bd41724b97891a18d258bc3e7162e2d025adc3b316b510560048414959f2b3c2b74b9585e62a8c56c45db88e6176c56243ff87fe020a20ac0ad171a105404f4a93805e2a4a5c6c00917192e4e0f289be97230ecc01882e8952707ac5494927891a249a5c7c39707321efa5c6c0ad137e027c5c5c2a5028916e61f385b900ae0cb4546ca8d0add2e261f38393162e165a5b6c35316da2a0a5c3c39905e600741668a390b830ecc2e04b8580aa) (q (ReplayFast.packedGroup 6 0x243c02b8357162d163e0198ada8afb00243e98c6919e21f5400f8057086a00cc2768d1717850c6e24687dc856f038424c82b719f6030c18d815b091a216a15bc0090636073c67980e109320f8c20f80c3003a0adc36c80490922246421a8443121a21ec297c2f30589107e5df85ed16210f8e44988ed0bf22c4218dc49917ba123444f848d0922126418d83df8886247a18dc49501c2126424883df07320074004831b123221ec42b843500662b6c486431b873200742468491092a12642d6891f086a0f8c423885506361ad21f1c48d001210d41f18575059a0bcc48843e3940a14ec2468bd5124221fa1efcbbf19e216b419ac43508860c545e187d506370bcc16343158d3602ec35343138fc202ec3d442c780320124162c03300122db20aac2f31a2e15fc2b98ad881c312640aa801d01c2338a0aacbdd058a12640708313088e0bcc5c38c4f058e311c6758c5b0aee1e4c02c843b0ad6324c2978155065a1ec2189c0e1062a0e641894315893233ac21a8ae286272f7401883b3058a124424c831511fe244c2198439123a0c4c440431597ba00c41d982c5091a126421d84350886243c47b887f0627181c1ab83130aee27e42b58314858b123424c80e117ba0b145c38c8e858f03845c3849919d6110c3cc843b19da313c2c08a050062002461e8ac503d6324a162c48d0922126407082c719c20e641628844858f123424c80e1086a2b8c1cc8843058b2f7424a800917de28e464640e197ba03841cb849909220c6c48f82c50b82160450285770b6e13841638397088610d421d801f0032126419a8bd509322e9443f891b0dba2bfc0f589171a162dba19ac01f0032107a18dc31b092212640708397123d0c6e18d8443086a10ec070839717ba1264018800917aa2e9443f891b05e6204462380490c090c6e2218435093203841cb8bdd00122f5443f82f3187a311c02a889e8587096453740e181c2110c68440e189321244246891f17ba0ecc01880e1066a0f9c1c985910b2626b42c382e705860c6a19ac435091a12641d9800917aa0bcc62785770afa15ac2ca82c907260ca41ee832511f90386246849117ba00c41d9800917120f7c0708055148e2a141a98329064625fa070c3df17ba0ecc0188b890922126407083350012012460a8a47150a0d4c19483230c1a22f44348b1112f10f7e5ee83e3076600c45c480e1001210ec21a83df00aa291c542835306520c8c444897315ba219a1efc435091a126407083df083d159e24688ca883f002430243e385e628ec62743df97ba0ecc0188b89093203840048049182a291c5428c4706a60ca417983230c16225219accf510b903865ee80310766007c5c480e108861264248858f11fd03865ee83b30062007c5c48491091a163c68c80551692311c27484e5150a165c17982f105de146c4d5839301c20f8c1ef89751116183c4bb841f0866159c4be8cff152606ec19a4975886a25d268ccbdd0b1e123424883b30062007c5c4897f17ba163c24c83b30062007c5c4889510ea10d45ee858f091a0ecc018801f1712002461e89748b1f007c1d980090b1e0e4c1ee8325064e28e61948353059e28e45c8458f8b22163c4d6856b1722158452e4c3d803e00c461e4c838bf234625eec48d093233cc478431380620ecc26e8a471906165c189839290b7227c42d82b7122d24860198bdc892b125424c892095b70bcc56d8d16958f072c0a14605913e1b7442d8605158d304e00c8c12828702ec00480ad07fe2d541b48143013d34663688ac7109d2df65a38b7c987b0bcc61e8d178a7215145ee497180662042305c60b12e22c444334d15940a2f72689c03314c9299e0198a669a23126448f4af38a8a2ada4ecc053008e1b4a064c15d019127364ec84da92431234490482d87ce2732043cb5f068e076404381e08f6320b405e87b095c71ebc05e882a8bdf00ac0288be309da06dc2a2816903022ada2f6c5ed017617ba1c2c1b103ea0e122d6c1d70b5a2d7c1a384af08d9297e2498cf685530aa4267446b836e11aa217c4eb13cd10ae2758a6e869b094c4f3415780562bca011c02301f2038a0aac0091622055421781568577009452f4155857e002458881d1085610bc0aa834c856f2c440e882b705762b8a687c057009e1dba686c049009e1a324cac9a90ce50f2e24c899481fb0f2c07e4d0b83021332588c00903a22c420b9c1730359280650081629a131264657488f809e325a43bc88f1102124443b488f8926223a66acd07185a124c66a4d07893212444194d05847e241a447c48f111d0336066816289e713cc2534d03836e079460c4cc38926123c24c8cc297bb06245ee4d018a8a05e267fc1eb037a01540d44cd599aa202a67ec05918c133ee3eb80bb0f3533e642080bd0f9933de40580bb0f99204e0278029026a204c2744be380a22f8a67ac00919a533466688cf3893212442468441123d33c63db80bb0fdd33be44a86d30bf62b1a301c603113a2b1c36d4bc197821faa669c8a10c12334a419c833017e1fba676c7b3017a20ba675c4990922338667088329027146c07245c9839a172203bc01d009201da3ccc799017a204a593c48d093221fa57fc47d15d1204602a823183d613b42a2854f102101de593823100ed054e0a9836715fe2caa674c72d106609644f34ce791fe10ec47d4ce5891a) (ReplayFast.packedGroup 6 0xb1e21b844111990b160078c70856f014c4e44079879a01e20a8c1510909084e26b8212854b014c282429d89a2168a0e7c05f039d054e03381528507003c14e428198b220d212ec0190f29082e02f8b8083ef017c0fb41f980d632320e9c06b17dd070e056803e82fb04941528202828707940da411b937216ba075c19702d5038603281b280ef12640708077181903261298a6e80ef03ac064807709220adc24c811b003a0e644e188ff08860b8420f411b81d60154064807709220adc24c80e118d233c419689cf0876110c21a85850b062f041f18bc309de16dc1ef82f315fd03ae064807709221264070811b073231a46788cfb00ae110c16f80eb07c5046e15b811b003a032403b89c30932124447f844310ea00cc60a800919de21442c88894823701dc15b849901c231a467d89c305be03ae00c8314819301dc15b849901c233cc18985b911cd01de2468491056e126424a8cf3058e0e6406480eb00aa0074061810d028601dc0be86df023621dc21c843f12262474179847d059a2f7c65b85750ebe0ca45a483ff004e196a08dc11b058a10cc0bfc2f3122505f602a810d0876110c21a852f05e60b34162856d0ade15d443e86bd09de13fc5a48bd908fa2ba4013873b06520ffc31e4143818604340608055003a050c42e81bd190e1b7c0be8877087210fc489891d08fa2f7c6408b430ebe0ca41ff865a82fb046c1628be308660bcc19a87808287015400e843b0886050c17982cd058a15b42ba887d09de2d245ec8a81030215f20a1c43508860074061810d10fe215416e8c870dad03ae67980e1093212444798435088610ec0648055058e0e6400e80c3056e04343f085f910e623bc475847d04f6193c075884f00ee17bc368875107fe050c19481cb05da32da075c1bd19fe06244fa40c9858e0e6400e849509220adc24c8cf3059e032403b800919a610ec22184350c0605f40e7886d113200cc179847d01d505f622c80090d7a1b5c592803305e603ae65b856114c9032607584910932228421d8443086a2274064889881d733cc24a8499056e12441638399059e007406181c3088610fc48e8439021a0024060891305e60b342b6857509de2f64540875f030207e40bf825d01d605f457a41c399e6125424c82b709220b1c1cc82cf003a030c08680090182070c43b860910ba00cc2c78c1512261b7c21981d30236013c3af820b059a29942b6835309c60c8c193832906760d141f6824904ca196c4d88187006a06dc052808084cb0c340e5420b8c120bb417a8ac70cb5046e0198009058a2a1417a83290236196a0e1c2c719e6125424c82b7092212341cc82cf003a002421d8393019221642c7887c81930b1c00e8cf3092a126415b8491091a0e6416782f3059a15d45ec85170ade13fc2b684ef135a030c08680c1095a002423e8a81089a0604132857d182a29941738353075e0c8c25383290b9a320422e855304160a0c14080c9038515f608680050066009c42385f30e7618f464386bd0286040c01d4393886a244219ac60105da0bd4563865485bb00cc21a843b00120b1454282f50652195408dc323064a046c1ff83ed16ed0b3e004889311e60b7421a843b08860074061810d0012213c43988ef11d611f41678c151a2e1b442b984ed14ba2dac02783290c9e0ffc3a842cf803a030c0868009000a0094015864f0ea2321c36881d307fe02b41948081036e3202163c491056e12640708cf300120c4c678843b088610d45e087d5178600cc17982c7062a0b7c67d805503d60b3c171835306460ca419a82c9071a29ac2bb84e10b6e2bfa19ac56d0ade14fc4d58cdc85c728b452b82e485bf33cc070849906261244678843517860bcc22187d5006600240e783df0fa6163c68b838d0afe29aa16ec15b00ee320a15bc49901c20adc19a8bdd05be12442c982e3003a0b72171c44311fd0b7e2be8bdd066a0adc24c849105be007417082dd85c60e641f3805505b90b8643a897119cd0b7e246849901c22e0a16ec2cd05ba2d2416f82e1105a289c1c9457d81c212641ef8bdd066a0adc02a84910afa0e642c983e28afb1244070849907be15f407084990b262f7419a844311fe10e41718b031225164e2218cf08afb038424c82b700aa0cd45ee83df07c61234248841f07ce0b8c16682dd168e21fa16ec5970b160b741c9441f90ea214447f8ce7086a07ac52988f687c7124463487d519e20f9c5a3843b0b16268c5e043df803e00743e94335856e1264070841f17ba124424683df066a007402a83e3123e10ec29782f3058a21fa297c87912e2243a19acbbf19e20cd4043c009010d107e24c8491091a0f7c0708499056e01545ee8491059e00742468491056e015424c83e310fe0b141798bd487c710d448f42cf8fa633c400f843508862f0c29787d4856f038424c82cf19f60e6400e8cf311260adc44a82e309220b3445082f3086a2262167c48d092233cc07084990afa0f8c00481cf056e107c2c98d11003a0e641718435059e0b3419782f30dad164e2fd8b1111f115f624880e109320adc2be8cfb073200746798893112a22841718435059a0bcc44c457d892212342be84431a2115f6246849117ba1264070857d003a0e64688843b086a164c42c885510a2211c1ab8a668b27126443f8591886a10ec1cc801d09320024019858f11ee)))) (q (q (ReplayFast.packedGroup 6 0x2116129825910891efe40582530fc91e5e3cb8235046e1efa3cbc8650f2d21262488896901b23cc1d989088e731264543448184ea1cfa153c49911c10a7e153829f09690846108848089072ef433742218442120a31fc4990d9d104624c8caa87eb124c474439f87ea0e7a1f5c2610cbe062431f435f88220fac1af824881d70c2c53d80eb032e0344021460383e2180a340c681037e1ce234cc33f146213422ecc33f15da2cfc1bf423986de08e411b869886ff0b6416a837f0411021e03080870015170613c82468b7f016c05681448b630bcc54042578066095a112c57d044a2c722a3c1e90bb200ac50a426d832e0c2c1364257880a184c378424d89321d0a106c25302f105960288ca082170d7455b81f10a8216fc23940a98022062c17b8027076617042a3857704ae093427c853109c200d42d8816508a20834054827f021511ae1ae802d008a134419f82ed08d62c8a212c0ff00790fce04f8b8b01410086008802084c318ec42f818b109108f61bb83c307e6098411e84248d77061c0c486468cf3061c0c486788c7b123448243af875e18f446244c38f5a1ed41cb87a686df1aec40686dc85370a6c261434f86de0fb41a74881866e0922144c2f3051121fe015862690fb00c45b2408381062b5c042487b87ce2d020a6c363064503be07f80ee822705340a5811290f3000c000825104e626ba43bcaa30ca521d605d863890e71264314486f86ba0b8a31ac01d002618d4318486d84b205ea0c8c19102d118d6009801d091e18d2434c48d12f5219e3b9848d0edd218e24688b690c315fc2c4840690bb014c57e485b809200cc4f740f582660eb407a459b80ce2b9a25dc2f517d10e7e25d859b073d056603081588bdb071c12382a3054e06d215cc21705720ac42f64859877a0d94175484b80a2326a144c01d15ed0476092811d05122c32385cb5f155610441a384d108520b641e98a2f04911bc60f58aa88d8701a40d9c1d10afa06cc0d8816d1616085c42b44fd84a60aea1becadf1a062aba094c2d505ae0df410440e789fa00da02ec05d025216744d980e70239135e0c484d68ae715fc2b982e50ac20b2a22ac06b07de2c52095c2f30255102e430823712a90e864f487ca87130d4c0e9412b85f2199a06ac12b01a90b06514876085430a64205813a850f006461d41df850e091c13c81de844b089422a838884c30f0c16083a082930c1c16b40fb8e16123437e40dd81ba098407d40e785420522065c0e701951ae635c86f11166070436146b990c61ae40df884a8de306f40dd86f090af0a1414f824690ab11f4066485195da2d3415e84d0896f0fbc13e84b6908f016453640e384b20edc07148458fc20ec43f2464f8c9a0bcc32748438c9a193c17986548fbb2c143eac2f705f2235a1dfc417077d1f4e10482d68f63126445047a597b21d323ccc2f311991e560c380110a5d1e4e0dd801716b91cee11f869a864b0fac19246bd891a1eb2353c48d112d0ebe1d788a507361e7231ec7a5115518461cc89068c1f126444d460d8dd21234371460b89321b4a304c6c70c0b126435f4603805629dc09a8a1e82f700bc0bd8a1301c917562fc85d481e302ec07f80f08a9b15340d54601805607a453e45fd801202822fdca0316dd12161b083eb0491082624282088bf312145884159890a05622f9c48516a917be2428b1286431214190431f890a0c7a2f6c48515f1174e2428b0e8b97121458d44d9890a2c62254c48515f511ee24285ca870712141c14277890a09da1b7c48506dd0af624282bc849312141244247890a091a17dc2fb066e0b521e6c48500ce0bac1e6832688c700b455243d580ce2d82136c16902d60b5416b846308ae10d41ea826d095111ae2df89ab06ba07b45a981a908f611aa22cc02d08b10e2e05a84d9071517361ac85e088cf0cfc23345b98b122a6a2dbc25913d9168e1d98a468b2f09c40a1459580ce2ca22c9c2f516b1164650481ac8b1f06ec0d4458d805a13b22c1c273034d15f60e881688af313b468b456f809a16322aac0491381154e59880348a5f00cc2758b6e8a5b0d6c416451783d2269c50645058a5a096a273c01d09b9116e22d8a0c89af007c0b24485890a2cec2fe44d1867e0b52253c4e70129127e00881871375126e1ab8a06890b123c24c861088bf0cbc637445d8bb2116e3098a6e88b315e4575445385aa0bb45ac444d93a606a221fc1e9183110e60168a2a8237009408d43c583ca29421d2c1e916dd0c3e02c89dd156108261d183a50491063e0c782090085051e16c830e823304640a3411387ce044a1c5c2190361089e1c5822684c7071c0c78168843f00ac680820f8056301a104c21f02d1071603089e880e700cc0c4801f05e62e54578843905ca29941bc85770b0214c42708a0502ca114c0bc817704fe098c1e2849b16b201cc0e285d3093e129a0e2c20f0aaa171c0e281eb041110e65ca845b15e1107e015842a880b07ac0bb43ff88be06a20a2c09d028a0282113c2270169031600e84f9030e031401b43f985ee2a9a1e6c3f9079a103c12443e3825204721efc8a903e221ba1d7c397193d0e4e24886cc868b124434a433b8922266219ac4910f090856023842e82fb08540be431583d207c444e42e7830e16bc4ef817685c306ec5f142df8266025a16ec36703a50b3e5a2840506a1) (ReplayFast.packedGroup 6 0x10d421548b5809e00ac542476d91de25843b684cb1169100e26782ad0546100a50ec253042914062808cfe8043061c0108af29433123c38149df8daa241c1cd85110f59059e00b816690971abc42541678376277c0b346c1803e005c3604a1780561e4a50ac1bb06e128460de8be29043013c01585788d5f005c0dd843e89430bd45cc80c50aed0e46019835700b2006c10e8391148d0f5e15b84a309420f5a1bac04d00b21aba1a5c34b06e91096212882084472f2c1114a07891e20fa501c05913f306f41b8446986ae11a24f5c05913d5127e012849e93eb01944f449f1968e30fa4f7c01f13d713ac5ba4371831207ac4f5854b0a9214fc2988371158911960c48416819b11f40de80cc882f13b44dd854508c9088e5fc883e8133088c0778a45082e02624efc9f113d5216e2758404907706dc4fb481f865e30e2269c02b01fd122619784d2884b122440f43b589d629da134c2ff04d101ee03d842480470ed412c8023142626f21dec35d03e217ea111c425044629a2134c42514d20ef4111c22304d206721dec00b148a03bc1de809881f300745be40e7801e03e4073442f805610ba413c83b104d064e12081928ad70be417d43d78c0e0d5c526438f83e2216a182c30906090b2602c838f14d60e341c88a8d05910e3e2bb857b0ad6161c164838f13ad0f4e1eb83d3007903b604f83f301da002a4eec033140627b24e7c1bd03761b624e4c9b91835271601982f7142217fa426c79f00362132442c86d0b2106b602c81ac9103106c1b98ac890b30184041436386c6272220dc9cf13650db604e841b06d91206030885085f711f417d442b8926255a207c1bd0a8d0bee2ff8abf0901054e17d80670b360d9c5958153079a103c1f78ac9085629cc05c45018c261012182c305049104c6098811e8563153c28089b481730fcc05c8a9d05622a5a39ac33d11010d7e580835f16d11c2e19f8aab06fe1c2a0a6c06702990d261a4830505a90fee59583fb0b3510ae1b38859066e0bac1dd824883a307440b643eb9536271430342b78056014c21540d781ae05b2130c3b3056d046e008811a831b0fac1308735031a22121f8c3b507e11ade00c83330d6d0b2e19982ca93a707040de86c685972b3c165434386860ce412449cd80923392409c25910251bae24886ea8d6b124435a4665891a199235bcac116e118ee35b8017001a18ea35bc6b700221872445c4cb0ca521c6246849111a91d2e246874a90db014402a872e90af126444f4735830e0982340c8910e9e07a4438448183161142230c6810d06222c39a43a79766236a1c1c235185d0b66033833f0d322d3416c8a2f074d09be196846083f706ec24040d984d609bc06c41f58762158a0a2c931092224fa070c1f503f60e0c42b80e0815f091c1908065015e0512425c0d30a371b74159c0d3091a1b5208cc1eb0dcd03fe02984ec81a7123c61b402d805a014c159409981fe1094020822301320674157826b0232034a265c25304e6116a232c22902f106ae0de8bc70c2606aa209c02d06ba296c42543f1826a21b209cc3f102710ffe0f88c7705cf28744d74295826603ba0f1c5390a8a0b9a0bdc07d1515039614a846503c50246209843b0995023e1a38594811b094420f408b80a207a44e640298052022c0bd80e50a3e146c04784e88117022c2c082e90122023427589a0811728145a3808b134106fe0df83fe939f00244f98b2d1592100620083d313930da412449c3831610124e0c3410b290a0e27182829363285c3ae46a78d4e227a4d7c04f00522aea4d3cbd312011af635e87b49347004400b861a8ae315c4481497f973a1d524bec48f0926258a4bdc01b11f925d60c4801b13722fb24b8c491115924e62468940924307c42ed48fd805e321247cc1bb096523b605e8834919f07942ed453b8a76345245bc1bd11bd221e24c8bfa909f124449d473d927223722d2c49911b90f7e24988dc81af035c06c80bd0b4907b60f6884f0e7907b61ef81e903da221a437c04f0e851cde34681bb0e6d016e02d81b516f20c8202ec0bd00b91e4e0258792894f00ac253403180622ff210ac02b0429039e01380e68c07013c301485b805a21ba2f6c01510b512ee00984ba839b07342f6443f805610fa3eac0271541038e01780e28c9f1f5432743cd86ce0f3220fc051083d031601280c48b1f00cc550411380ae044a242c04d0b1d10361f6848480f3002403c42a580560a9214dc40d053522ce0288a70883b01640d4431d80b20c72154c41d0551144600a8510870b01941c2421d80b2283a0eec273045d076e0ee821d03b5175e0f4835916de288455840e785ee062c07385d6844b089416a428f8a1e002c01e8061051d22ae24c88909137126448745ff804a319a2d7c1c10b5d086610082190bfe080a347c4930e991a0634081bb037a1a3a445c1bb03821d1a15ac2b502591a5613985908d0b1a542498684911307040dd88ce853f12fc14f484f909e1d92432c685091e1a4a28bc02b04a2145a427c1eb0e81113602c844c8bf700cc2fd463d8c7a246a3c1c78309121e121cdc4c307360e7446d47978f2e23c450c884e8e770e744c240b5816a00f235ac48d0e290dbe1b581d2847308e41b7873b0d69217e38a848d0e090ace1ac8a9e84af062410bc1bb04ad07fe10b81fe819f033c5ab82b31521)) (q (ReplayFast.packedGroup 6 0x2354200899c80fb0c34216828f007e0f6c1138456806b28ec1b080a1006a07dc2548441176900d60868361006a01b4050815916f201f407680b309c628ec3b3806d087a03a453f85a481db10b4213834105fa0b4c21883a3025903a6027802105d6006c1f840b380fa28ec07480351476138c03e80a10b5a0d84036843d016612643ad801f0c521d643ab82f90a7616d45e240d988821042059c01f00da10f4027882101da226a03ec03501420d840ac806d087a28ec0b78a3f08820c0c2f78437033a05bc03680b300fa2c041a980a500ee1d9c02780d903e20a9a06cc4a703120f7a059c2190361028601a806d06c210f451d816f01b20464595836702a610dc194835f0c7606340598339070e02840f2812f004a197c331861d10aa1982059c4370882054c2cd83fb06ce2cac036843d01660d4459b80a105520d0c0d7838486bf046451d834f80ee143a1a1c0e5095e2b3208cc0d9147603a41b0803501b228ec08c849913450466036843705d6273408c42eb80da07564108bd4823315e427681e30c5903b60108bbc81b30d8401a856900da043408c8b2b06ce0fec2cd80d9068609241a7838701da0baa097c1770a8a13b424680490dd10366036815307f60d9c595842d06060d441e682eb03aa0eec1e8812f015e0d7c06c804086bf0304287411986c200d42b48a3b02320e2c1af873509fa00ac3b344fd823201b421b86150d0e1d8c00b84fc8c2b169400b863e8b4b20842d2438b86c200d40b7806d085a0c0c1c58437033b00f401f8109057206722f1c18910a913f60248578872712643ab411980da118201aca3b06c200d40ac8119003e006c0088001086e0e4c1f8c66506820bf416983a3172d0e4e21e816f021a11041c985ef03da0fc427e8765127e132c47044fd87be2b142a089ab18f22eca1efc3df12750fc63a0879d115a07141f887d882330d8401a8159087a28ec0b7810d0232015427184fd165607dc1c98347095206342f18663127a06f408d45e380aa178c012865f13f219822f1c05510b513f6271811906c200d451d8a3f088217bc03b84fd0ed2124c3a744fd8056022c0c4884e89c710dc1b04119806a0d8451d84410bde04644b884a980ee26ca1c9c367084628fc1818a28823317bc21b843d02320b1e03b8a3e823322a43a0888f114d03a6012802b10e502e644788d0806b0d8451d8441086e03a408c8b2b0652054c01a8615087a02e416380250bc601540dd8371066b124433e42c780aa2d2427685750a72151460d8b750dce2c2431140b981720094248867a8173015427685390a8a153c19a840516a21c2201ac1530b360fb459583fb06ce019c35d86c10172009401a80490725054e2cd83ed07f60d9c595815309520baa05cc4910c9500d6194810d09da136c26e854509c615d40bb81e5014202941c380b904920eec17582ed05fa00d456a8642823303a41b08437088210f451d8a5b023213f416380170022178e248862489fb009401585e30c590b1e27685390a8a153c163818918362dd40458690858f0cd404584050ef9046607482c70232005c008861882330d8421e843701d2296c08c844109da151431086270e9a13f439f4621888210f45324615803e18ea2f1c025005618bc50a8614866b061c33c84010c410b1e012887e8233191c3a28021119103a61b08437088210f451d816f021a0b1c0338b2b06ce0fec2cd83ed01d2092418182eb02a60eec08c804900aa181208cc99b031221c42f1802f066a007c00b81190dd5178e23087f5142a1aa2230c07700150cd624884ed091a14e45a88714858f0d84220843d1476296c16385df16ce0ca42f181890d961184372837106691b96341874910aa1d1a365c02b0d961abc0f48ac50a8226ac0b284910e1d1b2e365801707251b2e0158189111e13b436588891571178e52d84370882178c24887808bc7177c1948b6705fe10dc2f186e5002e03ea372c1e90056022c27684e50302153c27d803f02ca029438381bb00e90b1e52d8361086e110421e8a3b02de0b1c0f686e50dd600ac3a08687142a1d92375cac50a8a13b400b86ea8dcb1b944538a390ec50b1e52d8361088210f451d801f058e29943a5878306e206ec3424a65831200ac447808b09da234c44e854504190b1e52d84370882299401584ed058d29963c084930ead0b1e2a78545086e110416381e90d9206ec384870d069a1b5a364c8b3034e09cc48742c7886e1b241638899143a232252dc04900aa013c341499b891a12444cd45e3886e159a0edc1bd087d033e0c4840e810b0d0416980610bc6021406781db0085145e139851694af0ca42ca448780c20d0424349f391262f8c3a846f589221bd24b0c43508662582258c1890115121e0a68b69064a0b541f6830704910b6603385d905b111e624c86d0880306ec37843d583d21e4a1b0cbad14750af60fb81fd965a0d0456482bd16c507de0308b2d13e62b24258840081230d840fb836b07aa2d2c0fe8487012211e2529c49911dd293624c8cb2947733445d84a39802e0b82518c02b011528b600f88da8603124c38241ff92021b543aa86af112d050638088c30d5e1dda074c36706020e1c1758b3707e60284074814103fe010a057c0af064209e40da4a2b89261dea2b4c36507da15a242ac01703822152514c1cb1719289e027842e943f) (q (ReplayFast.packedGroup 6 0x19c00b804901c606ac05980330af2078c10fc48f0926264c21a898483c700cc024801709ca13ec276853900ce15e43d6890103c601d6481807504e9078e00b8033009215e4480833f169a290c1ee86530bda165c3ca40e3835602cc03e803503c6012400b8067006615e4071848f130a012400b81c101c700cc26d851909da151426e858100ce15e448080c300ce236c08c86530016140c21a890901c616dc43e80f7030230920f1c03500fa02cc02481ab002e019c019857903c62404024892d043e1f120f1c035006606ac4ef81c18926123c21a8992835702cc03e8035002e012401980670af206bc5ea4075838201d2074c06708c22372059c07d00ce00d405980e903c6182402a82fd0bb227a415386fd0daa1bfc356827304a206aa17ec0e903c600d4304805500660a9c2e786d512ea1bf2153c4351991078e60b80e9816601f401a8033054e078c17e80e90092005c03385d909da14e42a78c1b120231d44c042fd83c606ec01a807d01660a9c019843505fa331c2aa854f08661bc465e42fd80ce17640dd8049002e13b427285390a9e13ec03a8275092631d44c641e3806a01f405982a7009200cc0f182fd0f3e155429c88bf031225d4561889e85fb012400b82fd117d078e15381e2867300cc3e4830383d61e4a17ec0670bb227a446087db13a612ca153c0b300fa00d415381af0066005c02484ed0a9e06ec37885391836124424c80cb9226027e21d890e80eb019c5218a7b0616143c194833d00ea029401f83d3007a066c1b180cb013d0a9e01a82a70066005c02484ed0a720b642b38189167a183a153c491086a1ec2059c0b3054e0be650c86d4854f305c059c07d006a02cc0248033002e13b42a78539054e06ec60d86f1179a0b4c48042eb920a10ec48442d388662412153c03300ce005c02484ed0a8a078c44b88bf12ea002c5478c4483c7332c0c6c435118d02ce03e80350066019c00b8049092213b42a785450a720d3c0c680b303c606ec60d86f1087624da0f1c8a711222a3c4ba87d913d21e720c6c491086a24e2074c1bb0092005c27684e50a72153c27d8c1b0de21f144c18a57136902ce4568c1b127501f601a80b300fa03a4069851b01d3012400b80e900da00cc2bc828f01d200cc024801700da15e45ea40e981d210d466480e9086a1ad2074c18d086a03a40c684350821063621a81af150e005c019804909b61464276843500da06344f48cc7120e14440f1839514f6194a13ac9030b5e194a0d7c49902b3124421a8cac80fb02cc036807d006a00cc0ac874f0d0e005c024857909261d8c21a876882b301f4059803502b218340368033002e083c68b873c82b301f460f88db025b124c05cc435126902ce01a8033016602e4432812d14b6005c276853918361d5c097c48f0efd04b652d873f0d061d1400b818904ea26ea07dcc1b002e26e205cc0b3006a00cc05c812d03d228e407d8ac50a8226ac0ff8273141904b63638017025a04ba05cc0b300fa00d401982a7017207a40d78c0f158a15044d581650922217c21d84990db2056436d40b9806a02cc302801705a606240198a5b0172124420b88a085a702e424888cc854f296c455863f03d2005c35781bb041e23742a7858282b311ac42840b9802e02e2059c159086a1a140ac843501d200d40198159054e005c21a8a5b086602ca153c73f086a1a3a0acc0350066056415383d5086a1c1426586d4854f10d435a803502b206be0f480330f25056621a88710d8e005c21a8433112e231c50e88c281431244469407d806a01f405081550232120c01a80a1023201f455181190ca6124c21a8676823301b400f803305ea15cc0f140a180fa00d452d81af01420a9c0ac8119030e007c019808a854f18ac337861f0d5e19120d7c03500fa02840d78a5b023106be21a81af030e007c019808b199906be666888b0ced04663a18737023618aa03ec03500fa04640aa81af051f2404113c48f1309087e00f84e90a2608d439d89e2835f12340aa849912210556036801f006605520d3c3b71025046603e8035086a34246868d0901d2007c01984db0a3201b408c89e90e72063648487e504b200c208cc01f09d2144c6638119092608d43828cbf13c5046615f89de80fb028403e818d035e296c00f8035006607fc27685390a9e069c63c811903f710ec4c141af831a01f4050803514b6007c07481ff03d2132c2978189130d069e3ba8c1b0d19063603e80a102b3007c096801f025f1b1c44b88c70e8622fc1298189043d04b63a188bf0233223c21d814080fb10d4050807d01d328ac3aa407d81d2028401a803305b607a452d801f057e13b40458545030229bc12581190f7e04b405d807c825b1ce44ef411994a203b653b890880fb2914077807d077d03a666680a194b6007c01a803309da2d1c29c8575014203a407683931836302434940ed94b6007c27685390d061d140c484d703f6293a074c0a1006a296c00f803309da153c2a280e901da0e940c4843b03d21b240dd870918f21b5a076c0e90142007c05cc43b091a02e446540e9814200d452d801f168e03a400f803309da153c2a283a503d2062424889130e1a09cc0dd81a681d315d401a80e9072e215a074c4910f32298a059c4ed0a9e12443af8c790f0902862198435006a296c00f803309da153c24684910e2a) (ReplayFast.packedGroup 6 0xca425d8ad500aa15b4141879e825b0bd42508b5900aa1e7a054c7db01521e2a074c0c500660434074859506d60ca413a86750c8a18cc02a8c6e81d300cc03e80e90ca601f42138033021a09d41868aef06a6070c1a38435030203f4463898d0a02264207ec259076e2772074c10d0fb618e402a8275061a13b41b581c30a8a201c0c08404818b01f401982650ca60bd43d68897015303145c2407d80c201f4191832707da17ca03ec06106d20d8c2f98324808301f4020808300ea00d40548779025a03a406185ad029a124c0d582510022007c496892f126a0624547848f0a8a14f428e84e101be03f4227847d087624c20a6c0c300c2123c1d08808825b03a400f81fd025903a60e0877900c2124c4108987056a2ffc0fd40a98082020c054801b17e502a603e808300ea00d405480e90eea055415e876081d302a403a807d16f201040418061006a00cc0b7810d009e124c41089870f8a08d44db81b70362020421d82188153010404181c080fb00d403a8083008201f4030810d038202a400f8011016609cc07487610c5627a404240e980c2116c1288309056a17640c4840f01d102ce45280b30c8a036c04240a983820a9c01980a908ca1dd2054c2a7168e070403e80a905fa076c05940a980c200cc5f288bf0a2e0ad203ec1c100fa007c00d82bd0f7101f601982a7023601f403084ed0a9e02a40458c7503122604240892c82371e7c4ba88be815300cc5a38be5044d01f638f89750ee90106041807500c200d401980a90b5a01043aa8903023624040aa88db06822b245b1835300fa00443298b9f081a2484482411b80c207f446d801f13d205343f240418152020c03a80610082240403e80b180361eb203ec8210ea9010608d80a9010601d401a810d185207f403e88db0eaa0464019804f0fca163429c850316f2018432980b100820d4c5808329028731bc483404189b627fc22c82ed008102c60c0819b02c606dc2e9404196f2010401f8101014a02c4123809504f2050a042c06106822b242ec8b63064a2e7c1f6830504920e0404241db80c20c242ec82b503b603a2184c1c50fe50ad60e28802815300d403a808301520ad415e88da85fb00cc15384ed0a8a0bf429581e906a62b14564892c85fb0af445242b580c2007c01982a7168e2f9448042a7821a21b443741f78cde18cc2738be48153020c03a81fd11b602a40618083006a007c08d8503029b10d43aa81a71211046e51f807481d3071440240b781560ee4293850c816707143ed40a980ea07f40418035016602a400d87b88167007c054c033021a225c3aa8055156a07a426d854f02ca27fc4818b5f068e2aac42c8353014a2b42041c075006a02cc04180b70932043408d80a9002207dc0a685ad16f2024403089e9006603a446f88e10c9a02bc13a82af06a6233c2df40a980c227a40198bd101522b241a98b910b0214ec5ea40a9829a01844f4808900e200cc07485f70bea345c054857f0c9a2e441a98274829b0afc0aa80e88237121c2548c1c816f126403a80b703fa307205bc0b3006a05545e9807500c2020c4f48bd1086600d400f848d12362ffc3ae4083893201d404184a901c63072041c07500c2043408d8341159210a45b1832507da020c12480b706122cb208dc4990236007c600411b983a00d403a80b3023605345a78cb0829b16042ba848d17220d4c580832914ba0e643da411b80c201f408d82c70e9e208446e407d803e006c03e411b858e0d0a071cac90852106a059c499016502de21882b5016d02ce03a803505b6038c0a68035054e0ecc03a80610166038c4f48033021a0bf402a811b069e007c00888dd0c9a062413a835306d617ec0f588e0869f0ecc16d8c47148e1f741a982751085046e03089e90236007c1a1c4351765046e02a83b3006604346238a4706a6123455582750cb20bd445b811a85fb0b1c44842a780ea038c01a82db054e05361a08ac9138205341b48880854f01d4059806113d20b1c3ef40e380ea02cc07181ab86822b245b183ed06fd05fe56281651219038e03a8035069e038c1d9817f003e124447288dd0e9e06241de843b11c105fe163849103562392071c07501660d0c071834f016601d401a817f006601845a48be5038a1f9a071c34f00ea00d417e82a706be038c3a0435f80c200cc5f28898869f0d3c03a4351803e30721a7c491091a28fc03b843512810d0e00f81c50fbd0bf600f8890854f2f6439f40b380ea02cc5648429083601d40fe80b284eb10544d941e38766006c0198a47172625ea059c0b3183a12a403a41ab8e9e05bc0278bff087607b447e8936816706ac01a80750922078c00d80b302ff1d3c071c033156a151444881e9158a2372059c01b073202cc21d803301c61cfc5a4857514c60bcc3ab40e380c20b6c08688b506522d8c19183ed01c502ce01980b30aea05fc53141e3835600d424887b70f4e00cc21d801f03c6015426d853f04ea1c844f7872284eb07a456287ae83c71c643d0888f0f4506ae03a8035086a2f3c24888e50066006c059857500c20e6452e832916c60c8c1f6843305b60434071c37307022162059cb490f4901f66398a3e80eb01d403e8a1900ea1b5403ec499182201d6059807d006a01240d580e303c6019c2ec8017006615e427684e50a7213ec10f801700ea24020f1c03500fa))))) (q (q (q (ReplayFast.packedGroup 6 0x157405988ab09321d3c3ef868111be2e4452c81648167039424c8cb1003e00cc02885a314221fa202ec083008207e41a081d300ba0d9c254892680bb020c02081f906820fbc0e9816f01ea040c07482c7124e10f41b281ed00ba10dc24c874f0fbe1e9c05988dc81d305bc0418041020607e41a080e91155040e1f781d304fa2abc565820b097211dc10140e98082020c03b80e901c903d6041855d008103a60fc845500fe2b7a059c05112f502a65f1835d037a02460f5802b00a22f8c04781570116136c64b842f03720a642e2818513fe2d4c1098ad081072e940418089012201040e981f906de0cfc0548063016603a405e8a3c81d300cc07486b5086a126434d89cf0dae1b6c00d8b3281d300cc1a980170376012c52384ed07620ecc29c854f18361bc43958435101d02ce02080850c0a024402081f9067e0214194808306de21c421a860f093222642f1889c815301040fc809101060cfc04281530d7202a423c804b002e0dbc0a98063149a10d405984b315262562054c0830122054c020808510c502460418041018a020c02080a903a60d4c042836f01d222ac51e80bf01ea1b9c36786a903d6024207ac017006606ec02584ed148e153c1d986f10fe903a60548033008207e419481d306a602141f7808306de019c00f8077023a04f404d80e501d2302c11c8a37181608e410d83a9150a06942f340e9803e06ec0258033150a13b452383990a9e0ecc378878c81cb123442b40a98082020c0e9836708f2020c02080a9018b02f428740a9802e020c02081d306ce02141f7836f03f2019c05488a3124a06ec0258a930fe202fc09e811c815301040fc83290106074c1b3808510c606ec05440b38ff20dc43fd40a98f2e2e3c51b404180822f2a041c083182d024612883b313b5020e24c8017010600cc04881d300d60d4c04280a9009613b4523853907620ecc60d8a410fde10d43f340a98152074c1a980170066291c1d980b30fad02a6023873e8107126404180a903f20cfc04280c501c710f40fc81d306ca0cf419f83ef0882100c14540c58da21ae400b89f2816701ac52040a9815202cc21e80410f9e1ac400b872d041e1514417844119d102ce02088248153020c020816f104a10f405980c5015219fc399804b03760dc421b8730818b036c00b801b002210dc3c7869704d2185a059c0410e5a1ac400b80470e5a10f4062806d086e02ca062c72d005610f421b80b30af220aa059c81d192e206a041c4990106010404880b3018a1d3c46b86cf0fbe014421e801703762a4c47040c580d60fbc0e988d7087a0d9406280bd18c611043a786cf11c20974472825904290316448827d155e2dec09240b380ee28f2048c04118fd020e24c8082811f014401581e90a0d020e041801f002e1b3a042c08503f1020e0208083011e01ac39688250d6210f40dd820f105e153c378408f80da01ac40b84410849020e02089e90122124404180b303f20ca44f4808f073229742ba81570ea211043af40b38e5a02a617086b0810701040418bca812305bc04881a10e9e1b3c3408a168123036c631882303f20fbc08e88d7112204fc21e8aaf16e62b7a047c7a90e361a6c21b86af0f5d020e0fc8329010602165578adf01ca12da041c3af0e7e1afc52e80470056271a020c499008101d61ae841301ea1802039c35d03e22954512824b0529010601a8c6c80770bd42b94035815201d40208083006a043401d8073010a01f4216841b17f502160aa8227023201f40748bb680e716b403e80e300e6066c4978493126a10d4048892d126206246138bed0fe614cc57282ed05ee072c32e407396f201f4213806102de055408c80730cde1f140568aef046a0674040832905da06dc51a4073823207045db403b815201d4020807d0106018401a810d0076007c00d8011033602cc4f480730cba18e44e0899480e701d40308041006a020c03e80a90076043400f801b033627a400880b3084626cc0428b8d18ae0dac4d48930807710b409681db00c2023c4f4812d006600ec0d582f5029a15cc02a8545117e2a3c3ed403b80c227a42118033021a26cc08380c5171a00ec1768353030215cc54f853900aa275403988be811f04b4030803301c6023c08182650c8a01540fb4103884e018408689b315de030419481cb02060bb401d857315060604124412d825a2fec07183a3029104b60308033025a27a40748bb7030e0bd40a6857300aa15145ed87da825b0184019810d025a2edc132c18705ea05342b9824980aa14e45f6879e815301d40208083006a02a403e842d0492106c46d424980fa055408c82490ca603a448042499202043432981c180fa04b64d98265018102a603a804100fa108c041803500660434054801f003600440cd80b3025a070432e866f1592270438583530ce619c410cc1eb0bb5070603089e9010a28b2054c0a900fa10b40e081db8836023e01988a5125a01540c484ed0a5e14e40f58163126206f4047892e838302a40308033038106ae33781ab0c89070644b890103572d245f2419b81c61ee2054c0a90336225c02a807d01d2194c0c3803309da151420289051382236a0cdc0a901c6236a054c061015204b40a68055112d053617a84bb0ac22d62096c07d0ca603a618680c5820e2b82054c06100660314074818705ea02a409683530646) (ReplayFast.packedGroup 6 0xcc26d89ff168e17141ac88c3168231040f8812c825301c4014810919ae0d64687803309b62cbc016853f05da04940948433027a04fc249890109462f1a09fc03309b614fc0b7898712120fe45e38a8f104225d433b87bf01321f3209ec8bf112e02cc46341298066136c29f89ff165e0d642568131025207c465d4131965e00b41e0803309b627fc5a385c50b160d644c881f113e22174096c09708ea0ddc1f0829c82530eb401982db1342025c12589fb1089049608681e9043a023c0878884823f07c41ac89ad0a7e16f42b184a513cd04260848b9c823b22ec2588972823323dc6488894821300a4038887b18d50216248849911fd01c603880851741041e0f4802b0a8a153c0bf40e38f8e14043e4407180520214687807101c6041c02f8821051d041e015810703d21a542588900820f00ac44b8103917e062408e89ba81c710dc5d840cd891e1dca042c0851739031624888bc810b01c404280c501ca017c0ea40c5809e00ac276854503d21a545628bd2816f00ac4a28189158a022c0f28ab3115d021621b8bac8107126448a4071810a01c4041876a80e302145d88441199211040148071086e00ac27680b70a8a031421e898301662642062c43d120902de64b82151202094c4c34085805201c404280b70d1211041a240b7805613742c580b708820314296843d0db6124c38940c588821bec24986d2816f1bb429686f308761bd2042c08501b20a4c042c02919e60212059c1890419027664b88f7069a25da04dc651092619b2042c071005613742c5820f0a8a0214296809b091a23c44af895b087606241068962813710d45264085841e15140158085128a062444789490876253410688e6810b10d44a6849311cd020e3aa807f888228aa03ec02918d501c602b804f0d1501861978399050d01063778485128500a60208029174e00a4020885280bb00341fc40358056003405382f70316154a014c041006a00a402e809b03a607e41b7835306ce0ca4030807106823254031807d00fe24c4491892f125a07ac01985da80ff007c03f8033172a260c4018981136607ac1288c531342282c2ee407f929e254c4a88189019901f60fc8063192a0d040e9832906ce0d4c03e807f124624bc3f9865d006606f412881870022280203fcca30b1e2eda03ec3ef00fa0dbc0e98067015a0c3401e81c3086a04240cc827709720aa420c809c80e3018404d83ef03a600a41b3835306de019c020807f00e2020c0198085169a02cc38086fd04321bfa059c0410136074c038802906de01841b3808300ba031405940858dc624c412b892c80e301fc030809b07de074c0fc802906ce0da41b7805d00ce01040388085169a0cf439a8307086a04a414582a9099e0ab41518130816700cc1c18338810b00cc3718303126101fe030809b03a607e4194802906ce0d4c1b7805d00ce00d4020807f010600cc5ca86fd00160e0c62940838dde253c4a981bb00960dc203fc11900b901c6377840b12a6012c0b340618052026c0308041180a0176014804100ba074c0fc836f06ce2414474803300c2225c0f5807f11b60d04038407f83a607e41b388e900660dbc482832906a6163c5ca8653120201fc03e8063061a1f940e18435030203f4484407f83d601c63c986d480c30fbc0fc81d300fe0212014c083006a01040598779008200d404180b300c205bc01580e303a607e464a83ef02060d4c1a08029125e22940de81e900a206a42a5854913fe14c404b85dd02661ee447683e28053010401a808301c6074c1a98c9501660184038801f0052330c08f8107003e01440f48a510056022c04784ed09ca116452381830a8a286c17882ef0812032405b8ad0823f28444a84029803e07e419481d306a605bc0818cc31162118c45f855d0fb6094401483b70319047611b88c4820f007c01582f5030e15cc2a283a481c7281c059c7550166038c0fc834111b5038e0fe8834816702cc00f8829192a284448140b382de20a408188968107010404d806b010a02cc083811d0e6e1a3400b804b01061dac0198a410e522dfc1158c2e8107026c08e80410106038c3b0411d8082020c04d8085020e02cc0fc802b03d20474371833f0dfe05942a5853f158a032437e84350e090476020809b010a28e4083c0b300d61d0c363801714821f6c128821501eb230c21d8ccc816701ac44b81ff0eaa1b5421a81bb1212117452082590f7d020e01a8041003e020c04d8085194a02cc3bc81e900a2294417086ac816707e40358ca506521f943aa802f00a2241c6378c230015020e00f804101ea00cc04181d303f201ac042835306522a94059810702321bf41c189e90f89046621a8738820f0ca415f86d5037627a448387ad073608fc51b40b386521d0c363804713d22314637879e810700d402080b300ba03d401a80411032055441e8435010503d6020809b010a041c07a876b0e6e1a3421e804b0eee10dc1b8877481eb010404d8085020e007c02880f5087a10dc08c8c970281046600f82e10df903d601580410136021408380f500d61bbc1c189e90f79041e60280f583fe03a621b88e881671cbc00f82e10d65026e0208035140e0172041c4931081017601a882900832e94041804103f20d0402e80b30952307a03fc27d155e2b7c04d807f023d02ce0fc834103a60d4c64a816f0206)) (q (ReplayFast.packedGroup 6 0x151447b88210231008602b802b09ca286c26e858b01fe170c2a281f106b6008464c834d023e025c04a847308ea060c14d83790bca13d42e380ab0ade0842042c05f0052138c0428131027a2e8400d849907ce015c248814908661d6a0a4c03313960ecc21a8cf0827b04c40428ba100660b6c2488499027905161ab882c827b0f9c02b875f08762c7c507413190ce0216042801b02620d6409e81450292038c03c8433086a26420a4c493086a33da0a2c13d06b2006c281813500f610d4484413d80360f9c09482610922126409bcbc1087633c2098ccd7010a006c24c814502490216223808510f610cc09b804f095a04c209bc033009e13742c58581080e04f2098c435092604c2042c08511ea04ce249812d886a25ba042c4350109049647d88f518d20d740a8411f86b61782087c71d0e4e1dc4613875282131d7c3ab8725031200bc27589bc81fb22844de87d681e3008464b866a81df0f7442e40e386b60ffa05bc04f0056136c29f80b7034e2a3c4bb40b78ffe20041298bc68167136c29f80b3031208344ba87c28167124c4bb40b19292325c4a2409b929a02cc4a24099813202dc0964099915e0b843764091823e1612041c849114101ee1db82590a3d01be1ad809080bf017c0378ba080eb10d43bd406f973a017e03a806f00be042400b89e1143101e609a825480eb042400b805f00de278436a406f80be0424008806f176e01bc02f81090036007c00180010052020c03a807906b201ec0f484cb04e604940d689d107ca0f842a5854f065214fc0788a43158a1f1203dc05f180a01ba03cc0290212006c02f806f003e020c03a800100f230140f484cb04e606b42a5853f158a10ec4ab8437130d01e600f801b0106000404d80e300f207a413981ad0a9614fc562848f130a10dc4aa4079916211044634075821a1f0445c807b04e60b6c22d824b04a21ff403c807512d5020e001800102de24a445288830f72132c1398879126a116c0d687f30496152c22080ef13fe0b0416f406f80be042400886530052042402f806f0036000c00088f50106225c0f4812507ca0f8409987ac8107017c0378029021223d40418433021a02640f48125019e07a41ac8003000215fc2848563012e043c251845a81330d6416d802902de213445f818901fa1f6c00580790132092c17689ed13fa10e2041c0290212017c0378a2d11ea000c0008083026e07a409283e507c202c4099c0f1019f15142a780cf074903c61ac857f0a1216242b18439135e025c2e683ad06ee0f04099814b055603c42f8413780be225a067c15f0839020e01488f505b6000c0b7849d088a0d6452183290632161408f890480df017c0378083087a10ec4ab4083887a0fd203dc943117210dc0a68967019e25a2037c0290212017c51680110ca604340b7809b00de01ec4a988c3086e05344c180cf131101ee08680030022020c00081f106b604dc4d78a1b13fe15042a58585156e2b142f0815f065222cc52188be80df002c037807b04d223a2071c10d01c605244038953118609640a681e9108e06f44c44149821a0d6c30181378fee1f6c21b814d1006280c40240e382de002c037807b04d20fd204dc01b0002043442687bd086e05343e2818901c5020e4a1866912d622e421b814d12ce27e44b4405f8212005c041849900bd020e24c8109010604dc1f3812504c21244094809b0022006c086814902a60c6c0aa864082930524324412586b207a4092415586b20b6c014816f001601e4037824b00f60264176843914aa16040f48a05178e22620a9c43b0f6d05261f38261005205bc3d987eb06b20434005806f00f6026417684390af6161c4164137893204da018ca8f142600c209bc1370052042400b814882a307c44d78a23172105264f086d2826f126409b407980162914077806f00f210ec1df4137805204dc0a2c491028310ec47f407b94860c2c03d41378052042404180110ca200a444a813710d200041ae83bd05d2057c2bd89ab116504de01488fb07660eb40f4801b00060004014835d0f561f8c0788a450266092c5304125889a0c740af85850a7e0e9202fc00b091a017c36e40c5898a3084050c4b507fa12fa041c0830876342204dc49906a1020e0848083013604a400b800b00be1b6c2478710813700a44f080170c15020e08480290106026c094844114a5026e2208b9a81070424008801f021a00a40a0809b02521db40508145066a053419d8189081e020a04dc141003e043401480c5026e052404d8125081e0624632409b8022026c0a6c2ff00162a540374149929a132c47341418052021409484370ed904a624c8128826f2364265892a825b251445780cf128d04a61f38011002e000c000852d03e20d6c1528585026a04dc4ff853f0b7a025455b89e708e60dec0c2818301561244133850a824b12444bc410982122e8409480710052042466b83591a1e00cc0928435025a10ec01682ed165e0f0401984db13fe2d1c2e2858b06b205040a68983029207c45138a89045226da0a6c03309b614fc0b783f9111e20844ba86730f92026454788068293260c0f8885d08e602541f283e102a10506482813f992e2402096c49d095a10ec096413d805a2cbc1e0803309b627fc5a385c50b160d6446d890503e227c442e8473012a0cac19683e502a104b60168b2f0782) (q (ReplayFast.packedGroup 6 0x88c05e88f50daa1eb446d8053065e050a034c0bd017e01dc24c806880ff014c02386e080d300ac3ef87a70d9e006c0238a3911222abc21a81e5076a2392018c0690062008411180a91466005c50c407b83d221840674069806200a4010822300d201fc04c84990ede00cc06c824d00b201ea04cc0690062123c21a809880eb124c03a409989261e1a03fc069006202a403f4069806200a40108223095a0264034808f0932032402881e90189032602881e914a20b842c68545019210d4400855d0df501a604c80310052008411180df015200ac058805302de124c5a3858b00d210ec071837d010a03bc4c140e3917e325c46140df8042088c0188499092610d4034c069118d026601880290042088c06f80e90132038c0f4805100560b842768545158a1104519870c8133038c0f48051034200ac2768545158a02644ae806f08762562074c029086e038c4a5806f12c1038e028802b09d60322037c02b00a213b42a78be100dd037e01580310042088c06f80e3015203a41be894f092611044c340e980a600ac08140e3806212642498437086a255a06fc02b006200a401082230932124c09680b081b30df43ba408f83d201441ac849914a20adc127802b043a023c09c830e818b14bc0c48966816f0cb4029802b09a6123c4db8a83150a16ec11a823307860e7c13740b191720df44b340a9893200c204ec0c3065e27dc54281b715be0eba04dc1e900a201c60158591045a107a02fc441116100c64bf80290042088c018805f002e01c404d8a33002e027442586d6813b268c0f48017148610dc19486d10bae0d640af8a74813728cc3694071946601c2045c3290766053a038c0170d7e01a6034800a80bf005c00f8a330d9d00c601082230062017c3ab80710e7e01a41be802f14821c92038c029006201c402f87530eb21d5c501875b087626c202fc021044600ac02f81890122022c015809386fa225a048c1890056022c015837d1915017e0188901006201c401488f700560084111816f0126226413e8adf0122017c029890f010a0d6c1ee8a0e8127134c083407192fe01c40188021044600ac029809b1202024c480818900560274662889703d210fc56281b70a8a14f42a085890a6226ac0d6827118420f744eb81ff120e0ca45618ad30f590276480818900560c5456285450a7a15042c485311356225c0d68271120e2b0c04e81ff0b3a1eb204ec3dd10ba241204dc07100a600ac01082230136024c0c4802b0116322a04dc03117a9024e0348578812312444894071806200a401082230ea623dc038802b00d22af468b820f0da501c647b81890056022c44a405f898a31ec062403180620084111843300be10d44d8405f80be056421a8cb902de01c40428083121207c401583d6810b01a413e8aaf02fa2b7a038c3dd10ba0244484405f81d210dc63e403180523172016c895015223ea010c08500be00a40188071005a008403cc4990ef1008601080110036007c016803300ae0d6424c809b03120274128813501c62a3c03c85450afe142428e84390126037c17680a501ee00f4055c673087619da04ecc57013a336c21d8a5e813b2adc430854481370d6462a80e300f202ac4c14021805a00cc02b802100f71194097402180ae00cc2768545005a0024653887b004100b60198057005a006c03d875507ce2f5c1d989cb0eb610ec655407b80360d6404d8503120204d40c4807b01620baa04dc01b07ce04a4130804f892204da016c02d0eaa015c01984e50a4a13b42a28539168e162c03b8145022612440278189178e033456289bb02c6097c14b820701b22d6c1d985a3091a0bb45c4835507560e5411e82d70bd5013e3be843b0f0100b604e802d05da013c1ac8057168e162c2c0807707ce07d418b832905aa238421d88e480e301c45d080b700e301c400d802900be0214018809b093203c4071848f022e10f44c7411792a610ec21540f1996a110452f409b80e2006c014805f010a00c404d89010a0606240588905087a23a2058c35b03e20b9c55b409b80e2006c014805f010a00c4094809b031203c409a80b1022e110421e891c822f23bc21d88f281e30c4c21e8bc0813701c4014805f010a00c40948491013501fe03f876a816f126405b875481b30a5c02b84e50a4a0f9c39f821d0346045c2488505054103360048578816f03643a840b383120f9c02b84ed09ca26ec50785390a8a16cc2928491091a058c5628179022609fc0f781e708e2097c227845109aa0f242794021804225d454788211889008625680211306124c055c43b130d0276015800912020624410808b112d026e042809b087610f44ae409b810a25642208998812f10f4487404f80ae00ac26e858b0a5a04fa018c09b009e219c00d8097013a02ac4b387c112d602ec21d87fd12de094401840ab8036126404b409d8036025c1ae83ff0932314204bc12511ee23d4634843b031204d408c404f8136025c06680330012013c04e80ab087602dc05d80b2813b00cc02784e5143603c464c835d03e206045ac8be70129026e04d801b186a1d4c47b88f518d2062409a809d023323fc058ca791379027622088e68137025c06680090056013c2768545013a02ac21d843d013502ae01589731042047204ec02b009e13b42a2846f013a110405840978ea60024027802b09da) (ReplayFast.packedGroup 6 0x3042045c04f00a600b403e80ef00a200a41118063076601bc073801b031202f416d8009004211bc1ab8391149617ec05c8641009a079435f89bf015a10a41b6406f83120ecc6498491013a338421d8cec80c72b8c44c84910722032a028c0ef009e01f4017805707660322027c499009e01f4016805300a203bc019803100362f5a028cc5f00ae01bc028404f893201f40168053004202dc031806f009e088c3c78c61017e0e443f5843b1a0d013e0198189016e002404483e7009e006c27680b3137614bc24885390a8a08ec0468163178e081c14b825b03e6155c2af404f99f603d4027406f806601dc5e188dd003612445a385810b16033c065406380fa00b4029802100a20314246849100c623c403784411a0d01be00d80b700120f9c045808d004a01bc220865a80df006c17f85df088210f4194891d03d6280c0378919152a1b7a046c18909da13a450785390a8a14841a98163158a07940d185510145022e22088a080c70c4c2208cf080a312444758441122501060eb834a806300840328030805b1264010859f005900c62bc837d00ae088a016c02100a2018c0298021005200b4018808d008100c603180290042014c018808b013e23aa04bc5990445022e02c89b30dae06ec5498096806323dc0468030805b226444a818901f6224c045804d0059022e1d9802f01b613b4523854506ae022c07e40fb831200bc06d89b30d7e01342768545088203f2046c04b11f1018e031859f0041018e03180410041018e081806300b2041c077803301f5018e08380ef020600843eb89b30d7e005c031803301661244046410781de014c0108899013f26cc36b803309221e4c48981eb013d040e077803300a60084014889511ee26cc369801701ff012c4e440f580662dd4510814480c7018c11140ef995e110463e40ed8afe162406740e98036297a072c433131d038e67b843b19b5014e0d7805281bf330c45840d999a223a2067c357019b2a6c2d382e481930f9c24889cb091a246c21d891e818b01dc60e40b980ee224205bc05719f902c621d896e8153130c1cd8610813b07ac1ab85fa8137241404cc43b199d024e24c8bb68123016420b408f9a0a26ea046c8a1011710ec44e407f986a317203dc0e5194901d64d986d480df015c0dd82b1090901a602a80490d89016e01984ed0ab6153c34a8417179a05c40ae81dc80a710d46674051802e01064d98c10806326cc369402d93661afa015cb790b82016a010c0290042088c01880bf017a00ac016810f008201443ba871f184e1ca2028c0bf017a1264020c7250e361d5c017801b06fa1cfc02c89eb021210ec3ad402d805600b403a8754805b2e74015c0290042088c018802d008200ac00d80bd18061eb2015c0530932006c00f8003005602f405f80990f5601ec02840538036007c0018499005602f405f8c9315c602643d58aaf031207940bb854510c2014667584410f510106016802b005200841118031017e0104029805103d213b42a28ac5100602344804053805602c402980cd01262402020c02d005200841118031093200ac020805103d213b42a28ac517a90106015804100a6023c034402d805200841118031017a00b400d806f0f5a124c21a8cf880df004400d801f017a02fc24c87a70f5618c43c484371486022c1e7402d805a00a40108223006201fc037809b00de02440298132812301bc01584ad09da032429c85450122027463b80f515be2af42498435036e02e405b898c813b02fc14087910fb608d441d8ade812302fc054406f805623d461680ff0a8a024444b806f05a50246557843503ca03b203fc0290042088c018849900fe014c048407f8056137427685810a8a01fc21b809100de0274161843511e620342b1409d88662f22048c435195101fe21b807e805b00841118031017a00b400b801b0b9d00b6016802b005200841118031013a13b40488545018a033c066c02b017a02fc08d80cd155e0f1440140c592020df40ff409d8056014c02880470df20df43624091805200841118031005a126401589d909da1514047806903d228e456286d6811f13b42a284dd0b0202fc0668aaf0fce079453b8913088210ec4758b1f172101a60488898808323dc1be8894805b01a40148021044600c405e802d0082005c00d869e808310dc04e80c5005612b4276854f019207a41708041011e1bda064c02b09ba162c2c08437017e287c20380a991721ff41e28aae813b031401588f50daa30b44748359002e291c5248435101900b60148021044600c40348499017a2764016801700361a6a016c437005613742c0858b00fe0274248840703420504016409d94721b4203fc02b09da151426e8581017e01fc557843503ca32a404e81f5165e2034419409d8fc229dc479407f912622543eb83b3165d01a601580290042088c018806900fe02a406480c5005613b42a2809d019f07a41708ac50df902762768539017a02c408d80cd0dfa1f1404e892c81530084111890103fe28b41be407f805602f405f807700fe126404cc16f0fbe1e9c46e801b12f60df43404069805600a40108223006201a404c80a90193007c00b86e2815301a4062802b013602a2062c053008e1bda054c4ed0a7202a456f8435092606dc67c8935046a27da054c4ed0a72330445286c71172027611a809c8133)))) (q (q (ReplayFast.packedGroup 6 0x1ec21d80c900a221dc31e8097812e25fa064c0d300960322028c0511131032e21083ed098e0a2a05ac241019500e62fc80b500720b5a05ac26303a208941a480d105a202d2065c0cb02d20ae40cf40cb838e07340ef85a88193034c03c8093001a01c201cc57d0d8600e406a4057838e0642010c0570042209a028c6551056014448780251021031e19e8337060a1f4a062ca4309be05ec07540bb82da05ac0db81810a8d018e0d08062811712640454035832a00d2039c0bb00e502be03280ae803f0d242688699067e007c0a384bd0241030e1a981d3164102a61ec831080d30fbc0fc806b059e048a01dc3ed0151007e00f822108cd009e013803a80af015c03440c180b21b4a05cc49517ed02de0e981f906a60ca43ea40b3943627fc2bd8585080d02c602c830f0b4e2a7a051c04b0146003450440ab888601f2054c06706c60c9a051c04b1861027e0f589a0813b0b64428409b941a184c1d2409786ba07c44e24091804e0bdc2d0407183d201c2047c22d0b21023623e81be8117123c1e5888d000221aa044cba51751020660f8baa80fb34246674075803200543d3405f80be22f402c804d0d9901be02c8055104d018e02c8c9d104d017e02c804b0df5016e02d800f002a186a02dc631001a1a6a028c655001a1b5a027c04f0c4a005431b404f801a003c35140418a8a153c66e403d97c617445184035848205aa017c04d08bd00b615f80a88057011c01a402980320b2a010c05706e9007e19f846c8003056c000401b865e0a1a00bc0550d29004617982e2801315d41c682cc800b0cbc1644003880a2afc5404001801200a4016802f1896001400d802f005a00840008599017a2fca000c005005e00b401080510b3e01940c480110036005c00f8001005602ec0018c57185621d40748b79015a010424e8441015e31340718cb5020a2cd42344003805602ec0328011002e007c001800104a2123c5478545009e016c02f86e309262de40568935015e10ec1578105126216fc01e835717d5017e0768703017601945bc80af055e310c2df405b8cba03b424980aa809f123c01580bb00ca004400b801f00de2de402d80ad015e041402789230926110449a404f87ee2552015c0650312004400d8017003e000406086330f721a7c06d8b79008202b40748081189a12740e4804f01c600ac2348101166901461118005002e00bc016802100a2123c4d9870280a3301400d801f00060004247849300a2315c071805f01da153c63c405f8fa2013a028c251151e15042a189ab0ab22f340b081dc809f1ef422087cc806301940da4005800a0026017802d043d0016010802d00520014004802f13661bdc018859f117100c602581bb06e2124c03a4005805e124c0028009005a0084018859f118d00c6002803100660084004802d0b3e017a002c031006600140048189005e00b40108493012e09cc247854d0376013c4d98704809f11044aa403180420024017802d0062013c0c489b30d8e013420b404f83120242004c04f005a00a40048c51009e00b40288009188a00bc018803301e10026028804f005e00b401480631072124c0c48bed0a6a13fc29984ef0a7e14e40048189117201d44b78441128600cc5b7855503ca1bdc0d88ab3036e25a42d88bc5160e169c4944063805e124c028804f005a018c11180bf10161f6c220803100661fda031c02f091e00bc02b8975006608d424f818917da14dc2ac85390a521454299853f00a20024027802d00420224031806f024e278c06383c7118a01f413881b503ca08b40ba407d80ae08bc08a8111049e0f9409d83e901b901be37784410601018e061802f021a030402b8975006608d424f818917da00b4010806300b623140e481d70056040457082ed198614cc2778951178a045a031c009005e00b4010805b015a02045bc80de80b7199c2208cd880a3013c017802d00a21e4402a805b01e101460278189005e2fb429a89ab00a200bc01680290ffa02fc111849318f201d2028c02f03122fb429b85590a6a26ac29c8235009e00b402c84ed0066014441b844119a90146139817303b9013e027802f091e00b4014896c809f013c017848f005a01bc462404f805e123c0c48aad005a00a402c896c805f00b402980210052013c028807d0116005c00d8011145a23d44808189001200bc06d8c230f5a225c36a8653021a2de40568063015e0104482810512062b841fb82ed08d223a2045c02d00a6240403e804f005a00a447a806f112d01f60168053004200a403e8003002e004451688f512021b543298063120a280c1b88903036e0d2a03ec02d00a62404027802d0052062401788f500b227ac27689050a8a10ec4de890880eb02c44b5406f805e00c2027c02d00a600a4027803300a2240461688f50a06062402b801b011d0146027802d0042014444b8075005a014c4808189042e026a031c43b19890146016802100ea00b401488f500a6240401980170061013e06c802d8932013c017807d005a014c01080ef0766018c028822304fa2abc56f8b4b03ca01bc0c480310bf6006c1ab8cec80df06dc5a583b3005e2b8c48786070aee14c42b2891080c7013c07783b3005e01f4016805300420144031806f0036039c045809d087622740468656813b12441d9806f01ce006c01788a10cb6023602c80ff03c6) (ReplayFast.packedGroup 6 0x123c013803b000e000c007800d0d41000e01e8029092612640128017008a012c04e86ef0e021c1437f84350dfa062c17b8002802f124c24c8025002e13b400485450e0226443bb843505b207ec4c48023057500a62478499004a011c276804100f1001e2498499004a009c219843b009e00f400387050ef60b641b7898d108209cc05140078926013c24c805f004a13b42a2800709f2255c4b7877b130e1f34058818b05ee024416285ff05760d4c2a98037075a00a4405403b892e123c013803b0086267c4b2871700960022021c00f001a1a9201dc4970926126421d8996800b00140404023845a028a005c0590096002a010c35713e20ca4229400b8016008437b869d086e02fc37c86ab0316008c220805e80570164644402983ca092c05280f70bfa03ca002c0050061005e24c802512fa10ec21a84ed12a6253c2a289c280271a3416e86b2801300cc276854503d6023c04f4005804e02e4002800900262ee417c804b09760cbc03f401391721b1c3cf8645009a0bd40154009804e02e4002863500122ee4019802900261b543598493002e1c140f5843b0e01004e025801309760d4c194832300ce00f45d140098d8e1e7c32280b705ea2064024802a800b00cc31a8499001200ec00282f50c3618c4328804b07321222002c499000a0e641668575168e010c060400589321eac002869a80771e6c35f80611129002624c849105b618d415f80090c82186c318865b00860e6421a85750caa193c1664009893200cc17a8029007630cc26e80090b4100ee24c80830f361afc40a8435009209ec44c402983a600a40fc402b81f20e74462402986a60ca42c740138026164a013c0b9005201c4014806f00ae175403685c9005601f40408031007610d402e89a710ee009c0c585b30b6215c2014c499091e01e402b806f005605bc24784990baa01b42e481cf00fa0204381898b088200ec21a805d016a2614095816d08fa06dc014405780e6015c038c07100f9015e039806f005601f4040807b006210d401989a705e6022404680870a3600640258057008216042b989e500ce2e8a046c08512050226015808105e600cc0f582e30ad61adc1c7835310ee146c5d181d3038a09d2042c2f303d6123403b89170d6e0e3c28d89b3174501ce24c848f00e601e6034807c80e700c4019848f093201bc015807d010201ec21a898500e600d404380d280e700ac04082f303d601f4019848f0932032c4c5838f0ad61adc1718ba30126034c1a98067038a02b40e983f280df00c403781cf005601f403d808100a601e462e89a705e601cc038407980a600ac040806f039e01ec03e8499091e25b44c282f300d201ce02c803300820d5c59c406f80de014c019802b00fa020462e89a705e6146c026832f093601c2037c05300dd01ae247849900d60202038c43b0c7901be015808100661264247806b81a625b440f898480d310ec4c74065806616e4020400b808a002a031c27d00d101762e482630326091a01dc279099200ea021c04b00322d1a01dc0a10971009e0098026806b00640258230805700ac018c07d08820d82015c0b9000205bc015808b18d900ae03e843b0056073c15e807b006218f40288c5c80631264247898f00a225b2015c0b900fa10ec015803305b600ec03d806513ea00d40d9803100ba18f44d38c5d06ae018c36a8903009a0cc423e849b08fe0bdc0f2804310ed018e24686dd122e1fb4026833107660faa02ec499091e034c4c7898b130a25b4026833108fa0d5c02e847f01260794021caaf008500ee05c807d087600ac01d863d03d6014462e82d900ce11ec0658435018e269c43b82f705f615c201dc43b0932123c069898f009607ac01c896d05b2019c23d843513160ca404689848063019423d833d066e172c01d81c7018e082416b80a901ae090407081df006100ee211803a80af13c4502804b19b9014602c8038808f016402586f6808717240c980ae806b172401a80570642091c13c8030807300cc1ab80410afe1624066402b80562e8c29180b905b600ac0b78001011201f421d8063017a00cc01c80c30c7a07c44ec8c5d0a3602cc04a80a710ee010c2e482630d860142021c0b9000202240b780c5134e01f421d863d0d4e080402140398002022403e843b0066126424780d3131e011c1ae81f1007215142e18041156e11d403d8181098209f436185a902d500e621d898f06ba0b6c2bf858905ca101c176896d09a200e2031c06b0bb200e2028caaf087602141018a2f053d00e60fc833701960dcc0e9402b8172000404482db02de00ac0e7805300fa01ec01c843b057a018c58f863d134e08040f589c500e621da01cc0010112073c03e843b057a123c24c803300f601e44c7896d00de2184020402b8172000404480510b9200ac0c9826300fa091c21d8279099212e425a8a2f007212fa015c05300fa10ec01588770c7a025c4d3402b81a601e424c8093091e00ac4c2405180a605bc028807d00f610ec1008071186618f44d3807392fe010e01980b90002022402085090afe07ac21d819305b602ec1ae824305ca025417680a505ae12ac0688043031e0604123809b0216132413884490bd212e418f820480e3034c03c8499091e012c03881e9130a263c41f887906ba09cc4d288090136112c039405180a602e4000808900fa)) (q (ReplayFast.packedGroup 5 0xc24780270f59000e00181cf19a2000c002806d03660d8400384990066003400780070006001448b800911c601dc1cc8cdf1062018c05c4009800a000c26c85cb067a0ca40db85ab0012002c418400f801a034c36e400d891a001e0298003000a01b40d98007000a1c0c4aa898513160054019800d12660bcc1998a83154a01241a9883f03a602e2006c005000613642e5833d065206dc2d58009107e002e25b80b8800f014c5dd800706c20e7400e800500660a2417985751a260d4c24786d50016074c5fa400b982620a2003c0070101002600a8a98800f2ebc002800300da02742e584d9067a16ac0db83290066123c36a80150916242c25b8a991051001600281cf0005001603f8031004e001400380330012034c013800d009a00cc24c8081065e01ac4f880e48013238c36e802d0035001e003848f091a0362003c005056600cc0178080800b01fc01880070012034c00a8005093201e2004c6dd002a0022003c031091e001c28d8009800a01c2003c0150a35000e03d8cd1004e002400880870016000c05c8017000e004c00c800f006618f401a851a800f021c003801e8033005c0048011010e002c001801904da10d41d34019804e00240088087000602e400f8080802f002400880870016005a008c0190022009c62440198022009c35e401180620064010848f001202e4019801d09321ce403c898b086a07ac4088985107e0e2400840218032002400582bd110d00660188019001202e4019801d0ae201f4038843503d620444d3808500220e2441440198102002415e851b006201c402580150031005e2378070801301ec03f801700b2009c24c848f0e721f2c66883610042020400e800900d100860288078802f005c013802103c213340ec826b048a0a141488059017201f425a844108da13141b0832900ca18f2010c02119a2009c02c857101020d84016832d00661af400e8a8480430164010401780f601fc00580230056334428d802701020d8401680168047002c03f802b00433344038803906c100660198230802f00cc244401380ea1a6c00e86ce801f23a403b803d0a1e1d42005ccd1001601ea006c00d0dd20074350400d803200543dd400b891e1264013800b0f960054069400b86c2002c02580d28017123c24c800900f1001e136819709be0c2c14684f7007d000e00188770126000e03d80270006016c003804b0a35001e01284ed008201c2001c003004e1264005848f000e2312005c00f001a1a7a003c499004e00f405c800b0132001a005c00b00aa012c00940078926126401284ed008211044c84003891e126400188c4800b01340104003800a) (q (ReplayFast.packedGroup 1 0x1600280ab17e100160558005164d0006000816f0115001624c8001800a000405c400598da000e013800500061ed424c8005004e000c3e54005891a) (ReplayFast.packedGroup 0 0x280030001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20016 : (runProg 6 (evenMask 217) (s20016,get4 s20016 0) p20016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h89 h105 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s20016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7375,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1197,(R u112 Z2385 112),(R Z6510 u89 89)⟩,⟨⟨(R Z294 u66 66),(R Z7586 u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1534 32),Z2866,Z6887⟩,⟨⟨Z599,(R (R Z7712 u89 89) u105 105),Z599,Z599⟩,Z1851,Z3378,(R Z7018 u105 105)⟩,⟨⟨Z989,(R Z7818 u105 105),Z989,Z989⟩,(R u112 Z2065 112),Z3651,Z7161⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7432,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1242 96),(R u112 Z2472 112),Z6725⟩,⟨⟨(R Z349 u67 67),(R Z7641 u89 89),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1601 96),(R u57 Z3012 57),(R Z6914 u122 122)⟩,⟨⟨Z668,(R (R Z7731 u89 89) u122 122),Z668,Z668⟩,Z1912,Z3432,Z7047⟩,⟨Z1042,Z2162,Z3756,Z7232⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7472 u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1347,(R u115 (R u113 Z2615 113) 115),(R Z6818 u89 89)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z7668 u105 105),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1723,Z3211,Z6972⟩,⟨⟨Z767,(R Z7766 u122 122),Z767,Z767⟩,Z1957,Z3501,Z7108⟩,⟨Z1114,(R u48 Z2247 48),Z3823,(R Z7265 u105 105)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7532 u105 105),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1419 32),(R (R Z2759 u50 50) u53 53),Z6843⟩,⟨⟨(R Z534 u9 9),(R Z7693 u89 89),(R Z534 u9 9),(R Z534 u9 9)⟩,Z1774,Z3317,Z6993⟩,⟨⟨Z900,Z7792,Z900,Z900⟩,Z2006,Z3578,(R Z7130 u105 105)⟩,⟨Z1146,Z2304,Z3880,(R Z7344 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7380 u105 105) u122 122),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1210 32),(R u48 Z2408 48),(R Z6526 u89 89)⟩,⟨⟨Z300,Z7606,Z300,Z300⟩,(R u96 Z1548 96),(R u57 (R u49 Z2895 49) 57),Z6892⟩,⟨⟨Z611,(R (R Z7716 u89 89) u105 105),Z611,Z611⟩,Z1859,Z3388,Z7023⟩,⟨⟨Z993,(R Z7823 u105 105),Z993,Z993⟩,(R u112 Z2073 112),Z3668,(R Z7177 u89 89)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7437 u89 89) u105 105),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1258 57),(R u112 Z2478 112),(R Z6737 u89 89)⟩,⟨⟨Z377,Z7648,Z377,Z377⟩,(R u96 Z1608 96),(R Z3101 u122 122),Z6922⟩,⟨⟨Z702,(R Z7741 u105 105),Z702,Z702⟩,Z1924,Z3447,(R Z7061 u105 105)⟩,⟨(R (R Z1065 u17 17) u53 53),(R (R Z2186 u105 105) u122 122),Z3761,(R Z7239 u89 89)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z7491,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1358 u89 89) u122 122),Z2645,Z6825⟩,⟨⟨(R Z484 u9 9),Z7674,(R Z484 u9 9),(R Z484 u9 9)⟩,(R (R Z1733 u33 33) u50 50),Z3250,Z6976⟩,⟨⟨Z775,Z7772,Z775,Z775⟩,Z1962,Z3517,Z7114⟩,⟨Z1124,(R u48 Z2259 48),Z3830,(R Z7274 u105 105)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7544,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1444 96),(R (R Z2782 u114 114) u117 117),(R Z6856 u105 105)⟩,⟨⟨Z545,(R (R Z7698 u89 89) u105 105),Z545,Z545⟩,(R (R Z1791 u33 33) u51 51),Z3323,(R Z6998 u122 122)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7798 u105 105),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2018,Z3619,Z7135⟩,⟨Z1160,Z2318,Z5563,(R Z7348 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7400 u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1219 32),(R u112 Z2429 112),(R (R Z6642 u105 105) u122 122)⟩,⟨⟨Z320,(R Z7633 u89 89),Z320,Z320⟩,(R u96 Z1558 96),(R u57 (R u49 Z2907 49) 57),Z6897⟩,⟨⟨(R Z639 u9 9),(R (R Z7720 u89 89) u122 122),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1869,Z3412,(R Z7031 u122 122)⟩,⟨⟨Z1028,(R Z7828 u105 105),Z1028,Z1028⟩,(R u57 Z2095 57),Z3699,(R Z7195 u105 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7441 u89 89) u122 122),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1307,(R u112 Z2487 112),(R Z6753 u89 89)⟩,⟨⟨Z391,(R Z7653 u105 105),Z391,Z391⟩,(R u96 Z1645 96),Z3147,(R Z6935 u89 89)⟩,⟨⟨Z723,(R Z7750 u105 105),Z723,Z723⟩,Z1934,Z3488,Z7076⟩,⟨(R (R Z1091 u81 81) u117 117),Z2203,Z3794,(R Z7243 u89 89)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7514 u89 89),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1374,(R (R Z2651 u50 50) u51 51),(R Z6831 u89 89)⟩,⟨⟨Z501,(R Z7682 u122 122),Z501,Z501⟩,Z1749,(R u48 (R u32 Z3274 32) 48),(R Z6983 u89 89)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7777 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1976,Z3525,(R Z7119 u89 89)⟩,⟨Z1128,(R u112 Z2275 112),Z3861,(R Z7300 u105 105)⟩⟩,⟨⟨⟨Z247,(R Z7578 u89 89),Z247,Z247⟩,Z1466,Z2797,(R Z6864 u105 105)⟩,⟨⟨(R Z560 u67 67),(R (R Z7702 u89 89) u122 122),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1820,Z3328,Z7004⟩,⟨⟨Z941,Z7803,Z941,Z941⟩,Z2026,Z3637,Z7146⟩,⟨Z1167,(R u48 Z2350 48),(R Z6267 u105 105),Z7353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7427 u105 105),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1235 96),(R u112 Z2435 112),Z6719⟩,⟨⟨Z328,(R Z7637 u89 89),Z328,Z328⟩,(R u32 Z1578 32),(R u57 (R u49 Z2913 49) 57),Z6903⟩,⟨⟨Z646,(R Z7725 u89 89),Z646,Z646⟩,(R (R Z1894 u33 33) u53 53),Z3424,Z7041⟩,⟨⟨Z1034,Z7838,Z1034,Z1034⟩,Z2145,Z3708,(R Z7216 u89 89)⟩⟩,⟨⟨⟨Z187,(R Z7461 u105 105),Z187,Z187⟩,Z1317,(R u115 (R u113 Z2605 113) 115),(R Z6772 u105 105)⟩,⟨⟨Z405,(R Z7660 u105 105),Z405,Z405⟩,(R u96 Z1652 96),(R (R Z3157 u117 117) u121 121),Z6950⟩,⟨⟨Z747,(R Z7756 u122 122),Z747,Z747⟩,Z1953,Z3495,Z7090⟩,⟨Z1100,Z2212,Z3813,(R Z7250 u105 105)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7518 u89 89),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1380,Z2734,(R (R Z6836 u89 89) u122 122)⟩,⟨⟨(R Z511 u66 66),(R Z7689 u89 89),(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u112 (R u96 Z3300 96) 112),(R Z6987 u89 89)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7783,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1990,Z3559,(R Z7123 u89 89)⟩,⟨Z1140,(R u112 Z2286 112),Z3868,Z7333⟩⟩,⟨⟨⟨Z275,(R Z7582 u89 89),Z275,Z275⟩,Z1507,(R Z2837 u117 117),Z6870⟩,⟨⟨Z567,(R Z7707 u89 89),Z567,Z567⟩,Z1834,Z3351,Z7010⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z7810,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u48 Z2044 48),Z3644,(R (R Z7155 u105 105) u122 122)⟩,⟨Z1186,(R u112 Z2375 112),(R Z6498 u89 89),Z7364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7377 u105 105),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1199,(R u112 Z2388 112),(R Z6518 u89 89)⟩,⟨⟨(R Z295 u66 66),(R Z7590 u105 105),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1535 32),Z2887,Z6889⟩,⟨⟨Z600,(R (R Z7713 u89 89) u105 105),Z600,Z600⟩,Z1853,Z3380,(R (R Z7019 u105 105) u122 122)⟩,⟨⟨Z990,(R Z7819 u105 105),Z990,Z990⟩,(R u112 Z2067 112),Z3661,(R Z7167 u122 122)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7434 u89 89),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1244 96),(R u112 Z2473 112),Z6727⟩,⟨⟨(R Z352 u67 67),Z7643,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1602 96),(R u57 Z3015 57),Z6915⟩,⟨⟨Z669,(R Z7734 u105 105),Z669,Z669⟩,(R (R Z1920 u97 97) u117 117),Z3437,Z7049⟩,⟨Z1044,Z2177,Z3758,Z7234⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7476 u122 122),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1350,(R u115 (R u113 Z2616 113) 115),Z6819⟩,⟨⟨Z459,(R Z7669 u105 105),Z459,Z459⟩,Z1725,Z3234,Z6973⟩,⟨⟨Z768,(R Z7769 u105 105),Z768,Z768⟩,Z1958,Z3503,(R Z7111 u105 105)⟩,⟨Z1116,(R u48 Z2253 48),Z3824,Z7270⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7534,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1420 32),Z2776,Z6844⟩,⟨⟨(R Z536 u9 9),(R (R Z7694 u89 89) u122 122),(R Z536 u9 9),(R Z536 u9 9)⟩,Z1783,Z3319,(R Z6994 u105 105)⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7794 u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2007,Z3613,Z7131⟩,⟨Z1147,Z2308,Z3881,(R Z7345 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R Z7381 u105 105),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,(R u32 Z1212 32),(R u48 Z2410 48),Z6606⟩,⟨⟨Z314,Z7610,Z314,Z314⟩,(R u96 Z1549 96),(R u57 (R u49 Z2898 49) 57),Z6893⟩,⟨⟨Z614,(R (R Z7717 u89 89) u105 105),Z614,Z614⟩,Z1860,Z3392,(R Z7024 u122 122)⟩,⟨⟨Z999,(R (R Z7824 u105 105) u122 122),Z999,Z999⟩,(R u112 Z2076 112),Z3670,(R Z7181 u105 105)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7438 u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1261 57),(R u112 Z2480 112),(R Z6741 u105 105)⟩,⟨⟨Z379,(R Z7649 u122 122),Z379,Z379⟩,(R u32 Z1642 32),(R Z3104 u122 122),Z6924⟩,⟨⟨Z719,Z7746,Z719,Z719⟩,Z1929,Z3460,Z7062⟩,⟨(R (R Z1067 u17 17) u53 53),(R (R Z2187 u105 105) u122 122),Z3763,(R Z7240 u89 89)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7503,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1360,Z2647,Z6827⟩,⟨⟨Z489,(R Z7675 u122 122),Z489,Z489⟩,(R (R Z1735 u33 33) u50 50),Z3260,Z6978⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7773 u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1969,Z3519,(R Z7115 u122 122)⟩,⟨Z1125,(R u48 Z2261 48),Z3854,(R (R Z7275 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7549 u105 105) u122 122),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1450 96),(R (R Z2783 u114 114) u117 117),Z6857⟩,⟨⟨Z550,(R Z7699 u89 89),Z550,Z550⟩,(R (R Z1813 u67 67) u97 97),Z3325,Z6999⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7799 u105 105),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2019,Z3632,(R Z7138 u105 105)⟩,⟨Z1161,Z2329,Z6131,(R Z7349 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7412 u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1221 32),(R u112 Z2430 112),(R (R Z6644 u105 105) u122 122)⟩,⟨⟨Z322,(R Z7634 u89 89),Z322,Z322⟩,(R u96 Z1559 96),(R u57 (R u49 Z2908 49) 57),(R Z6898 u122 122)⟩,⟨⟨(R Z640 u9 9),(R Z7721 u89 89),(R Z640 u9 9),(R Z640 u9 9)⟩,Z1873,Z3417,Z7032⟩,⟨⟨Z1029,(R (R Z7830 u105 105) u122 122),Z1029,Z1029⟩,(R (R Z2105 u9 9) u33 33),Z3701,(R Z7204 u89 89)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7442 u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1312,(R u115 (R u113 Z2602 113) 115),(R Z6757 u105 105)⟩,⟨⟨Z401,Z7655,Z401,Z401⟩,(R u96 Z1648 96),(R (R Z3152 u117 117) u121 121),(R Z6939 u105 105)⟩,⟨⟨Z724,(R (R Z7751 u105 105) u122 122),Z724,Z724⟩,Z1943,Z3489,Z7078⟩,⟨(R (R Z1093 u81 81) u117 117),Z2204,Z3799,(R Z7244 u89 89)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7515 u89 89) u105 105),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1375,(R (R Z2652 u50 50) u51 51),(R (R Z6832 u89 89) u105 105)⟩,⟨⟨(R Z506 u66 66),Z7683,(R Z506 u66 66),(R Z506 u66 66)⟩,(R (R Z1760 u66 66) u97 97),(R u48 (R u32 Z3280 32) 48),(R Z6984 u89 89)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7778 u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1977,Z3528,(R Z7120 u89 89)⟩,⟨Z1129,(R u112 Z2279 112),Z3862,(R Z7309 u89 89)⟩⟩,⟨⟨⟨Z257,(R Z7579 u89 89),Z257,Z257⟩,Z1483,(R (R Z2810 u51 51) u53 53),(R Z6865 u105 105)⟩,⟨⟨(R Z562 u67 67),(R Z7703 u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1821,Z3333,Z7005⟩,⟨⟨Z953,Z7804,Z953,Z953⟩,Z2028,Z3639,(R Z7149 u122 122)⟩,⟨Z1172,(R u48 Z2359 48),(R Z6406 u89 89),(R Z7355 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7428,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1236 96),(R u112 Z2436 112),(R Z6720 u89 89)⟩,⟨⟨Z346,(R Z7638 u89 89),Z346,Z346⟩,(R u32 Z1582 32),Z2962,(R Z6906 u89 89)⟩,⟨⟨Z651,(R (R Z7727 u89 89) u122 122),Z651,Z651⟩,(R (R Z1896 u33 33) u53 53),Z3427,(R Z7042 u89 89)⟩,⟨⟨Z1035,(R Z7840 u122 122),Z1035,Z1035⟩,Z2146,Z3710,(R Z7227 u89 89)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7465 u122 122),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1321,(R u115 (R u113 Z2612 113) 115),Z6796⟩,⟨⟨(R u65 Z434 65),Z7663,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1653 96),Z3181,(R Z6956 u122 122)⟩,⟨⟨Z749,Z7757,Z749,Z749⟩,Z1954,Z3496,(R Z7096 u89 89)⟩,⟨Z1101,Z2224,Z3816,(R Z7254 u122 122)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7519 u89 89) u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1383,Z2750,(R Z6837 u89 89)⟩,⟨⟨Z512,(R (R Z7690 u89 89) u105 105),Z512,Z512⟩,Z1765,(R u112 (R u96 Z3306 96) 112),(R Z6988 u89 89)⟩,⟨⟨Z883,(R Z7784 u122 122),Z883,Z883⟩,Z1993,Z3560,(R Z7124 u89 89)⟩,⟨Z1143,(R u112 Z2287 112),Z3874,(R Z7336 u105 105)⟩⟩,⟨⟨⟨Z277,(R Z7583 u89 89),Z277,Z277⟩,Z1508,Z2840,Z6872⟩,⟨⟨Z590,(R Z7708 u89 89),Z590,Z590⟩,Z1845,Z3352,Z7014⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7812 u122 122),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u48 Z2050 48),Z3645,(R Z7156 u105 105)⟩,⟨Z1188,(R u112 Z2376 112),(R Z6502 u89 89),Z7366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7378 u105 105),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1200,(R u112 Z2389 112),(R (R Z6522 u89 89) u122 122)⟩,⟨⟨(R Z296 u66 66),Z7591,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1546 96),Z2891,(R Z6890 u89 89)⟩,⟨⟨Z605,(R (R Z7714 u89 89) u105 105),Z605,Z605⟩,Z1857,Z3384,(R Z7020 u105 105)⟩,⟨⟨Z991,(R (R Z7820 u105 105) u122 122),Z991,Z991⟩,(R u112 Z2070 112),Z3663,Z7168⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7435 u89 89),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1245 96),(R u112 Z2474 112),Z6729⟩,⟨⟨Z353,(R Z7645 u105 105),Z353,Z353⟩,(R u96 Z1606 96),Z3018,Z6916⟩,⟨⟨Z670,Z7737,Z670,Z670⟩,(R (R Z1922 u97 97) u117 117),Z3445,(R Z7057 u89 89)⟩,⟨Z1045,Z2180,Z3759,(R Z7235 u122 122)⟩⟩,⟨⟨⟨Z194,(R Z7486 u122 122),Z194,Z194⟩,(R (R Z1356 u89 89) u122 122),(R u115 Z2626 115),(R Z6822 u105 105)⟩,⟨⟨Z475,(R (R Z7670 u105 105) u122 122),Z475,Z475⟩,Z1727,Z3248,Z6974⟩,⟨⟨Z773,Z7770,Z773,Z773⟩,Z1959,Z3505,Z7112⟩,⟨Z1119,(R u48 Z2254 48),Z3825,(R Z7272 u105 105)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7536 u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1431 32),Z2780,(R Z6845 u122 122)⟩,⟨⟨(R Z538 u9 9),(R Z7695 u89 89),(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R Z1788 u33 33) u51 51),Z3321,Z6995⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7795 u122 122),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2014,Z3616,Z7133⟩,⟨Z1148,Z2310,Z3884,(R (R Z7346 u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7384,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1215 32),(R u48 Z2411 48),Z6622⟩,⟨⟨Z315,(R (R Z7615 u105 105) u122 122),Z315,Z315⟩,(R u96 Z1556 96),(R u57 (R u49 Z2901 49) 57),(R Z6894 u105 105)⟩,⟨⟨Z618,(R Z7718 u89 89),Z618,Z618⟩,Z1864,Z3394,Z7025⟩,⟨⟨Z1005,(R Z7825 u105 105),Z1005,Z1005⟩,(R u57 Z2086 57),Z3675,Z7184⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7439 u89 89),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1267 57),(R u112 Z2481 112),Z6742⟩,⟨⟨Z380,Z7650,Z380,Z380⟩,(R u96 Z1643 96),Z3105,(R Z6925 u105 105)⟩,⟨⟨Z720,(R Z7748 u105 105),Z720,Z720⟩,Z1930,Z3465,(R Z7071 u89 89)⟩,⟨(R (R Z1068 u17 17) u53 53),Z2189,Z3764,(R (R Z7241 u89 89) u105 105)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7505 u105 105),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1368,(R (R Z2649 u50 50) u51 51),(R Z6829 u89 89)⟩,⟨⟨Z491,Z7676,Z491,Z491⟩,(R (R Z1736 u33 33) u50 50),Z3261,Z6980⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7774,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1972,Z3521,Z7116⟩,⟨Z1126,(R u112 Z2269 112),Z3859,(R Z7276 u105 105)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7567 u89 89),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1452 96),(R (R Z2785 u114 114) u117 117),Z6861⟩,⟨⟨Z551,(R Z7700 u89 89),Z551,Z551⟩,Z1818,Z3326,Z7001⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7800 u105 105) u122 122),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2024,Z3633,Z7141⟩,⟨Z1164,Z2335,(R Z6190 u89 89),(R (R Z7350 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7423 u89 89),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1229 96),(R u112 Z2431 112),Z6713⟩,⟨⟨Z323,(R Z7635 u89 89),Z323,Z323⟩,(R u96 Z1560 96),(R u57 (R u49 Z2910 49) 57),Z6899⟩,⟨⟨(R Z643 u9 9),(R Z7723 u89 89),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1880,Z3418,(R Z7034 u122 122)⟩,⟨⟨Z1030,(R (R Z7831 u105 105) u122 122),Z1030,Z1030⟩,Z2136,Z3703,Z7205⟩⟩,⟨⟨⟨Z164,(R Z7446 u105 105),Z164,Z164⟩,Z1315,(R u115 (R u113 Z2603 113) 115),(R Z6761 u122 122)⟩,⟨⟨Z403,Z7656,Z403,Z403⟩,(R u96 Z1649 96),(R (R Z3153 u117 117) u121 121),(R Z6948 u89 89)⟩,⟨⟨Z735,(R Z7752 u105 105),Z735,Z735⟩,Z1948,Z3491,Z7083⟩,⟨(R (R Z1094 u81 81) u117 117),Z2205,Z3800,(R (R Z7245 u89 89) u122 122)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z7516 u89 89),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1376,Z2673,(R Z6833 u89 89)⟩,⟨⟨(R Z507 u66 66),(R Z7685 u122 122),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u48 (R u32 Z3283 32) 48),(R (R Z6985 u89 89) u105 105)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7779 u105 105) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1988,Z3531,(R (R Z7121 u89 89) u105 105)⟩,⟨Z1130,(R u112 Z2280 112),Z3863,(R Z7321 u89 89)⟩⟩,⟨⟨⟨Z270,(R Z7580 u89 89),Z270,Z270⟩,Z1501,(R (R Z2813 u51 51) u53 53),(R (R Z6866 u105 105) u122 122)⟩,⟨⟨(R Z564 u67 67),(R (R Z7705 u89 89) u105 105),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1822,Z3335,Z7007⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7805 u122 122),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2029,Z3641,(R Z7152 u105 105)⟩,⟨Z1177,(R u48 Z2360 48),(R Z6493 u89 89),Z7358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7430,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1238 96),(R u112 Z2437 112),Z6721⟩,⟨⟨(R Z347 u67 67),(R Z7639 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1599 96),Z2999,Z6909⟩,⟨⟨Z666,(R Z7728 u89 89),Z666,Z666⟩,(R (R Z1897 u33 33) u53 53),Z3428,Z7045⟩,⟨⟨Z1037,(R Z7849 u122 122),Z1037,Z1037⟩,Z2156,Z3719,Z7228⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7468 u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1324,(R u115 (R u113 Z2613 113) 115),(R Z6807 u89 89)⟩,⟨⟨(R u65 Z437 65),Z7665,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1658 96),Z3192,(R Z6960 u89 89)⟩,⟨⟨Z761,Z7759,Z761,Z761⟩,Z1955,Z3498,Z7097⟩,⟨Z1102,Z2233,Z3820,(R Z7258 u105 105)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7520 u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1394,(R (R Z2755 u50 50) u53 53),(R Z6841 u105 105)⟩,⟨⟨Z518,(R Z7691 u89 89),Z518,Z518⟩,Z1770,(R u112 (R u96 Z3309 96) 112),(R (R Z6989 u89 89) u122 122)⟩,⟨⟨Z894,Z7785,Z894,Z894⟩,Z1996,Z3572,(R (R Z7125 u89 89) u122 122)⟩,⟨Z1144,Z2295,Z3875,(R Z7340 u122 122)⟩⟩,⟨⟨⟨Z289,(R Z7584 u89 89),Z289,Z289⟩,Z1512,Z2841,Z6879⟩,⟨⟨Z591,(R (R Z7709 u89 89) u122 122),Z591,Z591⟩,Z1846,Z3359,(R Z7016 u105 105)⟩,⟨⟨(R u115 Z971 115),Z7813,(R u115 Z971 115),(R u115 Z971 115)⟩,(R u112 Z2058 112),Z3647,Z7159⟩,⟨Z1190,(R u112 Z2377 112),(R (R Z6506 u89 89) u105 105),(R Z7370 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z7379 u105 105),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R u32 Z1203 32),(R u48 Z2405 48),(R (R Z6524 u89 89) u122 122)⟩,⟨⟨(R Z298 u66 66),Z7593,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1547 96),Z2892,Z6891⟩,⟨⟨Z606,(R (R (R Z7715 u89 89) u105 105) u122 122),Z606,Z606⟩,Z1858,Z3385,Z7022⟩,⟨⟨Z992,(R Z7821 u105 105),Z992,Z992⟩,(R u112 Z2071 112),Z3665,(R Z7170 u122 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7436 u89 89),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1247 96),(R u112 Z2477 112),Z6736⟩,⟨⟨Z354,Z7646,Z354,Z354⟩,(R u96 Z1607 96),Z3075,(R Z6921 u89 89)⟩,⟨⟨Z676,(R Z7738 u122 122),Z676,Z676⟩,(R (R Z1923 u97 97) u117 117),Z3446,Z7060⟩,⟨(R Z1063 u17 17),(R (R Z2185 u105 105) u122 122),Z3760,(R Z7238 u89 89)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7490 u89 89),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1357 u89 89) u122 122),Z2628,Z6823⟩,⟨⟨(R Z480 u9 9),(R Z7671 u105 105),(R Z480 u9 9),(R Z480 u9 9)⟩,Z1730,Z3249,(R Z6975 u105 105)⟩,⟨⟨Z774,Z7771,Z774,Z774⟩,Z1960,Z3506,Z7113⟩,⟨Z1122,(R u48 Z2255 48),Z3829,(R Z7273 u105 105)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7540,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1432 32),(R (R Z2781 u114 114) u117 117),(R Z6849 u105 105)⟩,⟨⟨Z539,(R Z7697 u89 89),Z539,Z539⟩,(R (R Z1789 u33 33) u51 51),Z3322,Z6997⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z7797 u105 105),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2016,Z3617,(R Z7134 u122 122)⟩,⟨Z1155,Z2313,Z5514,(R Z7347 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7393,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1216 32),(R u112 Z2428 112),Z6623⟩,⟨⟨Z316,(R Z7630 u122 122),Z316,Z316⟩,(R u96 Z1557 96),(R u57 (R u49 Z2902 49) 57),Z6896⟩,⟨⟨Z634,(R Z7719 u89 89),Z634,Z634⟩,Z1865,Z3395,Z7029⟩,⟨⟨Z1027,(R (R Z7827 u105 105) u122 122),Z1027,Z1027⟩,(R u57 Z2089 57),Z3697,(R Z7191 u89 89)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7440 u89 89),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1275 u9 9) u17 17),(R u112 Z2485 112),Z6744⟩,⟨⟨Z385,Z7652,Z385,Z385⟩,(R u96 Z1644 96),Z3141,Z6934⟩,⟨⟨Z721,(R Z7749 u105 105),Z721,Z721⟩,Z1931,Z3467,(R Z7075 u105 105)⟩,⟨Z1070,Z2191,Z3793,(R Z7242 u89 89)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7513 u89 89),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1371,(R (R Z2650 u50 50) u51 51),(R Z6830 u89 89)⟩,⟨⟨Z498,Z7678,Z498,Z498⟩,(R (R Z1737 u33 33) u50 50),Z3262,(R Z6982 u89 89)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7776 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1974,Z3524,(R Z7118 u89 89)⟩,⟨Z1127,(R u112 Z2273 112),Z3860,(R Z7296 u89 89)⟩⟩,⟨⟨⟨Z244,Z7568,Z244,Z244⟩,(R u96 Z1456 96),Z2787,(R Z6863 u105 105)⟩,⟨⟨(R Z559 u67 67),(R Z7701 u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1819,Z3327,(R Z7002 u105 105)⟩,⟨⟨Z936,(R Z7801 u105 105),Z936,Z936⟩,Z2025,Z3635,(R Z7145 u105 105)⟩,⟨Z1166,Z2341,(R Z6250 u89 89),(R Z7351 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7425,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1232 96),(R u112 Z2434 112),Z6716⟩,⟨⟨Z326,(R (R Z7636 u89 89) u105 105),Z326,Z326⟩,(R u32 Z1577 32),(R u57 (R u49 Z2911 49) 57),Z6902⟩,⟨⟨(R Z644 u9 9),(R (R Z7724 u89 89) u122 122),(R Z644 u9 9),(R Z644 u9 9)⟩,(R Z1893 u33 33),Z3420,(R Z7035 u122 122)⟩,⟨⟨Z1031,(R Z7832 u105 105),Z1031,Z1031⟩,Z2144,Z3706,Z7206⟩⟩,⟨⟨⟨Z165,(R Z7454 u105 105),Z165,Z165⟩,Z1316,(R u115 (R u113 Z2604 113) 115),Z6762⟩,⟨⟨Z404,(R Z7657 u122 122),Z404,Z404⟩,(R u96 Z1650 96),(R (R Z3156 u117 117) u121 121),Z6949⟩,⟨⟨Z738,Z7755,Z738,Z738⟩,Z1951,Z3493,(R Z7088 u105 105)⟩,⟨Z1095,Z2209,Z3810,(R Z7246 u89 89)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7517 u89 89),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1377,(R Z2680 u114 114),(R Z6835 u89 89)⟩,⟨⟨(R Z509 u66 66),(R Z7688 u89 89),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u48 (R u32 Z3284 32) 48),(R Z6986 u89 89)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7780 u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1989,Z3540,(R Z7122 u89 89)⟩,⟨Z1131,(R u112 Z2281 112),Z3866,(R Z7332 u89 89)⟩⟩,⟨⟨⟨Z272,(R (R Z7581 u89 89) u105 105),Z272,Z272⟩,Z1502,Z2833,(R Z6867 u105 105)⟩,⟨⟨Z565,(R Z7706 u89 89),Z565,Z565⟩,Z1828,Z3339,(R Z7009 u105 105)⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z7806,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u48 Z2041 48),Z3642,(R Z7154 u105 105)⟩,⟨Z1178,(R u48 Z2364 48),(R Z6495 u89 89),(R Z7363 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7431 u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1241 96),(R u48 Z2471 48),(R Z6724 u105 105)⟩,⟨⟨(R Z348 u67 67),(R (R Z7640 u89 89) u122 122),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1600 96),(R u57 Z3003 57),(R Z6910 u105 105)⟩,⟨⟨Z667,(R (R Z7730 u89 89) u122 122),Z667,Z667⟩,Z1899,Z3430,(R Z7046 u105 105)⟩,⟨⟨Z1040,(R Z7850 u122 122),Z1040,Z1040⟩,Z2159,Z3741,(R Z7231 u105 105)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7471 u105 105) u122 122),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1327,(R u115 (R u113 Z2614 113) 115),Z6808⟩,⟨⟨(R u65 Z443 65),(R Z7667 u105 105),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1712,(R Z3210 u122 122),(R Z6971 u89 89)⟩,⟨⟨Z762,Z7764,Z762,Z762⟩,Z1956,Z3500,(R Z7107 u89 89)⟩,⟨Z1105,(R Z2236 u105 105),Z3821,(R Z7262 u122 122)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7525,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1414 32),(R (R Z2757 u50 50) u53 53),Z6842⟩,⟨⟨(R Z533 u9 9),(R Z7692 u89 89),(R Z533 u9 9),(R Z533 u9 9)⟩,Z1772,(R u112 (R u96 Z3310 96) 112),(R Z6990 u89 89)⟩,⟨⟨Z895,(R Z7791 u122 122),Z895,Z895⟩,Z2004,Z3577,(R Z7126 u89 89)⟩,⟨Z1145,Z2302,Z3876,(R Z7343 u89 89)⟩⟩,⟨⟨⟨Z293,(R (R Z7585 u89 89) u122 122),Z293,Z293⟩,(R u32 Z1530 32),Z2864,Z6886⟩,⟨⟨Z593,(R Z7710 u89 89),Z593,Z593⟩,Z1848,Z3375,(R Z7017 u105 105)⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z7815 u122 122),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u112 Z2061 112),Z3649,(R Z7160 u122 122)⟩,⟨Z1196,(R u112 Z2378 112),(R (R Z6508 u89 89) u105 105),Z7371⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20016 ok20016)
