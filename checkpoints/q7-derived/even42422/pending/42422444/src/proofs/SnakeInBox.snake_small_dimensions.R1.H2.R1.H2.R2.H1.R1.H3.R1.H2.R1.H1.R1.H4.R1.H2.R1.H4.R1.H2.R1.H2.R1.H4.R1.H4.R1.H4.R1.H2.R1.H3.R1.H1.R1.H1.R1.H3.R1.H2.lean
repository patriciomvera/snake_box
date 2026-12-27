import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s11529 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228309023) (lf 3309863) (lf 7248609302)) (node (lf 43433863667727) (lf 16174948553) (lf 7379409277394614468624) (lf 16375513192)) (node (lf 121506572181645) (lf 17114587355) (lf 8043618178033072422952) (lf 121506572181645)) (node (lf 3288670225) (lf 1153058410180837560) (lf 91268860657676) (lf 3288670225))) (node (node (lf 1105927) (lf 1564849) (lf 3195211) (lf 16375513114)) (node (lf 1543675923) (lf 65426781003799) (lf 7526983236581629083676) (lf 1543675923)) (node (lf 270353) (lf 1810641) (lf 9150566947541339553850) (lf 270353)) (node (lf 103915996881045) (lf 115457138711701987074490430) (lf 78072305106958) (lf 103915996881045))) (node (node (lf 13356032135) (lf 117661570228358) (lf 3490145) (lf 90168141660196)) (node (lf 810733705035423890) (lf 14564384969) (lf 9371783744745506291740) (lf 810733705035423890)) (node (lf 100616656707719) (lf 68727060930605) (lf 639585915353808904) (lf 100616656707719)) (node (lf 135252682399910) (lf 3260675) (lf 81367216111636) (lf 135252682399910))) (node (node (lf 5033287691) (lf 1695823) (lf 3506553) (lf 6979928114)) (node (lf 828750302635262088) (lf 6241869853) (lf 7822257243650597011486) (lf 828750302635262088)) (node (lf 828759099802157192) (lf 138554908508340) (lf 9127690248) (lf 828759099802157192)) (node (lf 12752224443) (lf 3490065) (lf 11006148630) (lf 12752224443)))) (node (node (node (lf 155659) (lf 12819325111) (lf 3277107) (lf 11006148634)) (node (lf 7600842271574514024582) (lf 1522266157846519826) (lf 8043618164838932889616) (lf 16375513196)) (node (lf 17044242358287) (lf 14967038111) (lf 9298086847040151207976) (lf 17044242358287)) (node (lf 11879686313) (lf 1702429936633724986) (lf 9396125708) (lf 11879686313))) (node (node (lf 4764803079) (lf 1515697) (lf 3342667) (lf 7382827034)) (node (lf 3422740499) (lf 135804250415303) (lf 8855148809891132719132) (lf 3422740499)) (node (lf 1319057) (lf 1712289) (lf 10805526550) (lf 1319057)) (node (lf 1098981675520925860) (lf 1056895) (lf 9529868302) (lf 1098981675520925860))) (node (node (lf 40133852274697) (lf 119310502125705) (lf 3244399) (lf 11140956198)) (node (lf 30238650327059) (lf 14564368537) (lf 9298140883638609985564) (lf 30238650327059)) (node (lf 100066833784966) (lf 62129856946281) (lf 9126985736) (lf 100066833784966)) (node (lf 3825541145) (lf 3326211) (lf 81370840186900) (lf 3825541145))) (node (node (lf 1171595) (lf 61028197523471) (lf 3391869) (lf 13288456262)) (node (lf 50029859676187) (lf 14832853205) (lf 9150422816960100646942) (lf 50029859676187)) (node (lf 11879686309) (lf 140204444672183) (lf 945830695518486536) (lf 11879686309)) (node (lf 8389107765) (lf 3293463) (lf 91266713174038) (lf 8389107765)))) (node (node (node (lf 1204363) (lf 12819292335) (lf 3375425) (lf 91266847391770)) (node (lf 82209907429036952849055752) (lf 119861130453138) (lf 8043483061248158040088) (lf 135256305746036)) (node (lf 52228882915343) (lf 1056857) (lf 8043618184630142189620) (lf 52228882915343)) (node (lf 1378131176279400466) (lf 140754468896956) (lf 76972793872396) (lf 1378131176279400466))) (node (node (lf 2617434119) (lf 47834058006599) (lf 3342675) (lf 90167335862308)) (node (lf 5570453523) (lf 1108007568621101266) (lf 8043537106642709839900) (lf 5570453523)) (node (lf 12080971941) (lf 860197) (lf 1056876) (lf 12080971941)) (node (lf 65424633258023) (lf 2105599) (lf 891790798524825614) (lf 65424633258023))) (node (node (lf 756688309946753158) (lf 1486230763086635018) (lf 3482023) (lf 91266445033510)) (node (lf 84023517546404981246148614) (lf 51133398212635) (lf 6862963501421172195358) (lf 84023517546404981246148614)) (node (lf 57727112241189) (lf 140753663295664) (lf 9127018504) (lf 57727112241189)) (node (lf 12416639145) (lf 3547567) (lf 9933111316) (lf 12416639145))) (node (node (lf 774704907479523466) (lf 122059751022734) (lf 3359103) (lf 884810)) (node (lf 50031738740763) (lf 14832803997) (lf 8043681222930297585694) (lf 50031738740763)) (node (lf 103915460010125) (lf 136356019486902) (lf 78074720927756) (lf 103915460010125)) (node (lf 12685107373) (lf 3490073) (lf 851990) (lf 12685107373)))) (node (node (node (lf 2483101701) (lf 516153) (lf 3522881) (lf 14093533210)) (node (lf 7674638256168252850316) (lf 134704470319253) (lf 8043618169236979400728) (lf 7382827082)) (node (lf 1318945) (lf 1827033) (lf 8043708259921224646714) (lf 1318945)) (node (lf 29140480991253) (lf 69827243729007) (lf 9529638926) (lf 29140480991253))) (node (node (lf 11208302727) (lf 118211393167559) (lf 3375457) (lf 11006738468)) (node (lf 29139004497941) (lf 5973385241) (lf 8043618171436002656284) (lf 29139004497941)) (node (lf 1324087979945549830) (lf 66528037642281) (lf 10805526638) (lf 1324087979945549830)) (node (lf 135802505322663) (lf 3195139) (lf 81365605466132) (lf 135802505322663))) (node (node (lf 1006739467) (lf 14765654221) (lf 3277175) (lf 901170)) (node (lf 31337759301641) (lf 67626072694811) (lf 8043591150937750011934) (lf 31337759301641)) (node (lf 97318121824421) (lf 139104933028021) (lf 9127215112) (lf 97318121824421)) (node (lf 16711622837) (lf 3211535) (lf 1107966880113328148) (lf 16711622837))) (node (node (lf 25840603766799) (lf 14027448521) (lf 3539327) (lf 14093746258)) (node (lf 51129237069845) (lf 8523604055) (lf 9150566932148176764958) (lf 51129237069845)) (node (lf 97318524477583) (lf 136905775554777) (lf 76972793446412) (lf 97318524477583)) (node (lf 16980091053) (lf 3359007) (lf 16509747222) (lf 16980091053))))) (node (node (node (node (lf 90117) (lf 8523341879) (lf 3424553) (lf 7382827030)) (node (lf 81605370723237347941498886) (lf 14027399313) (lf 8043492064049366286352) (lf 16509747304)) (node (lf 990895282853224596) (lf 14967070879) (lf 7600959370658021179432) (lf 990895282853224596)) (node (lf 7583703057) (lf 69827377979483) (lf 9395650572) (lf 7583703057))) (node (node (lf 1006706695) (lf 1564833) (lf 3244363) (lf 16509747226)) (node (lf 1812111379) (lf 65426780905495) (lf 7822131141761518780444) (lf 1812111379)) (node (lf 1319071) (lf 1810593) (lf 9298140900131284402234) (lf 1319071)) (node (lf 134702859460773) (lf 140754603131102) (lf 78072707760142) (lf 134702859460773))) (node (node (lf 1122313) (lf 1646665) (lf 3514795) (lf 11140481062)) (node (lf 954862087250813074) (lf 16711885015) (lf 8043735265026314502172) (lf 954862087250813074)) (node (lf 100617059360903) (lf 69826572574799) (lf 78074452492296) (lf 100617059360903)) (node (lf 3825655833) (lf 3285391) (lf 9932324884) (lf 3825655833))) (node (node (lf 5033385995) (lf 61028197556295) (lf 3539321) (lf 115455700910130)) (node (lf 972878685320454292) (lf 8389369941) (lf 7896044219945569435678) (lf 972878685320454292)) (node (lf 1433773) (lf 2023543) (lf 134149546344456) (lf 1433773)) (node (lf 4094124061) (lf 3277077) (lf 90166933094422) (lf 4094124061)))) (node (node (node (lf 1161938600137375748) (lf 12819325103) (lf 3309875) (lf 11140382746)) (node (lf 1187857) (lf 119861130461395) (lf 7600959357463881646096) (lf 16509747308)) (node (lf 34636696870935) (lf 17114587343) (lf 8043618180232095678508) (lf 34636696870935)) (node (lf 11879686289) (lf 68727329366109) (lf 134149814779916) (lf 11879686289))) (node (node (lf 1543626759) (lf 1515681) (lf 3195219) (lf 135247849914394)) (node (lf 5570224147) (lf 135804653068499) (lf 9150296715071022415900) (lf 5570224147)) (node (lf 1351717) (lf 9445732885817342951584) (lf 1318938) (lf 1351717)) (node (lf 9002857885867424645268) (lf 1056893) (lf 78070292037646) (lf 9002857885867424645268))) (node (node (lf 40134926082057) (lf 114362699792520) (lf 3285391) (lf 11140972582)) (node (lf 47830836371475) (lf 16711885001) (lf 9371927859933582409756) (lf 47830836371475)) (node (lf 100067236438150) (lf 111225898279994892218925104) (lf 74771756924936) (lf 100067236438150)) (node (lf 8120639529) (lf 3449251) (lf 9932963860) (lf 8120639529))) (node (node (lf 1155085) (lf 122609439662223) (lf 3416479) (lf 134153707094086)) (node (lf 32437539397643) (lf 16980353243) (lf 9297996769550045495326) (lf 32437539397643)) (node (lf 12684992677) (lf 136905775308983) (lf 74774039298056) (lf 12684992677)) (node (lf 4094009373) (lf 3326231) (lf 409622) (lf 4094009373)))) (node (node (node (lf 9799024774) (lf 12819292319) (lf 3408193) (lf 409626)) (node (lf 79724190736521) (lf 12544308438262711230484) (lf 6862900447727854010392) (lf 16375562356)) (node (lf 52231030431771) (lf 729121) (lf 8043618185729653817398) (lf 52231030431771)) (node (lf 1378133375302656018) (lf 140754468700348) (lf 1107962482066817036) (lf 1378133375302656018))) (node (node (lf 4764917767) (lf 1468216364308684806) (lf 3391829) (lf 1107975676205875236)) (node (lf 14161191059) (lf 5973401685) (lf 8043555121041219354652) (lf 14161191059)) (node (lf 12081004709) (lf 958573) (lf 2105452) (lf 12081004709)) (node (lf 65424633258007) (lf 2105597) (lf 78072305500174) (lf 65424633258007))) (node (node (lf 900812294115631238) (lf 1486237360156401674) (lf 3506545) (lf 14093533234)) (node (lf 84023517546408279781031942) (lf 52232909840411) (lf 8043555122140730982430) (lf 84023517546408279781031942)) (node (lf 57727112241161) (lf 2007157) (lf 74773770223624) (lf 57727112241161)) (node (lf 16711622839) (lf 3211529) (lf 81371243282452) (lf 16711622839))) (node (node (lf 918828891648401546) (lf 122059683840142) (lf 3383707) (lf 16375513162)) (node (lf 85232590957989897410068490) (lf 14832738461) (lf 8043735266125826129950) (lf 85232590957989897410068490)) (node (lf 846773498580074636) (lf 139654554370230) (lf 639588120148426764) (lf 846773498580074636)) (node (lf 12685058221) (lf 3277083) (lf 884758) (lf 12685058221)))) (node (node (node (lf 1409392645) (lf 96718788214909369626001440) (lf 3547567) (lf 851994)) (node (lf 7674638256168252850312) (lf 1098999269854716052) (lf 6346391615862070296604) (lf 7674638256168252850312)) (node (lf 270367) (lf 1827025) (lf 8043735281518988918842) (lf 270367)) (node (lf 64324987412517) (lf 115457138711704186634747966) (lf 891790796242731022) (lf 64324987412517))) (node (node (lf 13355786375) (lf 117661570236615) (lf 3408225) (lf 11006853156)) (node (lf 46731190542357) (lf 5973286937) (lf 8855274910680699322396) (lf 46731190542357)) (node (lf 1324087980348203014) (lf 62129453998121) (lf 76974940848136) (lf 1324087980348203014)) (node (lf 104465954168998) (lf 3219847) (lf 81367216078868) (lf 104465954168998))) (node (node (lf 1812045835) (lf 13960323212) (lf 3309943) (lf 16375513138)) (node (lf 84628054252200188107210772) (lf 67626072629275) (lf 6863008537417445982238) (lf 84628054252200188107210772)) (node (lf 101716168335525) (lf 136905641074869) (lf 108860778528776) (lf 101716168335525)) (node (lf 16711622825) (lf 3244303) (lf 3355656214) (lf 16711622825))) (node (node (lf 43432789811215) (lf 16174948559) (lf 5829873768000938803216) (lf 14093860946)) (node (lf 33537051025421) (lf 8523603999) (lf 9298140884738121613342) (lf 33537051025421)) (node (lf 12819226791) (lf 136905775554745) (lf 76973061881868) (lf 12819226791)) (node (lf 4228341815) (lf 3211559) (lf 999446) (lf 4228341815))))) (node (node (node (node (lf 155653) (lf 4228243487) (lf 3457321) (lf 134148204068886)) (node (lf 81605370723245044522893318) (lf 8855378520966094717072) (lf 7600815242275805528080) (lf 999528)) (node (lf 990895282853224588) (lf 14967038159) (lf 7600977385056530694184) (lf 990895282853224588)) (node (lf 11879702701) (lf 69827377979451) (lf 9395847180) (lf 11879702701))) (node (node (lf 1543577607) (lf 1548465) (lf 3260747) (lf 999450)) (node (lf 3422724115) (lf 103367511432038939215151126) (lf 7895918118056491204636) (lf 3422724115)) (node (lf 1319069) (lf 1777873) (lf 9371927876426256826426) (lf 1319069)) (node (lf 134702322458773) (lf 1153061708849987774) (lf 90169483231246) (lf 134702322458773))) (node (node (lf 40133852209157) (lf 57729796874311) (lf 3539297) (lf 91264431570982)) (node (lf 954862087519248530) (lf 14564368585) (lf 8855419025868775440412) (lf 954862087519248530)) (node (lf 100067236446375) (lf 1648386740367253582) (lf 7305550239107557474312) (lf 100067236446375)) (node (lf 3825639449) (lf 3293443) (lf 91269397528596) (lf 3825639449))) (node (node (lf 9597722763) (lf 43435743043599) (lf 3219847) (lf 13288407110)) (node (lf 972878685320454280) (lf 6241820701) (lf 8043618172535514284062) (lf 972878685320454280)) (node (lf 1532077) (lf 1684415537855774774) (lf 135249057988616) (lf 1532077)) (node (lf 8389107771) (lf 3211543) (lf 11140382742) (lf 8389107771)))) (node (node (node (lf 1138823) (lf 12819325087) (lf 3326259) (lf 91264431472666)) (node (lf 82209907429036952849072140) (lf 117661972979858) (lf 5829873772398985314328) (lf 999532)) (node (lf 52228882915351) (lf 778329) (lf 8043618181331607306286) (lf 52228882915351)) (node (lf 11879653521) (lf 114852675792889672658288700) (lf 135249326424076) (lf 11879653521))) (node (node (lf 2617368583) (lf 1450145) (lf 3277139) (lf 91270471270436)) (node (lf 3422773267) (lf 135804116164807) (lf 9297870667660967264284) (lf 3422773267)) (node (lf 99517413531813) (lf 893033) (lf 2105448) (lf 99517413531813)) (node (lf 1499191) (lf 1056889) (lf 9530310670) (lf 1499191))) (node (node (lf 79791760605869319544422404) (lf 118760746303624) (lf 3309935) (lf 135251071254566)) (node (lf 30238650327047) (lf 14564270233) (lf 8043537107742221467678) (lf 30238650327047)) (node (lf 1384489) (lf 17181843664) (lf 74773770190856) (lf 1384489)) (node (lf 8120639513) (lf 3482023) (lf 9932996628) (lf 8120639513))) (node (node (lf 24740957921293) (lf 122059751022790) (lf 3506557) (lf 14093533258)) (node (lf 50031738724379) (lf 14832853149) (lf 9371783745845017919518) (lf 50031738724379)) (node (lf 11611185293) (lf 139654621749462) (lf 74774173515784) (lf 11611185293)) (node (lf 8389107741) (lf 3424537) (lf 6979731478) (lf 8389107741)))) (node (node (node (lf 872488965) (lf 17114325175) (lf 3440961) (lf 6979731482)) (node (lf 97316511015053) (lf 134704738771155) (lf 8043492068447412797464) (lf 108858631077958)) (node (lf 86441664369572614550765582) (lf 106390194915959185433296928) (lf 9372026953419035902006) (lf 86441664369572614550765582)) (node (lf 1378133375436873746) (lf 1153060609204125884) (lf 81373390077966) (lf 1378133375436873746))) (node (node (lf 4765048839) (lf 1468220762355195910) (lf 3424599) (lf 90168141168676)) (node (lf 14094074003) (lf 5973401673) (lf 8043591149838238384156) (lf 14094074003)) (node (lf 1368103) (lf 892965) (lf 10805526632) (lf 1368103)) (node (lf 65424633159703) (lf 2105593) (lf 78072574181390) (lf 65424633159703))) (node (node (lf 900812294652502150) (lf 1486237360290619402) (lf 3211639) (lf 852018)) (node (lf 1253401) (lf 67626072694859) (lf 7379481342685233922078) (lf 1253401)) (node (lf 57727112224777) (lf 68727597867061) (lf 90169080578056) (lf 57727112224777)) (node (lf 12416622761) (lf 3260681) (lf 1107966880113295380) (lf 12416622761))) (node (node (lf 918828892453707914) (lf 5436448841) (lf 3408255) (lf 999498)) (node (lf 15944730714125) (lf 6376087639) (lf 8043744273325080887326) (lf 15944730714125)) (node (lf 61027123585063) (lf 113643749955258445950812216) (lf 81373255860236) (lf 61027123585063)) (node (lf 12685058205) (lf 3293467) (lf 901142) (lf 12685058205)))) (node (node (node (lf 2483134469) (lf 1564861) (lf 3211591) (lf 884762)) (node (lf 7674638256168252833928) (lf 1761367) (lf 6641539521041959993372) (lf 7674638256168252833928)) (node (lf 270365) (lf 1826977) (lf 8043744288718243676218) (lf 270365)) (node (lf 101716973625493) (lf 115457138711704186634616894) (lf 78068681228302) (lf 101716973625493))) (node (node (lf 11208351879) (lf 113263121064070) (lf 3440993) (lf 90167202086948)) (node (lf 83417800140907063963435012) (lf 8120901657) (lf 9150422815860589019164) (lf 83417800140907063963435012)) (node (lf 100617059377319) (lf 7584194637) (lf 630578721601978376) (lf 100617059377319)) (node (lf 135252682408119) (lf 3227907) (lf 9932292116) (lf 135252682408119))) (node (node (lf 5033271307) (lf 14765629580) (lf 3424633) (lf 16509747250)) (node (lf 84628054252200188107210760) (lf 14899970267) (lf 8043600158137004769310) (lf 84628054252200188107210760)) (node (lf 92919941079177) (lf 138555110105268) (lf 9127411720) (lf 92919941079177)) (node (lf 1531963) (lf 3440913) (lf 213014) (lf 1531963))) (node (node (lf 43433863553039) (lf 14027448465) (lf 8043483056850111528976) (lf 884840)) (node (lf 51129237069837) (lf 14967070935) (lf 9371927861033094037534) (lf 51129237069837)) (node (lf 11745419407) (lf 9445854497302812229816) (lf 9395453964) (lf 11745419407)) (node (lf 4228341791) (lf 3227943) (lf 6979928086) (lf 4228341791))))) (node (node (node (node (lf 90119) (lf 8523341855) (lf 3195187) (lf 8188133398)) (node (lf 6420178585566483398790) (lf 1728595) (lf 7379481334988652527632) (lf 901228)) (node (lf 1302559) (lf 17114587351) (lf 8855364989270316662824) (lf 1302559)) (node (lf 11879702697) (lf 69827243499579) (lf 9396092940) (lf 11879702697))) (node (node (lf 2617319431) (lf 1548449) (lf 3293515) (lf 6979928090)) (node (lf 1812127763) (lf 135804250415315) (lf 8043492070646436053020) (lf 1812127763)) (node (lf 1319065) (lf 1777825) (lf 10805583994) (lf 1319065)) (node (lf 846777897163456660) (lf 140754602934462) (lf 91268994875406) (lf 846777897163456660))) (node (node (lf 22541666230281) (lf 57729259986953) (lf 3211631) (lf 11140923430)) (node (lf 30238650343447) (lf 16711885013) (lf 9150566931048665137180) (lf 30238650343447)) (node (lf 95668787273862) (lf 1648386740299874350) (lf 81372987424776) (lf 95668787273862)) (node (lf 8120639541) (lf 3318163) (lf 9932521492) (lf 8120639541))) (node (node (lf 1155211) (lf 61028197556239) (lf 3277179) (lf 13288439878)) (node (lf 32437673631771) (lf 8389369885) (lf 8855274911780210950174) (lf 32437673631771)) (node (lf 102266259734666) (lf 140204444672215) (lf 9127804936) (lf 102266259734666)) (node (lf 4094074909) (lf 3277079) (lf 91266444738582) (lf 4094074909)))) (node (node (node (lf 1204359) (lf 17114325179) (lf 3350935) (lf 91266444738586)) (node (lf 82209907429036952849072136) (lf 119860996235410) (lf 6862891440528599253016) (lf 16509747310)) (node (lf 34636696870927) (lf 761945) (lf 7600959373956556062766) (lf 34636696870927)) (node (lf 32439284441139) (lf 114852675792889672121417788) (lf 9396240396) (lf 32439284441139))) (node (node (lf 4764852231) (lf 9445588753034933305504) (lf 3293523) (lf 11006263332)) (node (lf 5570256915) (lf 135804653068487) (lf 9371657643955939688476) (lf 5570256915)) (node (lf 11544101029) (lf 958569) (lf 884769) (lf 11544101029)) (node (lf 30239992635415) (lf 1056881) (lf 9530343438) (lf 30239992635415))) (node (node (lf 92918464454791) (lf 118761216090248) (lf 3342703) (lf 11141070886)) (node (lf 84023517438318590189256710) (lf 1794139) (lf 9297915704756752678942) (lf 84023517438318590189256710)) (node (lf 22542605918217) (lf 17181843632) (lf 74774038626312) (lf 22542605918217)) (node (lf 12416639157) (lf 3514795) (lf 135249863294996) (lf 12416639157))) (node (node (lf 42333143965709) (lf 114363102445710) (lf 3539325) (lf 852042)) (node (lf 32437673615371) (lf 16980353237) (lf 7600959365160463040542) (lf 32437673615371)) (node (lf 97318390243469) (lf 139654621749430) (lf 74774978822152) (lf 97318390243469)) (node (lf 12685107381) (lf 3473689) (lf 14093533206) (lf 12685107381)))) (node (node (node (lf 1409359877) (lf 17114325167) (lf 3506497) (lf 606234)) (node (lf 6493974569610265067656) (lf 134705007206611) (lf 7600815246673852039192) (lf 108859033976902)) (node (lf 122056529404046) (lf 1827037) (lf 8043681238323460374586) (lf 122056529404046)) (node (lf 1482805) (lf 2089087) (lf 78068681195534) (lf 1482805))) (node (node (lf 9597689991) (lf 1468220762757849094) (lf 3318163) (lf 11006705700)) (node (lf 1220629) (lf 5973401625) (lf 8043600157037493141532) (lf 1220629)) (node (lf 1324083581899038726) (lf 8121098345) (lf 10805526636) (lf 1324083581899038726)) (node (lf 135802102669479) (lf 2105585) (lf 78072708399118) (lf 135802102669479))) (node (node (lf 1138699) (lf 59928551710733) (lf 3252619) (lf 884786)) (node (lf 13745439023113) (lf 50033349713947) (lf 6862999530218191224862) (lf 13745439023113)) (node (lf 89464347826477860678565896) (lf 139104933028053) (lf 91268592222216) (lf 89464347826477860678565896)) (node (lf 12416622745) (lf 3293449) (lf 81371243315220) (lf 12416622745))) (node (node (lf 1171471) (lf 7583965201) (lf 3506559) (lf 14093713490)) (node (lf 33537051025429) (lf 8523604059) (lf 8855419026968287068190) (lf 33537051025429)) (node (lf 61026049777679) (lf 113643749955257345633878072) (lf 9395421196) (lf 61026049777679)) (node (lf 12684992669) (lf 3391773) (lf 16375513110) (lf 12684992669)))) (node (node (node (lf 2483200005) (lf 1564857) (lf 3342663) (lf 901146)) (node (lf 1204243) (lf 47834326425623) (lf 6862900449926877265948) (lf 1204243)) (node (lf 270361) (lf 1810649) (lf 8855419042361449857082) (lf 270361)) (node (lf 134702591025317) (lf 115457138711704186097745982) (lf 9529671694) (lf 134702591025317))) (node (node (lf 13355835527) (lf 117661167575174) (lf 3473761) (lf 1107975676206366756)) (node (lf 117110136348821) (lf 14564384981) (lf 9297996768450533867548) (lf 117110136348821)) (node (lf 96218610196615) (lf 68727060930637) (lf 630578721870413832) (lf 96218610196615)) (node (lf 135252279746726) (lf 3252619) (lf 81370839957524) (lf 135252279746726))) (node (node (lf 1812062219) (lf 120960239378572) (lf 3449251) (lf 999474)) (node (lf 84628054252200188107194376) (lf 8389369947) (lf 7527109338470707314718) (lf 84628054252200188107194376)) (node (lf 828759099802173576) (lf 136355885252788) (lf 9127657480) (lf 828759099802173576)) (node (lf 67623924949019) (lf 3457297) (lf 6979534870) (lf 67623924949019))) (node (node (lf 43432789794827) (lf 14027432081) (lf 6862900443329807499280) (lf 901224)) (node (lf 85837127663781805736230924) (lf 14967070927) (lf 9297942731852075089960) (lf 85837127663781805736230924)) (node (lf 105015105872015) (lf 1153058410315055288) (lf 76972793479180) (lf 105015105872015)) (node (lf 8523341883) (lf 3260711) (lf 115455700910102) (lf 8523341883))))))
set_option maxRecDepth 524288 in
private def p11529 : Prog := (q (q (ReplayFast.packedGroup 6 0xbec1038127093204a424483a9063a0464194822d00fa147c0c1827706861464136827100ee08e418a83b307a20f341fc808f01b2045211cc2b70576147411c8516870b048c0928387070a134a1c1c123024a0e0c25fc4bf09d508ce3738035083e08ca372c6db0dc91bae0be814683b307641ad83808dd302c421146e7806a002a042c26702ee021236dc23f04f209021f8c1f3034d0ec60118267077907c6104813303e204c21a6c3ed08290b160f6838c83ab07540e781488507014402a8283013103760e682bd01ba0fc4047418783a2061a15fc2c5057e08fa0b8c317064209c20b7c16f02e208ba160c0410db60904160824e84f709ec1a641d780720ec40eb8130876301441d886ce8dcb093c11f46e385d60e4a370c17b045d1b26364838c8dbf04cc0ea812e8dbb05b427781d502651b6e020823c8db3057409781f302610976020824084b70974190825a8daf05ac35781f502650b0e1b7837305860e021ecc30b074d013606b804c84ab099c12a41f183a207c2042c25507b202120f8c18903e208ba36ac129024e00e40ae805085030a041a643098612045a1f5c3eb083d1afe0d780a9078a04e235dc2c306fd0c4e187831106260e140ff86be8a5b076c1c041c7838e0d5408f424d849a1aea195c24d065508be126822e89a71b4c27d44bf81d212fa268c14d0261126e24d84d301da1342126c24d0a591b4e29180e709911b46020823e8d9f00e40ae80548d9b0574097469b829a1a6a365c10901091b2622e83b48d8f057401c81468d8b0ba416e441d883a08ca361c24f06360ac2128c26304a11b0610881bc8d7f0e3422e807a8d7b06cc05481948d7707cc0c2822e8d030ccc19686808d630cb4332469b832e04c21ffc45907fd19de1968676882300c409c437588220dd2292c1d502bd143e19685ac88cb090c14e823e873b098c1ce43e7814e002a0e0c0a107cd06fe0e0821f037d117e01280170781112e0118598827706d4018813a888700d411a443f8032155a21ec24704690f9e06b8017004a03441f383c088770f1c2058190887307440de419f833e1ac221bc27f013510d60d08132883305640a34417806608d2207c32d066a18da206c3cf08ed0f962928234875b06441f280d0873f095c128411d85ae1a6a07fc11d01fd0e76019850e83170ae40c5438f87560e3a1bbc3ad06ed0e6e1d4839c86eb0ea41cf412187520e6a08fc3ad06e90246090809081bf047c06f40db823e036a06ec11f01b90e361d5838c8017103c00543f5881e10321f5c40f07d50fce21b83f487d310dc1f443d7886e0f5a1f1c45f08690f4e22583f28793112c1f143b988ca0f4a18ac43f06290ede21e8314876b10ec18a43b388720c5210dc4170435002e1e4800a82370ee4005408f8242023a08ac11b022902660948098876304a4221408d824202321a5c3af06950bb609282ec835307540d4409d8252027204bc129012d026e094809a820b0494082434f876e0d3a1a6c3b70699038e09380e2872b0ecc1ca4381876a0e021bfc3b506fd0df61da837c874f0ec41d343a587620e921d1c3b107450e4e1d9839287230ecc1c8440388be100a1e8c21b062a0f4420c441b8436106c20c46398126021a139c331065a18e2137c273063609ba044c06902fa00f404443c18782002a353c17d007a052a299c06901111496350840687ef0fdc09d450f854608da27ec2d90d35119e01d801288b3112c22c44578896119a224c45708910ef61de825489db018c16d8254899704ec1e2c00b078a1002260c39908ae11241a344af846e1076005841d08ca0ee2223c421068e1194223424d865a14ca0c5c11d0176072406f409983160262125c24b064a0932221c28301310e3e0f6838e839702cc14c828e82af072c0ab43e188860f82046c18304ee0232228c4510996130407884ae88a3114427680e90a49114607680e709f900de01b8444880b114420244ef82da04ba1f6c45f07d9105620a821a88e7047c06f809107e30fb422f83dc87bf110c1f843cd879a0f7a1fcc47307f113561b2840708ab119422a447182ba04c2235c3ff08120642234c06700e50d2e0c18277069511762358468888b01a4009444180c20942216c0b10d4d108e144800b085a112c1e042ed85da0412209c06700250d4618a839d08e210e20c3c187027a057a081c125020501f61db835080f7104c10d407980f201f403d84d480f313bc03c850e8823104410d41178246045a1e8c3d108890f9621183e487970f2c22e443388d610ca1e7c3cf08820c52208c41108e311cc23846b988ca0f92105c20904161ade020814a8d6b05ac09946b3825a05820d4c12d03e606a2070c12701c106760ce86b182b604c2164c0c1018a0b24072c12701c90f661ec846508410fde04283db87fa115c1ed43bf8166004a09bc3db077e0ff409b43a187520e8207fc3ab05ce086c07f841308d60fda1e1c005000603cc1f983c3084a0952357c06702da01c2356c1a502650f9e22583e6878f002c1e2c3c707890eee1dd813a8d5706c40ca442f886e10ba354c03502711a9e1448195085e10dc20546a5805a05dc09d442388ca101a1fdc13907770fec1dd840703291026225840884a7094c1dec00b0846115c1de4427886e109a351c06304a91a86232841c8d3f11941fd469d84c608da34dc0af0511) (q (ReplayFast.packedGroup 6 0x11b41e782b9056e0af425184a509560d6c05b849d08a20714189406b80860494091831d04460bdc1d38450808f04a40918329045a011c23f807d011e010c159806b062a0af408c8123024a011c24f82e100de0d0422882f7079e114c23081cd025211fc273806d06ee0ccc1a5406d8246011c021806b062a0cdc273406b80de048c0238043024a0234035806d05ea0bdc27180b708a101be0918047065208b41d7807a80d7048c0238125093e010c159832704560ae415b84e109c602dc228808f068601ac1bf838103b20dac1ab84d709b60aec0f480b9038a080c07f406b824604a423f8125093e0ca4191806b00de097c26f408d824604a423f8329045a01f613b807a80db010c0918125008e127c1708119079e0ed4236843300d901ee03e84e680db010c0918125008e127c17082b300ee0c9c115806d06a60e02036c123024a127c1138323058a13ac1ca835709c202ec1494047824a010c074808f097601dc29b8539069214d2021c06d065208b411c812700da126403d8521057a07340488125097204a4244812309ca08ac08c822d030609dc063808d03ce07ac07b80fb0a22142c2398043008e1acc28040c7824e1264094848902461394087810b040a080406e850d0a26010c02381870a010236063827703060f4410d80f901fa0f841ef808d0212036a063c18302260444086821b07c20f7c136407b812201b40938499024a04a4244812309ca01dc19380df00f607240e181c50a02144c288808f06aa147c228827705f614b40938499024a12e409184e502320d4c1ad83590a361b4c17282b90d91024603b852680f701b407380df0122049c24c8125097204a4244812309ca01dc193822b0232086c03d83df08ba036428080470316146c063838081b301b407380df012204a42448077011e036413b851e81cf048c2728125040e080422883550a25037e092806d0972048c27282270646079c0f6851106ea1b4a06cc1270932049425c812309ca0c9c08c821b00f60f7c22e852d018e146c17282b901760f4408680da818f0d4c1ab86d305ce0e32048c1290912060c047851e80db01dc09481230232049406c80c701ce078c241806d061a0c4418782b9056e0af427984f509f2024405b845101be04540e3841a822b0c9c09181c9038a133426c835b0a59037e193822b024611e4237839b06c60df41a98357035102de193822b06ce0dfa048c123024a07ec0ff84dd06aa1142036c123018e039c094848303c603641158119024a089c08a84cd008e06040e4811f08a2023c27b83af04ee04840fd84dd06aa13e419c806d08e6024405b80b907ba13641e5840306ee055c1a9812b035501b60e48181008e048c0928227045a01ac03680f50936037c0b983ef025610140ab412183920604023821b02420f841a6411f81b20724094812301ce120c0c0804703c60464194822d075207fc090821b01ea0f84048827700fa13da08ac123018e039c094848301b201dc08c8125044e0c8c171811f0432070c0e681c509ba13e426c808f09ee09dc1aa845106d20d8c1b584f505f20e6c23b83cf022a0dd61ac839486d30c9c115837e86ab0c9c115836906fd047e0918125023e07fc2288341863a088c1d341fd844e0c8c1c9411f818e039c09481230906047c0e3c18303f9047e06380e705c6048c0f18077064e046420d846f038e136408f84f90a5a0d4c1ac811503530e3427d411f818e039c091811905c6078c04784f7083611bc2318227064606a41ca8353023d071e08c80c701ce0b8c0f1841507da036405c81c701bd06a606381e301ce01dc0918125022a13ec1c7838d06aa0d041a984d90352126a1a6c0f501210b8e09183af03fb023c27b41c7818e048c07380d90252120c02484f100860c9c194824e8243011c0c0834d01bd031e1918227024a031c1c984c8823f0cdc1bb40c78246049425381fd01b2079406384c7039a0af41d58125025211f409184a700ee0c7408c8329045a088c29b811f074a114417d812100fa13140c1834906e904860918125094e0bec1d5812908fa046404784c5030609dc20d83d108c60e2c1bb411f86c601dc29b83ab024a04a423e8119065208b403e8535098a060c19c8341083612c42598463023e071c1a981a90969031e0f283ab0246049425381fd025211f406c8077064e08ac08c8329045a031c228853700fa0dfc1c08535098a0d8c1a983490306048423a847908ba106c1c681c505c612d41ad84c2818f0c7411183a50246049425380d900ee0da425b80c70a5101de18e8223074e01da152c3b707c60a921a1c129024611fc0c184e6862b048c09284e901d212f215dc123024a12fa159c123024a049c24780e9092509b604680f501b5045607382e709f503660918125024e1254073849080ef0c8c11383930252048c0928329045a11441c28383091201dc06c81830471036609284b90646089c1c9852305ce07b409184e505f6081c1d48119065208b406c841b08f20e841b18115047301f428f41158232049c24c812909120c9c115827707a20af41bf852081b3048c27282fb040e049c24c812909120ea4193822b0232070c0e681c50a261484288808f0a3e09dc1bf81d906c60dac28d83a10a3a0acc206408f865208b403e40778646089c1c98123024a11441c283830972148c17381ed09ca) (ReplayFast.packedGroup 6 0xf1a08fc177038a0f6c08f4121852a0a9c145411f80be00ac36541198296049408f82210379041e140827b0479034612b801b01a104160d6812281df06dc04740cf85d20afc06740ed806608a2074c0a903c5034e13382b2810700d404140d1815e03a2067c04103d102160168084819b00a421e40898076071a03fc0a9031d001e00380cc80e702b4094404b86e20c1c1b7404588561a8413b80cf005210c404f8045001610ac350829f087a1ae403f80d3009601cc09080d080e70a7c076808900e61682076c60d0d3a1842025c6a10052012c221407f8052011421586a1053e01fa068c3f5013e03b407781950c8a02242d540cf8052027c14f842b0d72041c06980450d4201fe21e81ad086201fc06780ed0cc206bc32840cf8c2a06bc307407f88561a84218809f00fe189c34e862880ff03b409086a70b6501ce03f811880971a7c35c80d100961042022c42b0d72027c014829f0d420b140398045019e041c11b826904c2005400c843d050e195411a8253016a161c16385a50b4e003c34181050b590b1e044864684a71ae43508029088606bc12942c588561a84014829f087a19fa11ac6b90d4200a411a81b304a7011406841e184ae017416a82528093140c2428049092d06de0dc81b7045d075e01f81d6815702ac0f042bd8bd20cb42f340bb802e035c05080ba828f01040a34293836204e2128c5550c6e054c31641f78aaa0a4c2af4189834a1ab4112818906bd01f6019807c83eb0dc41b7820f03e9068611f82510479010e0a48131028e010c097417f83ee0bb2082c17f020a06740d042058082004a0d0c205034208ba15dc6d700e1040e03a809b81360c8408142b98572151c00a85748573006c00b853a856f143c2d742b3888e0956030825485630ab4148828d055f090436d82ff05d20afc13f411183de04420a1c2470099010e0a1804285530bfc138406d84ce0184036429b85560a42021c211008509f613e809c80a7014c35e408384d205dc0414279859609e413f429382a2155a0f4c25d0db60bfc13f4117851a045c1484043808607a2088c043022108160218204811f010c047416f808605ba0f8c04303e109fe021832a845f010c117427784c20462113c2ad04b9088e1f580d2817702ec1e480bc839b0b6c0e641e18542108a021c31d044e0c8c11181e105ba010a136c05d073d04de27f85090102133a041c137010509ae00b83b90235073605381cc83b302a40ec425f890e0204240418983b6057e0c4815e84a30c14158424d87d608d2124c37f0d760b1c146423987221b8c0958392813b063404e422d82fa06ea0e7c06702da059a0bcc2cf052104ae14b828e8223073c0884105807a05e420c40c3826604bc0cb814d0255030606080c305e20412115c22b045a0b5c16c8674845b19ec16d866c8457189430c82d50c2d05660ac8169025d08a60c884070d4201f2112c1a50261086e0cb821989a2036210bc6e306c102e601c80b8810b0184042418580720612026c0170099031e11480c683a700fc0e94215807a1112103c03908250396072831f0209076601881d881731b6436a815d0d9a05a405c418f835e06440ca8197031e04c40a686a8840b04c4099815b02dd05fe0dc817f029502e605c822e84070b5c3514201860e0e8a0ffc3c50d4907f634f86a4839306c4352404785aa011c0e4828883f7009406b80d081e7042407940cd832a033407941f980c20ec20fac307074d073602f802b021207341e041c383860db20f9c16b0869061636a818483db05b435641eb82da04ca0eac35f011b02341ae41858db21b1c0ae86cd029204c40c2821103aa08ba0f4c1d504990136012804c83cf05ac0f2c1a30265078e01881af099507660d7843a83af0ab412041d3855e09ac12041298252065208ec2d7086210a408e829d0482098435141cd87a603ca0e4c42f08b5071e1548249047d07160d786a483870dc410a83d8835706cc02341a983a60e020c5c663016617220c3c5ef016616f20c1c679016617320c0c351068905c6214825080ab035412180548247048c1b941618b12006c2e641578b1e006c2e8412b88d604e2093c6530166049a094c0f307e6102a093c62f003e171a092c14b03a2051a091c397068d0486017805f0015047e0a3814b03a20582029c1b309a90146029805082330a7c019823680e70a7c20b405381c2038c166805280e301c403982f30205045e17f86c480eb01c421b8074822b018c2d1411383ea07cc089822503ea07cc04d8070822701d413f807082230824117410f829610e40a3410d864205c4160410b815a064a07fc31706320a6a07ec303022d03ee10b83a681f30c6c16e40f7806203b603183e681d30b5c031825281cf02cc20940df80c6167206ec195071206b41cb837281b7077c16c842c81b300c435f40c782ba075a05dc0a108bd02e60bd8146816f00f43754091858e0762047c1490296056c0ac86e0811b07e4177839280fb0a8c11a407b82ee1a941a3844907f901de2d885b704c616ca037c06305ae1ba2036c02b077901ae1568290808f0e641b240438a560494021804701e2048c076808f095201dc1138329064601ac1ca84ad0a6e0cfc12c84a080d701ac0928043008e03c4094812301da11ec04784a904ee060c1d78127091a01dc08c835303fa12b416f81e5071a))) (q (q (ReplayFast.packedGroup 6 0x1400085c70036073c2c14005839e055a000c0050002037430585c30036034c2be401f816600141438293024e037431d801f0ba1000e00c8007000600b413d400380320ab40038005000601cc04080c3018a031c04280dd035e0984113807a818f154400b85c2818b156400b85c68187159c00b85d08103152400b85bc80f7155c00b85c480e70064016c0b3022d0076196816080330adc00e85eb003a0064003807b00e6061401685e480e7006403d801d000e031c2f285f9000a000c00081b10bf617740ef82db0d560eec039840b0102109c276407b803a0064003807b018600b62fc8005000200b2061c01d0032001c14385e50be2152400b81870b7a033c0a5407b803a001c2bb80150a9100761638019000e0014000801d00f606bc069407b80f6001c0ab81af000a0004061810501660a640e581a502fe031203dc07b02131a2c196868280f7001c00181af010a071c33f82e900f5039e2b083330ac5007600c801d01ce061432740e7800e193c2b380170d0a174405980cf03f1007600c801d01ce061432640e7800e000c0d98085030a182a063c03b02ba031c36386c10291007600c801d0aca001c00a80170b9e19342c680b3021100760038003036602142a88007002a005c073801c8213019c102401d8aea1604059801c81cf170c05984130082182a00ec0cf054a161a00cc00701ce1784143801f003a00642a4818705bd039e00380e70212047c31886350c66099c0bb82bf0275047e09481098246042408f86408213048c084407b873201ea073c00701ce18bc094c287003200740c582dc81cf001c073863b0213000c149810903be0b6c04283c30366099c31f40e7803a007c09481550b1e039c2e8415580060a4c08481df05b602141e181b304ce1a3a094c041007610fa091c1af050e006400f8123066a15840c1823a82470074001858f052604a408481f6810b04240ef82db00e500b60b681b10185001e003802d0b31001e016800701520b8c2ce4007805a16a4003802d0192021402e81af006215c4069c16d0185021600380c9019600b42d4406d8d0207a42da406b8262057c099402d80da02141568061000e00b42fa826702ee048c04f806b059e09540698421072e1a7c16c837282470ef42fd82db0bb904163408228810b01b42f5806d000e17d42fc80850bf5029e34883330d1501b60aa8007014e041404f806b059e01b432c4105855a01840168123089a19641338177020a07fa053c007014e0556003806103b2065c10c80c88243196c19986568197086c0ec40c9881e074416a40a780c219742f5865904a206d41338177046a07fc0658198810b099c0bb82bf039101b612a8085084203240fe400780da029c003411982321702053c5eb014e184a067c299033e0694124835e80db001c0368007015a02a42ef406d81520b32003c1cd00da033c00380cf04e503fe185827081bb0b6c27681df084a102422b80dc819f010415686db0da206140678121049d033e02080cf01660ab436d822704e20aa407f406d80da05542d6806d80da008c0e6819b04ba00ac0c2820284bb00ac13b419b800e06142af406d839a066c1398185065a1a34036861c83f30cbc349419b80c2002c21481230d0a19f433f844d04ce0b94276862b0732066a0e6c647065a19220cdc33d0689066601683f68147028c1464007839a191c32a8007055a1a1414e85f10b5a018401583c108b21a0c0d5867e800f010412e86db055209840cd81cb05261a1403182db03be13b41de842507a6102400381930bc606642df419b85261a1403182db03be13b41de842507a6102400381930bc6066c30241cd839a0b9c2f641cd815a0a4a036c2db00da077c05681cd0a9207e42fa406d8cb201b42f542ed8c0615b40e085d285d316b4133867e8407112c2a440af80c602bc101411f823e0a4a0c5c01f0662062a173c0a705250a96197858a84eb018c373844f083e00d413181710d3a0ef420e827505ea0b4415a82a5075e0ea41a24203801610a410142e584ce1102171c0ad014e165a08fc267023d0b86332832f0cd501b6053806c85bf00ec00980670aed0b762ac823b0b050b660d686a485ab09cc31e42cd865a17ca163c657058b0cb432a41d186620cd433e41738d62199a08cc0ad0146029c2dd40ff855603fc145403d807a02dc353817d00d2074408c81bd042618e40b94179853a05e2157c1b30875048618f831905ba0482146c0a1014a176a11dc06708cd05c63738170822f0ab40358117051a0abc362803b04750afe26083fc8527186c198860884d306c421d83c7032e1004098814d052503b60d980a901d907fe01681fe83f702840fd4139804e04e420083d707d2013423281fa80ef01dc134869904ca1a5a134c26904ce1a52159c30106e50a9e18583a2852b0c1413f41a986da06a41b9423b863608ea128c65f07321962067c06b055a033c14641f783be01ca0a7c14f03ed055619685ae829f09440a781550c8d0a062b0832d0abd09ee2ca80170a8509de19885e084770c6417e824f0475094e33b8678847b1a043464235836a04ec1ff8364845319f40f4c32f0d11053e0a7825082e708441048221043a05cc0b341e38c36071e196861c838b0cb42c441b7865a161a0c7c5f102970cbc2fb41298b1e15f416d8584819f0104067412380c2) (ReplayFast.packedGroup 6 0x186a019c017058e027c039829f008a0a240d98033065e091c051805101e21882013c1e3002e0a1c0648073016a08940ae8027065a0a04022802b818e1a12013c017050e032403980b5044a057401380450ac1009e00b828700e60a7c04f822b0511005e00d825300960b1c0e6803b004e005c01580c9005b007c341402b804a01cc01980b3013e06cc151802d032e0644015840701ae11542b680af0add00b603982a3036603240f5802d03820bb4042856e805b018c02d8590804b06140644017802e032419681850ac1005e064801f00e600cc123802d019200f400b8197065a07ac2c94017848e027c03980170192035c021814d028600941ea83c9081202f4075810a804f00ec129804b039a03241638073006601740138131032e01940308027019204c40cb862300e600cc007809f054603b402a802a80cb03240398033013e18ac15180ed0056090c06a80d70d9e154a013c0c900e600cc0ae80650aa618ac013802c80cb03240ae8073006601862a88247005a188a02ec1cd00a7007c0644043801e010a01dc253007602cc2e1403b84a600ec05985d08077014c129804b039a032416380b300e6077c01d805d0192007c056405d803e1752029c253016601ac2e9403d80e6027c02d803d0d360092025c00102e5007e007801102b200a409781330dbe013410e81a303de059c09e82c3003e012c1d3404d82b203ba014c16b01dd008e0118028804b0094135804c805f01e412f848a804700bc011855a80a302a403e82a30445013e05480c2807f17f4123854a807b016c01e40378dca1b0c0674035821a0104160827106320a54372402d854606cc05d402b83660eb2014c02b0052166a013c2470c3500760288283012a026200dc0c9002b005401685cd005a005419685ca802b006400a801d0006019200ac01d0002000c163801500ba006c03180610afe054c196857b0ae606bc01f80a080370294027801a802b000401a8017000200dc02980150196180200ac017004e02940658579002a181a029c0cb0bfd00de0a9832d01b217ca01ac0a5006a006e29e854d0ad615a42b7801b0062078201ac035019600da01ac01b009d007600c8173006a007408284ef029a07ac0d1806702da00b4038808b056e01840418068803b00d4082802d03d6068c00e86dd09de04d4029852480cb0414016813509de07ac0d1806c80a70884032403582e6006404982c7006a031404080cd0d0e014c30e40cd814a017401a80d104ae05c430f40c580360202049c2c7018a00b40b08589014a00d402e852f0a621a1c13183bd0c3a09a416d80930cf903160db82c700ba095c00d80a502e201a205fc06101bd02b619685d8812b0c94071406d82da019c292818d00e10196032806c80ff040c0384077846e01dc066854301a61572036c22f02de0252035c32d0bad013e196853e806f0cb42a7402d806e00b400080f505c100de01b802d01ea048201bc06b005a013c035802d016600dc07a818f00fe109c036802d01ea001c05680c50479013e0b680b3082613bc0f5804f0d5e11a408080bf04b203e414740f583e602cc11c8299034a0d82056c61d015a15f2074c34f04de0a12072c061022902c60f68104805b094c16380b103c601cc0828031044a053401680c080d704d4035810481a709941338668815b02b430b40c1835e0fea046c0d3018101ae0d282250d5a01ac0c481db0119034e07282c880b30164069857080ff1004205807e802b00540f040cf80020682051c033019d01ee03d80a2805700cc01540dd865a07a2050c0a10271034e02d859e819f0a8c1f286bc818f0a7c27e405980be01642be40ad84ca09b203dc0ad00f5028e051811880f702a403d402980521502062c26509d900ae01580250a89025604a8070818700cc15740bb849a07ea057c2a30355024e0318263015a00d413a82330dce036407483bd095e0ad4122844f067605d416982d1030102262578179077902160ef803a80a7098c057403b8546014a00fc38105860c6407d400383c6006416380c9000600ec0c2801f039900b60ef802c803f04741fa801e80d319fc1968686803f02b401681df032a06bc039400384a6000600c8001007e000c156823f03ae074c0e182cb003e078c03980010006075c156803f038601a411f81d304f20a5c14582cf05961b940c282b10166007404f82610d4610a4042864301ee0b140b0408581ba055c07b864e80d3000401f8003055a08fc0e981d7038609e416582b10166004400f837b052e0a2c1758361034e0fc410e81ef074e059c1168372803f06a400f8380807b03d405d4003858e000c084401d80d205b404982ba800701cc01e80c9003202a401881b101a6000401f8069077e000c00e4081838a161a00ec031015209a403181e280070074001403d800200f404082bc807b022401e4081800203240d9803f020e020404481bf0c8e0214325864906921452044c069007e05f405b86a7030a04940de820b0426073c299827d010d021632583990c9d020610082a7048101ee05285b880e70b342f840538732014a016c685065a1a3200fc21f074d000600080198cde0cb433840078cde0cbc339400583be1822001c5870036172a000c019055a000c01d82410db603fc1b9808903520db41bd80070562098400f81850376082410881ad0166)) (q (ReplayFast.packedGroup 5 0x140b281cd019205640cf8011045e05ec00080390052025c002800f00120adc020826f041a092c01780030062001c15c81dd0266065c01681f50122002c00a401183ce0322007c11103e1002600081cd007201040108003002100160e680010072000c064819f008200840148159000a05ac0b68163045e00240dc8145025a07541bc800f00230ae4163825300e605cc00c81e3053e01ba007c025004e004413f4009839a03240cf8005000205b401c80410042000c0038009025a004c0ea40058002003406481cd025e04fc0b34001800a003c0004009801204c2009c0130572007a007c0c9039a04140cf8029000600ac0ae801d025d001608280c9000a0732000c1cd019204140cf8159001e05ac117817b02da000c0038001029a04c40a38009832e00b2000c0c9039a04140cf800301c20564007816b045e05ec014816d012e0d3c0188007000209bc01182b904b6092c08d86a1003e005c15b80130012012c1ae802f00ee04b41188505009204dc283833f0ac1007e12980730032078c08482d70155003e0e68029001e0006000801e801f032400780670266065c0018007005b0ae4163807302e6013c0844029805a0732005c2cf000205cc000802307820f4c005841f00ee08c4014861701e600fa013c02705560aca012c025052e085a002c04d000a0792018c07b0007032405881cd0192067401880c9039a07cc2388002806303240d281048023096c04b824b01d1002618480fd0021001e06481cd02b2015c01980b9006a05b427781eb032e00b40078075022601040a0813f045e073c10781dd000e1ab40184007806e00241618193080e1a8400382e1031e029c1ce80e4806f02fc30b805f0b5500d60e6802d00b100ce0e6815b0dba02dc02c4031813601c2001c003011900b600182148057000c103402980060222013c00305350096001812a802f000c11c401580060a3a009c003049100460018290801f000c009400582d200a2001c003039a003c0028053002a043c35b82090426005c14380c9008606140088037064a009404381cf013900960028017050e03240c2800f00a6007e01b83250069005600b8287016a032400f81a501ba005200fc0c9008604f4007808f0d6a032200ac01f01920054016401f8006191a00ac685058e005c03981b30542036c30b82c7002e01cc0d982a101b6027c0238628800b007c0b94003802a000c1398636800704d400a8005029e007c0a880030cc9001616380730062027c00283310d0a186c0ef80c0800b01cc0188015058e027c31d80050181007e00f801b0399007e0648027004a007c05380e700e6005c02280330056) (ReplayFast.packedGroup 0 0xd8105039a000401c800d0052000c0648159002200140b6807e800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11529 : (runProg 5 (evenMask 217) (s11529,get4 s11529 0) p11529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h34 h50 h66 h75 h77 h85 h89 h98 h116 h117
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s11529 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1578 32),Z3505,(R (R (R Z7383 u75 75) u116 116) u118 118)⟩,⟨Z320,(R u112 Z2073 112),Z4774,(R (R (R Z7756 u34 34) u98 98) u116 116)⟩,⟨Z715,(R u112 Z2430 112),Z5368,Z715⟩,⟨(R u32 Z1218 32),(R Z3104 u116 116),(R (R Z6961 u34 34) u98 98),(R u32 Z1218 32)⟩⟩,⟨⟨Z88,(R u96 Z1645 96),Z3663,(R (R (R Z7450 u34 34) u77 77) u98 98)⟩,⟨(R u1 Z408 1),Z2205,Z5064,(R u1 Z408 1)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2478 112),Z5744,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1350,Z3236,(R (R Z7076 u77 77) u116 116),Z1350⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1817 u97 97) u115 115),Z3762,(R (R Z7563 u119 119) u125 125)⟩,⟨(R Z506 u66 66),(R u112 Z2273 112),Z5147,(R Z506 u66 66)⟩,⟨Z970,Z2749,(R Z6732 u75 75),Z970⟩,⟨(R (R Z1412 u75 75) u89 89),Z3323,(R (R Z7191 u77 77) u89 89),(R (R Z1412 u75 75) u89 89)⟩⟩,⟨⟨(R u1 Z207 1),Z1977,Z3863,(R (R (R Z7706 u89 89) u101 101) u116 116)⟩,⟨(R Z612 u75 75),(R u48 Z2352 48),Z5261,(R Z612 u75 75)⟩,⟨(R Z1041 u116 116),(R (R Z2997 u114 114) u121 121),(R (R (R Z6843 u34 34) u98 98) u118 118),(R Z1041 u116 116)⟩,⟨(R (R (R Z1515 u77 77) u89 89) u125 125),Z3397,(R (R (R Z7310 u34 34) u75 75) u98 98),(R (R (R Z1515 u77 77) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u96 Z1599 96),Z3559,(R (R (R Z7401 u34 34) u77 77) u98 98)⟩,⟨Z352,(R (R Z2109 u33 33) u57 57),Z4854,(R (R (R Z7760 u34 34) u98 98) u118 118)⟩,⟨Z735,(R u112 Z2434 112),Z5395,Z735⟩,⟨(R u96 Z1238 96),(R (R Z3131 u53 53) u57 57),(R (R (R Z6996 u34 34) u98 98) u118 118),(R u96 Z1238 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1652 96),Z3670,(R (R (R Z7475 u77 77) u116 116) u119 119)⟩,⟨(R u1 Z420 1),Z2223,Z5069,(R u1 Z420 1)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2485 112),(R (R Z6290 u75 75) u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1355 u89 89),(R u48 (R u32 Z3274 32) 48),(R (R (R Z7118 u34 34) u89 89) u98 98),(R Z1355 u89 89)⟩⟩,⟨⟨Z159,Z1853,Z3821,(R (R (R Z7592 u34 34) u98 98) u118 118)⟩,⟨Z524,(R u112 Z2281 112),Z5185,Z524⟩,⟨(R (R Z986 u81 81) u115 115),Z2841,(R (R (R Z6769 u34 34) u75 75) u98 98),(R (R Z986 u81 81) u115 115)⟩,⟨(R u32 Z1430 32),Z3327,(R (R Z7242 u89 89) u116 116),(R u32 Z1430 32)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z1996,Z3874,(R (R (R Z7737 u34 34) u98 98) u119 119)⟩,⟨Z622,(R u112 Z2375 112),Z5265,Z622⟩,⟨(R u85 Z1122 85),Z3032,(R Z6863 u116 116),(R u85 Z1122 85)⟩,⟨(R u32 Z1532 32),Z3428,(R (R Z7327 u75 75) u118 118),(R u32 Z1532 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1603 96),Z3614,(R (R Z7419 u77 77) u119 119)⟩,⟨Z379,(R (R Z2135 u97 97) u121 121),Z4916,(R (R Z7766 u34 34) u98 98)⟩,⟨Z739,(R u48 Z2466 48),Z5603,Z739⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z3206 u118 118) u125 125),(R (R Z7010 u101 101) u116 116),(R (R Z1278 u17 17) u57 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1770,Z3706,(R (R Z7518 u89 89) u119 119)⟩,⟨(R u1 Z426 1),(R Z2238 u75 75),Z5083,(R u1 Z426 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u50 (R u49 Z2526 49) 50),(R (R (R Z6551 u34 34) u98 98) u118 118),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1375,(R u112 (R u96 Z3300 96) 112),(R Z7139 u116 116),Z1375⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1894 u33 33) u53 53),Z3830,(R (R Z7606 u101 101) u116 116)⟩,⟨Z536,Z2304,Z5211,Z536⟩,⟨Z993,(R (R Z2892 u116 116) u118 118),(R (R (R Z6783 u34 34) u77 77) u98 98),Z993⟩,⟨(R u96 Z1444 96),Z3339,(R (R (R Z7256 u34 34) u98 98) u125 125),(R u96 Z1444 96)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z2027 u101 101) u119 119),Z3880,(R (R (R (R Z7743 u34 34) u98 98) u101 101) u118 118)⟩,⟨Z634,(R u112 Z2387 112),Z5272,Z634⟩,⟨Z1138,(R (R Z3049 u115 115) u121 121),(R (R Z6891 u34 34) u98 98),Z1138⟩,⟨(R u96 Z1547 96),Z3437,(R (R (R (R Z7356 u34 34) u75 75) u98 98) u116 116),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1628 32),Z3619,(R (R (R Z7446 u34 34) u77 77) u98 98)⟩,⟨Z403,Z2172,Z5007,(R (R (R Z7804 u101 101) u116 116) u119 119)⟩,⟨Z777,(R u112 Z2473 112),Z5727,Z777⟩,⟨Z1315,Z3222,(R (R (R Z7058 u34 34) u75 75) u98 98),Z1315⟩⟩,⟨⟨(R u65 Z117 65),Z1796,Z3758,(R (R (R Z7526 u34 34) u98 98) u118 118)⟩,⟨Z471,(R u48 Z2255 48),Z5143,Z471⟩,⟨(R (R Z960 u17 17) u51 51),Z2646,(R (R Z6698 u119 119) u125 125),(R (R Z960 u17 17) u51 51)⟩,⟨Z1404,Z3319,(R (R Z7173 u75 75) u77 77),Z1404⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1971 u98 98) u101 101) u118 118),Z3855,(R (R (R (R Z7693 u34 34) u89 89) u98 98) u119 119)⟩,⟨Z573,Z2314,Z5242,Z573⟩,⟨Z1016,Z2985,(R (R (R Z6829 u34 34) u89 89) u98 98),Z1016⟩,⟨(R u96 Z1452 96),Z3384,(R Z7285 u118 118),(R u96 Z1452 96)⟩⟩,⟨⟨Z308,(R u112 Z2061 112),Z3886,(R (R (R Z7749 u34 34) u98 98) u118 118)⟩,⟨Z678,(R u48 Z2407 48),Z5304,Z678⟩,⟨Z1180,Z3081,(R (R Z6926 u75 75) u116 116),Z1180⟩,⟨(R u96 Z1560 96),Z3460,(R (R (R Z7360 u34 34) u75 75) u98 98),(R u96 Z1560 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z1579 32),Z3510,(R (R (R Z7384 u75 75) u116 116) u119 119)⟩,⟨Z323,(R u112 Z2074 112),Z4779,(R (R (R Z7757 u34 34) u98 98) u116 116)⟩,⟨(R Z720 u77 77),(R u112 Z2431 112),Z5374,(R Z720 u77 77)⟩,⟨(R u32 Z1221 32),Z3108,(R (R (R Z6982 u34 34) u89 89) u98 98),(R u32 Z1221 32)⟩⟩,⟨⟨(R u1 Z89 1),(R u96 Z1646 96),Z3665,(R (R (R Z7451 u34 34) u77 77) u98 98)⟩,⟨(R u1 Z411 1),Z2209,Z5066,(R u1 Z411 1)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2480 112),Z5745,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1351,(R (R Z3258 u119 119) u125 125),(R (R Z7078 u77 77) u119 119),Z1351⟩⟩,⟨⟨Z141,Z1818,Z3763,(R (R (R Z7578 u34 34) u89 89) u98 98)⟩,⟨(R Z509 u66 66),(R u112 Z2274 112),Z5173,(R Z509 u66 66)⟩,⟨Z979,Z2795,(R (R Z6738 u34 34) u98 98),Z979⟩,⟨(R u32 Z1419 32),Z3324,(R (R (R Z7192 u34 34) u77 77) u98 98),(R u32 Z1419 32)⟩⟩,⟨⟨(R u1 Z212 1),Z1989,Z3864,(R (R Z7712 u89 89) u116 116)⟩,⟨(R Z614 u75 75),(R u48 Z2360 48),Z5262,(R Z614 u75 75)⟩,⟨(R u117 (R u85 Z1072 85) 117),Z2999,(R (R Z6845 u34 34) u98 98),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R u32 Z1522 32),Z3417,(R (R Z7314 u75 75) u116 116),(R u32 Z1522 32)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u96 Z1600 96),Z3560,(R (R (R Z7413 u34 34) u77 77) u98 98)⟩,⟨Z353,(R (R Z2130 u97 97) u121 121),Z4860,(R (R (R Z7761 u34 34) u98 98) u118 118)⟩,⟨Z736,(R u112 Z2435 112),Z5459,Z736⟩,⟨(R u96 Z1241 96),Z3175,(R (R Z6998 u34 34) u98 98),(R u96 Z1241 96)⟩⟩,⟨⟨(R u1 Z99 1),(R u96 Z1653 96),Z3699,(R (R Z7477 u77 77) u116 116)⟩,⟨(R u1 Z421 1),Z2227,Z5070,(R u1 Z421 1)⟩,⟨Z883,(R u112 Z2487 112),(R (R (R Z6310 u34 34) u77 77) u98 98),Z883⟩,⟨Z1359,(R u48 (R u32 Z3280 32) 48),(R (R Z7120 u89 89) u101 101),Z1359⟩⟩,⟨⟨Z161,(R (R Z1867 u98 98) u116 116),Z3823,(R (R (R Z7593 u34 34) u98 98) u119 119)⟩,⟨Z525,(R u112 Z2285 112),Z5186,Z525⟩,⟨(R (R Z988 u81 81) u115 115),Z2866,(R (R Z6771 u75 75) u101 101),(R (R Z988 u81 81) u115 115)⟩,⟨(R u32 Z1431 32),Z3333,(R (R (R Z7251 u34 34) u98 98) u116 116),(R u32 Z1431 32)⟩⟩,⟨⟨Z247,Z2021,Z3875,(R (R Z7738 u34 34) u98 98)⟩,⟨Z626,(R u112 Z2377 112),Z5266,Z626⟩,⟨(R u85 Z1126 85),Z3035,(R (R Z6869 u116 116) u118 118),(R u85 Z1126 85)⟩,⟨(R u32 Z1533 32),Z3430,(R (R (R (R Z7343 u34 34) u75 75) u89 89) u98 98),(R u32 Z1533 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1604 96),Z3615,(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98)⟩,⟨Z380,(R Z2162 u34 34),Z4926,(R (R (R Z7767 u34 34) u98 98) u125 125)⟩,⟨Z740,(R u48 Z2467 48),Z5658,Z740⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z3208 u118 118) u125 125),(R Z7029 u118 118),(R (R Z1279 u17 17) u57 57)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1788 u33 33) u51 51),Z3708,(R Z7520 u89 89)⟩,⟨(R u65 Z441 65),(R u48 Z2243 48),Z5097,(R u65 Z441 65)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u50 (R u49 Z2527 49) 50),(R (R (R Z6552 u34 34) u98 98) u118 118),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1376,(R u112 (R u96 Z3306 96) 112),(R (R Z7146 u101 101) u116 116),Z1376⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1896 u33 33) u53 53),Z3831,(R (R (R Z7690 u34 34) u89 89) u98 98)⟩,⟨Z538,Z2310,Z5217,Z538⟩,⟨Z999,Z2946,(R (R Z6787 u77 77) u116 116),Z999⟩,⟨(R u96 Z1446 96),Z3352,(R (R Z7279 u116 116) u119 119),(R u96 Z1446 96)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z2029 u101 101) u119 119),Z3881,(R (R (R Z7745 u34 34) u98 98) u101 101)⟩,⟨Z644,(R u112 Z2389 112),Z5293,Z644⟩,⟨(R Z1147 u118 118),(R (R Z3051 u115 115) u121 121),(R Z6896 u118 118),(R Z1147 u118 118)⟩,⟨(R u96 Z1556 96),Z3446,(R (R (R (R Z7357 u34 34) u75 75) u98 98) u118 118),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u32 Z1642 32),Z3620,(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116)⟩,⟨Z404,(R Z2188 u98 98),Z5058,Z404⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2474 112),Z5733,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1316,Z3233,(R Z7059 u75 75),Z1316⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1812 u97 97) u115 115),Z3759,(R (R (R Z7530 u34 34) u98 98) u125 125)⟩,⟨Z472,(R u48 Z2260 48),Z5144,Z472⟩,⟨(R (R Z962 u17 17) u51 51),Z2647,(R (R Z6721 u34 34) u98 98),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1407 u75 75) u89 89),Z3320,(R (R Z7177 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z1973 u98 98) u101 101) u118 118),Z3856,(R (R (R Z7694 u34 34) u89 89) u98 98)⟩,⟨Z588,Z2315,Z5247,Z588⟩,⟨Z1017,Z2988,(R (R Z6839 u34 34) u98 98),Z1017⟩,⟨(R u96 Z1457 96),Z3385,(R (R (R Z7296 u75 75) u77 77) u89 89),(R u96 Z1457 96)⟩⟩,⟨⟨Z309,(R u112 Z2064 112),Z4751,(R (R (R Z7753 u34 34) u98 98) u125 125)⟩,⟨Z679,(R u48 Z2411 48),Z5305,Z679⟩,⟨(R u85 Z1185 85),Z3082,(R (R Z6927 u75 75) u118 118),(R u85 Z1185 85)⟩,⟨(R u32 Z1573 32),Z3500,(R (R (R (R Z7361 u34 34) u75 75) u98 98) u125 125),(R u32 Z1573 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1580 32),Z3512,(R (R Z7385 u75 75) u116 116)⟩,⟨Z326,Z2079,Z4791,(R (R (R (R Z7758 u34 34) u98 98) u116 116) u125 125)⟩,⟨(R Z721 u77 77),(R u112 Z2432 112),Z5382,(R Z721 u77 77)⟩,⟨(R u96 Z1229 96),Z3109,(R (R (R Z6993 u34 34) u98 98) u101 101),(R u96 Z1229 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1649 96),Z3666,(R (R (R (R Z7452 u34 34) u77 77) u98 98) u125 125)⟩,⟨(R u1 Z414 1),Z2212,Z5067,(R u1 Z414 1)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2481 112),Z5746,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1353,(R Z3260 u125 125),(R (R Z7085 u34 34) u98 98),Z1353⟩⟩,⟨⟨Z156,Z1824,Z3764,(R (R Z7580 u89 89) u101 101)⟩,⟨(R Z510 u66 66),(R u112 Z2279 112),Z5183,(R Z510 u66 66)⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z2808 u51 51) u53 53),Z6739,(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1425 32),Z3325,(R (R Z7217 u34 34) u98 98),(R u32 Z1425 32)⟩⟩,⟨⟨(R u65 Z221 65),Z1990,Z3868,(R (R (R Z7735 u34 34) u98 98) u116 116)⟩,⟨(R Z616 u75 75),(R u48 Z2361 48),Z5263,(R Z616 u75 75)⟩,⟨(R u117 (R u85 Z1077 85) 117),(R (R Z3025 u51 51) u57 57),(R (R Z6846 u34 34) u98 98),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u32 Z1523 32),Z3424,(R (R (R Z7322 u34 34) u75 75) u98 98),(R u32 Z1523 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u96 Z1601 96),Z3561,(R (R Z7415 u77 77) u101 101)⟩,⟨Z377,(R (R Z2133 u97 97) u121 121),Z4904,(R (R (R (R Z7762 u34 34) u98 98) u118 118) u125 125)⟩,⟨Z737,(R u48 Z2457 48),Z5537,Z737⟩,⟨(R u96 Z1244 96),Z3181,(R (R Z6999 u34 34) u98 98),(R u96 Z1244 96)⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1655 96),Z3703,(R (R Z7491 u34 34) u98 98)⟩,⟨(R u1 Z423 1),Z2229,Z5071,(R u1 Z423 1)⟩,⟨Z920,(R u50 (R u49 Z2523 49) 50),(R (R (R Z6548 u34 34) u98 98) u116 116),Z920⟩,⟨Z1360,(R u48 (R u32 Z3283 32) 48),(R (R (R Z7131 u34 34) u98 98) u116 116),Z1360⟩⟩,⟨⟨Z165,(R (R Z1868 u98 98) u116 116),Z3824,(R (R Z7595 u34 34) u98 98)⟩,⟨Z529,(R u112 Z2286 112),Z5203,Z529⟩,⟨Z989,(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R Z6773 u75 75) u116 116),Z989⟩,⟨(R u32 Z1432 32),Z3335,(R (R (R Z7252 u34 34) u98 98) u118 118),(R u32 Z1432 32)⟩⟩,⟨⟨Z261,(R (R Z2024 u101 101) u119 119),Z3878,(R (R (R Z7741 u34 34) u98 98) u101 101)⟩,⟨Z628,(R u112 Z2378 112),Z5267,Z628⟩,⟨(R u85 Z1127 85),(R (R Z3046 u115 115) u121 121),(R (R Z6870 u116 116) u119 119),(R u85 Z1127 85)⟩,⟨(R u32 Z1535 32),Z3434,(R (R (R Z7347 u75 75) u89 89) u116 116),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1605 96),Z3616,(R (R (R Z7438 u77 77) u89 89) u116 116)⟩,⟨Z382,Z2165,Z4932,(R (R Z7770 u101 101) u116 116)⟩,⟨Z749,(R u48 Z2471 48),Z5704,Z749⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z3210 u118 118),(R (R Z7043 u34 34) u98 98),(R (R Z1280 u17 17) u57 57)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1789 u33 33) u51 51),Z3719,(R (R Z7521 u89 89) u125 125)⟩,⟨(R (R (R Z455 u75 75) u77 77) u89 89),(R u48 Z2247 48),Z5122,(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨Z936,(R u50 (R u49 Z2529 49) 50),(R (R Z6670 u116 116) u125 125),Z936⟩,⟨Z1380,(R u112 (R u96 Z3309 96) 112),(R (R Z7158 u116 116) u118 118),Z1380⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1897 u33 33) u53 53),Z3852,(R (R (R (R Z7691 u34 34) u89 89) u98 98) u116 116)⟩,⟨Z565,Z2312,Z5225,Z565⟩,⟨Z1005,Z2959,(R (R Z6796 u34 34) u98 98),Z1005⟩,⟨(R u96 Z1450 96),Z3355,(R Z7281 u116 116),(R u96 Z1450 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u48 Z2041 48),Z3882,(R (R (R (R Z7747 u34 34) u98 98) u101 101) u125 125)⟩,⟨Z676,(R u48 Z2402 48),Z5298,Z676⟩,⟨Z1166,Z3075,(R (R Z6907 u34 34) u98 98),Z1166⟩,⟨(R u96 Z1557 96),Z3447,(R (R (R (R Z7358 u34 34) u75 75) u98 98) u119 119),(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1643 96),Z3644,(R (R (R (R Z7448 u34 34) u77 77) u98 98) u118 118)⟩,⟨Z405,Z2189,Z5060,Z405⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2476 112),Z5738,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1347,Z3234,(R (R Z7071 u77 77) u89 89),Z1347⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1814 u97 97) u115 115),Z3760,(R (R Z7552 u116 116) u118 118)⟩,⟨Z480,(R u48 Z2261 48),Z5145,Z480⟩,⟨Z967,(R u50 Z2746 50),(R Z6725 u116 116),Z967⟩,⟨(R (R Z1409 u75 75) u89 89),Z3321,(R (R (R Z7178 u34 34) u75 75) u98 98),(R (R Z1409 u75 75) u89 89)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z1975 u98 98) u101 101) u118 118),Z3860,(R (R (R Z7695 u34 34) u89 89) u98 98)⟩,⟨Z590,(R (R (R Z2345 u77 77) u101 101) u125 125),Z5253,Z590⟩,⟨Z1018,(R (R Z2994 u114 114) u121 121),(R (R (R Z6840 u34 34) u98 98) u101 101),Z1018⟩,⟨Z1466,Z3394,(R (R (R (R Z7297 u34 34) u75 75) u77 77) u98 98),Z1466⟩⟩,⟨⟨Z310,(R u112 Z2065 112),Z4763,(R (R (R (R Z7754 u34 34) u98 98) u116 116) u118 118)⟩,⟨Z680,(R u112 Z2428 112),Z5306,Z680⟩,⟨(R u85 Z1186 85),Z3101,(R (R (R Z6936 u34 34) u77 77) u98 98),(R u85 Z1186 85)⟩,⟨(R u32 Z1575 32),Z3501,(R (R (R Z7371 u75 75) u101 101) u116 116),(R u32 Z1575 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1582 32),Z3555,(R (R (R Z7387 u75 75) u116 116) u125 125)⟩,⟨Z347,Z2083,Z4816,(R (R (R (R Z7759 u34 34) u98 98) u118 118) u119 119)⟩,⟨Z724,(R u112 Z2433 112),Z5393,Z724⟩,⟨(R u96 Z1232 96),Z3121,(R (R (R Z6995 u34 34) u98 98) u116 116),(R u96 Z1232 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1650 96),Z3668,(R (R (R Z7462 u77 77) u101 101) u116 116)⟩,⟨(R u1 Z417 1),Z2218,Z5068,(R u1 Z417 1)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2483 112),(R Z5951 u125 125),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1354 u89 89),(R (R Z3261 u119 119) u125 125),(R (R Z7097 u34 34) u98 98),(R Z1354 u89 89)⟩⟩,⟨⟨Z158,Z1828,Z3820,(R (R (R Z7591 u34 34) u98 98) u116 116)⟩,⟨Z518,(R u112 Z2280 112),Z5184,Z518⟩,⟨(R (R Z985 u81 81) u115 115),(R (R Z2813 u51 51) u53 53),(R (R Z6754 u34 34) u98 98),(R (R Z985 u81 81) u115 115)⟩,⟨(R u32 Z1426 32),Z3326,(R (R (R Z7238 u34 34) u89 89) u98 98),(R u32 Z1426 32)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z1993,Z3870,(R (R (R Z7736 u34 34) u98 98) u118 118)⟩,⟨Z621,(R u48 Z2364 48),Z5264,Z621⟩,⟨(R u85 (R Z1089 u81 81) 85),Z3031,(R (R (R Z6847 u34 34) u98 98) u125 125),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u32 Z1531 32),Z3427,(R (R Z7326 u75 75) u116 116),(R u32 Z1531 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1602 96),Z3613,(R (R Z7417 u77 77) u116 116)⟩,⟨Z378,(R (R Z2134 u97 97) u121 121),Z4910,(R (R (R Z7764 u34 34) u98 98) u119 119)⟩,⟨Z738,(R u48 Z2461 48),Z5543,Z738⟩,⟨Z1255,Z3182,(R (R (R Z7000 u34 34) u98 98) u125 125),Z1255⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1658 96),Z3704,(R (R (R Z7512 u34 34) u89 89) u98 98)⟩,⟨(R u1 Z424 1),Z2232,Z5072,(R u1 Z424 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u50 (R u49 Z2524 49) 50),(R (R (R Z6549 u34 34) u98 98) u118 118),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1374,(R u48 (R u32 Z3284 32) 48),(R (R (R Z7132 u34 34) u98 98) u118 118),Z1374⟩⟩,⟨⟨Z173,(R (R Z1870 u98 98) u116 116),Z3825,(R (R (R Z7596 u34 34) u98 98) u125 125)⟩,⟨Z534,Z2295,Z5206,Z534⟩,⟨Z992,(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R Z6774 u75 75) u118 118),Z992⟩,⟨(R u96 Z1440 96),Z3337,(R (R Z7255 u34 34) u98 98),(R u96 Z1440 96)⟩⟩,⟨⟨Z262,(R (R Z2026 u101 101) u119 119),Z3879,(R (R (R (R Z7742 u34 34) u98 98) u101 101) u116 116)⟩,⟨Z632,(R u112 Z2386 112),Z5269,Z632⟩,⟨Z1133,(R (R Z3047 u115 115) u121 121),(R (R Z6873 u116 116) u125 125),Z1133⟩,⟨(R u96 Z1546 96),Z3436,(R (R (R Z7355 u34 34) u75 75) u98 98),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1607 96),Z3618,(R (R (R (R Z7445 u34 34) u77 77) u98 98) u101 101)⟩,⟨Z400,Z2168,Z4944,(R (R Z7783 u116 116) u119 119)⟩,⟨(R (R Z772 u75 75) u77 77),(R u112 Z2472 112),Z5712,(R (R Z772 u75 75) u77 77)⟩,⟨Z1307,Z3211,(R (R Z7057 u75 75) u89 89),Z1307⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1791 u33 33) u51 51),Z3756,(R (R (R Z7525 u34 34) u98 98) u116 116)⟩,⟨Z459,(R u48 Z2249 48),Z5133,Z459⟩,⟨(R (R Z959 u17 17) u51 51),(R u50 Z2639 50),(R (R Z6686 u118 118) u125 125),(R (R Z959 u17 17) u51 51)⟩,⟨Z1395,(R u112 (R u96 Z3310 96) 112),(R (R Z7159 u116 116) u119 119),Z1395⟩⟩,⟨⟨Z194,Z1934,Z3854,(R (R (R (R Z7692 u34 34) u89 89) u98 98) u118 118)⟩,⟨Z567,Z2313,Z5236,Z567⟩,⟨Z1015,Z2984,(R (R Z6808 u34 34) u98 98),Z1015⟩,⟨(R u96 Z1451 96),Z3357,(R (R Z7283 u118 118) u119 119),(R u96 Z1451 96)⟩⟩,⟨⟨Z300,(R u48 Z2050 48),Z3885,(R (R (R Z7748 u34 34) u98 98) u116 116)⟩,⟨Z677,(R u48 Z2404 48),Z5303,Z677⟩,⟨Z1167,Z3078,(R (R (R Z6922 u34 34) u75 75) u98 98),Z1167⟩,⟨(R u96 Z1559 96),Z3452,(R (R (R Z7359 u34 34) u75 75) u98 98),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1644 96),Z3651,(R (R (R (R Z7449 u34 34) u77 77) u98 98) u119 119)⟩,⟨Z406,Z2204,Z5062,Z406⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2477 112),Z5743,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1348,Z3235,(R (R (R Z7072 u34 34) u77 77) u98 98),Z1348⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1815 u97 97) u115 115),Z3761,(R Z7562 u119 119)⟩,⟨Z504,(R u112 Z2269 112),Z5146,Z504⟩,⟨Z968,Z2748,(R Z6726 u118 118),Z968⟩,⟨(R (R Z1410 u75 75) u89 89),Z3322,(R (R Z7182 u75 75) u116 116),(R (R Z1410 u75 75) u89 89)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1976 u98 98) u118 118),Z3861,(R (R (R (R Z7696 u34 34) u89 89) u98 98) u125 125)⟩,⟨Z591,(R u48 Z2351 48),Z5259,Z591⟩,⟨(R Z1040 u116 116),(R (R Z2996 u114 114) u121 121),(R (R (R Z6842 u34 34) u98 98) u116 116),(R Z1040 u116 116)⟩,⟨Z1485,Z3395,(R (R (R Z7301 u75 75) u77 77) u116 116),Z1485⟩⟩,⟨⟨Z315,(R u112 Z2071 112),Z4773,(R (R (R (R Z7755 u34 34) u98 98) u116 116) u119 119)⟩,⟨Z697,(R u112 Z2429 112),Z5338,Z697⟩,⟨Z1191,(R Z3103 u116 116),(R (R Z6940 u77 77) u116 116),Z1191⟩,⟨(R u32 Z1576 32),Z3503,(R (R Z7377 u75 75) u116 116),(R u32 Z1576 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11529 ok11529)
