import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32730 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3359063) (lf 7453286321284087955464) (lf 1155209)) (node (lf 97318524510351) (lf 810733698323562524) (lf 9224317884044176670758) (lf 97318524510351)) (node (lf 5235114059) (lf 9371756731943835041836) (lf 5235114059) (lf 5235114059)) (node (lf 1712289) (lf 725160913262510092) (lf 1712289) (lf 1712289))) (node (node (lf 44531361882121) (lf 7526974222785304559632) (lf 135249326424076) (lf 44531361882121)) (node (lf 134702322458773) (lf 8855274910680699322396) (lf 15839412306) (lf 134702322458773)) (node (lf 5436416017) (lf 7822338317239982850094) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 141303619944468) (lf 16577896691) (lf 16577896691))) (node (node (lf 50031738724379) (lf 9298059812248247402512) (lf 1098989369685524500) (lf 50031738724379)) (node (lf 67623924949035) (lf 900819985864507422) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061571222) (lf 7896107283534492270646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69277555056698) (lf 137449960325153) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 127005338443943) (lf 7527055291976643887128) (lf 111061009776666) (lf 127005338443943)) (node (lf 516145) (lf 7822230227550390878248) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 7896161338824648720460) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 1126010966175072330) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 3441009) (lf 1108019657879502856) (lf 13490069641)) (node (lf 3288719377) (lf 7527028272577902870556) (lf 115460130095146) (lf 3288719377)) (node (lf 5436448781) (lf 9297996777246626889772) (lf 5436448781) (lf 5436448781)) (node (lf 2056427) (lf 10805673996) (lf 2056427) (lf 2056427))) (node (node (lf 46731190542357) (lf 6346436645261274316816) (lf 9076689875064563744782) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9371864809538799108124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6040502355) (lf 7896026217641687826484) (lf 6040502355) (lf 6040502355)) (node (lf 136905641074869) (lf 141303619960854) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025421) (lf 702645106767003672) (lf 134151425671190) (lf 33537051025421)) (node (lf 138001260044443) (lf 954873077803057182) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384969) (lf 9298122883533751631926) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 1107976778603741222) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 92919941079177) (lf 7527091320773662916632) (lf 1125991177314582566) (lf 92919941079177)) (node (lf 2105535) (lf 7600959370658021179432) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 9371927887421373104206) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 2105588) (lf 3473693) (lf 3473693)))) (node (node (node (lf 41784394874893) (lf 3473789) (lf 6272586616372495335436) (lf 41784394874893)) (node (lf 16174686377) (lf 9371720694350722990108) (lf 115460666966066) (lf 16174686377)) (node (lf 52232104534087) (lf 7896134299634698403884) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135037413930401964) (lf 801729253887852558) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295670933) (lf 7600833256674315042832) (lf 84672327663636) (lf 14295670933)) (node (lf 9076653869361651925142) (lf 9150566931048665137180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 9298059832039456702516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672231) (lf 945844442769276954) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8117414157133615890572) (lf 810731499300306968) (lf 9076689879462610255894) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 1080981565829988382) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 9371864826031473524794) (lf 67626341195803) (lf 67626341195803)) (node (lf 139104664527037) (lf 909824992068845618) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128655344107691) (lf 7896107267041817853976) (lf 1126008769500627014) (lf 128655344107691)) (node (lf 5637767240) (lf 9298086847040151207976) (lf 5637767240) (lf 5637767240)) (node (lf 17114587355) (lf 9372026971011221946454) (lf 17114587355) (lf 17114587355)) (node (lf 3359023) (lf 76974940848136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43433863667727) (lf 6862873421732043227152) (lf 7453250294686092181516) (lf 43433863667727)) (node (lf 33538661834773) (lf 9297969746852769595420) (lf 9076743949046417866822) (lf 33538661834773)) (node (lf 122609439694991) (lf 7379508373079091216430) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114456239) (lf 1157516373631746068) (lf 17114456239) (lf 17114456239))) (node (node (lf 1253401) (lf 8043591143241168617488) (lf 9224137730163476873236) (lf 1253401)) (node (lf 16711622839) (lf 927836086473162782) (lf 16711622839) (lf 16711622839)) (node (lf 103366625961301253300994070) (lf 9371900851529957670964) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372058511608756486326) (lf 97867542044722) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270353) (lf 7379454317788934766616) (lf 1125990077131866138) (lf 270353)) (node (lf 8523341883) (lf 7822194198753371848744) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 7822338331533634011208) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114816735) (lf 134153706717217) (lf 17114816735) (lf 17114816735))) (node (node (lf 130304007577765) (lf 7896161310237346398232) (lf 135255769251958) (lf 130304007577765)) (node (lf 5436416071) (lf 7379481350381815316524) (lf 5436416071) (lf 5436416071)) (node (lf 729121) (lf 725162012505718792) (lf 729121) (lf 729121)) (node (lf 3424585) (lf 82472499068936) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1351821) (lf 3391835) (lf 108860778528776) (lf 1351821)) (node (lf 11879702671) (lf 927827290380025884) (lf 137450094542886) (lf 11879702671)) (node (lf 129207314784459) (lf 7600878308063751618604) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990891) (lf 1157509776025010188) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849055752) (lf 8043483056850111528976) (lf 1126034056657453068) (lf 82209907429036952849055752)) (node (lf 9002857885867424645268) (lf 7527172387765978988572) (lf 1999084) (lf 9002857885867424645268)) (node (lf 16174948559) (lf 7896161322331974303790) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 1125981279361122324) (lf 16846348531) (lf 16846348531))) (node (node (lf 49481915793435) (lf 9371864802941729341456) (lf 9224317874148572020756) (lf 49481915793435)) (node (lf 103916399648923) (lf 981884780365135902) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 7822338321638029361206) (lf 1777753) (lf 1777753)) (node (lf 140204713140459) (lf 1157518573862993958) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1035927981531660455) (lf 8043564126041450856472) (lf 135250265948186) (lf 1035927981531660455)) (node (lf 499745) (lf 6863008542915004121128) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 8043744298613848326220) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 17248698450) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110511187435657) (lf 3539313) (lf 9224011624975863758860) (lf 110511187435657)) (node (lf 7583703085) (lf 8043537106642709839900) (lf 16375955498) (lf 7583703085)) (node (lf 130306960629963) (lf 7822320301741961707564) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846250155) (lf 141303083008012) (lf 16846250155) (lf 16846250155))) (node (node (lf 46181367611413) (lf 7527028265980833103888) (lf 9224281842053018107918) (lf 46181367611413)) (node (lf 101717107859607) (lf 9298086840443081441308) (lf 101717107859607) (lf 101717107859607)) (node (lf 133055269994707) (lf 7527109350565335220276) (lf 133055269994707) (lf 133055269994707)) (node (lf 1117027414004367540) (lf 90170288513050) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 85837127537679366701088780) (lf 6715317487938654404632) (lf 7453250300183650320406) (lf 85837127537679366701088780)) (node (lf 9224227824150619963546) (lf 1135017065582231582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 9298239977124063477814) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 891806195512819754) (lf 2072701) (lf 2072701))) (node (node (lf 1400875) (lf 8043600154838469885976) (lf 11409850410) (lf 1400875)) (node (lf 2105533) (lf 8855337967672552390696) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 8043744303011894837332) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 17249026170) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 9224065668171392303116) (lf 95118293082253)) (node (lf 32439284441139) (lf 7600842270470639566876) (lf 135251876560946) (lf 32439284441139)) (node (lf 12322848423588720623630) (lf 8043735273822407524396) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734823) (lf 10805690382) (lf 17114734823) (lf 17114734823))) (node (node (lf 47830836387863) (lf 8855211853688846254096) (lf 9224065672569438814228) (lf 47830836387863)) (node (lf 3825655849) (lf 9372026939125384740892) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 129753177866266) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 34636696870927) (lf 927825091356770328) (lf 115458787917846) (lf 34636696870927)) (node (lf 12685107357) (lf 1117012562409111582) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 9298113878533520130106) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131196) (lf 129754318774322) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33538124898317) (lf 9371846792941266337816) (lf 134153975922762) (lf 33538124898317)) (node (lf 5771952199) (lf 9298113868637915480104) (lf 5771952199) (lf 5771952199)) (node (lf 1144036915530088654) (lf 9372063014101892137072) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3506485) (lf 9224002615577585745928) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11678122127) (lf 7822104113566684741648) (lf 9224173754562449391628) (lf 11678122127)) (node (lf 1387141674337476628) (lf 7527091322972686172188) (lf 137452242026566) (lf 1387141674337476628)) (node (lf 13893165199) (lf 8043591159733843034158) (lf 13893165199) (lf 13893165199)) (node (lf 1144046262452601006) (lf 891801246838079508) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 84628054252200188107210772) (lf 9371765723749927010320) (lf 1098976175545794580) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 1144008871808172062) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 9298140896832749518900) (lf 135804250415315) (lf 135804250415315)) (node (lf 1693423836756377656) (lf 115459727441953) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 99517413531813) (lf 7895963151853741735960) (lf 9224119719063502241818) (lf 99517413531813)) (node (lf 4228243487) (lf 6641611585233067819048) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 8855365006862502707272) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 945866981079924810) (lf 1056895) (lf 1056895))) (node (node (lf 130304812884109) (lf 9371900836136794882072) (lf 7305676356389798494246) (lf 130304812884109)) (node (lf 5973286921) (lf 9371729710346070769708) (lf 5973286921) (lf 5973286921)) (node (lf 1827033) (lf 765700456466169864) (lf 1827033) (lf 1827033)) (node (lf 3391821) (lf 9224065665972369047560) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 22541666230281) (lf 3408225) (lf 1062960571861254152) (lf 22541666230281)) (node (lf 11745452175) (lf 1080949679992324124) (lf 7453376411968333201450) (lf 11745452175)) (node (lf 128657491853515) (lf 9371765739143089799212) (lf 128657491853515) (lf 128657491853515)) (node (lf 1892519) (lf 765700456734605324) (lf 1892519) (lf 1892519))) (node (node (lf 114908697059465) (lf 837748699420672016) (lf 82472901722126) (lf 114908697059465)) (node (lf 34638307680295) (lf 8855337961075482624028) (lf 16779214970) (lf 34638307680295)) (node (lf 14027432081) (lf 9298122879135705120814) (lf 14027432081) (lf 14027432081)) (node (lf 16846315699) (lf 765700457405693974) (lf 16846315699) (lf 16846315699))) (node (node (lf 14631010459) (lf 8855391997673941401616) (lf 137448886583316) (lf 14631010459)) (node (lf 105015911276715) (lf 954865381221548062) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401625) (lf 9371864823832450269238) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 909818394999078950) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1384489) (lf 7379508360984463310872) (lf 1108019659087462426) (lf 1384489)) (node (lf 1056825) (lf 7896026211044618059816) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 9371927886321861476428) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 134154512121889) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155085) (lf 3449251) (lf 6567707499954620760076) (lf 1155085)) (node (lf 11879702701) (lf 6862963500321660567580) (lf 1108015262114693162) (lf 11879702701)) (node (lf 1062970472298815690) (lf 9150485875051465343020) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307900154029) (lf 1125988426924900364) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339658901) (lf 8043537100045640073232) (lf 16375726094) (lf 99516339658901)) (node (lf 100617327796375) (lf 8855392004271011168284) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820755) (lf 8043618184630142189620) (lf 6241820755) (lf 6241820755)) (node (lf 69827109511255) (lf 765700457674129434) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 103914386186389) (lf 7822122132363240767512) (lf 7453286328980669349910) (lf 103914386186389)) (node (lf 4094124085) (lf 963883575726948382) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 7822320309438543102010) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227422780) (lf 17248370730) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3892674603) (lf 7822257240352062128152) (lf 11946721330) (lf 3892674603)) (node (lf 1450145) (lf 7822338313941447966760) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 9298140914424935563348) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 137455329353850) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13758603405) (lf 3506559) (lf 1107975677682827276) (lf 13758603405)) (node (lf 102816619602099) (lf 9371729701549977747484) (lf 1108019660698075186) (lf 102816619602099)) (node (lf 114912858300559) (lf 9298122878036193493036) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734767) (lf 141303619895310) (lf 17114734767) (lf 17114734767))) (node (node (lf 47282624069655) (lf 7379481334988652527632) (lf 7305658332095684329492) (lf 47282624069655)) (node (lf 3825639449) (lf 918826688060915742) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 7822347327737772490804) (lf 52232641470535) (lf 52232641470535)) (node (lf 135805995245751) (lf 1107974029354909722) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664234464075638292494) (lf 1080947480969068568) (lf 137449020801046) (lf 86441664234464075638292494)) (node (lf 16980091061) (lf 1144052852273938462) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 9371909862027747311674) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 1125997772035538994) (lf 2089087) (lf 2089087))) (node (node (lf 97318390292645) (lf 8043699234030272217112) (lf 129756466282578) (lf 97318390292645)) (node (lf 127008023060679) (lf 9298122875837170237480) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056863) (lf 88520619204628) (lf 1056863) (lf 1056863)) (node (lf 3375425) (lf 5682263782215928414216) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13825851535) (lf 9371630615761105649680) (lf 7748542315054057996300) (lf 13825851535)) (node (lf 103915996995733) (lf 9297978754052024352796) (lf 9224480031222948347974) (lf 103915996995733)) (node (lf 5436465229) (lf 9371765740242601426990) (lf 5436465229) (lf 5436465229)) (node (lf 202318730371152) (lf 945844442366623764) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 6789122479188201341064) (lf 7822257235954015617040) (lf 108861583835156) (lf 6789122479188201341064)) (node (lf 33539064487963) (lf 1135002771930857502) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631495) (lf 7379535399074901999670) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 2105508) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98967590600869) (lf 7379472332187444281368) (lf 7305712378589747757082) (lf 98967590600869)) (node (lf 12819325103) (lf 7600842277067709333544) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 9298113886230101524552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 129755929387082) (lf 2105599) (lf 2105599))) (node (node (lf 8707709976289488437388) (lf 9371909843336049639448) (lf 7748524314949199642662) (lf 8707709976289488437388)) (node (lf 118761216090310) (lf 7527082324569524437036) (lf 118761216090310) (lf 118761216090310)) (node (lf 1810649) (lf 945844441561317384) (lf 1810649) (lf 1810649)) (node (lf 3457359) (lf 129753379045384) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 39585103085577) (lf 3514795) (lf 15838806024) (lf 39585103085577)) (node (lf 7010555477762724118670) (lf 6346436651858344083484) (lf 9224263843047671382058) (lf 7010555477762724118670)) (node (lf 44535388921869) (lf 7822257251347178405932) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941739) (lf 945832893064945676) (lf 1941739) (lf 1941739))) (node (node (lf 7674638256168252850312) (lf 954842291477135376) (lf 93468018163726) (lf 7674638256168252850312)) (node (lf 65425170161703) (lf 7822338307344378200092) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 7379517383576880857140) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 945844442500841494) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 9371927853336512643088) (lf 747687708163620886) (lf 1286173)) (node (lf 138001528610971) (lf 1116994970222805022) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 7896161326730020814902) (lf 8120901705) (lf 8120901705)) (node (lf 138005018534075) (lf 11141128230) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10920724719606218145800) (lf 8043591147639215128600) (lf 945847192219435046) (lf 10920724719606218145800)) (node (lf 1564861) (lf 7600896320263237877800) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 8043735292514105196622) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 1126015366369067090) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 9224038646573628030988) (lf 42334217805837)) (node (lf 11879686313) (lf 7822194192156302082076) (lf 9224263847445717893170) (lf 11879686313)) (node (lf 1062970472097464460) (lf 7896125292435443646508) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 1157509776159227918) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136316053) (lf 6641602564839673528336) (lf 7305586274501646270484) (lf 117110136316053)) (node (lf 135802505322663) (lf 8855401011470265925660) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 7600959377255090946100) (lf 134705007206611) (lf 134705007206611)) (node (lf 69277219209270) (lf 891801247240732698) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 6936696433977169445004) (lf 9371648634557661675544) (lf 7453376400973216923670) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 981901273039798302) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278171) (lf 7822338323837052616762) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 1125993376136511530) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 129205167055019) (lf 9371783742546483036184) (lf 945864784405479494) (lf 129205167055019)) (node (lf 5704884297) (lf 7822347321140702724136) (lf 5704884297) (lf 5704884297)) (node (lf 6375989279) (lf 9372081013107238862932) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 5682227753418909384712) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1171471) (lf 6198790635077291409424) (lf 1062940780920094732) (lf 1171471)) (node (lf 133053390684339) (lf 7527082315773431414812) (lf 9224281872839343685702) (lf 133053390684339)) (node (lf 122609439695047) (lf 9371927868729675431980) (lf 122609439695047) (lf 122609439695047)) (node (lf 15772278959) (lf 90169885859860) (lf 15772278959) (lf 15772278959))) (node (node (lf 14362542231) (lf 7379508356586416799760) (lf 7453250299084138692628) (lf 14362542231)) (node (lf 8120639513) (lf 783720896249823262) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907527) (lf 9371873829932193398836) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968363702) (lf 91270472278054) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1318945) (lf 6346436649659320827928) (lf 1126034057328541718) (lf 1318945)) (node (lf 1564735) (lf 6862963506918730334248) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 9371927876426256826426) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893308837950) (lf 945864784204152902) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 95119232770189) (lf 7896134288639582126104) (lf 1933476) (lf 95119232770189)) (node (lf 126457663258823) (lf 9372062974519473537064) (lf 126457663258823) (lf 126457663258823)) (node (lf 1056861) (lf 1157502079175065608) (lf 1056861) (lf 1056861)) (node (lf 3506497) (lf 81372987424776) (lf 3506497) (lf 3506497)))) (node (node (node (lf 44531361898509) (lf 6420169578360718196752) (lf 115458116829196) (lf 44531361898509)) (node (lf 134702322573461) (lf 7600896313666168111132) (lf 135253487173706) (lf 134702322573461)) (node (lf 5436448841) (lf 7600959373956556062766) (lf 5436448841) (lf 5436448841)) (node (lf 16175177937) (lf 129753177817108) (lf 16175177937) (lf 16175177937))) (node (node (lf 7969822190145161560200) (lf 7600959357463881646096) (lf 9224263830953043476500) (lf 7969822190145161560200)) (node (lf 34638576050203) (lf 954862082686615582) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804116164759) (lf 8043618185729653817398) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 16375906337) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3087335463) (lf 8043555118842196099096) (lf 108861986488346) (lf 3087335463)) (node (lf 17114325167) (lf 6715425583125804515368) (lf 17114325167) (lf 17114325167)) (node (lf 9224362949183415074970) (lf 9298140907827865796680) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 134153975898186) (lf 3416479) (lf 3416479))) (node (node (lf 25841409253391) (lf 9372026936926361485336) (lf 7748542329347709157414) (lf 25841409253391)) (node (lf 972891882211819656) (lf 8043591158634331406380) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777873) (lf 141303619846152) (lf 1777873) (lf 1777873)) (node (lf 3391829) (lf 7305676339897124077576) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1220745) (lf 3424599) (lf 97865662087176) (lf 1220745)) (node (lf 11879702699) (lf 819740897712521244) (lf 15839051814) (lf 11879702699)) (node (lf 6040420427) (lf 6863008545114027376684) (lf 6040420427) (lf 6040420427)) (node (lf 9445732885817342951584) (lf 1157506477490077708) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44533509398537) (lf 7600761199080276983824) (lf 137448349712396) (lf 44533509398537)) (node (lf 6936804533563976614036) (lf 9150422815860589019164) (lf 16376283218) (lf 6936804533563976614036)) (node (lf 7583965201) (lf 8043699246124900122670) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 1107974028952256532) (lf 16846332147) (lf 16846332147))) (node (node (lf 50031738740763) (lf 9371846788543219826704) (lf 9224281845351552991252) (lf 50031738740763)) (node (lf 67623924949019) (lf 918834384642424862) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076770979996205891734) (lf 8043681236124437119030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68177976049722) (lf 137449960644730) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 127005875314855) (lf 7600842268271616311320) (lf 115459056353306) (lf 127005875314855)) (node (lf 516129) (lf 7896017203845363302440) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 8043735291414593568844) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 1157562556744679498) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11342651529) (lf 3457393) (lf 1126034056389017608) (lf 11342651529)) (node (lf 7583703087) (lf 7600815248872875294748) (lf 1098993769208496170) (lf 7583703087)) (node (lf 6241755149) (lf 9371783753541599313964) (lf 6241755149) (lf 6241755149)) (node (lf 1925323) (lf 17248124940) (lf 1925323) (lf 1925323))) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 111060204470286) (lf 46732801155093)) (node (lf 101717107957927) (lf 7896134290838605381660) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953392339) (lf 9297978767246163886132) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 1107974029086474262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 51129237069837) (lf 6198808653873847435288) (lf 1107975678353915926) (lf 51129237069837)) (node (lf 7010609527555859234970) (lf 963880277192015902) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885015) (lf 9371909859828724056118) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 1125991177113255974) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828759099802173604) (lf 7600878297068635340824) (lf 801734203166572586) (lf 828759099802173604)) (node (lf 1548473) (lf 7822320299542938452008) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 9298239990318203011150) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 16510099574) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10537279629) (lf 3506557) (lf 6567734521552385032204) (lf 10537279629)) (node (lf 16174686353) (lf 6862972507520915324956) (lf 9076743938051301589042) (lf 16174686353)) (node (lf 43435743043599) (lf 8043708252224643252268) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399170220) (lf 891801246435426318) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 954862087519273109) (lf 7822194185559232315408) (lf 1062934184387100692) (lf 954862087519273109)) (node (lf 9076653869361651826838) (lf 9298140883638609985564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109332) (lf 9371846808334429126708) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204444672215) (lf 1157540563290570778) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17044242358287) (lf 837753097467183128) (lf 111060741341206) (lf 17044242358287)) (node (lf 8389107741) (lf 1135024762163740702) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 7822347331036307374138) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 945853789087875122) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128655344124075) (lf 8043681219631762702360) (lf 945866983428735050) (lf 128655344124075)) (node (lf 1630279) (lf 9371873823335123632168) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 9372081014206750490710) (lf 14967038159) (lf 14967038159)) (node (lf 3522863) (lf 1062926487000285192) (lf 3522863) (lf 3522863)))) (node (node (node (lf 42884040622095) (lf 7379382255796850196496) (lf 93467883945996) (lf 42884040622095)) (node (lf 11363464596172608782356) (lf 9371756723147742019612) (lf 15839313990) (lf 11363464596172608782356)) (node (lf 13893197967) (lf 7527082325669036064814) (lf 13893197967) (lf 13893197967)) (node (lf 1144046262452797646) (lf 765700457271476244) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 13745439023113) (lf 9371756716550672252944) (lf 7453286327881157722132) (lf 13745439023113)) (node (lf 12416622761) (lf 954857684640038942) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 8043744285419708792884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 108862657576993) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 7527028270378879615000) (lf 7453232287984164061210) (lf 1319069)) (node (lf 4228309039) (lf 7895981175048344272936) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 9298077857433082495048) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114816703) (lf 1107994370789785670) (lf 17114816703) (lf 17114816703))) (node (node (lf 130304007577741) (lf 8043735262827291246616) (lf 137454792507514) (lf 130304007577741)) (node (lf 5973286983) (lf 7527055302971760164908) (lf 5973286983) (lf 5973286983)) (node (lf 663585) (lf 725164211529007112) (lf 663585) (lf 663585)) (node (lf 3457353) (lf 1062931984558505992) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1351829) (lf 3490139) (lf 1062958372837965832) (lf 1351829)) (node (lf 96218744414351) (lf 954848888546902044) (lf 7305712387385840779306) (lf 96218744414351)) (node (lf 1053962173398221003) (lf 7822239236948668891180) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16242262246) (lf 90170759151628) (lf 16242262246) (lf 16242262246))) (node (node (lf 79724190736521) (lf 9371648630159615164432) (lf 9224479999337111142412) (lf 79724190736521)) (node (lf 1499191) (lf 7600959364060951412764) (lf 16510713974) (lf 1499191)) (node (lf 14027448465) (lf 8043735274921919152174) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 725164212468531222) (lf 16577880275) (lf 16577880275))) (node (node (lf 49481915809819) (lf 7822347307946563190800) (lf 15838904340) (lf 49481915809819)) (node (lf 138001394393267) (lf 1135007169977434142) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 7896125297933001785398) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140443) (lf 801732003941990438) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 126455515512999) (lf 9297942723055982067736) (lf 137449289236506) (lf 126455515512999)) (node (lf 1056829) (lf 7379517376979811090472) (lf 1056829) (lf 1056829)) (node (lf 6241820701) (lf 9298122895628379537484) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 129756465610785) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 5534689831825006821388) (lf 110512261177481)) (node (lf 3288670225) (lf 9297915703657241051164) (lf 135251339690026) (lf 3288670225)) (node (lf 130305886871693) (lf 7896107278036934131756) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 134151224262668) (lf 15772246187) (lf 15772246187))) (node (node (lf 46182978224149) (lf 7600815242275805528080) (lf 115458251046926) (lf 46182978224149)) (node (lf 135802102669479) (lf 9371873816738053865500) (lf 135802102669479) (lf 135802102669479)) (node (lf 133055538430163) (lf 7600896326860307644468) (lf 133055538430163) (lf 133055538430163)) (node (lf 1135041812513849524) (lf 90170759266330) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663781805736280084) (lf 6862891440528599253016) (lf 93468555034646) (lf 85837127663781805736280084)) (node (lf 9224218816401005428890) (lf 927853678659469342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 9372026953419035902006) (lf 14564368537) (lf 14564368537)) (node (lf 68727731888189) (lf 909820594022334506) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 32438747504683) (lf 9297978751853001097240) (lf 134151828439082) (lf 32438747504683)) (node (lf 1515697) (lf 9298059825442386935848) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 8855401042256591503444) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 137454792482938) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112710479126669) (lf 3408255) (lf 747687707492532236) (lf 112710479126669)) (node (lf 3624304691) (lf 7822203199355556839452) (lf 137450899849266) (lf 3624304691)) (node (lf 12322848423588720590862) (lf 9298113870836938735660) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175128783) (lf 17248141326) (lf 16175128783) (lf 16175128783))) (node (node (lf 47832447000599) (lf 9150359758868735950864) (lf 945846091634065428) (lf 47832447000599)) (node (lf 3825655833) (lf 9372062967922403770396) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 8043699249423435006004) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775308983) (lf 141303083122714) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915343) (lf 954846689523646488) (lf 15838920726) (lf 52228882915343)) (node (lf 16980091067) (lf 1135026961187029022) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961290) (lf 9371900854828492554298) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345000124) (lf 134152365285426) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351112876781576234) (lf 7600977376260437671960) (lf 1107996570014367818) (lf 1351112876781576234)) (node (lf 5772001351) (lf 9371900844932887904296) (lf 5772001351) (lf 5772001351)) (node (lf 778333) (lf 9372081028500401651824) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 7453124191697502322696) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13825605775) (lf 7895891089861657165840) (lf 108861046964236) (lf 13825605775)) (node (lf 101716973740197) (lf 7822239228152575868956) (lf 134156257902662) (lf 101716973740197)) (node (lf 14966972559) (lf 9297969756748374245422) (lf 14966972559) (lf 14966972559)) (node (lf 1144046262184165550) (lf 891794098737430548) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 84628054252200188107210760) (lf 7379535378184181071888) (lf 9076599806370551054356) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 900815587817930782) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748119) (lf 9371927873127721943092) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 115459728089170) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11611218085) (lf 9371702677753190219800) (lf 7305676349792728727578) (lf 11611218085)) (node (lf 8523341871) (lf 6715398561528040243240) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 9371873840927309676616) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 13557309514) (lf 1056893) (lf 1056893))) (node (node (lf 6936768500368374268044) (lf 8043744270026546003992) (lf 93469628776486) (lf 6936768500368374268044)) (node (lf 12101460473106039095304) (lf 6715425585324827770924) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 801729253485199368) (lf 1827025) (lf 1827025)) (node (lf 3457357) (lf 747687707224096776) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 40133852274697) (lf 3440993) (lf 1098989368880218120) (lf 40133852274697)) (node (lf 105015105872015) (lf 1116978477548159004) (lf 108863060230186) (lf 105015105872015)) (node (lf 128657491869899) (lf 7379535393577343860780) (lf 128657491869899) (lf 128657491869899)) (node (lf 16577781959) (lf 801729253753634828) (lf 16577781959) (lf 16577781959))) (node (node (lf 6493974569610265067656) (lf 900799095143383056) (lf 11007016974) (lf 6493974569610265067656)) (node (lf 30239992635415) (lf 9298059818845317169180) (lf 137455463252086) (lf 30239992635415)) (node (lf 16174948553) (lf 9298140893534214635566) (lf 16174948553) (lf 16174948553)) (node (lf 16309182643) (lf 801729254424723478) (lf 16309182643) (lf 16309182643))) (node (node (lf 119859250954395) (lf 9298113855443775946768) (lf 1108019658684809236) (lf 119859250954395)) (node (lf 105015911276699) (lf 963872580610506782) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 7822347328837284118582) (lf 5973385289) (lf 5973385289)) (node (lf 139105067163835) (lf 945847192018108454) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 26940786663433) (lf 7527082313574408159256) (lf 1126034057596977178) (lf 26940786663433)) (node (lf 401441) (lf 9371765736944066543656) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 9372062994310682837068) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 134154512769106) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 7453151215494289850380) (lf 24740957921293)) (node (lf 11879702697) (lf 7379472334386467536924) (lf 1126029660624207914) (lf 11879702697)) (node (lf 990906280989769868) (lf 9371846803936382615596) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104396091597) (lf 725160913396727822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525703317) (lf 9297915697060171284496) (lf 135249460641806) (lf 117108525703317)) (node (lf 135801968418983) (lf 9298113862040845713436) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704933397) (lf 9297996781644673400884) (lf 5704933397) (lf 5704933397)) (node (lf 66528440148023) (lf 1157518573057687578) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121506572230797) (lf 7895909108658213191704) (lf 97866601611286) (lf 121506572230797)) (node (lf 4094124077) (lf 981897974504865822) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 7896107285733515526202) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14020102025499227422780) (lf 129753781903402) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3892690987) (lf 7896044216647034552344) (lf 134152365310002) (lf 3892690987)) (node (lf 2105521) (lf 7896125290236420390952) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 9371927890719907987540) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 1126035157578367094) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13758734477) (lf 3539327) (lf 7305658327697637818380) (lf 13758734477)) (node (lf 133603213631667) (lf 6715425576528734748700) (lf 7748542346939895201862) (lf 133603213631667)) (node (lf 14027448519) (lf 9371909854331165917228) (lf 14027448519) (lf 14027448519)) (node (lf 16174932143) (lf 1125988427059118094) (lf 16174932143) (lf 16174932143))) (node (node (lf 47282624118807) (lf 7527055287578597376016) (lf 91269397528596) (lf 47282624118807)) (node (lf 8120639541) (lf 954855485616750622) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 7896134304032744914996) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 1125988427864424474) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798358) (lf 1116976278524903448) (lf 134156257509398) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 6420241649148895789096) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 8855419042361449857082) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889002893577470014) (lf 1157562555134066738) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 97318390292621) (lf 9298077831044803428376) (lf 134154512793682) (lf 97318390292621)) (node (lf 127008023109831) (lf 9371927866530652176424) (lf 127008023109831) (lf 127008023109831)) (node (lf 778273) (lf 111061479989322) (lf 778273) (lf 778273)) (node (lf 3408193) (lf 738671711876186120) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1187857) (lf 702640708720492560) (lf 111060070252556) (lf 1187857)) (node (lf 134702859460787) (lf 9371765730346996776988) (lf 115462277578826) (lf 134702859460787)) (node (lf 5436465225) (lf 7822257252446690033710) (lf 5436465225) (lf 5436465225)) (node (lf 1657395039200477232) (lf 945837294265974804) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7969714099905612644488) (lf 8043618164838932889616) (lf 1062958373643272212) (lf 7969714099905612644488)) (node (lf 33539064422427) (lf 819754091852234782) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976631447) (lf 7527109351664846848054) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315055288) (lf 15839035425) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1368103) (lf 7527046284777389129752) (lf 97866870046746) (lf 1368103)) (node (lf 17114325179) (lf 7822203205952626606120) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 9371900862525073948744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 129755929124938) (lf 2105597) (lf 2105597))) (node (node (lf 1433647) (lf 9298140881439586730008) (lf 108862791794726) (lf 1433647)) (node (lf 972891882211819656) (lf 7600869300864496861228) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810641) (lf 10805641224) (lf 1810641) (lf 1810641)) (node (lf 3490127) (lf 1107975677414391816) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 39585103151113) (lf 3539297) (lf 16375676936) (lf 39585103151113)) (node (lf 1450033) (lf 6641584557038233780252) (lf 111062083518506) (lf 1450033)) (node (lf 6241755211) (lf 7896044227642150830124) (lf 6241755211) (lf 6241755211)) (node (lf 16846266603) (lf 945844441829752844) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252833928) (lf 963849490866094096) (lf 97866064740366) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 7896125283639350624284) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033618231379) (lf 7527091336166825705524) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 10805755926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944730714125) (lf 9298239956233342550032) (lf 945846091768283158) (lf 15944730714125)) (node (lf 102816351084699) (lf 1135009369000722462) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 9298113876334496874550) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 17248337958) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1333096279248805896) (lf 9297969744653746339864) (lf 11141414950) (lf 1333096279248805896)) (node (lf 1564857) (lf 8043618178033072422952) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 8855392031758801862734) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1933473) (lf 3375389) (lf 3375389)))) (node (node (node (lf 24191134990349) (lf 3391869) (lf 82472767504396) (lf 24191134990349)) (node (lf 11879686289) (lf 7895981168451274506268) (lf 111062620389426) (lf 11879686289)) (node (lf 1062970472298815628) (lf 8043699245025388494892) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135039063399416012) (lf 90170759168014) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12147990677) (lf 6862963493724590800912) (lf 7748308132271480815636) (lf 12147990677)) (node (lf 135801968320663) (lf 9298122869240100470812) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 7822320306140008218676) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204444672243) (lf 909815645750247450) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8117288054694580748428) (lf 756688302966554648) (lf 108861718052886) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 1135023662652096542) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 7896125300132025040954) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180253) (lf 1157562554597195818) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102266259734699) (lf 7527172385566955733016) (lf 13288898630) (lf 102266259734699)) (node (lf 630857) (lf 7896134297435675148328) (lf 630857) (lf 630857)) (node (lf 8523603999) (lf 9298140915524447191126) (lf 8523603999) (lf 8523603999)) (node (lf 3440941) (lf 6272523563778688778248) (lf 3440941) (lf 3440941)))) (node (node (node (lf 25840603766799) (lf 6346364587667236257808) (lf 9224119711366920847372) (lf 25840603766799)) (node (lf 133053390700723) (lf 7822230220953321111580) (lf 115462009143366) (lf 133053390700723)) (node (lf 13893198023) (lf 9150666019036560490540) (lf 13893198023) (lf 13893198023)) (node (lf 17114652879) (lf 90170759217172) (lf 17114652879) (lf 17114652879))) (node (node (lf 117659959230615) (lf 7527082309176361648144) (lf 93468420816916) (lf 117659959230615)) (node (lf 12416639157) (lf 810742494416699422) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 7896161325630509187124) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372063017957968232630) (lf 93469494558753) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270367) (lf 6420223625954293252120) (lf 909817295017689114) (lf 270367)) (node (lf 4228341815) (lf 7379472340983537303592) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 9372026955618059157562) (lf 138003542139035) (lf 138003542139035)) (node (lf 17114816759) (lf 13288874054) (lf 17114816759) (lf 17114816759))) (node (node (lf 130303739125925) (lf 8855364980474223640600) (lf 1999012) (lf 130303739125925)) (node (lf 126458200129735) (lf 9372080988917983051816) (lf 126458200129735) (lf 126458200129735)) (node (lf 761889) (lf 725157614459142152) (lf 761889) (lf 761889)) (node (lf 3522881) (lf 9076464691784659927048) (lf 3522881) (lf 3522881)))) (node (node (node (lf 26939175854089) (lf 6641530507245635469328) (lf 9224317869750525509644) (lf 26939175854089)) (node (lf 134702591025317) (lf 7822257242551085383708) (lf 137452510462026) (lf 134702591025317)) (node (lf 7583965261) (lf 7822320302841473335342) (lf 7583965261) (lf 7583965261)) (node (lf 16175177905) (lf 141303083073556) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 7822320286348798918672) (lf 7748542319452104507412) (lf 1269787)) (node (lf 67624193450027) (lf 963869282075574302) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804116066455) (lf 9371783759039157452854) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 16375906465) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3624206375) (lf 9297933715856727310360) (lf 1098987171064889370) (lf 3624206375)) (node (lf 1144019321196298414) (lf 7379508369780556333096) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9224371956382669815962) (lf 9298239987019668127816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 134153975636042) (lf 3449251) (lf 3449251))) (node (node (lf 11142112670088899674150) (lf 9372080980121890029592) (lf 111061815083046) (lf 11142112670088899674150)) (node (lf 118761216090248) (lf 8855247897879028072492) (lf 118761216090248) (lf 118761216090248)) (node (lf 2105561) (lf 1107974028146950152) (lf 2105561) (lf 2105561)) (node (lf 3424597) (lf 7453250292487068925960) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1351817) (lf 3473751) (lf 9224173752363426136072) (lf 1351817)) (node (lf 97318524477583) (lf 837755296490438684) (lf 16375922726) (lf 97318524477583)) (node (lf 6040436811) (lf 7379517379178834346028) (lf 6040436811) (lf 6040436811)) (node (lf 1925351) (lf 1157507577001721868) (lf 1925351) (lf 1925351))) (node (node (lf 82209907429036952849072140) (lf 7822122127965194256400) (lf 1126029658610941964) (lf 82209907429036952849072140)) (node (lf 9002857885867424759972) (lf 9297996768450533867548) (lf 135254024044626) (lf 9002857885867424759972)) (node (lf 14027448525) (lf 9371864819434403758126) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 1125981278890631188) (lf 16443662547) (lf 16443662547))) (node (node (lf 31887850700827) (lf 7600977371862391160848) (lf 115458653700116) (lf 31887850700827)) (node (lf 67623924883483) (lf 927841584031383582) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798002144061472918) (lf 9298059833138968330294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69277487677498) (lf 141304022728826) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 127005875364007) (lf 7822203197156533583896) (lf 15838953498) (lf 127005875364007)) (node (lf 499769) (lf 8043591156435308150824) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 9298113888429124780108) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 14093533217) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13490135177) (lf 3482023) (lf 78074720927756) (lf 13490135177)) (node (lf 3288703017) (lf 7822176177757792567324) (lf 9224317886243199926314) (lf 3288703017)) (node (lf 12249052440094493458444) (lf 7527172396562072010796) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925291) (lf 129751767588876) (lf 1925291) (lf 1925291))) (node (node (lf 46732801187861) (lf 6641584550441164013584) (lf 1098989369282871310) (lf 46732801187861)) (node (lf 101717107957911) (lf 8043708243428550230044) (lf 101717107957911) (lf 101717107957911)) (node (lf 1089990970954121427) (lf 9371765743541136310324) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135043461982863572) (lf 1157560354231730198) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51129237020685) (lf 6346382606463792283672) (lf 91269531746326) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 981894675969933342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384921) (lf 9298140897932261146678) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 801734202965245994) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828759099802173576) (lf 7822239225953552613400) (lf 891806195714146346) (lf 828759099802173576)) (node (lf 1548465) (lf 7896107275837910876200) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 9372026966613175435342) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 17248993398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11611021453) (lf 3539325) (lf 84671790792716) (lf 11611021453)) (node (lf 8855234388183685070992) (lf 7379481341585722294300) (lf 15839150130) (lf 8855234388183685070992)) (node (lf 52232104501263) (lf 9371873825534146887724) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734827) (lf 909815644944941070) (lf 17114734827) (lf 17114734827))) (node (node (lf 1237015) (lf 7895981161854204739600) (lf 1098962981406064660) (lf 1237015)) (node (lf 1515577) (lf 9371927859933582409756) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 7600977391653600460852) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672183) (lf 10805788698) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34636696870935) (lf 900803493189894168) (lf 1098989369819742230) (lf 34636696870935)) (node (lf 12685107381) (lf 1144031961552699422) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 7896161328929044070458) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104127525053) (lf 11946696754) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1417261) (lf 8855337958876459368472) (lf 13557334090) (lf 1417261)) (node (lf 47834058006599) (lf 7896161319033439420456) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 9372026973210245202010) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 1098955284019249160) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42884040736783) (lf 7526956208386795044880) (lf 9224137725765430362124) (lf 42884040736783)) (node (lf 1387141674337476658) (lf 6863008536317934354460) (lf 16376184902) (lf 1387141674337476658)) (node (lf 14966972615) (lf 7822230230848925761582) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262452797614) (lf 1157518572655034388) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 31337759285257) (lf 7896026197850478526480) (lf 7748434233061047418900) (lf 31337759285257)) (node (lf 16711622837) (lf 981879282806915102) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 9298122882434240004148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693423836756623448) (lf 108862658322502) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 1319065) (lf 7600815246673852039192) (lf 7748380193164053757978) (lf 1319065)) (node (lf 4228309023) (lf 8043555127638289121320) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 9371864833728054919240) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099733975230) (lf 1126008769299300422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 130304812884133) (lf 8855392002071987912728) (lf 135256306122870) (lf 130304812884133)) (node (lf 4899528713) (lf 7600842279266732589100) (lf 4899528713) (lf 4899528713)) (node (lf 106390194915959185433296928) (lf 1157509775756574728) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490121) (lf 84671522357256) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 90169886736520) (lf 3539291) (lf 1098987169856929800) (lf 90169886736520)) (node (lf 11745452199) (lf 963856087935860764) (lf 7453286339975785627690) (lf 11745452199)) (node (lf 119860593524939) (lf 7896026213243641315372) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023655) (lf 141298251169804) (lf 2023655) (lf 2023655))) (node (node (lf 114908697059469) (lf 774698303697960976) (lf 81373390077966) (lf 114908697059469)) (node (lf 31339772796967) (lf 7822320292945868685340) (lf 16779149434) (lf 31339772796967)) (node (lf 14027432137) (lf 9298113871936450363438) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 1157509776696098838) (lf 16577880243) (lf 16577880243))) (node (node (lf 120409073885339) (lf 8043708236831480463376) (lf 16375775252) (lf 120409073885339)) (node (lf 103916399583387) (lf 918836583665713182) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401673) (lf 8043699250522946633782) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140411) (lf 1157522971909570598) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 126456052383911) (lf 6715425574329711493144) (lf 134156257542170) (lf 126456052383911)) (node (lf 466993) (lf 7527091329569755938856) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 9371909871923351961676) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 129756466258002) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 5682263784414951669772) (lf 110512261243017)) (node (lf 7583703081) (lf 9371702679952213475356) (lf 137450362978346) (lf 7583703081)) (node (lf 130306155323533) (lf 8043681230626878980140) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 141303619878924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46182978256917) (lf 7822176171160722800656) (lf 1098993767329447950) (lf 46182978256917)) (node (lf 105015642841255) (lf 7896161312436369653788) (lf 105015642841255) (lf 105015642841255)) (node (lf 133055538446547) (lf 7822257255745224917044) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135043461982617780) (lf 141298251284506) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85837127663781805736280076) (lf 7379400274593406222360) (lf 1062942980614471702) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 954875276826345502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 9372062982216054931510) (lf 16711885001) (lf 16711885001)) (node (lf 1711438235534573660) (lf 945849391041364010) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 31888924573739) (lf 9371765728147973521432) (lf 1107978977828323370) (lf 31888924573739)) (node (lf 1515681) (lf 9371846801737359360040) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 9298122900026426048596) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 141304023318650) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112711552868493) (lf 3441023) (lf 945846091097194508) (lf 112711552868493)) (node (lf 3892740147) (lf 7895990175650529263644) (lf 1108015262651564082) (lf 3892740147)) (node (lf 114912858300615) (lf 9371900847131911159852) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175128751) (lf 129753177767950) (lf 16175128751) (lf 16175128751))) (node (node (lf 47832447049751) (lf 9371720687753653223440) (lf 11007066132) (lf 47832447049751)) (node (lf 8120639543) (lf 9372080982320913285148) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 9298077846437966217268) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421719) (lf 134151224377370) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52231030431771) (lf 963853888912605208) (lf 16375791638) (lf 52231030431771)) (node (lf 12685058221) (lf 1144034160575987742) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 8043744288718243676218) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 1107983375673507890) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11068316686594672508940) (lf 7822338305145354944536) (lf 1126010968523882570) (lf 11068316686594672508940)) (node (lf 118211393167559) (lf 8043744278822639026216) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 9372081032898448162936) (lf 778329) (lf 778329)) (node (lf 3424567) (lf 78074452492296) (lf 3424567) (lf 3424567)))) (node (node (node (lf 113261375783055) (lf 8043465042451602014224) (lf 1098987170125365260) (lf 113261375783055)) (node (lf 134702591025331) (lf 7896026204447548293148) (lf 1126029662503256134) (lf 134702591025331)) (node (lf 8191291231262545068174) (lf 9371756733043346669614) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144042963649282222) (lf 909808493555621908) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 84628054252200188107194376) (lf 7527109330774125920272) (lf 9224173758960495902740) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 954858784151683102) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 9372026952319524274228) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 1343521) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12148088997) (lf 6420241640352802766872) (lf 93468823470106) (lf 12148088997)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855771) (lf 7896161336625625464904) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 17248632906) (lf 1056889) (lf 1056889))) (node (node (lf 8707709976289488486564) (lf 8855401009271242670104) (lf 7305712385186817523750) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 6862999537914772619308) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 891801246032773128) (lf 2105567) (lf 2105567)) (node (lf 3539277) (lf 765702105733611528) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 40134926016521) (lf 3473761) (lf 9224281838754483224584) (lf 40134926016521)) (node (lf 12819226791) (lf 1134992876326076444) (lf 1062958375119667242) (lf 12819226791)) (node (lf 1679437) (lf 7527109346167288709164) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 891801246301208588) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674566190327676371080) (lf 918813493921300496) (lf 91268994875406) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 9371846795140289593372) (lf 135256306712694) (lf 65424633258023)) (node (lf 14027399313) (lf 9298239972726016966702) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028083) (lf 891801246972297238) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119859250954395) (lf 9371900831738748370960) (lf 1126034057194323988) (lf 119859250954395)) (node (lf 138001528610995) (lf 981886979388424222) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 9298086854736732602422) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 11140382753) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 31338833174537) (lf 7822230218754297856024) (lf 765703207124287526) (lf 31338833174537)) (node (lf 1056817) (lf 7379535391378320605224) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 9372081008709192351820) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 1108000967859552338) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 81373255860236) (lf 42333143965709)) (node (lf 11879702673) (lf 7527046286976412385308) (lf 1108019660161204266) (lf 11879702673)) (node (lf 1062963875027697804) (lf 7600977387255553949740) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104396091565) (lf 725162012908371982) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147957909) (lf 9371702673355143708688) (lf 137448483930126) (lf 12147957909)) (node (lf 135801968418967) (lf 9371900838335818137628) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544200349672429731860) (lf 9371783757939645825076) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826975031351) (lf 801729254693158938) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121508719730843) (lf 8043483061248158040088) (lf 1062947378661048342) (lf 121508719730843)) (node (lf 4094124061) (lf 1135020364117164062) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 9298059835337991585850) (lf 1794139) (lf 1794139)) (node (lf 1711438235534327868) (lf 134151828414506) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 102816082665643) (lf 8043618169236979400728) (lf 1107983375874834482) (lf 102816082665643)) (node (lf 2105505) (lf 8043699242826365239336) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 9298239993616737894484) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 5239505895649074839560) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552966797) (lf 5756068777307456864272) (lf 7453232280287582666764) (lf 112711552966797)) (node (lf 1089973376620331187) (lf 6862999529118679597084) (lf 111063962566726) (lf 1089973376620331187)) (node (lf 114912858267791) (lf 8855419034664868462636) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114685647) (lf 693635715132768276) (lf 17114685647) (lf 17114685647))) (node (node (lf 118209782161559) (lf 7600842263873569800208) (lf 1062940781456965652) (lf 118209782161559)) (node (lf 3825541145) (lf 963862685005709342) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 8043708256622689763380) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805189939383) (lf 1157562553523453978) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550798350) (lf 1134990677302820888) (lf 1108015260772515862) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 6641602578033813061672) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 9150566947541339553850) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634616894) (lf 909835987185123398) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 130304007577771) (lf 9371864807339775852568) (lf 1108000968060878930) (lf 130304007577771)) (node (lf 1035945575865450695) (lf 9298239969427482083368) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 761945) (lf 137449759055994) (lf 761945) (lf 761945)) (node (lf 3440961) (lf 7305577260705321746440) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9346855575561) (lf 6198808649475800924176) (lf 1062960572129689612) (lf 9346855575561)) (node (lf 99517816152213) (lf 7379535384781250838556) (lf 15839346762) (lf 99517816152213)) (node (lf 7583965263) (lf 8043618181331607306286) (lf 7583965263) (lf 7583965263)) (node (lf 1657395039200477232) (lf 10805739540) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7969822190145161576596) (lf 9371783738148436525072) (lf 1098987170662236180) (lf 7969822190145161576596)) (node (lf 67624059232283) (lf 837768490630152222) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 7822257256844736544822) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180837560) (lf 15839035553) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 30239724216359) (lf 7822194189957278826520) (lf 1062947378929483802) (lf 30239724216359)) (node (lf 12819292335) (lf 8043564134837543878696) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 8855401035659521736776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 141303083515978) (lf 2105593) (lf 2105593))) (node (node (lf 26941189349415) (lf 9371927857734559154200) (lf 1062958374851231782) (lf 26941189349415)) (node (lf 114362699792520) (lf 7822230229749414133804) (lf 114362699792520) (lf 114362699792520)) (node (lf 2105565) (lf 9127862280) (lf 2105565) (lf 2105565)) (node (lf 3539279) (lf 91268592222216) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 10268844169) (lf 3375473) (lf 135249057988616) (lf 10268844169)) (node (lf 3288719405) (lf 6862945485923151052828) (lf 9076707904856236048426) (lf 3288719405)) (node (lf 5167996941) (lf 8043618180232095678508) (lf 5167996941) (lf 5167996941)) (node (lf 15906726091) (lf 945832896219463692) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 981863889644011536) (lf 7453376396575170412558) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 8043699236229295472668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5772050515) (lf 7600878312461798129716) (lf 5772050515) (lf 5772050515)) (node (lf 139104933028053) (lf 17248206870) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 33537051025429) (lf 9372026932528314974224) (lf 11007082518) (lf 33537051025429)) (node (lf 138001260109995) (lf 1144016568389681182) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 9371900852629469298742) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 129753513467942) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 97318121824421) (lf 9371756720948718764056) (lf 129753513492518) (lf 97318121824421)) (node (lf 1564849) (lf 9371783751342576058408) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 9371900865823608832078) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 2105580) (lf 3391773) (lf 3391773)))) (node (node (node (lf 41783321034765) (lf 3416479) (lf 1062931984826941452) (lf 41783321034765)) (node (lf 16174686381) (lf 8043555121041219354652) (lf 9076707909254282559538) (lf 16174686381)) (node (lf 1695823) (lf 9371864818334892130348) (lf 1695823) (lf 1695823)) (node (lf 1135039063399415980) (lf 747686058359308302) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14295474325) (lf 7379472327789397770256) (lf 1062931985363812372) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 9371909845535072895004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854716114) (lf 7896107282434980642868) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775538391) (lf 909811795781828634) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8117414157133615939732) (lf 774702701744472088) (lf 1062958373777489942) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 1144030862041055262) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 8043699252721969889338) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067180221) (lf 891810593559330866) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1053944579064430763) (lf 7600959361861928157208) (lf 134153707487302) (lf 1053944579064430763)) (node (lf 696393) (lf 8043708250025619996712) (lf 696393) (lf 696393)) (node (lf 14967070935) (lf 9371927891819419615318) (lf 14967070935) (lf 14967070935)) (node (lf 3457325) (lf 6567671468958578475016) (lf 3457325) (lf 3457325)))) (node (node (node (lf 43432789811215) (lf 6420151563962208682000) (lf 6567806579146423091212) (lf 43432789811215)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1062964974068580422) (lf 1482805)) (node (lf 113813078204559) (lf 9372026947921477763116) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114652847) (lf 141298251235348) (lf 17114652847) (lf 17114652847))) (node (node (lf 117659959230615) (lf 7822230214356251344912) (lf 1062942980480253972) (lf 117659959230615)) (node (lf 12416639145) (lf 837764092583575582) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 8043735278220454035508) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 93469495533610) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270365) (lf 6641584554839210524696) (lf 945846092036718618) (lf 270365)) (node (lf 4228341807) (lf 7527046293573482151976) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 9372062984415078187066) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889951) (lf 17248600134) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 130304812884139) (lf 9298086838244058185752) (lf 16510124150) (lf 130304812884139)) (node (lf 126458200178887) (lf 6641611587432091074604) (lf 126458200178887) (lf 126458200178887)) (node (lf 729169) (lf 725160912994074632) (lf 729169) (lf 729169)) (node (lf 3547567) (lf 9224038644374604775432) (lf 3547567) (lf 3547567)))) (node (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 15838838796) (lf 44531361898505)) (node (lf 134702859460773) (lf 7896044218846057807900) (lf 1108019662308687946) (lf 134702859460773)) (node (lf 5436448785) (lf 8855337970971087274030) (lf 5436448785) (lf 5436448785)) (node (lf 16174948529) (lf 134150350970900) (lf 16174948529) (lf 16174948529))) (node (node (lf 32437673631771) (lf 7896107262643771342864) (lf 111060607123476) (lf 32437673631771)) (node (lf 67624193450011) (lf 981883680853491742) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061571270) (lf 7527172402059630149686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 17248977060) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3624255527) (lf 6641611576436974796824) (lf 9076689881661633511450) (lf 3624255527)) (node (lf 516157) (lf 7527082322370501181480) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 9372026963314640552008) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 141303620386890) (lf 3482023) (lf 3482023))) (node (node (lf 11142112670088899641358) (lf 774704900767727644) (lf 9224281855247157641254) (lf 11142112670088899641358)) (node (lf 1663051) (lf 9150395803058917769260) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 1125988426656464904) (lf 1777825) (lf 1777825)) (node (lf 3490133) (lf 93467615510536) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 1220749) (lf 3359067) (lf 7453376393276635529224) (lf 1220749)) (node (lf 11879702695) (lf 918820090991067164) (lf 135251071254566) (lf 11879702695)) (node (lf 120410416455883) (lf 7527091331768779194412) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990887) (lf 725164211797442572) (lf 1990887) (lf 1990887))) (node (node (lf 82209907429036952849072136) (lf 7895909104260166680592) (lf 1108019658147938316) (lf 82209907429036952849072136)) (node (lf 9002857885867424759956) (lf 9371783744745506291740) (lf 137453047332946) (lf 9002857885867424759956)) (node (lf 14027448521) (lf 7822347324439237607470) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 1125988427461771284) (lf 16443662515) (lf 16443662515))) (node (node (lf 49480036745243) (lf 8043699229632225706000) (lf 9076743921558627172372) (lf 49480036745243)) (node (lf 103916399648939) (lf 954863182198259742) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 9371846809433940754486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140467) (lf 765703206922960934) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100067236446375) (lf 7895990173451506008088) (lf 16375824410) (lf 100067236446375)) (node (lf 499761) (lf 9371756729744811786280) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 9371900864724097204300) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 14094180434) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 1098956383799328780) (lf 92919001391241)) (node (lf 3288702993) (lf 7895963154052764991516) (lf 15839084586) (lf 3288702993)) (node (lf 130306155323595) (lf 7600959372857044434988) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250187) (lf 129753177751564) (lf 16846250187) (lf 16846250187))) (node (node (lf 28589181566997) (lf 7379454313390888255504) (lf 9076707889463073259534) (lf 28589181566997)) (node (lf 135802102669491) (lf 8855364982673246896156) (lf 135802102669491) (lf 135802102669491)) (node (lf 119861130461395) (lf 7379535397975390371892) (lf 119861130461395) (lf 119861130461395)) (node (lf 1135043461982863540) (lf 1125988427595989014) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85835946946058649289785356) (lf 6641530511643681980440) (lf 1062940781591183382) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 1080973869248479262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 9371927874227233570870) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 1157522972178006058) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 828759099802157192) (lf 7896026202248525037592) (lf 909820594223661098) (lf 828759099802157192)) (node (lf 1548449) (lf 8043681228427855724584) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 9372081009808703979598) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 16778535034) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758505101) (lf 3359103) (lf 1098962980869193740) (lf 13758505101)) (node (lf 1466419) (lf 7527055294175667142684) (lf 16376021042) (lf 1466419)) (node (lf 12322848423588720623686) (lf 7896161321232462676012) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16175161551) (lf 945844441963970574) (lf 16175161551) (lf 16175161551))) (node (node (lf 30238650343447) (lf 8043555114444149587984) (lf 9076491719979493965844) (lf 30238650343447)) (node (lf 3825655861) (lf 9298239962830412316700) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716052) (lf 7822338320538517733428) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905775440087) (lf 17248239642) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 52228882915351) (lf 918817891967811608) (lf 9076707893861119770646) (lf 52228882915351)) (node (lf 12685107373) (lf 1080983764853276702) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 8043735281518988918842) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131228) (lf 17248436274) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26941055131661) (lf 9298059816646293913624) (lf 129755929411658) (lf 26941055131661)) (node (lf 5235081287) (lf 8043735271623384268840) (lf 5235081287) (lf 5235081287)) (node (lf 17114587343) (lf 9372081016405773746266) (lf 17114587343) (lf 17114587343)) (node (lf 3424565) (lf 9076428662987640897544) (lf 3424565) (lf 3424565)))) (node (node (node (lf 113811198713999) (lf 7600743184681767469072) (lf 97865930522636) (lf 113811198713999)) (node (lf 11363464596172608782356) (lf 7379517370382741323804) (lf 135253218738246) (lf 11363464596172608782356)) (node (lf 122609439662223) (lf 7896017207143898185774) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080992568866095278) (lf 801729254290505748) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 48929945329673) (lf 9297978747454954586128) (lf 97866467393556) (lf 48929945329673)) (node (lf 12416524441) (lf 1135001672419213342) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 9371909858729212428340) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259286072) (lf 111061681578058) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319057) (lf 7822176175558769311768) (lf 91269800181786) (lf 1319057)) (node (lf 8523341879) (lf 9371720700947792756776) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356763) (lf 7822347338732888768584) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 945866983227408458) (lf 2105473) (lf 2105473))) (node (node (lf 130303739076749) (lf 9298113859841822457880) (lf 1126035157779693686) (lf 130303739076749)) (node (lf 5436416009) (lf 7822203208151649861676) (lf 5436416009) (lf 5436416009)) (node (lf 1827037) (lf 747686057956655112) (lf 1827037) (lf 1827037)) (node (lf 3539273) (lf 1098962980600758280) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1122313) (lf 3375457) (lf 111059801817096) (lf 1122313)) (node (lf 12819226795) (lf 981870486713778204) (lf 1062947380003225642) (lf 12819226795)) (node (lf 128656686547147) (lf 8043600165833586163756) (lf 128656686547147) (lf 128656686547147)) (node (lf 1892551) (lf 747686058225090572) (lf 1892551) (lf 1892551))) (node (node (lf 97316511015049) (lf 783705503086919696) (lf 1098959682468478990) (lf 97316511015049)) (node (lf 65424767508519) (lf 7896107269240841109532) (lf 16510779510) (lf 65424767508519)) (node (lf 16174948557) (lf 9371900848231422787630) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 747686058896179222) (lf 16846315731) (lf 16846315731))) (node (node (lf 12483526811) (lf 7896161305839299887120) (lf 135249863294996) (lf 12483526811)) (node (lf 138001394393243) (lf 927843783054671902) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 9298077847537477845046) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229403) (lf 891803996489564198) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 126456052433063) (lf 6862999526919656341528) (lf 1126029659550466074) (lf 126456052433063)) (node (lf 466977) (lf 7822239234749645635624) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 9298140910026889052236) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 141303083581522) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652559497) (lf 3424633) (lf 6124985642184786214924) (lf 900812294652559497)) (node (lf 7583703057) (lf 6641602571436743295004) (lf 134156257673258) (lf 7583703057)) (node (lf 130306960629901) (lf 8855337969871575646252) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 1107974028415385612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537345173) (lf 7895963147455695224848) (lf 15838855182) (lf 10537345173)) (node (lf 105015642841239) (lf 8043735265026314502172) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 7896044232040197341236) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 747686059164614682) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 7526974227183351070744) (lf 1098971777633435670) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 981896874993221662) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 9372080996614564446262) (lf 14564270233) (lf 14564270233)) (node (lf 1711438235534573628) (lf 11409825834) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 3087368235) (lf 7527109335172172431384) (lf 909824992270172210) (lf 3087368235)) (node (lf 2105529) (lf 7600977385056530694184) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 9371909876321398472788) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 135256305745953) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11611119757) (lf 3473791) (lf 11007000588) (lf 11611119757)) (node (lf 3892756531) (lf 9297942725255005323292) (lf 1126029661161078834) (lf 3892756531)) (node (lf 14027448523) (lf 8043744281021662281772) (lf 14027448523) (lf 14027448523)) (node (lf 17114734799) (lf 134151224279054) (lf 17114734799) (lf 17114734799))) (node (node (lf 29688827412503) (lf 6641611572038928285712) (lf 134151425654804) (lf 29688827412503)) (node (lf 3825639465) (lf 819747494782369822) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254295) (lf 9371864822732938641460) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421687) (lf 141303619993626) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86440483642843358226989070) (lf 981868287690522648) (lf 135249997512726) (lf 86440483642843358226989070)) (node (lf 12685058205) (lf 1144046255204073502) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 9298122885732774887482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872510601273245884) (lf 1125997774183022642) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1351112876781576204) (lf 7896125281440327368728) (lf 14094205010) (lf 1351112876781576204)) (node (lf 127007486189767) (lf 8855401018067335692328) (lf 127007486189767) (lf 127007486189767)) (node (lf 778321) (lf 88520216551438) (lf 778321) (lf 778321)) (node (lf 3522871) (lf 1062927586511929352) (lf 3522871) (lf 3522871)))) (node (node (node (lf 113261375783055) (lf 9297843639466133225488) (lf 9076689873965052117004) (lf 113261375783055)) (node (lf 103915996995749) (lf 8043600157037493141532) (lf 1126034060549767238) (lf 103915996995749)) (node (lf 1712209) (lf 9297978763947629002798) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 909815645347594260) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 7600896307069098344464) (lf 7453376399873705295892) (lf 84122774184073)) (node (lf 33539064487979) (lf 981880382318559262) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441649815) (lf 9372080995515052818484) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284664) (lf 1343649) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12148121765) (lf 6641602569237720039448) (lf 1062942980882907162) (lf 12148121765)) (node (lf 12819325111) (lf 7527055300772736909352) (lf 12819325111) (lf 12819325111)) (node (lf 138003407790235) (lf 8855392028460266979400) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 129755928674337) (lf 1056881) (lf 1056881))) (node (node (lf 8707709976289488486540) (lf 9298122867041077215256) (lf 97867675353126) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 7379508371979579588652) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 909815644542287880) (lf 1826977) (lf 1826977)) (node (lf 3359055) (lf 11006967816) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 40134926082057) (lf 3490145) (lf 115457848393736) (lf 40134926082057)) (node (lf 11745419407) (lf 1144000075715035164) (lf 1098987172138631210) (lf 11745419407)) (node (lf 5436448843) (lf 7600896322462261133356) (lf 5436448843) (lf 5436448843)) (node (lf 15503777959) (lf 909815644810723340) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850316) (lf 927820693310259216) (lf 7453250295785603809294) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 7600977378459460927516) (lf 137455329968250) (lf 65424633258007)) (node (lf 16174948497) (lf 6863008549512073887796) (lf 16174948497) (lf 16174948497)) (node (lf 136905641320661) (lf 909815645481811990) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14631256219) (lf 9298122862643030704144) (lf 1098962981540282390) (lf 14631256219)) (node (lf 138001528610987) (lf 1080966172666970142) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 9371873831031705026614) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 11141390374) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10920724719606218145800) (lf 7896017195049270280216) (lf 801732004143317030) (lf 10920724719606218145800)) (node (lf 96718788214909369626001440) (lf 7527109343968265453608) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 7896161339924160348238) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 1126015363751493665) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3539321) (lf 1098959682334261260) (lf 42334217707533)) (node (lf 16174686383) (lf 7600833263271384809500) (lf 108863597101106) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 7822338316140471222316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 725164211931660302) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295441557) (lf 6420241635954756255760) (lf 6567716511551922028564) (lf 14295441557)) (node (lf 105015642742935) (lf 8043744272225569259548) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771155) (lf 7527172400960118521908) (lf 134704738771155) (lf 134704738771155)) (node (lf 65978684325942) (lf 1157522971104264218) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 121508719730837) (lf 9297861658262689251352) (lf 9224173760060007530518) (lf 121508719730837)) (node (lf 8389107771) (lf 963886874261880862) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978131) (lf 9371846811632964010042) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245805) (lf 1107978977626996778) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 129205167038635) (lf 9297996766251510611992) (lf 909835987386449990) (lf 129205167038635)) (node (lf 9445588753034933305504) (lf 9371864816135868874792) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 9372026969911710318676) (lf 8523604047) (lf 8523604047)) (node (lf 3522857) (lf 5460866824533992112136) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828892453732493) (lf 684626310210977808) (lf 91268860657676) (lf 918828892453732493)) (node (lf 133053122248883) (lf 7379508363183486566428) (lf 1062960576022003782) (lf 133053122248883)) (node (lf 14027448463) (lf 9298140892434703007788) (lf 14027448463) (lf 14027448463)) (node (lf 17114685615) (lf 1157509776561881108) (lf 17114685615) (lf 17114685615))) (node (node (lf 12215058583) (lf 7822203192758487072784) (lf 7305676346494193844244) (lf 12215058583)) (node (lf 8120639529) (lf 981877083783626782) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 9298086853637220974644) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363734) (lf 91270471270433) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86441664369572614550765582) (lf 1143997876691779608) (lf 1108019658819026966) (lf 86441664369572614550765582)) (node (lf 16980091037) (lf 6715389554328785485864) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 9298140900131284402234) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889002893577273406) (lf 945864778902454305) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 103915460059301) (lf 7822347312344609701912) (lf 1126015366570393682) (lf 103915460059301)) (node (lf 117661570236615) (lf 9372026945722454507560) (lf 117661570236615) (lf 117661570236615)) (node (lf 761937) (lf 725156514947497992) (lf 761937) (lf 761937)) (node (lf 3473729) (lf 7453151213295266594824) (lf 3473729) (lf 3473729)))) (node (node (node (lf 26939175854093) (lf 6346382602065745772560) (lf 1098989369148653580) (lf 26939175854093)) (node (lf 134702322573477) (lf 7527109337371195686940) (lf 16376217674) (lf 134702322573477)) (node (lf 5436465169) (lf 7527172397661583638574) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200477232) (lf 17248190484) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7969822190145161576584) (lf 7527172381168909221904) (lf 9076689878363098628116) (lf 7969822190145161576584)) (node (lf 34638576115755) (lf 918833285130780702) (lf 34638576115755) (lf 34638576115755)) (node (lf 118211661586583) (lf 7896044233139708969014) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 17248911524) (lf 2056315) (lf 2056315))) (node (node (lf 29689901285415) (lf 7895981166252251250712) (lf 9224173762259030786074) (lf 29689901285415)) (node (lf 17114325175) (lf 9371729708147047514152) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 9298122893429356281928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 134153975185441) (lf 2105585) (lf 2105585))) (node (node (lf 34637770743847) (lf 9298239960631389061144) (lf 1098987171870195750) (lf 34637770743847)) (node (lf 118760746303624) (lf 7896017206044386557996) (lf 118760746303624) (lf 118760746303624)) (node (lf 1810593) (lf 17248092168) (lf 1810593) (lf 1810593)) (node (lf 3375445) (lf 1062940780651659272) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 11342585993) (lf 3408241) (lf 137448081276936) (lf 11342585993)) (node (lf 3288719401) (lf 7379454319987958022172) (lf 9224281857446180896810) (lf 3288719401)) (node (lf 51132458688525) (lf 8855274919476792344620) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726059) (lf 1157540562351046668) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004497941) (lf 1134986279256309776) (lf 108861181181966) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 9298077833243826683932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6040485971) (lf 7822239241346715402292) (lf 6040485971) (lf 6040485971)) (node (lf 139104933028021) (lf 129753177833494) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 51129237069845) (lf 9372080975723843518480) (lf 129753379160086) (lf 51129237069845)) (node (lf 138001260109979) (lf 927851479636181022) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384981) (lf 8043744286519220420662) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 134151559979046) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 101716168335525) (lf 7379517368183718068248) (lf 1107976778805067814) (lf 101716168335525)) (node (lf 1564833) (lf 7527172394363048755240) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 9298122896727891165262) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 1999009) (lf 3440925) (lf 3440925)))) (node (node (node (lf 41784394776589) (lf 3441021) (lf 6125012663782550487052) (lf 41784394776589)) (node (lf 11879653521) (lf 9297933718055750565916) (lf 9224281861844227407922) (lf 11879653521)) (node (lf 44535523139655) (lf 7822347323339725979692) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080994218401956012) (lf 765700456868823054) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 7527046280379342618640) (lf 9076473705580984451092) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 8855419025868775440412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573217428) (lf 8043681235024925491252) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775538359) (lf 1157536165243994138) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8117414157133615939724) (lf 783709901133430808) (lf 1098987170796453910) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 981902372551442462) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 9298077849736501100602) (lf 52232909840411) (lf 52232909840411)) (node (lf 139104664527069) (lf 1157533967831318578) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128654538801323) (lf 7822320290746845429784) (lf 1107994370991112262) (lf 128654538801323)) (node (lf 696397) (lf 8855364989270316662824) (lf 696397) (lf 696397)) (node (lf 14967070927) (lf 9298239994716249522262) (lf 14967070927) (lf 14967070927)) (node (lf 3506477) (lf 7453115184498247565320) (lf 3506477) (lf 3506477)))) (node (node (node (lf 43433863553039) (lf 6641512492847125954576) (lf 7305676342096147333132) (lf 43433863553039)) (node (lf 31339638579221) (lf 8043591149838238384156) (lf 1098993771087544390) (lf 31339638579221)) (node (lf 14966972619) (lf 9372080991117006307372) (lf 14966972619) (lf 14966972619)) (node (lf 15503843503) (lf 747686058761961492) (lf 15503843503) (lf 15503843503))) (node (node (lf 14362787991) (lf 7896017190651223769104) (lf 1098971777499217940) (lf 14362787991)) (node (lf 12416639129) (lf 918828887084204062) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151174) (lf 9298113875234985246772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957162926262) (lf 97867541135393) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270361) (lf 6715371531134182948888) (lf 11007115290) (lf 270361)) (node (lf 4228341791) (lf 7600833269868454576168) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 9372080998813587701818) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 129755660951622) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 130303739125901) (lf 9371873814539030609944) (lf 16778559610) (lf 130303739125901)) (node (lf 1646665) (lf 6862972516317008347180) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 1157506477221642248) (lf 1056857) (lf 1056857)) (node (lf 3408201) (lf 7453160220494521352200) (lf 3408201) (lf 3408201)))) (node (node (node (lf 26939175837705) (lf 7379400270195359711248) (lf 16375709708) (lf 26939175837705)) (node (lf 134702859460757) (lf 8043618171436002656284) (lf 9224480033421971603530) (lf 134702859460757)) (node (lf 7583965257) (lf 9371846805035894243374) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 134151224328212) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 50029859676187) (lf 8855337954478412857360) (lf 1062960572666560532) (lf 50029859676187)) (node (lf 32439015923739) (lf 837769590141796382) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 7822320307239519846454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 135250937389174) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100617059377319) (lf 7379481339386699038744) (lf 9224263834251578359834) (lf 100617059377319)) (node (lf 516153) (lf 7600869298665473605672) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 9372081006510169096264) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 1126010968322555978) (lf 3514795) (lf 3514795))) (node (node (lf 97318524510375) (lf 783712100156686364) (lf 115459861659686) (lf 97318524510375)) (node (lf 50033081294923) (lf 9297969755648862617644) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 725157614727577612) (lf 2105553) (lf 2105553)) (node (lf 3539285) (lf 9224137723566407106568) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p32730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dcc04e87710eea34b43bb8d2b0ee634bc3b385ff076a0ecc9bc8a7302ba16441a192b90e6a0e3416b82d91076210c5c989ad0ef21dfc40f87a30cee04bc23f84830062341c474802d01354de69b9809d0eee1dcc740863b0c7a1dc43ba8d2d1a561d9c9bc86e9105a20bc41a87790ef61dfc41d88210f2e4df44d6815f01da003c9bb88e926ff08bc2418676a6fb1dcc3b88d2f0ece02cc0588d1d194a16249bdc33d0e694de616c82d3135a02c465253738eee1dcc740863b0c7a1dc42fa83b507524dcc539805502814dce3b887751a5a1ddc69587731a5e1d9c2fd83b5075e16441a18735257220ec1c682d705b21de45c989ad103e03e433b802d08fe341a95cc3430b221ba439a882d1dfb20f441d404d8eee1dcc740863b0c7a1dc43ba8d2d1a5634bc3b385f5076a0ea495c8b9305ae08b49b9809d26f21ba4416882f0ef21dec41d88210cee175c241873511d20d0c0268efca6f34dcc04e87710eea34b42ff85fb076a0ebc28785190a3a348c68389ad01ea13dc1f853778bfe0ed41d99378a6e71d9c3b987711a5e1dd4696849925722e4c16b937726e54de6026809aa6ef14542c486e9096a1fe441653738ee2347473b84bb1f414ae63bb87731d0218f43ba8fa10d0a1a9c0b48ef0a5371e043cc4efd828229ca740cefd1d024de41d787710bfe17ec1da83b3000203e40d383fb1bee4dcc4d64efd8ee6187c740861d0eee4dda740ce8126f2186c30f8efd255e4dea740d2b926f2187430487710eea1ddc69587731a5e1d9c2ff85f5076a0ea40a08a730b220d0c39a883b0ef2207c74086a51cba190c688816908f64a6c5c952b9a6f218243ba87730d4e4ae4740537980164de29bdc77107420ea41928cfb1e8e3cc41808fa8a6f3001c30e861f0eee1dcc9bbc5ff0bea0ecc1d481eb0866190a9bac6fd1da94dce683801717254ae60038efd80621dc43bb8d2b0ee634bc3b385fb0bea3bf40f38c1104520d040e787bd098e1df468e88410cd7162439a46698cd618143344e818ee20ea42fa83b51d0205045398efd0ee217ec1da83af2572001468e80f9014226b29b8c59106864dbe095936d8f461dfc4218734a6d7002c0f853698d220c7c12d52af8d0e4aba9b3c31f021d4d9630783dca6c717fc2fd83faa6c317fc2fd800107f54d7e149817ca6bb150c24f535b8eee1dcc30f863aa6b31dc42e38602a6af16142d49354947f4d5c19b8333147d4d5e518834115094d5699a812ea6a317949a88754a6a717949729351a652203a9a7c23302fe06929a6c6df25cd211e423884910714d0e0b1834906de0eda99cc37502fe4d0c99c534b80be017449f53498d06182a98fc777263d4d1e2f685ef076d4d1634482c09cbb166c219467f8eee19fa72dce5d1cb60eda4c1c94900b6260a995c7d3072d2c7e12c86930d0e1302575cb1f00be01745754b1f963e016c63c46dfa6560e5a36dc6db0c0e1b7a9a1c2c326831a3412c533fa6521e6a99ec301049d4cee3c0881aa67305fc15e53378ef620ba99ac5e50f3a20f44084b6b97260dac5b552fda5fa049a999c7d30f7320f43dc532586b64c92998c1630b46015409f47f9907a1fe240bc77f102e1792997c5e908d94cb616386b5072e4b94995c7d12653212442351d7a3ae15148e6532586620b1c1248397264a098a3e2c83d0f894c9e1348397264b1f1441e87d2a64714b43795321860a250a98fc4930cfd4c7630d8640a6370c5415693198d22096a98bc61b0c7d38367068e0b076d4c5611c834d02d207aa782cf031e0a0eda989c16501ee17ec1db531182d2069a987c12f261b09a43cf930b90621f1a984c6890c154c1e314860aa60b186c981c6170c154c061a68239076d03c60b280f0a5ff186c30552fd8f460e5c3bf87d89e13184410a87630cd9398672f8e61076d39967838f09076d398e7318e65076d4bee308860a81ef059407b52f98c1e182a97bc62b0c154bd6312860aa5e7189497752f18c56104a3acc7690b661d62977c60d0c154bb63ad860d0dc14bae314831d03854ba6310860aa5cf1da42db8758a5cb1da43ac52e38ed616441cb812f0fa64b8641e879ca5bf1dbc96ec675072e208c41287d6a5b720f440f52d98d1a182a400c84910014b5e40e87ef90921fba2ecc7c50f8e1de43bd87d30f3e0e5c2ec812ea59707e40d94f3f8c421dcc3b88f3f0d221c7c18e82ed0eee1dcc79881b1038a18f47ce52bd800a07aa79fc62102e61ddc3ba87730ee217d42f692cb0d12183438e871f257a198c36b86d905da15cc21e84c90516116c12783cb1e7d4b360a1810aa59718843bb87711e8e4b2c33481f302fa0a547d252cb9e8e18843b98771259a4b2c39152cd887a4b342b4845b25ab3d747d292d387964b462698f88a59f06440bd52cd9e8e18843b987710bea17b42b9868f0e3e4b2e17692c71f494b2626983caa58f0a5412752c58d22182a95fc7770ee64afa961c4d309414b0601b8e28a57f076c31e52bd8eea1dc41d783a10dae1b6427c82bca577028c74052b98bf617d400584c6a56f046c05652b582360422959c7750ee612ec35252b1882a100a957c7750ee609dc35352ad85fe093a955c3dd255310f420252a7851605f2020c11b00814a9636b82b509fd4a8e27b84aca5431ddc3b8820d0cc94a7e15986150db14a7623f929b845a19d294cc17f0345) (ReplayFast.packedGroup 6 0x57470280ef1b6e0284095879f0ef612843fd84b480ff1dc43bb83a100f62d3c1d4814701fa356c3bf8db70f6e27e405080830dee01fc19447b780f603141da85fb075e03dc00180f48eff1dc43bb807b018a0ed45a780fd1ab638142fd83af01de27e407a87710eee2d3c07e8d5b1c0a03bc05b89f881df1dc43bb85ed00f603145a785fb0192031c6e0804d0946140436a87b681831de4357882d0dcd020e3b987710eee372c1a1859102ba4e6c3ba8dc90ece17fc1da83b30a2a1cc441d88430ef21dfc3c888110f4617949c884211a56101c6d2847708e624746be809b26e600a40078bd713f20b5c076407f8ee21ddc1d0807b018a0ed45a780fd1ab6051c0a2815d0ee61dd46e487670bf60ebc07780c11b6e145404180f500fe27e400780c701424e5c95d804d0d5e1ab412882c081071dc43ba87771b92145403d80c50ee6372c1a1859102ba4e6c3b385ff076a0ecc1d783a907420274001809b2626054448e89f90ef20b643c887d3102203b41cb80830bc903063b887770bda03145a787750ee617ec2fa8ddf016e03044fc80c91b82128c2ba8501097a1a243534ddf8ee21ddc2f680c5076a2d3c3ba87730bf617d41d783a901ea27e40648dc1094615d428084c10d120c7414186a681df01ec06287770ee217ec2fa83b5075e002c00280f513f203246e0807f1b6e128c25f407f8ee21dd43bb8dc9076a0ebc03d80c50bf603d44fc82d90bfe0ecc9cd809b123a1dcc6e5834302ba1d9c0a880ef0ef2380c6ef87d300fe0e5a9c7c3a9076607ac3bb87731d43190c77b4e0587520e84315862706511ede368860a8d6700e471442d385a609a20a7c5fb0bea1eda03dc7770ee201ec3bc814e82a31dc43bb814f90761dcc6e583430b221d9c39a40ef8eee1dc42fd83b5075e027405080f913f101ee3b8877702ba4e6c3ba8dc90bfe17ec1da83b30f2201ec4fc851d05b203ac007809b123a01f600983fb1af901ee3b8877700f633b441687751b921dcc2fd83b5075e0e8403e80f501723a846db82790a2a03bc166804d05821a0435240ef876a0ebc2fd80f51d420e843b887750eee37243b386e70d5e0b0402686b30d0a4aca03ed39b0ee21dd43bb8dc90bfe0ed41d9814f1b82143c03e891d013603bc7118e770236054203ec7710eea1ddc6e4814f1b82143c40887a90ee6372c2c8815d27361d9c9c7837f05ae2f5c70280ef169e16d42f2815700fa01e46ec538f8ee21ddc0a78dc10ee21ddc3b3882d0eea3a046e44e05876a0ebc2fd802301f1053e3b8877700f633b43e987731b960d0c0ae939b0eea37243b385ff076a0ecc06a8b4f009a0b341b28397029e03bc04d891d0456089c5eb938f18b9053e3b887770f5205749cd85ff0bf60ed41d983af01f2381448e809700b239dc711811b029d38163bb87710456008c5eb407b8fa61ea43c887730ee21ddc6e5834302ba4e6c3ba8dc90ece17fc1da83b305a64ea44fc93ab0b9a143c28a8dc11b6e4eb406a8b4f009a0d941cb815700b2025c48e8e0500f54eb62fd83b5075e02dc07a4e058eee1dc41c0807702ae2d3a03dc7710eee1dd46e493ab0a3235f42878dc10b9a1e449d489f905a61f4c3d487731b960d0c0ae939b0ece381406a8b4f009a0d941cb8157045601ec5eb802d1bb1054640887a90ee61dc43bb8dcb0b2205749cd87670bfe0ed41d98b4f0b6a17940a8805900f2025c48e53ab8ee21dd43bb8dc905a61d9c41686e8a7530b4c0ae851d013e03a29bac0ff26e91ed641287b4a70f057c9c353a789ea0b02752c34327311ace3b887750eee37242fd85ed1d4a140435953a5872e03ac3ea93a190621e4a9cdc00927354aee3b887770bf617d41d783a925754e6e1d983af0002069c000939b27414e8e3ea8396a7434d849be52bb898e0a246db92bb19d94cce9998396a73f057c0768089273b1e4c41887868ffb1dfc3fe47cf8f021f3a3e5c8490f954e6e2fd83b5075e001c00080f8a66b4cd409653998ece20ec39a539785b21b9c0768835272b20643cb539381aa03da9c8c343025d4e3e1d983af26214e363bb87730c794e2e3d3880ea71317943c4c7931062204a3bec77d0f111e9e42487a6a70f03b4696812ea7034e046fb53858eea1dcc34382790d4d4d6e04d891c9b27364c7ce40b5816a1dd43b980b70d59364e3bb877307660ea43218d9326b60a0400381ea8d671acc6e053838bca1ba499b8812a7030f947ae537d8eee1dc44fc8bd71afa005c6fb478d8f021e329bcc7750ee617ec2fa86a70d5a1a1425f530f82ba4c3a9bbc2690f8a1e42950c62525414dce2ff83b5076600ac04d4d2b9a563e72740c50f0dd1348e3b987771a46190a6c9c7770eea1dcc35386090c7534b63ce883d0f21208e3be88229a571dcc3bb86430eea1dc46c98d950ece17ec1da83af1a56013c0038aa1000203e44ea851d05b24ae2695c7750ee2364c3b98d950ece17ec2fa83b5075e0ea4691800502de002c66780f902820b4c4ea8aa10a3a4ae2691c3b307522e4e9ad81ea8fc720943f14a7387660ebc474c1a3000a06923dbc09d098d02ce3c087b6809b3e7474087710eea34b43bb8d2b0ee634bc3b385fb0bea17b431e863b009a2e4c2ea85dd0a1e145428e8d231a3a26b425e84bf016602e453986a706861a0439a8501107603bc3bc9377103e23a411786769727)) (q (ReplayFast.packedGroup 6 0x1a140e080ef080e0ea41da813f00f61dd43b987710ece17fc2fd83b3075e1a94959860b094610ec30b83d703b6068c1fd80250f3a23d45658acd155628b449c833708ea08b40af8ec71f520bf436848f5923a23d4756491d87660ebc1d483a11c1923d61d983af07520e8408d8e5a8f63388c763811b1ced1e763ba87730ee21d9c6af8d5d150e35445ce850f05ae4ae2077c45b081d01f62fa83a9076a04fc3ba87730bfe17b41d9807d11ea15dc2ba86850f3a1a9c002816f0f62026c07748f580fa17d41d483b5027e1dd43b987710bfe17b41d986830e3e1814313861b0d4a15cc21b81ef094603bc1ed802101351ec62ff85f508124e3421d479d87520ecc0f5938f1dee10249c6407d8bea0ea41da813f0ee21e7403e92af1d5a1ec46ac8ac9150d1ec61d492af0bea0ed409f87710f620b4c56247b187520ecc3b98771075e0e840808acd0dfa3c123cec7730ee21a0c390407d8bea0ea41da813f0ee217fc1d9891d0f62356403e809711ea2c7407f8e091c7200cc03a879d257a379203ec7710f6235642fa83a9076a04fc48e85fb075e0e845a68ed513f201f475f85431d861f1c07a8e8d13722c7406380c9009a4e9c6a849f98bfe17d44fc4b4d8ee22ba66ac8ac981fe2c724fcc45d081a104c30e843a8f8f1a1495147b18f8e1ec418183051e4d24763b98771159a2b1454386fd0f8e1ec679d82ff1ea51e063c087b08f8f3acc76a83011d6d1e763b9877118be2ba462c9375184503be3bb87731a56190c077477f9d9638a408d8e7a8e631ddc3b9861f0c791b4616b92dc85a7040407e8b4c82a30ecc1d48d2303e1053e18281b081df1dc41d983a91c5207bc05cc0b9111600e446640b9806a00dc52040af9e363e9414a8f4680fb17fc2fa84331b2501ee3bb87710bea0ed41d4939b00f62b240a08003273602bc03e8e2c815f4e6c3b8877700f62b241d485f5076a050403fc7750ee602ec05e86ac80fb01f43b887770bfe0ecc1da939b013624742fa85fb1bf201d4728807f13f2004c6be843307e6020622e806a80ff4e6c3b8877700f62b241d485f5076a02bc0a0407d8ee21ddc2ff83b3076a4e6c04d891d00fa0ea42fa807b1592050403f800b172501fe2fa939b07520ed43b8877700f62b240a083b326d501f6695939b0eee1dcc3b88c5d0c864b0203dd39b0ee21ddc2ff83b507660ebc1d483a100f6031403f809b262624744fc807d1a5600d46ec80e31c06364c716407d8bfe4e6c03e85f5086501fe03e939b0bfe17d403f84331a5501fe0ae87730ee21ddc6e585910686003c03f8db7010203bc096939b07660ea401c8c5d017200140f840b9a7361dc43bb815d0ee6372c2c88343001e01fc6db808101de04b401c8c5d082a02e44fc87751b92147416c80c1013e33b40a7807b018a1d9c1d783a11a4618ec39a92af02d2181441d8779105a1b9c35782c1009a063414b829b1e19053e3b987710eee372c2c88343001e01fc6db8081017227e43ba8dc90a3a0b640a780c081df1e743bc882d0ee21ddc007807f1b6e02e44fc87751b92147416c87670dd103060ae877e8173020403d80c50ee61dc43bb8dcb068616440ae87751b9217ec1da83af01ea02e404e8ced02561e7c3bd87c705a5020603e807b018a4e6c3bb87710bfe17ec2fa85ed076a0ebc07d8b4f01fa03fc6ad8dc50aee15cc38d871901de27e407a92b31c5a3df4219841d1a5501fe03e807b018a1dcc3b887771b960d0c2c887751b921d9c2fd85f50bda0ed41d7851500fe03ec5a780ff1b8a15dc2b986f709321cc441f877b0ff612d404e80a1010101fe3b887750eee37243b98dcb00f603141a1859102ba1d9c2fd83b5075e2f5c368407d80f603143b987710eee372c1a185910eea37242fd83b5075e01fc07d807d001e03046db8bd713f2054407a4bd78a2a057416c80a10eff03b4696812a82a3000c03e40c180fe1ddc3b8877f1b8a15ac07d87731b960d0c2c8815d0ece17ec2fa80c1097d01f63bb877100fe01f46db83b307420ea41d7807b018a4c4c3bf8dc50ad617ec2fa936326fa069c00584be80fb1dc43ba87771b920ecc1d083a9075e01ec062931313f20b6428e85ff076a4e6c04d891d02ba17ec05081510ef21e4403e80ec8f6f17ec2f6850109fe184c1ec477f8a6a1dfa3c1c43b08191dfe03f81190221020e1668363072d020607a89f880ff0ff403d80c527361ddc3b98771075e0e845a7807f1b8a03fc2d78e09010627e4063804d0102027c676877f1daa189c391871d04a24d123bfc7730ee21ddc6e583a907421bdc37e8d5b04a20c9a040c7710eea1ddc6e482d90a3a1dcc6e583430b2205749cd87670bfe0ed41d9812b0f3a1de43c8881101da1794007808126b5020e3b88777074201ec06283b5169e16bc07f87731b960d0c2c8815d0bf60ebc1d480f5013a04ac767879b0f06201c2a786f70dfa356c9c2832680ff01ec06287730ee21ddc6e583430b2205743b385fb076a0ebc03f80830da327e407a80c1813a4dba041c07f0ee21ddc2f6807b018a2d3c3b98dcb0eea37242fd85f50192031c6e0804d010603046db84a30aea140431386d10e3d030616c851d068616440ae87750ee61d9c1d783a1095e0284767812b1cae1ab413c879d01820b02041c07b0ee21ddc5a780c90eea372428e807f0a6a1dcc6e583430b22) (ReplayFast.packedGroup 6 0x1dc42fa80231aa21be46a74c5da5a23e925edc549080917d63b987710bea35325ecc54709412e4e176824e969f0a2c0be8f1a969b07cc0be40538c1a18440294b1da5a63d721dac4d50795014e02983b50ee2181c30287730e3e0c7c79f8f1a876b183c3b886070c0a1dcc38e85350e3e0ea41d083230ada0ed2574c3cb1eb92b2e303856b09592b2626e83ca85a70a2c12740539e621844307860d00a618143bb87711c96118c334841303e60b4c2b58f1b0bf617b427e8fa502fa0a2c14d80df1d390b4e23187770ee219a40f982d2920b0c140d943b59f4a3d749618f88815f3c6c057817c80a73cc41da80528fa70bb40d945f59b761bec6de43b593f224140f9865f1f5206cc17683011e8e181c1da85f5075209643e9806a920b24147b647d3821e010c3e949058eee1dc4334843d120a3e72543c4c90795241630287770ee623d631d84150801008e37f86fd00451ace29a840480a7014c2ffcf3105a73ea416981b280a7014c79842d3860a3b1a029c6050eee1dcc1698f9d0c76014c31e4437801207b2169c7770bea18143b985ff05a610cc31d42d38bea0ea41da813f0bda15dc1d083290bfe0ecc0f7843705a623d40d586b3150e3dd2359ca7f0d6634f247ac5f50bda15dc3b98905183a308454386f91f050b4e2fa83a9076a04fc2f6857707420ca43b888f505a63b2a543cecb0a923eb2482cecb060a3eb2469c8d3120a018444a4a7380ba017c57749f98c0a17fc2f689f90c1e11b2516caeb11f101960a1806493f31ddc3b883b3074219a4331861104311e660ae80a105aa03b205ac0ed07d602d43cc491f8d32182a1fbc23b012d0fd61fa85f907ed24761ab874c90770004001813a905f12342ca86028ceb1dbc33a481f892a025a339c2230ce505060b181408fcf08ec0f747d3817605023dbc3430e651ec606a82df075d1e8e2f385eb086d1e7629085c3090e180a3cbc6190cd91e4e0ad847100c21e2e2f2938b02ad1e2608186fd049245da3bdc15d066a040409547678a220324074473182c200d42c7812e8cef057419f8033025d19ae3b5866a8c631a1425d84aa89b70b6428e83d18bca1e2407443af8a4a03d2011c0231f41054610581c2824b0b5c0cd40b58fba1f9a03fc0a10b164e1a03dc8190f15013611784830109008e03f87730ee20ed42fd85f5075e0ea40118141009a03e44fd807b1afe37dc0098043123d01ee1da807f075217d40119361028101361d4807f0bea0ed401180010281008e3b8877302a233bc03f83b50bfe17ec1d983af004603e41fd89fb1afe0f446fb4023800201ec3b987710eea3734011851d05b2003c566815d0ece1ba441a88190f2e03ac062882f1062204c03f80b50d0a39dc0a88cef0bfe17ec2f683af0752013471183f11eba04946bf83e10bca136c5398dc30342141494f828280f71dcc3b887751b9a008c16c851d0ece1ba44178831104201ec2ff85fb17b608b4000804d07e23d746bf83e10ced008e00787730ee22b340ae807f0eea373403d8767076a17fc2fd83af13f603d401183f1005200b4026891f17b600c4117848305ae022405a878b09ee20646e188351d01008e3b887730eea373403d87671afe11fc28c802317b608b416b86e9105e20c4410867680471dc43b9802313f502d63b987710bf617d425f80b51b710f4600b8bdb02da069a0a8c25d00fe4de205ace7709663e2203fc00300fe1dcc3b885ff0bf60fe49c08d7e80ff001c026407d8b224db49c8404d80fa013403f8d92810713dc06c404d8bea01f41d483b50282013403f83b5075217d40a087770ee634ac3218e291f1e39ec3b885fb0bea12fc2598ab500723132026c07d009a1ddc3b9807f1a56190c714841d1eea15ac088407f8bfe17d4219843b0c3a4e3203ec3b3075201f40f5800b010501f602680fb0bfe17d41da83b3075201f404e8d93001601fc00181f1013610cc3188151018a02d41e8807b0eea1dcc3b8876702be1dec9b88dcd0e62247a3bdc07b0eea1dc43b38acb11161cc616c873126fd1de640c87a28e63057c3ba87730ee2207c41087790ef61e4c07485d50a3a37347528aca87a301ec3b987710ece21c449c89fb090608bc2c883430cee4b6c9cc41518bf617b40a892f10ad61cc43db850107a21dfe340860a8e6317fc2fd86d187f60f5a0a8c4070221020e0b7937880fb01f40ed8f9c80fb0ea41d9815103e218c403e868725f101f61d783a905064de2026c7750ee61dc42fa83b507660ebc1d483a1027e01f43bf8329064e4abc34386d10c2e1a9c9c281a304a2013439881b501063c6c3d8817514a1020e03d87750ee61dc43b38bd9145a2f6c5bb815d0b220d0c11180830e6a3bf43e947318e623e72368c7770ee61b443ce8ea08eff01f42ff85f51e7e1a0c3bf883b0c16189c30d84368eff1a0c79f86f707520e846c9877f02a24abc19186d11077185c78d477f80f634ac23d85f507520ed409f87770ee61dc43b386430efe2b34520858d0e5a08a441d8779103e19da3cec5ff0bea1b4439892f7086d1b460db860a80fb17d41d483b5027e1dcc3b8807d0f3a1b444dc8ed5123a2b3456286fd150d26e61698ac5150e040c50b491d80fa1e7436887711d8e0b4e1698ae891eb1dcc3b88acd158a2a1c37e8fac8f3b1dcc3b886830c521c7a368c07d0bea17b42bb862b0aea))) (q (q (ReplayFast.packedGroup 6 0x8c7ce536d866e1f6a9b5c29304954d5e3149356a66b13ec15f4fa99aae03f456140b7816e03727d0c2b101ad3db62a2849e9b934cdc40848f583e601c23bbcb1315fe032c4a14773808e026a3b8c013273d198e01a93348bf7054c3c085e48bdb0eec20040538a86100a011c023087a014a011c0231eda1ddc3b9861911e90ece96c832480a7014c3bb87710cc50ea630c860a87431a4c12d40af804201aa011cfa91f4218746e4802308b602ba011c45b0c3a1dcc3bb863b080e1bdc1d483a107661a1c19286810d0a17ec2f680229f5318747d0936b1f510ece30e83b2a6d7014c9a453638c3e182a9b0c61f03be06fa9adcefd101d4d5e19081c2a6ab101c2b8534b82d607aa9a2c31b03854cee99492e48e57088c339881d104e20a49948d93102e1cac3ab53399046213a998c61b26914cb630e842b081d4c8e3f8884e8cc7186433153138c3a103a987c2e10de54c0611a80970002026297ec161102620443be93a1010e0e3407652e3869204fa96dc5930aed09d63488274805b00b417380f8a5af1a3c2b684aaa5ab01c403592d3846a026a72bc1f31cad3a761fd85eb0a013a6e74e8e9b076d4b4626b8eb6a5833bf4995427584ea096295fc56d1e354af614b824e80e710f40368073007d4aee11c81eea5730d3411883b6a567183c1ec4e1f9c3e386c1db4ec39d863b041db52af88964b5c33a52a78d061a8c39252a5852a092a950c48f0cfd4a7e27e80d89d671a441378eb29ea713747a9529d8a5603d27d6d3370dd13e960c88f8f851605ea7c4c3e51fc93e0e13582c29efb134c1e44f7589120f627aec36b0dbf1b7c3ab4f5385363ada7a3c27704ad0b4e169818e9e7f132435c4187834e061a79dc2ff258d3cc634792e89e4f14d42648f1a8abf154c2af86029e371a3c2564f0d8ea21ae2099c11102c604cc301472385b21f6a390c7230c121c8214cc43d00e10a3e14c828f0fb53bde3f888129de30bb40874ed58d223b3e31092f89d9707e40d74ec79c121d5a75fc44308013ade07180d09d670c2c12c4ead85ba0b02752c62126913a361878e8c9d431a0c31087270e4a1d8c39c83b69d1b0c641db4e818b4a0d5c0a04e7b8c22081c73bc19d0315397613c8e029caf0a2c0c74e51899210f41ee4e4b842e062a71cc1f3035d38b603a803e9c5306440f9818a9c47188430793488f270da43c94e09902e2142702c2771c071a4418f82589bf315142504df788860f2a6f2c6751046204a6efc367265902d628d80b49bb305749aa4dcd82ba4bf26e5c15d26ad136e0af84da80fb057403e4bd786764c3a4c1c76b2571212616e93388bb305742ec483d82ba4b8a03fc51700fd20c62c58bd6904b05749b8481ba696260a3ccc5170f3119ce3b786728ecf057c3b347b78ed61eda40cc76d26f520560ae93908fbb0b8c98046e98eda1ba2372c76d0dc904b60ae812c82570574095412782ba049a094c15d025104be0ae812e8eab1da43aa47578ed21d5a3a9c7690ea51b9e3b686e68e5f1dac397408982c20222042c161010919c63b7867081db057c07640e982be03a2075c15f01d51cd63b587348e5b1dac39647338ed61cca3e1c7dd0f851e963ee87a49017206440547f390321fca3f2c8190fc91ebe40c87ae8fe320943f847eb904a1faa3dec8250f79200e41888028ff720c43fd47e190621f823e6c8310f99202641e88088fd320f43f448079092201a2f2c81b0bc9204e40a85e49023204c2f2480f902217923ecc80f0bc90e5e3ec83968faf1f5c1cb4dc98eee014c3b8866282a7056c0a9415582b60552043c161010d055e0ad81569077058c41d47758eea4c8a48ec77312390fde0b383f6903f059c40f43af82ca0eba6e2c33d0cd501360b0804c8ef716143bd4dc18ede4dfa6dec48d1cb9026e0b3809a812b059c04a409382ce024a04cc167013104f60b1813c812f059c04b413b82c604ea09cc163027104fe0b1813e9b6f1dbc94e40f982ca03e2079c16501e503d60b280f48e9f1dcc3a746f58eea1bd2379c7750de51bc63ba86f08ddf1dd437746ed8eea1bb23b2c7710ec91d363b9874c8e971dcc3a547498ee61d223a3c7730e8d1ec60b287b09b4b0d4c99847d5872e1f543d9c8310f651f6e1cb85e526761f6a3e8c7d1072d364e1cb87dd0fb5348e307846907b93176342860a8f8321243e04b1d8c521a3c3054ae9803e01a2565c20b031d008e27e8c5d00451b6e03a80628bff0a540be40af80a64a8478d8f5d00a61dc43bb86250cca02bc0f987750bfe132436d49f98a8e127a2ffc77100a61ddc31286630beb10f41e543b380a6182a057c05325421dc43bb86250cca07cc05780530c4a0ecc349860a8767014c3ba87710bf617b41d9868d254a1b621d9c0530ee21ddc3128663087a4b52029c6110c1e2c742fa83b30742014c02c82190eee1dc433489f91a4610f45748acb0bfd35f614582ed04b5357e2b5841295d32c7430386050ee61dc42b4871c95972b2c2648ae8963b183c58e4d5d85da4b2a6adc53509412c763088b1c8db74a9c36d4c5d98ba3d7258ec60d163a3e926acc31b04b535460fc817c9a5707140b84d239e3607e47984b4f82de096258ecb1d03e62d3c2f685fb09fa037c78d8e9d19db0a6c0be4b1d8eee1dc4334843d1639317e02281f080a7014c2facf9d0c0a4afc77840238ee6) (ReplayFast.packedGroup 6 0xbf670485f7074e1bdc3a6816305fa52b4a62c10302021bf450a54ad8dee17bc1cf87650d5e059c0b18a83295a530c07f887d090611dc540864f14f152b6a5f851d05b217dc1d386f70e9a4e3c3b585410a7a0564a564b1982ce22441178b169507058c58c80ff15054e3e0b1938ea987059c448848308ee2c5c3278b0ea97f058c0b2892b01fe250a17ec6f70bde0e7c70487650d5e17dc1d3874d02ce056430083b102ca19fca6182fd162a23cc6ab89b51aaa354c3b5834305b2147411794bf0f1a4a6c6c98149028a5306026811b01d10bf60b3815905ea0bf4a5c80fd16922d2c44e94c1168d530e0b3815902c6059453f8ac31582222449a8abf05ea0bf4a60c76b05b214741178d93297f20dc37354bd958203f45a454bb81fa16445a554b982c605944a780fd126952d63b682d90a3a52b66e486e69c1317dc1d386f70e9a059c0b18601076226e4a5794ad11e6382411794b69c13058c53f85f7074e1bdc3a68d570b220d0c58a85bb06da1da40ac8601076238246c9885325ca1abca5a94b78cfe354aa5ac15902ca26d40b388f30bfa0eb424187db0a3a1bcc6aa4e09962a16ec1b68165136a059c47987690bfa0eb40ac82cb05b20b4467c8d55196252cc6a984830de6526c35786cb1a8e4b946a6850b1c1152ce30083b10cfd52c6043877d0fad52be0b186ff0df64e62a56c1630df24e3e9c78b1aa9571a3412d54a985b60b0a867c4b3219d0c261848258a85b5254a1654a78a5603e2a52c20b0315528e3128666a943166409f549f8a1a16c42f2549d8c56103a02ac0552815526e17286a10de9526611d809aa92f189410881c2a6cb4d949fb92b2a92b0f6c24383dca92710442428412a923186c34187370e49523e1378258a91b09dc34386aaa917357c2b586090959522612c82db04b51b462f485eb0da14f46242868f25721a3c78d93d10955521e259849ea90b188c20954838d0618a439b871f0cba4c1a21bc16702c60e9c30085f7076210c421b54818642043a99ac3ad073e059406b933501b151c6a38802e886f10dc02b547f89ae1282a3ec4c901b151ee26984d51d4551e60b282bb01ad51de26a84a0a8d351a47ac5475875a0ec4a39d46f28e300140d1546f8bfa059c300816507e200baa36c16700d551ae0b38080a8d315ac75c54679c22002476e408382ca020aa32c16700d1518e09581530f4e1e6aa30d3a12745517e9d7812ea8bb16ec1b681549cb70e9c1d683b1073e396aa2dd4571c41516609693710109515e0048eeea8ab094406b54538bfa17bc30a86170a0951463438256a89f016c71d544d887a01aaa25c3ad074e0ec41cf8e0ca89312bc12e80c2a84b122ca12544785c60b6c0c65445865a0c241605443822e043ca20c59902814e7616c851d01d6141e9ce80868a07141c2f48502a87f11f42c38810a69f0b749a7543d8a4e147c1ed543b83ca0784196543988ba103a98fc3dd0cce19a431086d29eeb4c7c7ba867ea86f185c9e983dd0a420fea725c6111c9550d630a9308a867188c231840ea8630adc0c7542f89aa1272049ce7b012550b61fd83daa857165c3a6542982da062aa13c4890ca606fc0e881db0cfd509611a8067012d508e2e087170ec95086315837906e6070a9f2c62b06ea4f92a0fc7210e4e1a0c3a7541d8b8e506e1bb8764a8330dcc3b25417846e19fa9fbc5bd27ed5056248809aa827076c3205411a6b61ccaa07c625037d503631593eb037e0dc4119832ca817168c0a054098b3e0502a03c075003150163088217031d10e61f29236886b10e42f984348db31b6437094038a461bd2a00c617031d4ffe2a18404a7db082c312861127da05429fec5691e354fee0e18347037d4fe631286110cd94fde290882ea7eb1afc30553f38b2a10ca9f8c00702794fbe30b81c327db062c0df836f05ba4f9a9f5c62b03814fa63e28264a7cf08e41a3832ca7cb0dbc0e14e5f9d5e046c72f4fa182ca3e829f1c1630636043a9f0c31d0ae94f7e1058068a7bb06441ef802ea7b70c9408753d982ce05944ec886b00ba25329ebc69309514f5631e863f06a216843a553d38c2e0f629e8c51f279f170c1db53cd8792006c0bd84c901c20a2c06e53cb8d22096262fc23b18bd4f26149817aa78f026c9e2c235037d4f0e29186f2a78313e434584a8a77f0ba437a53bd813e14440744229845219d2094c03502511b4e2e283770da61d929ddc53105d603e29dcd3b9006a00e445e53b9946600dc43f53b78486026a9dac53101e94ece9a4874ea763000c0008140a75f34b407453ad8a621bd29d5c95d1702028450d469b8d360d4430586210e994ea62b48410a6871a2497752b98b2a166c255402380464ae2750c0231d4104ce01181328abf008c2af4e8d80463a32417c023105d1e76011879c8fbb008c3ee460380464d0a1dbc0230c050cb601183b686570cac1cc832ca74f008c0df818b031e075416e83b6a73714d421e8412a7333ea45a5539799be266c0508a60a72336c467480a313e54e3e07f8a84a71b188c305538b88ba104a9a8c5bb06da4d429c2c36d0ead4e0600481eea6ff16ec1b687daa6fb283406389329253280c0648928a6f71a249835379a6521d5a9bac56d02212b764fe8ae502022b729b9c629064207029b8c77d0f410b4e0f982d2a6df0b6428e86e70cea3e7641188328047)) (q (ReplayFast.packedGroup 6 0x59c0ac8163074e17dc0b280ff0b5e21f409089b90ed252cc540848302921d343a7941f0c4e052c541869d0d3e29ec52a80c30afe145c051880f1cde1fe42a284b48297058c08e80ff29662a042d7812113721da40b3887d090617dc1d381490e9a507c31394bf05b214740ac8f6b0dd214ec6e4414982420bf455b4123874e17dc310941e8243058c08e80ff0c020ec4090867f150104860b1811d01fe52fc17e85fd075a05940908123150651843da8a6501b6031c753875b0de5048e0b3816301fe21f4521805b090608bc3b785af297e056428e8de502c6059c1d385f70b062a143a687090292196c0378e488243048408e816702c603fc43e84830ede16bca5f81590cae19743308a7900ba05240918a8328c21ed45328a7d018e14443c541238a3a048a0a4c163074e17dc2c1857f150a29ec0a3c91f0e9d048e0b3816310fa120c117876f02b23792090c16702c6047407f887d297e0bf41c0836d029205141b483651372290c532865128c22a045418483273a004450e8e0902fe05dc79186570eb6530a08ec1690c020ec408e94b6823f16ec9c2411d82ca05a44da82f31aaa147416c879502c629fc0b388f3162a0eb40ac83b1045e120c08f804d06760cfc08e8121196230749cf800f00224c445cd411f82ca26d40b388f3162a05240a2836906ca4e7463a8cf9001e00449a78b9a809b051c241822f0fb60e5c08f812300f64e54026814301d1051e117814d0296051c1cb807b272a5302179c79502d205944da816302ce23cc58a82fd0bfa29cc17982d505960b445cd8cf9196252cca308d531372120c2dd93bf02ca26d40b18a7f162a0564350869f1a8e3ea42c5851728211e560b48b1505fa058c1d385f70ede1da43b58dd51aa626e47d487090c924eca179c169158229cc1798165136a058c53f816711e62c5417e85fd075a05641cb932b272a3bf45378b9b00221e646a387950de929be0b48ac114e60bcc0b388f305fa52cc53784831aa52b0658a816306da0d944dc946119f129ce0b1816914fe2c541d385f706760d0c65894cb1f5129be0b289b502c629fc58a85fd02b20e5c99593951dfa4efc3ca8d470b16145c05087db028e03a23cac69d1f52164439942f382ce23cc11794b31aa505a617e816702b2058ca5c816901fa0cd444e82f30b9a177c2ea85170a22147459c8b3f16921e543da89b914e62b045378d92958317f416a82d115ae2bf435093be94e717f41d68853108a1d5435786f10d3a2d2a3dac5fd075a1b0c379479582c60d6c1b08b0928c226e2179c16901fa059c44e833529720bf40ac816305e62b5c008822b05aa2b044dc8a73168e1dbc2418b2506b62c24a308b490f2a02247d687868f2b0b541158011023603b43ca87b502492c9616a822b00220e5c0c0807b164929ce0b3889d02b2193c3288b3300de2bbc23b8a7306ba373ca584ac1a9720b540b380fd113a08ac008833502b21da41b081811b260e5c08d885300f602242e7875685e705a407e8167113a52e417e815902c60e9c2fb8ac105e60dfc16582d905a22c245a48afd29662d1c24194611372532435786cb167e16cc3aa8851102e52eca65c69f0e9d53262fe83ad0de551862fe83ad0d8a1bca179c16901fa0bf40b182f306ba0d6c1b08aef161226e40bf8e090cae5184a61c5ef075a0e7c3b282bf0d221c92a30c75b1f5538261d385f70e9a1d3c3848e0885e705a407e8167113a0bcc537c22f14dd0bce0b480fd15820cd417e85fd02b2364c42282f315fa51845a493bf0d3e52ec5a5c733169551860b480fd02b22b0419a883685e705640b480fd15820cd49d193a12972027c17980ec9ba303b4592c11b01112b063b78a6fa9662d1a179c16901fa52e40b3889d00262c9400785fd0c020fea178c031087505a6a5c816702b2058c1d385f702ca283c444835f14de2b0c3a781690d3e1a7452f80c3155e0cc416880a31ba252cc55f822f264d07b6985826883030044115946101d905a62fb83a702c629bc561874d0e9e1a0c507835f02ce2224a5c860107622b0416c851d0cfe2afc117848305e61c24a61833306620bc451e8a5f0c1605a451480110dd23d1441982770efa07c4018808882d30eb41d383b102d207b40d181810385530e0b18167111208bc28e82d9295b1db40ac88369d3f03140b982c29c1319749a442f382c6059c44483b10c0229bc56194b915820b6428e867f157e08bc3b685f7074e1d343a78683141e0d7c0ac87270c523cbc17988379b2620dc3744a6f82c6283c1af94b9066e29bc56082d902c6059c44481590c020ec433f8abf045e120c96f4a6f8e520bf45378ab78e423e9a537c7290bfa17bc1d6839f14de1d9437886210d061c92537c163141e52e417e81650d8a1b0c53780db018e1d6c75347778f960a7a17ec5ef02c60e7c0b286f71c121d9430682fd0d761b1436180db0eee3a7c18294b9298603f455b8a6f019a52b2a61c16501b62c2459f80cb295b4bd47484e9f82ca17dc1d386f70e9a059c0ac81630c020ec458a88f31aae29fc4da8d4d19f21dac2c883430a2216d416583650cfe354c11784830fb51dde37b85ef073e1d9435785f7074e1d340ac81650a7a151c2a094ad297e4e3c3b58e9f01fe530c3bb8b130a22531e40894c59006138a74fc16501b6058c5028a65018e3a7aa56c1632989) (ReplayFast.packedGroup 6 0x189c9d44b9b8d124bb25a5c20d27f11ede2c887b6902b164440a4b498c56104202ac35300a92d1e294949a967f185c1ee4b398c2e0f6a599c52d277d2c9617593ac9637125c9db4b1985d64ed258bc37328452c4e31581c2805b14bc0164b0f8d26096248ec5a512392c3629a84c909592c263438f4695df187c0ed8171000a06fc9a7825695af16743a6457b84fa05c22bcc57b0bce15e2561c611157f081c0c74a8589ba0f22541c68d056a095a540c6870d5129ce1d183a5253128fe28c86e694270d441728a0f8e9617c437a4a058b2e1d2a41bc231043120ce29486f48ff30d2c388874a8f97057c168932a8e5f08cc1ba817f04311ba61b5851101961ad40ba80eb05421f2c3c741b78e3606dc19246a385b21b9a31cc7f90f210bd62f2878d010d05a6009848102d217920c0d38901d504762c88734809b04747cf86e905ea1cbc026833f06760d0c60e8cb11aae1a8c31c8d47077e34f2026c6e90e5e2c540b18181023a3e7ca48883313720db45428a1302ca26d416c851d02ce23cc3b68159009a30741138836809b1ba4397815903022c540b388f305ea05944da8a8514261db416c8163023a3e7ca48883313720db428e804d1aa616ec31a863714e634f42c8873508fa4d6a397c2f5150a1ba4509876d023a3e7ca48818102ce05640b194b901fa0cd416c889d106626e41b0872f157e281453994af29761edc41c88452652364c110875715de16dc3298b32940b06043748159023a2a1450982f5066a52e416c816701fa22740b18f9f292220cc4dc83610e5e2afc3b686330c6a2cbc56e8057006a089c71887d7060a1ef40e6472f8eda08bc24192dc85eb2a143748a130eda04747cf94910302059c0ac816302ca29fc4448935141e147416c8833137216ec17a8333066e0cc451e8ac314be18e43518a9d155e3eb4a1f42f585ea058c3748a0f030204747cf9491106626e42dd8a7f06be2a145098165126a0b6428e816711121db40ac94ad044e08bc5028a3d157e29cc31b872f153a3bf423e858d101d0bd60b18181023a3e7ca4886e9106626e453f8a0f06be2a145098165126a0b6428e876d02b20bd4a578837140b058c0b3888914fe060408e8227045e28f431a8abe906717bc1cf89828dd304747cf9491030217bc0b1839f0dd220cc37f89b9130729f43b24833823a3e7ca488fa68dd32a1408e818102ce058ca5f8a830a3a0b644c1887d147e281453b86e9105a20cc77e88231b822a04319938f0b061cb2502c163140a16bc0b3887d297e0b6428e876d02b211f42c09382947f058c4c18a050b5e059c43e8181297e2a1454182d90a3a1db40ac853d147e29dc23e9382947f060429e8163130628142d7816710fa52fc5428a830a3a1db408e815915ae20b441a8efd102e120c54086330c6e4e3c51f873495af0604a5f8a8515060b6428e86e893070604a5f8a8515060b6428e876d023a059c0ac80ff0b0a22444c1938f15ae15242a08aff161a18cc1798b1695ff11f401a880f0fd2109256bc167112204747cf94910302058c37488331046370458b86330c6a015c5868add006e38c24c1c181297e2a1454182d90a3a260a560c6af0de52afe0b18abf01fa2d1a55bc61307e12a1608e8f9f299229f6340869a942706045098d5494e706040b1939894df076c0de4a1d81fa297a509c163297928460b280d893ff1854305491f918e00d451e483d83e6070a3dac1db03811e56306877e8e471a2c27a84ac8e13118ca4246a18d1a1a6e30c92ee8cbb031c16582a08caf18b430542fd8c96182a179c22f090637920c0c16302263b120a6c51d0e45052e9b880888293004c609414782ce0482091c2d5030104860f98068823b04740b181131d9104760b183a70bee0bf408e8121020604040a381491372048c1b0874d0eae28544258583066e3bf43994149828e058c08e81210206059c080887329662844241876f02b20e9c2fb81490296370441388170b0615fc50a8a0b0e9a1d3c384891e8297058c0b388730cba196c4ff806f1412017c724414982c6059449085110a3a28343da8a12828f058c08e81210202040c2d58a090b5a26e41d385f70cb6051c19b8331142a280434d874e828f048408e81030202058c2d689b90b56282433089ff06ba059449085a9141a1ed450982d902ce21cca598a11090608bc0ac92de8243059c30083b1024222440a6811d297e0524541851d02b2058c0908a050b0a052c0a389b90b5a205c41a82d90dd1051e30083b10cfe04840a5811d297e0524541851d02c628142c28159028e205c4138b17163219d20b4d29b0f1a37420a3c11d024217bc1cf85a90a7e16ac5898b0f0caa196c0b481470eca1b3430541478eb6051a0b4c45b1ed5051e2fe85ef074e17dc27e868f0e4a051c25541498296048408e816302d20bcc0a485a90b5a2c4c3da89b88297048430083b10ede052a179c12102c6281408e94bf0bfa0eb428b851116222c4c3da89b929662c6417986f30dea526c365869d15ea2bfc9c7833d013e0b441b3883c85e7059c4488163140a18042fb8031006a10ec586416982ce224430083b1029b120c0a54149823a058c0908a050b0a056440b88430291052e33f8b16829304740b18121140a1614a5f82fd02c628141d385f702ca1edc58d874f0d3a1a7c58880c3014239e2090c11d297e)))) (q (q (q (ReplayFast.packedGroup 6 0x4684ab18f6b234249eca8d8d3d21454686a8591a101a649e28d0d1a125b94dee1a38322a5bb47eca90921aa343184c9bd91fb24f60a4ca89471d8e6e1c7277dc0812a164952040d1a1010255dc30b8efb2a36034ca98928a9df7126406280fb1df6185c85790b32162187426b8bd9269242d277dc61725ba1174aba86270c3a4f4c29095150a020fec2f385bd00021e0a040d1a10c2a55dc040951b26124a44aaa928c89db3bec0058e7e8103126407d80810c2a42bca9490b08103185496e845d2aea189c9e984ed2a2a0fec0108080aaef46ec0058005001243c4804906b0966038c08d80a8a997085ca6551a1a34255dc0699206aaef4684a9080d30faa48aa8d0d57d2af6184c98491a1212a546c90451a18c2603ec24c95752aee13245ec91a0aafb55ec30993090faa55f2abbc61308ba55d41ec84ed000a55daabed5212a4a0c0c916557ba3e65484abcc7d5242555dea8a83faaa173db41df92ec8fab0a4ca92950b02f91ae6a148170824b1ae435b8ced02f61da410f87d5024955d622e83dca63b1cdc98e5573852a3542ab8c54529b555be6a28aad01fa2cdaab6c63b0c921c72081c627020555ae0ed87370c79040e3418102aad314d4a4355358d0654d2a74c62729d1530631394c0aacf0a6c6a8556584ba092aab1c61526f55586004906aaabf07d43ed555d82ba057c054555b8572084c0c740cf82b6057c06747018ed21dac3805559a85e0ef4a5755578c461e52aaac61d13fd554e77e8734a67f4cfc97255518d024bcaa78c24d29e21c0a4ffc68113fd054610593fb02a22b2c1b78326aa9f1cdc31d553d8c3e54f2aa6c61f03ba0c340e054e7899212829d6c4691a46501410b94e707b214849d683faaa971a1c3055549892a0feaaa3c1c50361551618192c682071cdc081554385da4b1aaa0c4d7093954fe18092c6aa430bfca9241038d561a9c9c2952081a7135c14b84a101a6040c95e553d83be10ac31f553b89ae2f62a9cc7410d5954de1f783d6aa6b1cdc35555338c4e4d22a98d28f26624a4aa97c41d20ad54b620e9058aa5715cc02655298c3a1dfaa93c61f0efd0a162fe85f7097a0a12a92c293049d48ce1819232aa470c0496552df873e17dc1d3832725bd47f62a291fca07b107481e55218a5212faa8fc14301a554763948702aa37151c18192ccaa334a6c4295517827e030aa8ac5f30bd612342ba840c9bab08343128dd4aa270c0c1275511a5ca055c3c08852aa1f116c311936507ba182c1cf83b10bde17f4a3582190a021b3433653098c4e4c22a86c24f2a1707cc1768b12aa131a0c8f255078c52070aa82c69125d1540e2a48402aa03189c96254ff891a50daa7ec629269153ee2d0843aa9f311a410b8de5280953de1058dd4a9eb1aac35294f385ca4f0a9b2c62326c953c6394825d0d5553be17f92bc885f10b421754ed876e157c25c84a4a55715146fc84c9255553ae08c80aca9d315bc208428582ca0e9c0b183ad050a030a57fc58f15fd2c5612386f7060215e4195824f019a2c52a73c469042e392c036802b07b153965a681bea5bb51ac96e54e39dee111aa70c3032431537e41e817ca5bb50e422e93d325ba2cfaa6ec2e10de91e36044878d0bc9536e2218404a9b3110c03254d7860206caa6ac0cd021506663fd84b481673c540cc8f1901661792a69c43d150d534609c8349299f0d4c0e054cd8422532e2318070a1bf12cc86f54c98966443281bc4b3206d530e94d8844905302cc41454c18ade104aa5fc4b7094952f6269849ca977063c16e818aa9730bfc0d854b78316063c16e81a6a96b0f941e354b3863a0702a58c2b3031d52be26a83c8a95b08340c753478a3e12fa27fc32d268e17f427f442f885e0edaa4fc5bf25b5526e2648b3ea8c30f7c21e93d2a88b081c0c4543f869a0d149f54fa982b63ea2a11c3750045507e10a818ea7f3004446c53ef821a4fba856c36f0659423e1f283c89d5b063c756818a95fb423c8564af5a78e04ca50ec36f27f1280657a8a1d1402040457e4a1d8206287257aca55196203fc57a53f986e250029f7c34902794fb617f824ca79f104ca4993cea7a3179c2f484c6a78f17cc2fc84c6a77b1d6c38e498d99422bcc064898ca76b4ed457d80c7132d4ede16f80f4a76b03340658940a76726540648af8a75312a49d484aca75b114c33c8de4a753164c26353a7821e15da9cfc46d0b7e170c6a941e983d2078c196539d841a062a9b2c45b08264d9420753998566095a9c7c2ed161d4cce99981cca70b164c2cd8410a70714a4376537f852e092a9b8c4eb09514d461e5939b09414d0e18e8b0ea63f15a467c93d108254c4629a8d52a5db151420144fb86360962262c4fb07b5130e26285f1098520f6176883ca5bf15d402652dda7ee104a847c4b3211d074e0e98203037d4a6630f93a695ff058457f414d82be05327d4c76926fd377e3b48dde85e70584179412382c2048a7d3c36f28893d1e0ad9350816b057c05a46e985921ba2753c15f29693a86239949e9c130584a1f4093800a024a6f2c60f263d37569f794009ba3013475044db8eda136a03ec34300f906de1a381b68cbb0d9432e4dc98c424d0a094c58f0251355e16893bc9aab52649e348258ed62092537c61f14dd284e34f8a1290670ba441946a38a3a1a8a6a9c693095934f69f6940499f3) (ReplayFast.packedGroup 6 0x23e1ba815b02c2226c0ac814128165104a8a832d0b3e169444e82311132129c1144025800217840b0815b0162023c012889281630d4c1a4888d03562242047c15b02c205042cf958d1131022e1b782c280870004021808b000605840ad813906a60074446408b8086057c0b0815b10ae24f402483531c49010e021815f02c2056c047834f0162215c0458e2481630d3c05880010271023e000883b0b3e023c0b0815b003a2264012958d1125023e02185e102be05840ad88571282023c11a8943035624fc1ba942507ee20ec2cf85a31296251c0ad815f06ae25546e28839100e20ec20a815b02be0d5c4aa89490bb6174c09b8599081a253c1ff86fd1cda12cc2a543f782b6057c4a4816110ae05644a994a1027e0cb44a3840d129e167c2d282e107fe1ab47bb4235869238920f6d53b268209641618607031504ee0f6883e8087010c00e804305be05840ad800100061ec409c813b11360e941a483570b3e1664448889f113250c444e849b0dfa3e5c6e88f908453190c24d8f8a8087057c0b0815b10ae010c1a9804907ee17cc09f404382c2056c0af88570bc206a42f18393071e0e0c2e9800f127a010c4a181ab127e1cbc1ba8235043224ec0b981970f660014754884d10420c143ab822912ae19444a8404382b6057c0b088570692010c71243f780920fda712c0030271254e0259528903308d433445e1a8463b6c0af816102b6215ca688e250c3e4f140af942302ba056c490834902b2180c85682e105ba24ec7b7893d02be056c4a989410bc2176c1c7881902be056c2f185e107260e3c31a89510cea3eb44104f6f87260e3c1c4800f03961eec3d9819a9c4b057ca11815d02b62484a6883491c4a251c2d193b09c4b508ca68815b02be0574490834902c2215c71295811279389620a942302b6057cac8958f02c2215c76d81c5037e5094a4e8e251edd56460af815d02b624840b0804310ad563e3128eda9c4b107471254d19db61894a11815b02be53440ae89211db60584ac88856a9a30584a11815b02be215c0ac8edb02ba2484ac7861f0382534417082db02b6057c4a0895302ba24842f085db071e564c40cc95510323eb441f559386a616949d8559183820d4cac0c0052b01563e1ba836f0c4a070aa9dc2bd058218540c553c584764f12a68c1c3038208d41a9832ca8473b6c00194d12845543624b953aa9a30014900859f276220ecaa68ef2a8471ec40b0815b0002009400e92011132224ca6894231cfa12a4253860928820434a67542382c2056c44c92012b1a00049d8942306a60d241ab950d038156360b0815b0b460ee444a54d1827650c409c94d10b4a39f41a7950d8c121aaaa18c7b1027616642534e7d9f2212cc73e4edb800a3b6a05fc2512b1602fc08a5423869e05029dac34f28114e4e25c951aa403057c0ae816102b6248400e8872a2c30b7c8b050ad85b642b28fec6151cef081473b51f985b6429ca1192eaa3af0854a1851698d0e09628b0c525272545763498eb70516095c12e950c931b4ed44c6420f8b2617041db40d3841e034a8add16522c245742a1915aa2cb475c2a485472385458e8b1920122ca15248fc5163a2d2151c2a19162a2d347f48b4558b8d2612aa9e7d385279d504e30f9412ab1318ac0df558784d60a9cabd558584ee05c2ac1c4f9056a037a35cc60d294507fe0ff86b8a9530e84a548b0ea99f533c0875581847601240f8557f961e4f2c2bc557d8cfe19a20ebc1d704de070430482588d73067435c555b8662556aabdc69304ad55e62d2813eaaef181c12b47cf8f9e214aab1c91d0b4a4d8409f55298b4604fa35cc1d12a52181435c555b859e1f42aaac0b1027955063e18852aa77090c04b553186220c743b2552983a207fc0df551b8d0a12aaa8ac375046e0cb2a89c52d0dd9543e34186ab0d4a14b417286f2aa1b038c05544ef89de53e607c80d6a9db181c3028411095612b42cd93cf8a3e4f3a9dec621277952b62c9851f0b7a0eda9e4c41d080545f6249863a9eeb14c406c4e6b85b60b8435347d58a620bac37942ef8a8e4b32092c25d0205033eaac86230faa53e4a76829301024daca92830105ee0bbc06793c91aa20b3c005917d09ae52b40928e6b1ee945f6a86909f1b92118ca60917caa1b49bc3ca927082ef05dc0e2819102e11f563ea9578a9ef524c2d1843a8fab1f54a7b5507aa1a05f2a76d55929da46eca7cc1a929ef031424c81730c1e543aa76d4ed0faa4692a76d3650faa3b72a59c61323b902ee02880bb281552b62599540a75b1a3ca7647938b721e4a6efc5b31bbd0bce3b782f29e8f1da47a3531f8c4e4c7a03ec76b00f949fe30a955aa3431844a5650a98d164e62853c6292965131630984c48e571dac395416982c205a27bac19503264c9a77dc4c907be0f5269ec07b01090206aac8080962b0834308818a959707e49af40d384060cb2040c08101a63bea50ec61729f2392c9d681bb84823dd2069d1a101a6185c95541518d064c12069c15101a6486ca77927882a305448d092750c2e186c3bf927682a3034c07d8499243649ec2a38b1517b1034e8d08d3d01a618a493c8f6b09ae0a5ca8f94f72145034e07d80c5048e0544853951b01a649fa0a8c61704162b2ca52815105ba187c1608399143a06ec9ef816b18bd429e853953b21514b760f995069a7b)) (q (ReplayFast.packedGroup 6 0xf0c7bb8ddb0d02091c0b280d701b21b546e48e9125ee38926edc28507863ddc0b282471bba035c06c86d5261205941238ddd01ae036436a94fd1bf90a160b280d71df237bc1428ddb048e05947bb80d909921b5476d8e949eef17f42f78165253d3d560b280d69df337bc6ed816528fa3d5476d8df91d7137be1428ddb048e059499a80d9099237ba76dc1631db537be30b824702c637bc76dcd5b022137be6f78ddc850b091c1428e751bb6059406c84c90966127274cc5350221376e0b28f591bb60a2c06b4e9782ce058c03a811b10f5376e7c98ddb0c2e091c0b1824f05da28240878e95aa663772142c00b05093a466ee8e3582c60e9c1cf93da9bdf4d24a7e86271bf937762f792de9bb7091c99a47198bde058c2fb860f0106376c088871925d215c26edcedf1daa37f2504c5ef02c617dc76d804c8cb317bc0b3860108da196403442b582ca0ad243cc1671412376c43c8039111a018445b487982ce058c43c806110e5376e0b1803700ba00d44fe4a099bb600d45044ddb82ce058c4608039110510de34492fe83df07bc6ed8ddd086e185477783a707623e2a6eec68b0d123dda6edc43703de185477782b31d2114060b28501133e251406689c08a03140468080c91601140606580c7164507be0f7889b086d07be7778437000a07142fe85ef074e17dc1d881b71f42376c30b8f970a022cfc21e8ddd009a541477c81ef1f22227430c94010d0e1fe4329863b082a10047228def1c5a385a6eec5ef0bee3b542b84ddb886e06dc7d08f971bb638d474b8e951d32110ca3d83ca9bb73bbc0db800b086e3e847cb85fd0bde1414300846d000a058c7d69201258a37bc6ed8df11bba110c9ec8aa301421272962d20100164b147378df71c654b1690080e327b23adc1458b091c9d480626a84dd1f293eb66f68e431ec639a47ac80e309ae4f627cbceef036e10dc34983a707620024524c1ef113b18441d4483b9c6a376c75b8e32836f3bbc21b80050bde0e9c30083b102ca3aa452481b701061a3c23680d7001207bc97f8185113906de21b8ea902c60e7c6fe810f022206dc41d4a499dde10dc1d6839f05822924780c6171d2305ac0c64a49838a3c040f98f97149206bc7484a49838a29240d78f36949313745244f97835e3ca2780c39f075a0b0421b8611031d22762fe860107f224f444e4a499c9237dc7b548d585260a6c7a648378d1a38ba15ac2b501ad1ace2fe83ad02ce058c30083b102ca06941fc8ded10fe24b40088a1e886f10dc41b816702c60e9c1cf806900d6197c21e86590d6601340888323258a3b7a41bc43702ce048479581c5035d10de7b58eef086e0e7c41b85ef0c0211b479788d5038a17dc52481b105da396476f8e370ae60bfc3478b4f1c8139660b1810e9493071472c48d5838a23542218ecb1e1d235646a84011412071400480351d96383a504c1631492016c50448d582ce23540fc8401001210747074437886e3c0476f8dfd1d9f1a3c7674edf8bde0e9c2fb839f1dbd3e462f785f70c1e54141d4857104a60132780cf01086f183c21b83a90d0e3e7a7c5c3a9270110de1d383b1086e07ba780cee31dde002430783a707623c040f74f778bde0e9c2fb839f064a15c40264f6f82ce11a40354dfd8bde0e9c2fb839f1bf93c062f781630bee04442b8871925fd3be62f785f70ae204ca771c163074e0e7c9ba93da9dbf0ca42bb804c9db7043c2b94ea98bde058c1d385f7073e0c949d3804c9cdb17f430083f89cb3013417681b09c4b17bc0b185f70222043c1908570830f0eb41d881869bfb0c8ca954de5a9b63cf26e8c61126c52c7e0ef8ef4945b1a249de4951863a37f24a7c01710d122767248167113925060878574927f07e40bc4133809a17f42f783a70c020e7c099493d9be60f947ad489d95d622744688061112522760b38a2c9137059c10b8068911f14d4176804c8e3317bc0b185f70ae615c438c810e826704cc194483b8e3217f42f78163074e0e7c0b293031f420c8c9ba9479253d20a62d2814090430dcc19445e1833e09ac2f047c38b8614023a7c277150117663a4874f0aa61674ac542638bb2098a3d8c6930dfa42a45a3827728064f5a37ec6f3278614a42544207840e062c1208de48d5b0d2c321c74928564e4c3a645e38a4a14ac25445e1aaee06322edc68d2731174e11f809a8b4729f433f454b8a3e16741db444b8e1a1d921fbc485086610d42d0863c86170c2c9e5439387fe160440788090a9d0e3e22581fd0f861fd2012c025240108d61e2844a845319d499c87568337181431d41358b4a0d5c9d84043891e10ca012c001000a056c0af8025008617840d48229027204d449e413986a607aa09ac15b02be058442b801f127600844a2800302b2003c0cd81350692250c08b81ab127e396409c942512a2252424b8235129652b44a683d7078a3b8a11ac16102b6057c42b83b90966251c774856b026d066e0af815b02c2066c42b422982c2056c0af802510ae0e940cdc00300424ec4a0589450b3e251c1dc894a804b000c012413987260e3c6db8829033504de2488432804b0074012408f847607aa012c0010f620b7c02185e102c2056c012888f011e04d41a48357069e224409b852b163e001425f92bf1e020c0476f413782b6058444c80051cb23be42598ee90d0a1aaa058c49b0a99) (ReplayFast.packedGroup 6 0x6e4359403b82ca060c35980d70516036426482b5010605649f1803b1d823b442508535093a1adc02684af0dc6094c12886a91d9900ee0ac818302ca1acc06c84c9010600ec73884a10a6a151c026831d1d0d00eea2b81590306059435980d70516036426480831f420eb41d383b1073e00ec70f8e0f094205f42a381f325d638c201dc65902ca060c06b80d9056a020c0ac93e30bde059c0b185f700ea046c439885510fe039407383cd1106006401d803d08e2089420a949d0ae60134444953104a216044458e9706723ea2359d4570432060c0ac93e31c2a3ae4734811b03063e8432c800f04321aca32cc659000237ca32cc2190cb237b410c80051dc919660c1815927c617bc1d683a70bee0ec40b2808301b2132432c8003000a1c640268a0927d615d458981f12796520c14447198306056418e8eeb02b2060c9f18eab17b23c0a32cc18302b24f8c6f18df1094214d42a38951009906e60b2818301ae0364041815902ce51b403483d328d6282412981b8843337f41e441b782b2060c9f18ec4830728440c182191e7a06dc6f5846d87ca3c1210cc21908b6060c0418f4302b20864315889b08250a160058ee08433516c0c18219050a390210cc2190a6a060c7a0815908da3ad46f28e2488db086429a81831e8217bc2fb80fb1bca15ca10cc1831e82059477c8eb501b2132410c80831bf23d0a10cc1650306086478580d90992059c0ac93df1c823d046fb8f3c8433060c77c8eb51e8217bc3008173266a3cf41428e4108da110c32c80751bd6000c10c465982ce058c441889701fe2432142c15902ce08440344219830605cc77c8eb5073e0e9c026832705da0eb40b28e67256a15147a18e951e350566a2d8159009a0e9c1cf8ef906463e841428ed902ca19641428e3b1bd222441d8839f1f4208642fb8601006210cc0f785ef10f21c64236428582b201340b183a7073e3b8c7d082849dc700140b18159022237a40f783ad07623b8c786c1a502e13b8e1d38159009a0e7c191816528a93aa6734811b1c29228e5b688a30026256a6f4c159009a22440b280d704a6094406c82b5073e17f42f78163074e044419486270822104c22d84fd2b1637a4732c00b1ddd37a62fe83ad0c0217dc26386f328b600c421d87370d4d22460ac804d02c60e9c1cf828582220c8a0acc16702b20a14231806a850b39247328285112237f47d081590932020c2b48ea91dc61a4c2b5839f074e15a4194825b0516059c0b283c9079605f40bd8d5100c2017c6f4801710ad3b8e4488dfd050a39947d081590932020c2b486930ad60e7c1d3832904b60a2c754816702ca05ec9ee83c8912337f41428e651f42056424c80830ad215ac1cf83a706523aa471e8f071d5e3c8c182890502ce3b8c448806107953b8e02f83ca9d533ca4a348e431eca0c147544e6582ca51f41428fa11cca3b8c29a84a11e593b8e0b280d70516356c6a88e469ccb14d42508f129657188c469c60d25b121e60b3816310f2234c5958be30066291a595c05b00be2caa0acc2850bde058c2fb81590ae64d9c2b841599ed6020c0b281591e52399471f947d1bed39961cf83ad074e0a147d083b11cca373e0b2865981ae0a2c220c16708332d340344159850a020c0ac869328ca51b432c865f0c150566041828503de3e8430083b1073e4e7c10c8159010614d40b381630832100c20a887900ae385220cc53529b50566771808303de0a1429a80c502b2390c6e78e37088237fc20c841e8883059c0b192b100ad107e719800b1c75106629a811b0806101495a8107083e106422082ed05f2055cabf87a704ba1f6495b8517014d3b8e1428ee31eaa0a2c14281ef1eaa058c08782511f4238f40bd819102e238ea771cfa10a6a058c08782ed0106536c754d2cb1e1d0a161428ea91db715ac2b78e909bcb060c0418de49d53060c142871b9db617dc300843303de058c0878ea90e2a1c6c3208f489db700247704dfd89922842142c183050a3d0c44dc53502ca539c06c4285874e0e7c19181831e4a14d41d6816501063cf4a2b8e13050a3d04a6d8e4101b2035c27c889b057d23ae5178925014628e2142c18301063cf475a85fd02ce058c30085691e9e0c140db8deb07e60f944758a750066053a0dbc183000a3b820c1c183050a020c0b28edb01ae0aec06c828b036e0a2c2648dfd1d72091c7718eb900b212642f78601073e3be4a34856d08da1d945a54dfd9ec6093c9568f2900b217bc30082ed060601347b2856908da3c345a541b7848e059c72193df1e523b8c9568eb883073b6c44d8165050a035c14581831422132404181b70ad637f449e83c89bfb00146fe41b7850a020c0db8a89927a001477741b79db6184414280830c02284427c85fd07e2091c2fb945b006210cc47b8eef02d64e740db48f782ce058c9dc8a8911ee00cc61241b98372182a7bbc1ef00ad060e142839f074e091c0268ef9064e1a3c19180830bfa059c300816507e23ddc06b8ddb005e060c9834f77850a020c49e839f074e091c0268ef9064e3c6c782c4c907913be60b181108e370e9c1cf871b06493b6e1428247075a0e7c0b28a111d2b035c27c82be9bfb093c176804d0ad20eb41d383b1073e3c141818eaa850b0a147c9816501b2035c264828b1bdf128429a8b930099376e1d6816707620594a384285850a))) (q (q (ReplayFast.packedGroup 6 0x58c4304187814e053c0b38163030e21840c18623081e10f422d8e15050a2b2441b42858c464b2c97d8e0e830f06a4053814f075a059c0b183a707620e7c0f780571c62385c7068183001638040d992cb1c1e00143088dd701c6061c20285431c4e386c34983a8830f059c0b2806100be215a0c2c61925f103be9e48f2a814f0bb40b1810f014e002c0778edd1e060c1475540ef829e002c2f785f7009a058c0c3810f0aee001c1d0828b074e0ec49f58b1303e207cc077817d1db103be0c386931ba1029e2f785f705da01340b1814f030e043c2bb8693075a0ec4053949d27d603bc22d8b4f034651bca2b800c81df2c4c1d08693030a4bda053d45705da053c0c383a102c6043c0538285056617bc2fb804d0aee2c3c2fa88970c4603ba44bc03b0d2617f42f78505275209dc75545f585da061c1d082b302c6043c2f785f7009a15dc587825d0a6a060c0b385f5060a3ecc7438e3102360a1c729946b00d63d9421e8ac88beb060c1d683a707620e7c7318e11023617d4a3582871c7d17d601d85fd0bde14149eb84af256d0a167838eaf060a3c8a053d45703060bb40268163030e043c01d839f02e652a42f785f70aee0e841458b0f04ba14d41428ed31d0e38c408d92b7020e029c257814301924f5c72984f528da17d47b2428585da013429a8183075a0e9c1d8839f0c46103c2318285060a398c7088e3f02360a1e0a18106850b3ac46a88e36830f01342f781630bee25020a7c163050e3bc40a782870306061c14284191e82225ca928f10912f093c14591a0850b053c1438ef90a6a225c44d8285290e399a44dce25113623560b18165093e5124126489b830651fc067862b075a0e9c1d8839f290e398474186150efe39fa44bc14f050e3894394c1831e8618aca928f13257a3e5430a877f1f25061e0a78729030e22441278e129123059c0b1888b80ae06d60048b1e830f053c1438e590306059c0b1828b036a015c0ef81871e920a4c78e41b58306384c7138293052e383c71786152a4e38aa0c3c16702c6015c0048001036a061a394c2870e33107420181631d310a1e1cf83a7064e053c2f785f7009a15dc58981f3293a10f40c1816702ca0a1c75a80651c824f7ca358f0b1e7a0f1c0bc83df07ca06440178dea850f0e7c1d38327029e17bc2fb804d0aee2c4ca4e8ddd050e1a1432f92f6850f0e7c1d38327029e17bc2fb804d0aee0a1ca4e44ed80123bd2143c183073e0e9c19385ef0bee01342bb8b1303e610f40b38ecd1f6201941818e4f2a4a4f7c78f414f8bfa0eb41d385f7073e0c94394888b09da0a1c2638e35029e3cd40b181650e323b3473f811b14f624ac0518a54829f38d43948e2b02ce058c02b81c51d9a3ec40a78f3489db1ca404e84ec91173d2c394ce91074e0e7c1928163021e1ca4a2d4861aa8e015a394c3a7073e0c9402685350e523d3c7928eb5060a4ad41428e668e533b7c02685350306059c3948f391d620c0c9668e3f28d63ca4035843d049e53541e547299dbe013429a87190e523b4ca8e81832a4a3abc0188685074e0ec45248ec90c3a1902394cedf0e3200c402683a70762222c30e8729038a07ac005814f10c11ca638c804d0a6a190439487031e06002c430488b809a14d477a92b5001639e2430c7190a6a3b4c95a8e868e330bfc1808ed28d6f15d40268b4906511ace106940e8cb3058c76d8110883315ac77c43cf813e26fa15ac6890db9094e0b78282843318a430793491f3d020e1d68167076205949ef808328da086412983cf28e1086658e816727be0864129946b056a01a40f9803b075a0e9c1d8839f26be3a6a15ac03b1d1e3c4c0408e251d5d094e041816727be51d210cc08302ce4f7c1d683b128e651ac504831d1e89020e7b780828373184ca93418380760eb41d383b1073e3a6a041c03b075a0e9c1d8839f1d3624f404186891cda3d6c0b393df00760eb41cf8f050a020af418e90a7169e3bba041c0831eb6059c9ef803b0bfa17bc28281830372086446a8f0b052e3c8210cc16727be0eb41cf803b058606da0dcc18302ce4f7c1d6839f00760b0c0db816727be06e4176949683730eb41cf803b058606e41278f4c8373059c0b284dd257a23944d38f0b002205ea0c1c16727be18a401d8ea31d1e060c0be81f325d6070caa18e92830700ec0b393df075a0e7c1618183036f1a4418e825a830700ec7518e8f052a3a4a0acc31d0741039e01d8e8b09ba3b42041c16727be379c073831d01061102073c03b1bc2059c9ef8de71bd60a4c20c408380763784145829b052637eca558dea8077060c01d83df1f42376c6f9808303063e8478b40d7802602a2041c1b701ce020c06b803b02b2060c9f185ef02ce058c2fb8165002a005c42a885701fe03f443693e110c1039e01d816702c605940738015002e21540dc8ee50012002c75441b987ca00ea073c00f03063e841d683b1034a039c777816702c621d401d800900160f9475440e78076058c0b28013124624ec0738009001605e46e7805b1bfe046c71940e782f2373ca2740d782ca035a01dc03b0016086477280e70076002c0b2818301b2132404181591dd6128429a8547009a0c7478140e7830600ec005815927c63aaa06bcf8f01ad00ee0c1815927c60594359808301b2132401d80e71c8e38dc2508bd90a6a394c18e804c81cf) (ReplayFast.packedGroup 6 0x19405380e729d23ac40848569009a0bb4a7481208213029c07394e90c4e0422090d54702c904260c1839f074e0eb41d88ec3081e104429a810909aa116c75c4109873e0e9c1d683b109423b0a041c0a701ce33e47c380e7014e189c207845b01ce060c04184d52866390a041c0e7014e189c6ad841080cb029c07394e903062d24a4e80830a6a15a421e80651c8e38dc0408e410d220c74975825b03e60834145817d1c7901960c183ad074e0ec41cf80651d8608641da8eb880cb4b3403282ed25b9039e0b3816301ce04240908e0700ae06d40f74121814e048408480a702ce058c0f780571c4e4c74715410981ce029c084841d1d763dc409081ef263a3de2090c16326ea3892084c0e7014e060c084808303de04840a380c9018e053c0b2cecd263a3b220a7c08302c64dd49b3814f1bde1c6c088414fa8da10f42008f66828f053c0a3412182c60594090892e8213029c073810902d207bc220931d1e6a0bbc7bc44419ee207bc79982ef8802100c21e853510f201340f987d282d3029c0738ec502c65202084c1631c6e52040f781088243059c0b2897300662192084ce4f263a3932073c0a7030600ec1d68163073e0594073810901060484220841d02d214f4719811b140e24bc72780c9018e53f454d8a6928a60bba29ec41d0306058c0a1814f140e051c08d81db1cf111060c18e6f1c8a046c142c143020a223c14341699c76060c0b18143140e046c72d412181ce042405381211f3d053e0b38163029e281c0198894829f059c0b18039006e21ca090c8370d0600c42fe83ad074e0ec4090800b03e21cdc0a784bb163a12a435286c70de5053e041818301f617bc2fb8573009a0bb418e8eeb010215149668e4082434c74090410981ce029c0f78f9f263a0424090c00b1de904260f78f331ee203ec01d8167074e0e7c20e93c9080214d42a2843d009a0bb41918ef51f1a06cc6a98b0903e61324145887900de001441d40e7875a059c0b183a707620e7c084812103de039c02b8e171c1a059c0b1805701f6029c2fe83a70bee0e7c0a78dff0e3214d42a2804d1c360c8cac58e2700164c74263414f81f6060c2fe83a70bee0e7c96692cb0a6a151470786210c22013470d83232b16002c9a484c68243053c0048e208213029c0b3816305da0424073808302d204844458dfe8243059c0b182850242512c142c183009a17bc2fb80fb0ae61a3c2fe83ad0012385c707828503e633b4a6c8e2f1c2a13d4306875b1c461bd436b4285801229bc713416981ce18a4176804d0bde17dc07d85730d1e4bea0a7c16702c6512c090cb1f00ad0426176804d014e17bc2fb80fb0ae60eb40b38163074e0ec41cf81a905fe07bc02b8e13161e389c0848e0d0d1e00ec2fe800b04ee4bfca2993a882130bb41d08b0f0d1e00ec2fe839f2952382c005827725fe1b549d440ef8c264bfa053c0ef014e3882077c121014e2244a3340e782ce058c7bb8e10814f03bc76280e701de3b7c0a780a702d2059c9ef85ef0bee15dc084828502ce51342004285829e029c07380ef1dbe17bc2fb857702d2059c9ef81091efe11047b382851ee111060c181650a8e128459780c913a104260c1816702ca10747bf8f71050a3d9c2a384a10212042c01a80c910d90a1601d83ad073e1a4c256958b095e0a1473792b704ba4d8c12b82ef8daa0b0a0b4c5ef0bee15dc0c18169083a3aec722814305de041408d8e6f050b18c47bc4169875a0e9c1d8839f02d20a1475d8ed300a63b0a142c28505df060c1778f67083e3e62177c183259a0bbc2a28f7e850b39149768e4682d317bc2fb85770306059c0b28693095a562c26484af050a374c7bf8ebb1c8a050c966951f020a251c44a85410a7a0b2c03b83c10a3605a2142c5ef0bee15dc34984ad09923b7c31282850882540c71b44418306107c6fb92f91d71107e2a492cc850b394c6fb8fab1eca183c9b140ef9df214d409080e7029e4f8c07740e78242053c07393e31e5d039e090814f01ce51aca36843d083e0a140c18167074e0e7c9ef83291e520e841e582b309ba3cda20fc5ef074e17dc1cf86b6850b039ca36843d014e3b14a3582850a6a042420f8e5f1e1e0f1c1f280031bcd107e073946d087a039c20f8440850b2d24142441f8306053c073946b0062029c1d3839f05160e841948b490a6a042408580cd07963aa40058ee481cf048420f8eb1293a116c20f85ef0bee04847588b490aea1264430949d029e10f431580e700163aaa073c6930bfa0f2c26480e727521834aa5441f8242029c0c183a7073e107c1948e3f009a14d4966441f8306029c5a48535259a4ad420f471982ce06cc0f98405087a01ba0c3c54328fd051e0b3816315be27f401a888c8243029c0b38187028e226c38c81211c89234e0f981b28e3306a438c8ede9137051c0d481ef030e029c0d981f310f210f47b58897883a100241bc00b1dcd051e0538147036517d630e860a828f051c311840e828f07cc0a7843d08b6051c0fc88370be921867ac84191d7120de0a780a7030e188c22d9547074e17dc41b8f5f113a1904343874a906f184421e8183159220dca588efe906f17f4300800507e624f447b45f58306188c7878ac911a63c820a3ce49014e051a090c12103650a161d3839f009a3be41944187814e061c1428dff028f051c0d9428582ce)) (q (ReplayFast.packedGroup 6 0x574425885125c21ebc40b812d02aa11dc018805911c9171e1aa834b06a22fb41af8357145e03f419783a50b7a17045fb8c010d624b9c425885125c21ebc0aa815300b2017406280cd019222e45f5896f012e4edc018809d024d083e0b485a7018a2b6c07e835f02a61eac3d7880310a2171c5f98891093213cc5fb84ad0a1e138c10786b11801171e2d385c70b7e170c6008bf917ee1bfc3588754912305a42d381530f5e2144424858517f2116c1078bf718021ac49734849a8c6027425f46f18d3a1bc2260c0c506aa0d2c1a88bed06be054c3d492e10f021e9c2fc846f0be60d5c517815d065e163ca31812d013a00d445c8497092a122c5fd8bef17e61dbc75087d917ee146428d8bfd12de1a7444884f90981009e07e8ada803b0cbc3d492e1025a00c43c087a706aa0d4405284af11aa02741d183a5004e007216bcbf117f618cc95040278bf214c4297852501362ff45f78bf7004e1db45aa8ea105ae2fcc3e89425043e2f7207acbed06be03f40ad83a3065e0e940a98155018a016407a80f116320ebc2fc85090a5e2ff45fb8bef0eda03345f588491172009c04b8b5500620b5c096879f0ef21e9499b83971d421b9c10f8bf30d622f743308c0090931db45f6835f01fa056c197805b09022f7440792e1025a01dc3ed82d710922d5247bc479101e4b840968031006a239604b88b891ab232c4b780a117e9232e052809f12e9232602d8221010d231e46388c9153215fc54e48c98b02161c55748c78b16163c2c28d829137031c16580ea8703056c23b805d0701225624d85a9298d0e062dc878a86fb0e041be9458912314c417586f0911f1ad43aa488d911a223c4b480cd12bd223e06380c91721223656a893b01962b3a11ac5b10469222e3b585830b5a1be4a08487988b6164c251848f081e15c2439c3c501961392436c5b5019a518a361c6c32785112e1b9844a89b3120c26c42f985a20be200ec01d01f11dc6051877090c30324075477189020b443b8483b8b061cd241bc34506e2059a177c20d0c4a070c30891a106de0bba417c29b09ba03423f0c48b0ba51f7638281b30ea207cc3cb47d38ed214440af836d01924e923cec4a30d5510e621c90028e530cd419f833b17d91c6e5e2858717651c662a1947688a7114c0b44449a19e474a17cc0a301d90bde17b82f885f711c41ff844885f30be417d91768dc71b5483482ff20911b56182830120851ade1cb87790255196600a8088833316a424d850b033220421c9c5ab08e20e4a26dc2ed0e490526288880e80cf0264570806715b102d628485f902be132405a809f01422fe45f68bf517de2fec2d481010a521dbc2f2881117fa1e9494d93370fc20b640968a3f0062136c07584dd07d502d628485f9016a1adc007814918aa1b543b7809b006219646ec4149801e14242fc815f0b521b8c6e585e500621e9404d877b029222ea371c0e10ede307c62d81010a52030c08a8e548d6f14240af86b70b521b8c2f2876f0722307c08080c08dc71e9494d877b01da0b445f646b78a1230745fc82d1018203f456e44d9845e021a05ac50902be1db416c86b701da4e549d08835102216a46168a3f09b202d235bc76d0dc6132428485f909b600c46ec8dcb0cb316d457244db82be003c04d86590d6e1b542c285a90e321db440792e109b6027c5f780131171136e26d80c915ba04aa38ccc310026232a36acc2d0026231a35bc6b7185e120c45e46b7802611fc46446599856004c46246018ada4da405f8e02816f0aec27c80b7278117f62df86d08bef185c59f94950b7e05a2099c0d901be14ac099430d861a533a2f7c5a506ae04f22afc4a9293e12b22a5c3e5295d034e29a84a6807700ec069453d8076152a280c03b2a2913fe01d93ce89db00eca7644a5807647e2107c03b041d116e01d94ac888300ec856442f807610ba20cc03b1ba9102601d93ac876f00ec98f43b580764d920f4c03b03d10ec601d8fa6875b00eca1d43a780764fda1cfc03b28190cb601d93e685df00ec94c40238076008a143c03b0abd0a1601d8e8c843300ec41741ef80761e720dac03b26b1060e01d87dc82d300ec1db416780760cb20b2c76906ce4e8a0b1cdb11b661bec6a3414f88860f1a0a3c0df01b204ce16f80f88243186ca1a41098d164bca073c3391b2501969be8a6c809b1a3c252403b809a183c01d404d80ca0134aa58f9e80cb01947a28109024214d4a438e7480cb058c0738065021e0bb432c84190e51048677c8064809b039c02686010bee189c30e862b081204cc21d410982c6019408782ed022214d446a40659d8a039c0268f9b085600eca358e211c92019408d8e651ce900ee02686010bee00ec276843a80773d6c073861d00762a241e4403b830618042fe83f10992135426e8f871f462a240268415030600ec1d6839f078214047cf84af13fe4f5c15e40e7809a17dc30094570865029e003843281071a4c25d82790d5501961428182809b029c0c183a707620e7c07394e928b600c403280830212050c0a381eb0242053c191804d0a6a0a1c08d800b0306399c0408e70829f039c032808328b6060c0848143028e04840538627081e0ec41d3803103d654040c1803b0bfa0eb4300839f029e116c1f886111b920b0c28080051279053e01d83ad074e0ec41cf83d309fd048667c80a68213) (q (ReplayFast.packedGroup 6 0xd441aa83a50ede0a3a03cc5e90b4e0d541a5835117da0e8c28985190a1a2fd45fe8bf70de216f42e286af17f2300437f8754805b0cbc1d287a50f0204b42e3803100b2025a015c35106aa0d2c5f68357145e009c00e8bef02ba0e8c1978481005600b44b7851b15b617a42d385e706be01e402e8bf3036a170c6008bf70ed203242fd407982aa1eb43d3877d0fb20e54043402d865e0d5c1aa8351145e0d2c5f68027003a2fbc016812b013a0e8c01585a7074a2b6c07a8079057a1eb203cc4810bd2169c2f3815d00ba03d45f987a7036a170c6008bf70ed214343ec402d890228bc2f485a70bce05743d283f315b601745f981b50b8630045fb87690a1a1792015cbed145e009c2f485a7001e004c4b780f701f2031404e812b0f361e9c56d835f02a500761ab835506a228bc1a58bed07460cbc016802b117202cc0b4802708b604ac096809d006200d45f8801d001e03e446a93d10e8210ea00ec32f06a20d541a58bed06ae28bc0ae802d005622e40598169004e116c096803517e201e42d3801d180206d456d8bf306be055423b87ad0efa13644648bfb0ca22f7200ec32f06a20d541a58bed06ae28bc0ae802d005622e40598169004e116c096803517e201e42d3876903de16fc1d38adb17e62fdca2e801d08ee1e9c5fe87d90a1614445fa846792de1a7459241ef865e0d441aa834b17da0d5c517802d005622e40598169004e116c096803517e200c42d38bf90dfe07bc2a783fd0f461d0439e8113232507be1aa834b06a22fb41b0880b10a21d5a03cc03100f22b6c0b485a706be01745f981ef036a16fc5fb8c0117f21da437f8467101a201c40587810fb221440a984cf0ea9119e2a6854f09360ff46de8bf488b72fb45178169004e169c3cd93290f4e201c1f98adb06be01740a98bf303de06d42df8bf718022fe437f875509ae15321f9c79b0f4e2fb451780270b4e0b5e2e38ada857b1df426c828f97f6083e319867e81670d441aa852f12de14b45fe82d90a422fdc1ab8a2f05ae0d2c5f6832f01660266013812a80570d5c1aa8351145e0d2c5f6832f074a116c4b7802b0a1214b429082d717fa2fdc16c8099001e026c018812f01671e7c9d0876715b5026616c8027018100ae1a8835508b625bc0168357145e0d2c19783a502d2026440f809b00b2003c0158b5505aa083c04e80b311a9083e5f68a2f004e030409585110f362fdc3d386d081670d541a883a50132026c0158b55001e207c016845b12de0fcc263835106962c3c016816906ae0d54517815d17da0e8c19783a507321d0434e869917fa10ec1078bf10a3a1db416a85a707e219fc23384f117f62cfc23d822d057a02cc753828f17d50fce01684be81330084016835106aa0d5c1a583a3065e0e9404c800700b205a4517804707e613045f885bd09e21b4450084bf0f524b841d744c189820fca368c5a717da16f456d8a010b8f0d7c0aa44c188ce1b4222dc3a3074a14bc2e3402d86ae0d541a88a2f06962fb41d1832f074a17c42d0859d0e861d142cb8bf117f204041d787a10efa00b422d84c10b8f00a404d800701f113065f68a2f17f2040406181152185116e5178bf100ae22e401a8bed145e2fe40808115208d00b604e88d501f200b4007802916aa22e401a847d045602221d7c12d025600d404e88d5117200a407c42d78a4e14bc46a407786aa0d4401f801d17e60d2c5f6835f06ae28bc07e83a50afa17542c5858f0b0a2fd45f88bf90b7e116c0b48bf70a56149c4b78bef01920b640a987ab2742218400780130ee622e201fc35506960d445f6835f06ae28bc07e803f0b1e2fc4248848f090a22e45fd8bf300ba05543d688231b8100fe237835506960d445f68357145e03f43b6815d07460cbc093803f0f521e9c97087d902561464287851d013a2fbc5fb896f091a0ebc2608bf0807f11bc2f98bed06be03f43b6815d02aa00fc970880f0a32143c5f78bf703de12545f9805d117100fe5f6835f01fa0554237876d065e04b4095809d01ea25bc0a68077117200fc24a83bb17dd049e5f680fd0eda05741978bf50a2a203c2f292e10f0204ac04e80f511a900761aa834b06a22fb41af8357145e03f43b6815d065e0e940938bf705ae00743cd92e126521e9c0aa805900ba22e404c800f0b8e2fd428a8831101e25bc239802917dd171e1aa834b06a22fb41af845b0a7a2fe42e28c010a3f1bfc3ab42d786a20d540938bf706ae28bc2c585c70a3e2fd200ec35106aa049c5fb834b17da0d7c1ab8a2f01fa1db40ae83a3065e04ac04e82d717ea235428a83af01ea031400e838111710b5e1a88355024e2fdc1a58bed06be0d5c51780fd0eda0e8c197859d08b6147c29e8bf90b8a300416b851d12de0ebc06284f310910b5e1aa834b06a22fb437f835f06ae28bc07e832f074a22443ab412786aa0d2c1a88bed06be0d5c51780fd0eda05741d1832f074a143c09387a70fbe1f6423a847105ad1f7e1d2832f07460d441aa8357145e0d2c5f680fd06be049c3d588030a1e0e642c5858517ea2fe42e385e90a56149c4b78bef01920f1427286af0d62300438587648b8f0d541a88357145e16145fc857d0b8e05a2093c50f0eda05740aa815300b2017406280c9117225bc04b80990062003c0148bef08e60f141f587df0fc64b8440981270b16027494e8bf49123) (ReplayFast.packedGroup 6 0xfe5fa858b0bf2173428985150a162fbc5fe8bf7091a1b0c5f88c0106c200fc01383ae807f1e6c9948ac125c900ae00e835506a200ac5fd849317de00fc28c851b08ce2ff201fc35706aa0d44517801d00562fec2478bf10b1e12245f984971172124c5f785eb08de0574197803f013a1cc43d087a50efa01dc2f28ea10b6e16ac5fb8c0117f21c2c322887880ef0d5c1aa8351145e00740158bfb091e2fc424b88b9006a124c5f7846f0eda0e545fe80890d3a20cc00a8b54807f0cbc1a8835506962fb41ab8a2f003a11bc0158bfb092e22e42478bf1006a163c2fc849317de00fc2448bf30be605749e384bf0d3a2ff43b685e51d4216ac5fb84a317f100fe3d2802d804e04b2015c35506a200ac5fc802d0b5e2b6a016c35506a2007403b803f17f900ae00e85f90be60d5c1aa8351145e0d2c5f6807717fa00ac37b87390e1630041b0802d17e2163c0588bf7094612f2016c46f0922121445c8bf3045e16dc114402b86aa0d4403b8bfd003a17ac23785f3073201e4248848d090a22e45f78bf3045e14640158747084e19d42b8881d0932128c4008bf7078a16c426f86af0d621d94600402b86aa0d4400e8079090a2fcc2468bef00ee2ff42fc85eb0be60d2c1d18741016a15c425d84a3086a2fdc05980010b6203e44b7802b005a300205ac35506a201dc5fe801d00f212145f985eb073202d460085b7007d01e61aa835100ee2ff400e85eb0be60d5c517839917e2163c03c80b3094615c405a8c0101ee173401f40f787fa128c1ab835506a228bc5f8858f0ede00742fc85eb08de0574aab84fd078611345f985b729c502d6aab876481670d541a88bfd003a17ac1cc8bf7016230043b287950caa2fcc2d8803f807e2b6a058c50f0ede0074237835706aa0d44517815d06bd01e61aa866f003a17cc3a386190c7d01de00e85f9074602ca00ec35106aa0d5c51783a3003a162c5fa807717fa14a4059407786aa0d4400e85cb00ee2b6a016c2d917de2fdc3588bed06c228fc99d882a80570b641cc835506a20d5c517858517f2170438587650d5e175c1d38a3e803b0af41aa8351005a300400e8bef00f22fec23f802b06ae28bc1a5832f074a0e642f880b10a4614c45fb896f016a1c2c3b286c10d761bac1d4874681630d541a8814d17ea14240168c01003a2fbc03c8bfb08fe00ac07b8357145e05741cc8bfd02aa205c2f287d9106a209c3d2880703de2fdc05887650d5e19d41c686e681630d5c1aa8351145e0d2c5f686f70e162fe408080b083df0d5c1aa8351145e0d2c5f6832f073214944b788d501861dec0f7870b17f105561aa8351003a01e45fe814d005a300401580f706ae28bc1a58bed065e0e941cc815517ee14944b788d5018607bc3858bf90b56083a0f7c7650da6444435786cd0d46095441690e725c20c0c095415586aa0d442da8ada829b0d541a8802d180200745f7807917f611fc01583990a7a14a40f7852b17ee2ff4385896f0eca1abc9b78ea7044616c45ee866117e500b61aa8351005600b40b4814d0a520b5c5fe414d805600b40b4835506a200745f7807917f611fc07b8357145e0d2c5f6832f02aa05345fe43a79f3a19c20aac50902ba148c2988bf711aa16cc04cc5e50f4a0262016c0f706aa0d4400e8bef06ae28bc1a58bed065e0e942d0859d0b2e2fc45fa8bf90a2600b20a6c35506a200745f78519005603dc1ab8a2f06962fb419783a5029a05a42d0859717e200b45fc414d86aa0d4416b834b17da0d8400e8bef0a3201e45fd847f01ee0d5c517815d065e0e941af8bf70a4a25bc46a815505b20574408814d1bb24e84117803101da22e4007809a86bf16cc3588817106a1b9216bc35506a200745f7807917f611fc015859d0a7a05a45fb852b0b661ac4753896e857b0d541a8801d17de00ac0b485a10b3a0a3e5f883b917e9083e5fa850917da28bc5fc810117de2fec23f815d12de235405a877b17ee1e8497085231046203c5fe8dc10ce616bc41888b900cf003c03341ef86aa0d4400e8bef00f22fec23f802b06ae28bc1a5832f074a14f45fb852b016a25ba03cc01d074a01e433f835506a22fd45f78633024f0ee45f8407986aa0d4400e8bef024e3004015864f17e611cc324864500f22ff428c80f706ae28bc0ae83a50732167429e816917ee14ac4b7867f0b621cf440887650c16200c35786cf10e62faa093c35506a20e94093820f17e1049e1aa835102aa0d541a8801d17de11e4015834b17da0d8403c8bfd0a3203dc1ab8a2f02ba1f6499492e50d622fdc29e812715b500b623c815d020216b401641b58b5a3b1a0aac5bb15b501e607b835506a200745f78357145e05741d183a50cfe01e43a0863318021bd459286ef17e21424294852312de235434d86bf08f22fdc5f585b30596032c1e840f786a20d543b787690eda2fec6008bfd00f30e941d1867f0c3219243a0860b0d761bba015c35506a200745f78357145e0d2c5f6832f074a179c2f4802700562fc407b80790ed230040da85c117e62fe408983ff1d7a188c20540f78bd20d541a883a30a2614645fa8bfd01671a7437a407988f2009c2d3815d005b23dc2f280590f020b5a015c35106aa0d2c5f68357145e009c2f485a70bce00745f7815d005622e456d835f005a214c03c80b30bca11cc5f981b50b7e300428f8bf88167)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac36a4263918e0ca419280fb048e098c6008ccf19d6338467388e314c63364285849b0b52058419f83ff1ed2141a131c057118e098c5db8aa10dcf242461e8d870dbb0b3c052869580662f5a131c0b90da2098c5bb82cf0d291b464668a4118b2314c6268c4502c211f4052849b07fe3da40cc426384c641d41ff837d955636745e182eb814a0b3c5eb4263867236845628db317a6246423880a5059e017c1be826284ab062412a825706490956175805704aa1b4467d8d111a4e304468b8c71035602e436ac3ff20c11b4602b86d1176e2d9c5ce8b77017209240d5905c8da3015c46386d11a8230f464282490356468a368c2c701721a540ba904a8d2b294464780a517ad0bae02b8b87199e33ac6528c6d19b202e40ba83ff20a906d60da86f30dde17c434a860b0c5a19fc1d286210da106d61d583a3058a0bac17282e905c219fc31686330c6a182c0b886952a261bb42f885090a4614a43a587f90dee1c1c34786910e1e1b540da86dd1986333c1dc8ce08dbb1b746838d110772347236ec6dd1a9634dc1dc8d408dbb09248d941b58dba06d437387390e9e1ad47d7474f82be26944d4849b1dd11ce619c85b30e7208946ef874319e60ee467a47438ed20d849bc955a8e731da439c875710a2214c6c9821d0e861d1e3a385810b0e2f1a3a3cbb50afe2ec23a1c769102e00fc23c8baf0ca62dba39cc36106ce2e22373c5b30ed21c743ab88510e721b9c5c28b7d0b0211e440b473982be1cc64c983b913291b9e11285b30e3a1d5c42987691b260ccc4c780170dcd1c761b08367192d1b9e2d987690eae213442993a11b2603ac19980cb192d06d63b481b5044a1b9c6718cc9132e32bc2d6858108f2057c1b083330fb506d63b48b9117661c6c4b48bcd06ce11e40af81b48dcf0ce411286e719ee347c4d383610b5a057c11746e78ed20d9c3738d4d1a7626cc2d6858108f2057c3ed46e7849246c236ec7690dba340465e8d6d138234cc5d2815f0146089499246dd8ed216cc36e8c99194e2dec4c88367066608940af86de8dbb1b9c5ca8b8b17461b745d346e78672089438e86e719fe1bc44df471d9a06270c378c15f1bbd1b9e2d9849b23aa3ba435a8cf106c208ba36ac6d5187a30cc372c3b918991b5636a8c0518522fbc6158c130dba30b236ac7690daa25dc6238b631872313c5fb815f002e161c23c85ad27120be236ac6d5186e30ec6038c1517e21b7624d86b50492490a36ac5b30ed211e41dc8c0b12ea31241b386b502be16049a946d18e961d3434a83a88c5f1684317874c8d9f1c54a15434f86da1d5205dc34f0175195646a86548d9b1a4c158867504ad1b0e2e286a28817189c20546b18a522d1c98782568d471a0c30d871c8a4b1a2c2924699aaf619d633783a08ce715742f585e7089a354c30e85c30f0519c6584930f0e9d19be55f818f288e20da331c4a3021a030a0a5c2270295198634287150f39195635493bb11d517ee30386a887f31a24305861307f117ce1ed87c307b11786088811706920502232c0dd27761b72229c46508a5175e13c8a828ba309e4a2845cb9aba09622e3c5bd0aed16fe03894d301bd165e161819d02cd16161ce82ad034915e615185e08a5f17e4997452b8992037a292c61309ea147e256851d89520f74a4a85bf0b2650f40b44519844a0ce41cb451586920434abc450f8596032c07440ff81fe04aa286c371065905260af814888830d14220450788fa198a270c5b10a22057c23983c50fb2200427044fd813e0cec6ab8d2d025513a62df848502d10d7e306835e897b096425e825a89b34d84a9e86532659133e34584ab0952154427481688983045c0888349281512f616d8b1327d64f9401144978c2e0632243c803109911fe279816888f701a43f0807088cf3e248bc445b800e545a226cd5309fe562a21ac2592912008a1f9c69126d2129427d43d18cda0f743a88f3e876717742eb945e875f34b409743a78b66223a1cac34b07650cd619a80fd0192518a1c8c0a10b164ebc095414b8cee00cc0a5438d8482168c9df435f8eb6188433242d981fa04aa16bc2c902ea0a82166c48111910af62398234845f1da419886ff0dbd08a63a5956306560ca434a836f04ad088e2dd80612a21083e972954103f907be23a92ae82ab0c54393837704b505362c88343025904f6193832b06e206fa093d0410daa412208ec36f02cd03de1b7832c81eb4bf41c88395016b141c07640b38f0e1df49d08813072203aa058c349021a04fc09e932d0af2026634284bb095101e61b9898280ef0d0c08e403f8b6e00b62398816805705742c8935b0f6d009e1218818803b0d541a8801d00562fd401388b9092a124403c4027805600741a8835506ae28bc1a58bed07460cbc016803f0ba201dc5f7848d090e124c5f88bf317f600d42db85b10b5608bc6008bf717f21c2c36186d317fa2fac166802706b6373203bc32f07460d5c1a8835506962fb400e802b005a00fc5fa807717e61214093407786a20d5403b403f945e00fc5fa858b08de057404c80b117e902665fd876f013100b65178bf5005a2fec058c493091e01e60938bee805b23541d185f9013a03e4007832f17da00fc5fa858b08de05743b7802d006a2fc42428bf300ee1f643d380f515b501de2dc8ada805b08bc5fa858b08de02243c292e10059) (ReplayFast.packedGroup 6 0x956052837f053e26ec12a8cfc86ff27546888d4105a2143c065835b04921ddc3c7429f8b1602942d9829f134233cc1b0833516050a7e3b4858b014a0df46ef884b109a214497093a1007e04ac0e689cb01f625cc4d786530aea08743bd8c82853b0a741dc8aa1125e29a40518254853b2a545338a75053e24b2096c7690b664d4c1b0836714c9007673e835706960cbc00e837f025a0a7466783b919850dfe66483b919790bae06182eb02ca336a175c2eb14d62ab455a893114f60a7e163837d06ce032c124884d0f9a0a7a175c2eb071a027c1c3837e871b05744df89e9139a26c423c87690b66163c1b09352870f027c1c38d8704aa34221c3c09f05a2163c01c812f0f3e4e842878767160d0bae4f08d191a8a027c12490e6825b298c52c8a570ed216cc38e812c853b162c2d9871d25ca212c42692e12742098c05081cd025e00e464d42639326083e1dc8990839b02842874165932a331c52d8c9f19c232ec0af858f06ce03fe3b485b301fd04b62c380ff88f24d4a033c20f017218d43198b2514261abc3a58a050afa17c42ce85a5277e1bd4061817107360b140b2812d053a019c492897712ea25e446a826280cf057c0e68c5314762fdc6238c4f181a1da41b3833b11aa145c2d692e526a6048c425884d10a611c446292e12742364c07f8799043e019a0e6c51105d630045178beb06fa23540e642eb81860bac51c8a3d11d6098a175c5110676235486582eb06ff302c12a8c4c864f54641be42eb85d6126c60742eb8a22032c28783910f1e03ec994832706fa31640808c22853b2d545b38b5716c628644ac8b611196142c12ac37d039b5464287412d817218cc31a8a050e9615f42ce85a502ca0b140b880c30d5e04b40e68b8714362e0c5bc8b81275625743b4833f007216cc28580cb05d507360e68a29144e289414e8922839b0ce401c81cd014a04bc3cd879f26524e8412a895f12d225ac1bec3670eb1095628b888d01d107360ae8bc7171e2f145e589670b5a0d9c06585110ed2027c1d99352825b02e43198635140a1d2c2be859d0b4a059416281710186089412a8769025a0ce40e6815d0072073c3df87b90ef24cac0978367014a027c4d241cd867208942248a6b12621bc4556412d8d5e04b452f8a5d14b6249c52985ad0a16126c1b380cb25ca121c271412d8ed20b141cd86af02ba0cfc01c81cd025a04bc07d83270e3a0df46c980a110a633742d692e486fb2664080898e839b1da4162839b0f421de43de8397039a1c740d4839484ab030c12a8ceb19c2339c531899d194a142c24d85a9067e00e405080cb1ce60bae1d98dd884ab089412a8ac5156a2af449c829d8936028c8654255867200e40e787bf0ef204bc052809f13d105960b880c302ca36345508ccf1b220a746c34165858a05c412a841102c909560618bf1146a30dc61d88cb1872126c8824165818609540b28a59153624bc53483390de105960ae833f05d6332464d8cc71326059428580a12742143a175c33f02ba1da41758d0b1b0236241b380a522ca1ada175c15d1bbe3434684829d814a098e24d90ca84ab030c1c3822517662df45c68bb5176228844b180cb014a142c24d839121f61524884420f874a0eac507405780ae195c05cc67f074a1d2202bca13036a1abc375869d0b460e34305839d04360e9411e8237048618b43178171123a50ac32292f32aae191c05c876900ae083c5f18bf1146a2d7461a836b02ba0cec167934c841f1da446386af04c616b41078329064a03ec12382570d9609545238a9911022a5c54d836b02c20baa12ac15d067e0df414e88a9176200cc12a437d8ed2318c6648cc711b633141b582eb8a1611dc9a9429d867e05743b482cf04ca1f243e28779265604ac1b580a51901083e1bf820e84c7231c54e8ccb176a360c36e8906841f32a45cb8d3914ee1b74476405780ae231c0b886af04c6083c14e837d07fe0dfc4778cab1a8629e41758b9886ff1bfc8f1437da0ea00e401b887d0dfe473214ec37d053a0d841b58c74853b1da4973884b053a4b8453f8cb11a8e23cc052867686fb24345528cd5177a3664175c03705d50a76427877d265211c41bf829d145222c41be8b7486ff11c452f88e118d20df601c805f01090a76779955a841f1da4357820f147a30745fc8b65188605741b085b72676556a107c6af0b5a0dfc365820f06fa0a72107c8bb182e300c5ac8bdf00be0d9c0ba820e853b16b41b086ff25ca212c42688090f9a153c1ff8bf316be2f9460482cf02ea092414e437f8b5a1da41bf83610dfe0df4972884b1012153c2a683ff1882126c61f437f983622ec5f68a311832142c23e8729006a02946ec437d8b5a1bfc0808a2f143221dc0b0874284c7015c46381710d5e0ca419280fb048e562c12b86cb04c60df41bf85ad094e28e451d8a3709360ffc83844a78ed205742538bdd17e62fdc5fa836b08e2142c9a944a7867604b412a879b17ce4ca41b592e486ff28f46248bf9067609521bec37d123e0ffc8e2437d946e00d44604263a09e00e401b8885110e2224441849b07fe470a12ac0a5025a1e6c3cf93292616099c1bf82cf25ca4b9c2d98bba8173015c46382550d96129c1be826301710df65db8aa10dce333a05cc0b906fa1b44600437d8a0e41d41be83ff158a36cc1758bd28a0f32d46758c6d19b2)) (q (ReplayFast.packedGroup 6 0x1da42db85e4811330a40448039026a2a32073c15f253606d414f8d7318520dac073429f8a2e0be20dac7690bbe0be46b94123997626446308cc317de32e465b851702be0b5410f836b0ed211c42db8587101e17943ed87e925360cbc19f833301da295c653809d0b4a20a49f78031197e02e61ff842480ff01fc65d83bf196d01fe03f8123036a089405c41b5985222f46198be1184e309428b80a30022017c23885b70b0e03d205ccfef02be02e2091cb1b0062048c1128088824730a41df8c2481130b3c19c81cf0f7e1eec3de930b011235cc05182688113057c3b487d706d631ec63b8c790a2e161c23885b7102d01fe167897f12e227244de89bb043e0dac19c876900fe218c58d8031039e1ee4776932a80ff11c410f82cf02c2017c01b8d3d0a3101460098391070e18341bf83630faa181c302839d04360e941d5823d046e090c9e186f30dde05c401785f10bd214247768649011201fc09182cf036a25fc4b889bf1382218c4e4836b067216cc3b481cd1b264c2c134809d105201444dd847d0b0e17920dac29f017306d405c429f875e04bc14f88bc875f0b3c6b98c7b185235b43b4836b0dd20ce428c8cff039a4e543d980eb1d3e065a14fc2f90f1e4e84994812f185630cc5f085b30ed20dac704829f184904be1678339025d048e3248eed197626446308cbd11b2330c5f7836b0b6600443b48123013a20a40188051196e11f42c3878c8247004416a860501da048c9d083331c12329c65b863308621b3c325841280ff01fc05c83af27f226421d7c2cf036a25c4431892d014a162c34a41b5859e0044051890311a222f43b4836b06724c9a03fc07f10c623640da88bc80ff030c1d783b31976264452b82d5067e00cc03f43b39fa60ecc54680a312590ece05283ce875f030c4b88bef18662f8432a8a330ed20dac19d812285e30ee44ba42bf859e27544b9898106d61462044c0130c1a1f541b1837f07220eac9e18387047a05c4121802f0de617c42f48509057e0222162c86115ed0afe00a8fee8113192411e82431dda08dc1d2821b0c0a022416a8017057e06d447188dd119e237c2d9836b058a0274050887b105201441dc88da858b03b41dc878f11b64ca414f42bf918622e445b88c5119a0be42d9836b0f1e4ca41dc88bf053f18cc14f874c839b1da41b593a2836b0b5419c812f11ae06fc7f681ab11e2112c48a88990fa6243a097c0a326ee0be2044c243046e08f41d2821b10d6217c42d885d059e0ce4324867b10e21d342d9836b0dee0e52009c391070e18341bf83630faa04bc16283ab04864f0c37985f1002605840af88588027090c11b823d07560e9410d839d076602240e6801316c625a45c181b5115d073610d83a5047a08dc1218089076607344b48bb3170622bc31982f10ee107361218237047a0eac1d2821b073a004e33d874d0c92192c30786110dee0ebc0098b6916fe2e1c15f88a480271bdc22d83af076607345b38b5311420dac00987572a320be222dc3af12ca25ac4ad8859057f11cc02f836b046a4c8c3ab41cd867200bc16880a3039a2f0c45a83c50026402a0e6c3af0dee00bc1ca81cd06d60afc4518b711c060f1422d8fd4872b1da436f40898766259c5b98b8116c22f14168833901122ec4319874d0c92192c37b8bcb075e1da47ae4089915a004c2408b8105a22d8401b80890f0e4e844308ad2858b18343ea837f070e0e4409783b306c6181c33f864b0c6618d4324864d058a17c42f48523072a11dc5d88bcb12ce2dcc5c08bb916c22f1423c876906d616cc10e82d1078a0ce46c98ddf04aa214c3fa8b8f0e8e1d5c22382e10dee0ff437e857088ef1f541bf839506c60ee45be8b6f12c62d745db8bb305a2028c10e83390ed20dac9d193a10ece2b421d7c5b10b662f0a1cac15f12ce0ee44b142c58faa0dfc1b186f30dda4c3c162873f02d20e5423b83af02b6057c49d44778ed20ee45e543af88f20ecc1dc85a7039a2f2c5b98b8116c20ce410e83af0fb50ece289851b12cd0ebe2c38747171e16f46ef871a872b169c0e68bb116fa2dbc4b18baf16ba2e345db851302be11cc10e83391bbe1da43ed8bb30b7a1d1a1c8c52d0c1e0fc21c3c2410c220baa097c60d06c61f544b08b7b02be0b440978b9f0c664a84a0b821b074a08f45b686490c962d6c5d68ba106721da41b587d1265216843a685b7053f1bdc3ab412f8c1a1f544b0837f1746145c0af83630b0e0a7c33f864b0c6a1924326812e86ff1a749c1436385ca1a7c37742eb85d223a2097cb5b17422eb45b68b7b12c216dc238876906d60874168812e853f086c1d5823d046e090c12093c30de61dd45b68b5b174a14242988b7b114e2584168833902c211f412a8649175909563b4836b0b661f6a0e6cb6b06ce0d8c5bb41b5806e1dc2097c3390fb502e605c894f11f502e600a8011137d019e5e581751a39015e86f9222803b00746e481b4803b06d43578a1300ae1824340868d0d161af435d86bf164a02e4319863500ce0cbc1d1834b06ae1d1437a85e90a1214a429680c305d6007409781cd014a028c49941cda1d207341248d33077234ea0e6cd0b07723402097ce7d053a029412a83b90b1604bc61989c91a0e00e41d7850e825f162c2d981cd180a33c401c8361267e04ba0e6c58b06fa212c42692e1274204bc0e6803912e1) (ReplayFast.packedGroup 6 0x4e8414f83b9139102e605c8ccf13aa03b46ca40b9817233346c589d31a1e0c9c14f40b98172332c4e880ed853e530c6e240b98b5a1be4972884b109a3bf49d087331b8a0e1466489931936032c075404986a6059c1ac80491b06361c6c28cc70b0616b437c92e5067a211c399404986a6059c1ac800f01da060405c804900ff01fc0058140830306046d68da91b5e27843b585ad02be4d4a0c0c1ad1b6636e44f48d1d19c216a43b5815f058e032c0c041ad8b66065c972815f0712212c4f189e71dfa1be439940ed8b0216346d8408982b6057c4a5401f848219fc31b85f10bd2072c162800f118e030c00f80ed065a0d6404481ad053b2a645568ab501fe2a320d6c28f057e16cc0cb92e5109a4e84096847914d224bc44d8a06825b24b414f8a5681db030c0768e7d051e0afc14e812d14b211e452b40ed835a24c454c8aad156a2a340af80fe803f030c120867f0be217a40e5801f06b20cb407681ad835a0d6c1b08d1c835b352c1b38cf481db0d6419683ad034604540c781f302ce07740e2805705ee06b200fc2410cfe17c42f481cb058a007c07642299326264407f899c82cb00240f4941f034503b60ae80c30c6e231c12082c5001e0b3c0b28001000a068c03f8173068e26e4ab782290b66065c97287cf01d90b3e12082c5000a1122162c1a5034e507c1d641cb848219fc31b86190ae2103c329818f02d60072097c7690b66065c57f8479039606d44804123825e048a0e5c47903950af614782bd057f2a6c1dc8a8e857b16cc0cb92e510963bf415e81231b8a296215ec47908fa21fa147caa107722a520b2c11d044a059454c8aad156a02e40cb4165823a05946d68cdb13c20d0c1474165844a059419d8229051f0b4404f80c0845327a443489bf0902065a112c16102ba2212110c3b91981072e66188d908fa065a0dac0a51049065e2d98066825f0d0c09789d5139e26844c08865132608846ef412f81422092091cccd13a6362c54f8d0f019613f208ec11d024616242c58a9e8247047454c85911b0904762c3858d0b1e2aca076c0b9165a197468440b988f211f447d408982b6057c73e894a80ff068c17781ea80cf1da49a9405186d2088a00ec2410345004e00e86050c1a0d8c1bf83870026014433f864b0c6618d4324864d0c1e18440b8807f0112048c033828f06c60dfc0cb80170a360b540af80ed025e1da41b5811d186e30fc23c85b7036a1f6c409833b06621fac51c8c190b4a3a049f78031017231220dac36b0ed215f42c0858f189228e49f785ef183203ecaad8ae30f4e0184a2e411d8ed2146c0af829f272a4a6c1cb833b06620ee461a8a35182a11cc09a85a527de15fc61d40ed8a36057c1bf83630faa027406180ed0f1e4e8494d9329023a04be3728c3c823b0dac0e68331023a04bc60a8c1708f2161c09a412f825e0ee461a412f8b4a0d5c23985b7026a1d5c2c3857f0dee08a461d411d8b4a0d5c61b8c3f183211e42db81350eae160437b82291891019e091836306fe065c00b851b05aa057c0da8339233605d40978067039a04749d0809d01d9019e1bf80671b3a0b849e186ef1b5e1d041e2816706de06f46a581ab2349047619c815f0ed20dac0e687cb27421ee407681cf0396027c01881ab1d0229ec535834b05c204720dac0170a360b540af837f06c61f541128cc719c2334423c876906d616dc15e82bf026a4a6c07580c5036a4ecc66d42bf8afa16042c78cdd14b64fbc7408cad00620ccc0d59332857b1da40af809d018603b41ab85a50f1e4e549d09329072e20443ab83330b021bdc656822919b9089628d82d502be0dfc1b187d5057a1e3c9d0929b26520afc06183570b4a08941b581cd06660ee46628ca908e604d42db857f0eae332c37b8229821a08a215fc225039a0cfc19983b9198a29646548473026a16949f7857f19950af600b82d50a3603ac062837f06c606d41dc82c5199108961dc8cce836b148c28285030dda16f4a8d412386c60dfc0cb8017024606d463283b918c506d600b851b05aa057c1bf8339025e32046478c8708f21da42db81b501da027404f8a4b06ae16940a08031039e1efc3dc803f265616041b08c8b27de31ca0dac76906721e449ca93a10f72146440881cf06c216042c7803118e6322c28a8a4a8247146c0af8122832f005c28d815f044a087c091cbe717c62f945ee8be9053e11e42c3929b026902263ea8089044a087c4b6408986fe1f54044898507722602044c08901cf3fbc1f291ba81130dfc3ea808905e225ca044c37f06c61f5439887d5059e0ce48cd817501ce0ee44f489a513ae1da41b582e1004a364c99593c30fea1ee404489e081cf05d419c82cf0faa27544e589a10ed20dac1708025057e4cac9e187f30f72273c044c2bd03f2072a03fc3870c1a0d8c028867f0c6a05c41c8837f0c66184432686490c96004c3ea807f001e048c16780e7011225fc4b889bf139226f44dd83390b0e16dc23881971dae00940da419786d61da43ea81cd0fb61ecc2848197261e06d60ba899e81cf089410f8be08113057c3ea836306fe003c09182cf011235846128d6518ee0a7c19c93a1039902260af87d506c60dfc0078123059e022414f93a101ce31e46b58c2706720732073c29f2536161c28b815f08e2039c09a8c7e81cf145c0af82cf01ce04d40978c32826b))) (q (q (ReplayFast.packedGroup 6 0x24c21980dd082615d407d807d01da0d240278dad13c22ab404f8824809f022407e804f137e24c4060897510d20f14019906e81db022407689e913ce26fc4f080c11362275c37d83c524e103b60278dad1b5e351459b8d190df6031c1249136809f01fc07e804f185233fc6b980ed11f503f661f8d9d1216344c076c2271bbd01fe06480cb160d01f665d8cdb19a22634027c3c5227500d6328941b031d00961748034803f090433f82e9004a007c2848035a77e29f4379402585d21dd453e8b32803f090433f863705d2004c00f802501fa1aaca9a86810d0e1a1437993c30be217a43ea804f006a030c08e807d19be331c4ca8cbb19b6296c3b583430e6a057c23c8843102e16cc2d88ce10c9e334203ec2410cfe18dc30c807d00fe03b44f489e7137e24c44f089cd13621da437d85b308f200aa076c2410cfe18dc08e80ed01fe36e45598dad06c216cc04f8335167503fe1988735107220fc99493a1261603fc6d78aad0df6027c88840ff81fe2ad41b086fb0b661d5a07fc33105a2027c6ab882504ce135c181910881db047453d8d4b1a7235146a48d3106761da42d9873508f23bf40a4407f823a193c328941b081e15c4089807f01da34e46a28d491622350c63980c90ed61e4a076c33101da1f249858779107e1cd459d8ab3013e0b62076c33105a209a4132809f049229aa03ec6370c3201f4327941b081e036c2b88113009201fc04f8a6b1566282c53d8789155d01fe4f3894b136226943c489e280fb18dc03e8931071a278203ec637023a057c03e809f221d01f655a829d06c229ea01ac0fd2a6a1aac34382e901ee1434303807d28260cac07d832d06b20dcc34086f30be24f0c03f808901da013c08e829d006a27a44df89e101fe273207ec2e90d2e14a434d86f281db337c6638af9197633842c685bb08f2019a03fc2e901ee0cb41b9850d0d5e1bcc9e185f10a52013c3559535023a181c343807d28260cac07d807f018200d466d8ce10d6a327a060c9e913c21ad44d2407f94d62ab435a8ab4806b0b4419d809f0181009600f82410cfe18dc30c82e9002612bc35595350c0e1a0434386850faa1bcc9e185f10bd20094027807f00690306986812a80ff03dc286816b00fb063c0d1404f86a6013c03f4035895e030c08e803501da01f406089af13a606d407d81010aea2742060c0ed095e030c08e807d014a0cec16880b91a7e030407d81010aea363a060cd6301820f941ed90f080fb01f405c80fd077235da07ec0a506760ee469a80fd096a442487287ff06061e9409540fd8936135c6bc84fd01f615d203ec1ad014a05743b581b500fa03ec2ba83b9084227040cc89c281db098c05080ed1952333441280fd15ed03b6110882501f615d45004035895e047415f803528360a3c3b485b301da29645308a57124e295423c83372aa60522076c11901722a7c1dc8a928173028c1688dc5067a04ea01ac2bf095e030c01a86b5051e193c1ea840f01b615c408980ed017224d449b89210f1224aa05cc0cb014642e426990ba806b29a41dc8a66804b0ba400f8013048219fc25786ab0d021bcc2f485f127861f5434286870c0e54d431b8619004a0d641d68167065a068c1a98035031e194c207857101ba045405c4035895e09041ac816706a6030c33f85e90eca0cb431b812f221e00d405280a112fa0dac4ce4035851e0d841b58a42804b0ba400f8013048219fc25786ab0d021bcc2f485f127861f543429535006a04a4a0d802506a604fc00481df0271009600982410cfe007c25786ab0c0e1a0434382e9278600d41ed95350de617a42f886850faa04a42ba80f70c6e1864208812d292e00940b38139000a06948eb80b98172048a09cc1a7000207aa012c4af018607940d38025219904be28081e514e504b630c852f0cda14040ee872e825303dc120867f0c6e186408b8571081e194c32781c3025207a41d681a70272000c012910e825303dc1cc810f009e4d2a012c4af023a003c0128129014a02841148996825312bc08e828f057e16cc0cb92e5109a4e84096847914b2028c497403585d2007c00982410cfe12bc35586810de617a42f893c30faa1a1434386072a6a18dc30c80350eca193c1b9839901b6103c2b880b9022e0ba437985f10faa048c9f8813e824712bc061804901da028c08cc92f077224b2076ca590772295a05cc4af0232030c0898049014a02841314049a20e43ac85f8081218d00d62f485f1048219fc31b84af0c3201242ba857101f60ff4a19840f0ca602e406180ed221e04740b2815d024600d4050812e806b161c23e8035084a1fb43d2814d02520294110412f82ba161c438812f10d5059615e816102be2152076c2410cfe059404b40b986a604341bd816680930b1400780b8803f090433f86370c320ba40098b250dde1bd441986af0c1a4b642f885e90a461a6c344868b0d761afc0e582c5001e007c1a9816706b2012405cc0b90afe16242c38d8e817302e407682cf041e371441c883f26524e843a992e5053e1be42d989ea841f083c0af82e10b9e11e49728cbd193232fc426849b01965312170c769032e4d4c2d68ce2859f0604972884d274206b40af829f00ce11e466041ad8772271a0c0c5ad0b6636ea076c0ed077235fa076c76b01da26746758ce7198632940af847901962252076cdc5107e) (ReplayFast.packedGroup 6 0x1a2c68e857110e60ff440287f1013d024e23983c50b62057c3b5858302921f6477e87ef10021ccc04f854309bd01f60af876b05d21bbc02586af004a14b428485e90be2162405c8c0119860d04033865319b216c41e2847302921f6477e87ef10021ccc04f84df0dee0ff424c849b0ae233aa033c2e90dde0904306804f80ce063c17540358096009429885290a4600d40498dae8097183430c86bb0c1500d630686af004a14b429885290a46142430c8035009636b4672804f06ce4fd4690404f98a22d0c16883390146057c3b485bb25ca213442993a11b260a7c074821d001e031c648934f1a41012e01285090a4614a4298852d006a057c3b4860d0d5e1864027804b00fa03b46238cdb043a0b443e8932925ca16ec59b407d8c32009429185290c1a013c05c8bf70682087403e85bb15f501f6012852302be1da435792e510a6364c1658ca100cf1afc34d404b82be1da40258589017232f4633865319a616dc23993528097057c3b4824101da311c66d8d6d19120b443298d970b6e11cc973806710a616342c88d931b022ab4113890f05d6012c10b950c809f0d9c02780b927ea3462027d3f5194100d63b489e1132e27044f78dc50b1220e44219329006a0e0c1b5803f130e194c4ec40358d5e4b942dd894c805b090433f80250a5a14c429485230a1217a400f861905d2004c37586ab2a6a0bac32086070d0e1a1401a804f005a024c0588997138227bc6e285891072210c99481010ca601f44c380c113d504063b4866d13b2085c01f8161260221aa058c2410126186432085090bd217c40808c5119ca35dc19c80a3025219b46cf817f042a34840b3812b0afe162c6dd8abb0aea02c40988d4f01b62d0c12480c7216d04ae1b384730b6e0b440af8769007e04d49a987c92536099c14b80e882530b4419c815f0ed21424329807d192236ec0c0836b043a15fc1cb87db272a0f9c14f410182be1da4284858901722fdc65e83410cd620e44219329007e334c329807d18ce338c060c36b0b5a1be43ab40939b86339c05c89f0805b004c174801f048219fc01285230a5214c429686eb05d6013c2f495350d56181c01a8b3902e61a1434385090be2024c329817f042a059c19780c1023204a4095802d1afe371c6778da70ae2028c2d883fd025a143a016c15f0ed6162433580b90202210c66c85b1005904ae65280b91a5d04a60b3832f0b660474094812b194603f468a8d2501460b442b880e907fa04b63c787ef013d04ae3b4815f0b1219ac05c8843007e3272094cd050172326208ec6b506ce0b2c06580ff0f9e0a8208cc119023a267c4e380ff0247211c335411d8b66047441c866b135627cc07f8571109e0ff43f8809f13b904762d993290fde03fc4d189a9078a11cc2b883fd088d04664fa89fb0202277c2b885890e6a16c41e2847307fa20e43f7844681ff1ad41be40c182ce0cbc2bf849b014a03043b480ff138e26ac4ee86b5078a498207fc0fd01fe33042708cd681fb03240658b0a818334bc67789fb019603fa052c5a9093615fc3b5883b10863bf407e81010232205c0a48f57078a277a049c6190c8205cc2848797031e01f4049857f093616a406080a50ed620ec42180fd020204647c2881682330f8492d4101998602e44e440fd8df24a1a052c49b014a33bc07e860301864e5c88240fd98d62ffc0de810119650296060849b0afe03f405282c106de06f408c815f01460b4407f84b501921fec5a88af1043a073208cc9fb0232262a052c49b0afe031407f89fb1316029430181bd023326dc080c1ab0dfe4892052c49b018624dc052910481ff028c16884b50c7203a207ec49b0afe25ec05182d1096a1ffc94d876715cd0306197816706de030407e83390662308207ec0c117fe0ccc65940c186820cf419b8bec8127024c0608341067a2fe2060cc57067233a2049c0932722324c4f98dc718ae33a41b5821d02be0b443b49326812714243b585890e6a20e477e93290f82024c65f899918d233ac5fc815f06d608742d9880f03fa120402c88e10a5e10ac04b4093817226244fa897906d608742d9875703f61bec0d489b50656180c07d81b51269013e12085e90cfe54d43558607006a1a1434386190c8214242f8804f02fe1e5c03e809301da030462489e31b6233746d98c8b02be1dac16885b306d608746c98395108a058c03b8603155d03b60768c4b0672337a076c341067a2fd2060c0c102be03b2060c9e90182279a076c0ed189a36e46708c8f0ed620ec168821d108a364c1b48b3c81db16a412086ab0d0e1da40608c4b19be3234168836b043a0e5c11793951a920dbc30182c1156603146ab40c18b521be441d88392652047c3ab836b15d9024e6d68c4719b636bc4f08c891b520d040af82d106d608742d686f9072901f62f485f126a9013e12080350cfe18643209405031e194c10a8167065e013c0d3807d1672036c0498cbb19a2327c4c68ce1078a1ad48a040939672024c02380968127022400780fd000210cc1fe84130aea03ec04989bf0182252c43483c500ba4282049c5b105a201fc075878f0fde1e9c049809f878a11cc2234093964235cc1b6815280fb003c6d68c4719b636bc4f08d6d1b2e34643b5815f05a211cc1b3888b1b5215c4215950d121e089c1cb939511362cda027c32f280a2ce430c86410012)) (q (ReplayFast.packedGroup 6 0x2ca45788b35113e017c11a40518a16056c2da80cd0112341468a8c6f1a52239c1e2805b03dd007e285801f00ba056c2da80891a2a31bc0288d2e80bb0174501401f803e03141b383a70b66142c425884d1dfa200c27280c716520f1459a40c78b121cb2062cb51104a285a00fc50b02b616d41b2808902a6007c3d3858b10da0e2c3ec40c3818616d406280cd06ca054c3d587af0f9a21441d38bcb05ae323a062ca6b104a346a061ca0b104a2cea044c76b0b12022205cc01d03aa078c1ce86830e6e1a9430d937b27ae4b6405c86c10d4502ee2f885f9086500a6014848d22f902e62ca85730bd610ca053c34d03ce07a418a82828113203c77e872c80470de401140658c361cdc341823d050a059c3b1871e805314b41f8401daa6a1cdc34186a505ca007401440499036219c42b806110b900fe0328929019a032c490401f95522b3450a8a4f14e20d9c111401d8d061cdc352852d0a6217a498e80a70d46165430d871f003a126431e9535003e09e4a46831f062a15cc03e842b0482090c017800c803f1a0c39b86a50dd6148c29685310a124cc498e80a70d46165429a95350c361c7c1a2801d0c7a123c172825d0dee00b405d8433017215bc20380c5256619ec326844102ce007c1ac8065007e01241408003011220942338d76811302048d8403f813a0a0c0b6803f011102e629182ed1eea0934899403f81fa00fa024c49928fe0122053c61b0d0603a4305401d8c361a0c305861b0e6e1a0c00e80e90e3d007634187370d4a00746e487d4803b00742648683095254d41a287370d4a186c31e931d091e0b9437b80b9073a0dcc18c85a30c961a8c37985950bd215cc21594a106de132406d80a7229102e6a9a83450d061cdc352861b0c7a0b9406140a78a1214b400fc01f019a032c4a48945124200cc4aa401f925201742da80c9003e267c4d189ab0ed20216239802a80bb2c145808b0b006716c4239876b0055007639b86830d4a54d4172801d00533724379401daa6a1a0c39b86a50c3618f400e80290c161a0c39b86a50a4614b42988509263a165430d863d2a6a0b9437b80e90e3e4fbc019864b088220dc0428dad1b5e311c6448d6d13c22ab46cb8d19166e0d0c10e859100b9021607e80ed007e2aec55e8a8f126628ec5268aa314da28341a0821d00bb11cc1658fa8807f057405089c113e227bc4ec87690e5a00fc42140338436090411b824300ba03f40428d7718a227bc5e8891715760b5400b8033067e02849c340858ed61cb441f8841108a1fec3be84b5010a24cc51d8a27149a057c1a082d51b260dac55e4085814227044bb886b12d200cc240865880bb36b41128daf188e2f1464489e1155a1dac1a082d506d64b043db402985ca1a8ca488373068a030a00ec61b0e6e1a0c352953505ca007428480290d4603043794029803a17542e685092a6a09fc04e931d0c361cdc31e848f0d061a9417286f70b2a05a42e085bd005236b459b8daf0e5a20e499486f30d5e0d3a014c48f0a1216540b485630b7a159c27485dd0baa0b9434186f70a26145c014872d1082210c3be8779086600c440a80a72aaa254c4bb894d13b221ac02e82270109029e547860b156e1dd2014c2e51aee31444f7877507f25554014800f1576052c48b401daa6a09e413f80b92a6a0a0413f809d263a186c39b863d091e1a0c35282e50dee031c2ca81690a62148c254860b01d2029c2b9842b0c2219ec32694a1003a059c1ac808901da03f62c58589157503b607684b4811332240448dad166e36bc5e289e1188e087c1a085bb05aa0e52076c7f70ffa4ca4421872d1686047c6e140a78b2a15bc05340e98c361cdc324863c818f54d413f861b0e6e18f434186a505ca1a8ca488373018719ec0b340c18d82182a05cc0b90ec21a8a05cc5e90bce4c7430d87370c7a123c34186a52a6a0b942b385c10ac61c7c21986f30b460e7411b9361064502c685482b30c2a19d2052c159094a4d0a04fc31b268a10d40e04093847e01a203fc2b90556059a03ec26d04e6059a033c56d25ae380c18f8621254d013e13c9169013212ec31880c3000e198c2cc92e280971a2c25640358c2e062a016c00700120a0a012c68b0d35007e4d680cd12ad004e00982e9048219fc00f80250be217a428485230a5214c4296802d0dde1abc306804b006a01f42d9809302e62ce402780670ca605fc10a86d917361a2c06e809f00fe26944eb89bf129603fc1e280cd109a200c272407f823a01fc6898cff078a44fa04fc167065e027c05c80a50231027e19785b3013e048c972409f86da0d9c579404f804a14b404982e90dde00d403e860d0d5e14c429485090482013c0b985b30ca605fc04f836701fe0474426899b0f9a0b1c15080cd12a9027e68d89ab1946345468280fd05a2028c1e280e909ca20043c7409384820baa03ec2e90dde00d4025860d0d5e009429685310a521424120807d13f635fc6778db9009e194c6d385b1078a024c3c7880109ca03245a8409381460a7c287800f269e34ba03ec2e90dde00d4025860d004a14b429885290a4614243b5807d13d227244ce85891b8a210c033865307aa277c2d883c508e63d8440b407d85d21bbc01a860d004a14a4120807d01da013c012852d0a52012c6b986af0a1217a42f882410ca636742d880931b660bac34d8dc902fe) (q (ReplayFast.packedGroup 6 0x1a4c25e413b8c0a55d209ac135241653848b54135827604d41829238827745c4180917e82730d443a6413586060bfc90c4131814205a495c840c82571a4c09584bc825f05a49c284ce825b01ac00f83d8825703141838311065a0e7a094c6850751049ea1c85952715048e30c863f075a0dd41bb86688103185c25480810959047e30a872309ea0204254411d8ad613b208cc559082502862ae80a0821b10a42138168820f06740cf8166820309e48b440ff852a541a07ec485086503de26493fc81eb1a44310872481db17641a8830a81d74b2c6be8d5081d31b4ca0e83dc81cf09c418440bfab160e845878115017e4ed206dc4432591033626993508197056c0ae8106819314d495a40898112095a063c717162e1ae441040c585ba0b8cabd40c389220252060c42b286502e6a498411085205a205ac46102d102ce22f8168814f04f40e040a18aa205a202bc4af0022015a04ec60f2661025e35386ab0a524c3a047c5db05660226337825a810f13bc06f40858dc6049c82e830320c902062c9943d0bed01ee0af80b280ef0b742cb40658c3655aa030c39b0b09017e348815480bb0c4c087405b8af21ec202ac611040d012618381d6807f0b7407b403388d24aca017c34b0d9d00b62ca84e8805718448eb40298c4a074a011c2ff0365007e290849502d10056035846b002900762d582fb0b023bda00ac45702d10046341861b00220bf434187370c3654d400e834d0d4a0b94008823d02ce00541bc83710e3d005600e9535069a1a0c39b86a505ca004411e81670c361d8c38f831500ca1e5c30686f30be21a8ca7983170bd2094c1a68281095207ac996857280231cdc30d863b2a6a007434186a505ca1bdc00f86f30faa53cca8785f90a12016c011805d007e00b421593fd2982369402a80110066060ca109314802336940c8802f002200540af8017005600a403080490b6211cc044805f1235012655380491b45017e0af85b101122b1c64a858b0142017c07a4061957236fc024c79929861eda014c911156236d46d58d9b09021dac014402b802e0b546db90171fca400c4138081272a03aa00ac191005e02742408015126227944f389e113ae1dbc014c5b1005500562408161002a27dc4f6802913b5005600a8481045605843b78db7203a405c41384b100f61f9440b808707d6111496440119b4a004404e89bf138e27044e289bd02c2012202ac23b00e2025a008c15f1b4a01540088d6f11f635b46b38d7118f62c843b7859100c100462c580a1002223fc6ba8d7b1ad231f4593876b00c30da4064838080231dbc00888d111f2224c23a836900c223f40af85b101921e2a008c22d05aa004457584830169015643f8a9115162a3c5498049151900fe02e95350d061cdc35282e5003a016c011801f0de61424a8794f30faa186c31d834d0dee09e4a468055010a0dcc128831f063a029c0c1808f005e00cc866803f00ee24b443f8a9115162a3c5498a8d02be012624180298b6200a201fc0db0092005c05c803f1fc102e600b8fc102363f92024c06f013a012400a8fcc810b1cdc30d863b003a54d413c80550d06182ca4686a5003e53cc02e82e500b6008c37985090bd217e42f8950f0faa0d3437b8725018610ac58981eb262a023c10d802f0c1e00cc86680e700ee24b443f8a9115162a3c5498a8d148a29d40af82d50ede120c2d8858906ba4db203bc0c10ed601dc05c808510c503064e380a11ae102e641f88412742208c6e089c51ade00443cc4033818a00cc4538bab174a2ea45d08591017100ce01980c109021dac03b802b1082208c6e08bcf0b622efa019c8af115600cc45940c59446287c43a8a25144e28ac2d8847302c20222061d3d70ae64da41bb81e9086503065e48bd117822f542c580b8810b0284487890b122623ec2d88084817316c4179409d90d621544338863006621ba016d535003a0d3434187370d4a0b9401680ba80bb016c341865b0751016e34195350e6e1a94172801d0c3618ec00f94f30de617c42f4871f0d46543c04e805b0faa01741ce81e103aa08e411d937b005e09e4006405d8d0654d439b86a505ca007430d863b003e53cc37985f10bd21c7c351809d00b60d340b3831700b9027635187370c361a0c38f9535003a1a94172856f050a078c05d405d82de07aa02dc42b095215ca00fc7370c3618eca9a801d069a1a0c35282e50dd6016c00f81670ebe1c7c41b835e80b7109c21481690ac61d74351401f8d061cdc352861b003e030438f40298a16022200fc6830c36182c02d801f003a08e411881e103c61a0c39b86a50dd61abc30d863b2a6a0d3417286f70d82184c36486c70d4600a405c855b021a13a407d831f08660a0c237809d00ba36b46bb8dc301fa144c7a3405d82b620945138a8f154629b45568ab9149a2af416485130b720d94395405b803e00740f186830e6e1a94375861b0c761bdc99886c10c261b1c35180290172156c08684e908662d045988a0d168a2c8c5a18b3708de1dbc2db85130055007e34187370d4a186c31d84c90172030400f40518afe066200fd535003a0d3434187370d4a0b940f0831f0506027407d823b047208c410d86eb0c361abc31d86f70d46156c2b3810d02d213a410c846f003e1b24305401f8186142c00f8051018a01741b383a71096213c77e87f1018e) (ReplayFast.packedGroup 6 0x5de040805524f201540bb868b0c264d8c93a417780aa06b40bb81830d26068a0c1c055035a02042928182810301540bb80810d26072c93b82a324e9072e02a81ad01021a4c0bb81a3a4ee09dc2e5921a8103015491d808100aa06b40bb82950345020602a81ad010248ec90d952324f5068e0849274810306b435780550346020405291432ace486a040c08102ed068e02a923b034606b402a823f039618a4116423f9e76460495f84f72285072e02a921a8347015491d81ad053605dc02a8acb243618a40d19274837b15e40de41ad80aa47ec0d68055036b058c93a41ad80aa49da0d3c56b089905de02a83b52389056602a90a2823f1a4c12d94a90da60562041c23f010503a66a981a727ad020627b92bf0101015602a80e9030a1a1485840e980aa42ba073c693161209dc587836f05860e8c3218e6a81b3183c34983a901cd020634784f7254603649eb800b0aa6072c2f184c680ab3b3c29280810c1e03a434983a900aa039e5848277012e1ab458740558102015434980eb0c1e1a4c1d480e7245d020608f80810c1e1a2c1d481ab2295047e3078081023e05dc34283a9036a44d20bbd247023f183c0408055023e1a141d481b501ce4554ab9912c8253002c886411f80aa03a4040811f0c324a3c14a9573034648a208fc60f22a64a5c0d592952a461824116922e8213187c0d140818c1e020434583a9248a183c07480810d160ea402a810905264dac12e8177244d020602a860f0102047c09492510c1e1a1414e4129aace491c094920e823f0204307862518ba491a040c0550c1e020408f83a9035a2b2c91841ad8c1e0ea4ab39226823f015414980e90d0a047c6a8923482ef07e40bb8eca823f1824149956719da07cc088843d0802107414f40818c4a0202076c1e323b1020e04181010ba2013c18982df058503a630791db0d0a0ea48ec4081aa4a20f49af405581d21a4c1478617023e020404484e7055a4c3c0d6805518ba09dc3388005161e1a9c0ce871303ae055202ac28f035a03b40a8805481db0a3c30b80e900aa03b415e41ad835a03a41478693260a03a414781ad0c2e03b414441ad81d20a3c349861701120a2c04084c9035a01540058005221a406c75b914c83ff07fc0b3826f060e2c3a0dece7b03790af6074828f0513185c0d69185215e0a248a542b9a91e059a076c69304824bfc07642ab8c4a027a151c27715dd0a8600590d281d30a3c07486171e6103a6147811f01d106ee21e87dc81d30a3c02a80e90376058c92241bb82c6185c94681ef0376489a074d2470c2e4a440f79229001241fc20e8401087a03a214fc00920c50a761d4924c81a712bc069428fa40a1a140c2920281eb002482b40ed9c0a15b418f80ed01e90a26040869909920a2ca8f41bb8c2e06ea00ec47100390a1611980928173187405c42838b7a17f20c5c59303150a06315844c811f185404741118c1e0f42010c6250041015602a8111233503a630791a101d22d2a088c4192351039e30792f4813f356404f837526890156140919b0c2e1b34040869909920a2c02a915f223a547c84940558102139c02a845304fe476a02ac6170d9a447434c82ad05460a2c04084c90d260f6402a811102ce3fbc0738eb72199044604084f109ce0fb40b485550222562a140d1b12336185c0f791de8223167c088427f8aaa4e4a022c305083d0086307846900660844a51806d037e124c0108045293109e670c8e1d265509c62b692d704c702f41314267aa9201aa132d3310e6e19e40cd40bd817a0442131c1110b3e1782129cdc91fb5090e2cd84be848315b40338e0326d20c7c30080f505b60a2439e80ec847f18c404c810104f2198211dc53509b508e609984a8846b43d487b8a7d21e507a622181e884630a2c295422fa1221314859422d852a537c963422b837249e2077c68901dd08a600884af1ed9089e2599100843f0edc10f4225887a52d2110c60b296646ea10fd1cf0442189c066821e844714d4a4390cc84430ed48dd421f9b92477210dc19102f1086630385690432189c209949307a61164204421989ce52fa107c211281d081e15282568107020c3188101040e0d2ca154207810618c404c873f0b8d07f6a5284550ba64f7a0eac40503aa12820fdc42f0c7d07be18081eba67a395c0d941e987963c9c20241bb8c4a4e748d0820d037603a433241dd8e820ca20dbc1dd036d078e34383a8836b13dc0da41df84ba4e3a0eec691063a129412c41d78af20eb4ac2408f8d1a023a0eac43d2935074e269908e839b01f48b441cb8d2609dc5848b0f012e0dbc01787150e822bbc19441bd9d66059a0dac6850a3a1f1a0d6c693035713dc28e92a2834f4f4496d41a383b653920cec2770d0e2c2404b8061056201dc1a58258823f1a2c08f41998aa64e4a0cbc411292653ea0c7c4051ca212820c5c4a3268d060e91e8acb243906067e1841d202105b617f83012315059634584ab09fe012a0b1c611025105860b08163246645ba0b1c30105fe463a0b0d20f249e0c148ba40f38bc603ca0afc6d729ba1b8209dc13b08ba128c206415d8d16133c2ae84aa82b30dd433440b3889e02ca0aac34b15ad02d622880b482a7103c30283d881031a4c040414d8a4e14849eb414b8c46103c208844f014104ee09d9438829353ac08a41398c0e17ec09c86a4827f))))) (q (q (q (ReplayFast.packedGroup 6 0x555c8ed429d8d1a027a140c62304431a2c97741e988be4bc204cc01f0131078e00f91bb03c60edc0f181e92389078e110868b03c64bcc8d4422184421a148ed422183c607f48d48625051e47748ef860b01b2007c08f91c5023a55148af41fd81b2466a0f1c0d923b200948ec81e303fa46c48ed91dd23363cec965915f05da15b4a4841fd83c646c415191de83c7466c0d5c69301d5061e31181a681b3424c06c82e5030e078c0d591b883c7061c15c41ab8c1e078c8e8418781b20b940c381ab223600ac1588ac300fa474a0d5c6110d9a44720c3c2eb05ca061c0fe8693035507f6221829c83570b3c1744187a39e0366172808f05ca061c06c81ab050103668df83b5239603648f386210d2208820d5c61100560ac455f807d23c9061e0ea81ab05ca0b8c0fe82bd236e061c8e042bd857a47120fed11d056200ac56181fc835706ac17283b50c461844aa591bc83c7078c8e942f3803e499a178c01f24a90bbe85a80d921450bae04782e585ca46c2174d1c902c6471a172c2e3007e46a40f591de85c718448ec82e1a662476a16fc4d509a6451a16ec685051f110c14742dba9224c7416cc2ed2a8d0b5e34182ce85ab42fc01290bc85a3110c9ff40f781ee0f22167c611271908361f2901e838715ac10c403f8c4a083458a91a10d6600fc0e141498a6a052210cc6850432546a165c20d0d66468458a803f162508c61818bd90462093a08ac6270ade53a4a7b8114809b12bc026419b877600f209bc13703350b2600f9212858f4afc96b856d04e213cc27580bd15e90b163088f30844f12bc008822685870b0c10b8ae91c9507ae180861103d5073614c8ac88127024c0e642c39c96184410b8093296d07361d881cc8233046421d840e85830f9480742bf875a18fa15ec617029b05348ef42b9803e46ea153c4b31ed90a962a194868547548c8cd428387360a0a14fc5290dad0a7656491dc851f37dc5868404851315ac0b2428387560a9403e4281aab2448a06ac1d5239502661fe811e809f174404c80d5009d099e3428263896e4dc212dc415087a103211fc2630955086627f84ac8417556488e41fda3b601f603e945083bb47740eac4d31efa0ef424e41cba9d215bc26041ad8bda0f1a016c491005a01aa025c535009502de05b81ac809713e402541ad8c2a1a2c15d84f908c9052e086814a823f46ec8e291b1023e2cac8ee81ab89a6188c9a841a38a8e4b0a0c7c68701d504fe1538218823f46c431191cf23361a4c0d3821f22be04fc84987092866118c29a85510aba47648ed8b2b018202d482785e3096e013c9eb90cd09d653d495a863305da047a09fc623034e457c34991d923b603ac8d4813f050213641768535209e4ad48668153809e02642e8800322c1032609f828105da032205ac61d016a0434207414d8a86063a09cd10d22220044885413182a24a1a044c005238a00140448131024f049c000904e8263476404e91da825b007c83c4127a3be039e2a193c881bf0f0c11086892a1103662a181d4815f12cc4fc4089800a007c8e740558516037a00fc01f00aa13dc691401f8a4a036494781ab01ce007c0448173036e099c8a68089003e039c0db8127015e06ac005817304ce1324002813081cf06ac073800b025a036493b80d9229a007c34981ab047e002c06c814d0263022414d910d1d6e406a06cc01f03563b5406c40e7847e02240b9801f03560024073800b039604e4098927702e6039c0a9414d8992354c9d485350299039e00f8e2301cd054e004907f083a461ca8192908113007c0d5808902a606dc133920482a7015400280090c2e082c0fe8070825b04b402a4089835601540d1801f0d2602249028055003e06ac0d18693011209dc5848b0f06120dbc17680772b0a07140d891ea826313c4273869300aa117409881ad00d612440a941a3803e06ac0ee81a301ce48120eec055003e06ac12d813b9c464812096c45d291613c4273801f0d26015422e812d026215ac9e3958a827301546a993d701d2154409d93c7027210ea073c69304ee039c5848b0f012e0dbc0ee42678d2609dc57780e6829b053495483d683ff15e415681fe8113185c2bc80891cee0ec415682b884b73acc2bc931b02ce185c73b423f800a06aa057c055036e1a4c6a993d70a3e164c302809f0abe15dc1eb80af050508661368256835b0f340d6412780aa1174a4e813900d601c40238491024e4b4a0e5ced5003d06b602a84e704cd06ae8ec801f0d26061209cc61d0271049e02a845d0c5650e4093843b012201aa00fc0550042007a09cc05508ba06aa00fc01f248e007c30786850752491200fc1cb1d9e007c09c8219035a455a10cc13900aa11a447a935e8273007c0d19204803f3b3c0e580551a4613c4307803308d2068c34283a90272086413f801f00da07cc9af914a8433068c0e58ecf0d0a183c1d48139229654848c24139a24a04e490341cba452183c34283a9244d06b6a9f91508357103c9c5932d084e028496a84e72a6d04e614b933d241104b6096860500aa11749c58127081e086403584910142139c25b83d707de14b496a932d027104b6342805508ba55d4278812d0aa212e420685a129e9068e50e8054830707bc9494177860a05662a492b481030a5c0684055876a056402a81770102184c34581ab22850206040805524f1) (ReplayFast.packedGroup 6 0xf9400d921b006f10741e484c927920f0429a804c80370f9407b4019803a006400d80371f763ef47e4933d052a3f0c0128fc6806f3ff48018037083a3afc80f8301267a535ca9292c7051607cc0288025203901467e785bf1fc500de80a83012a464cf4a9281b31f960a2c0458fde8037006400e800b003600dc83383e507921324839907f0d0a12b42548535096e100c0288025210654fc8404051a10a0c040a39525207900de831801b806e006400e805107ca0f24264801b247501461f283c90992006c02880fb24f501460058051220500de00c801d07ca0f24264921b003710749e480d30781006600e80550032006c7de8fc92a463ed401b8fb91e760a047e340378ad61c2200dc05500320074801800b0036188c7f282ff1e763f6495a853504320594810401b8ad6188c1448219204654fc810401980aa007400c906707ca002c01b80850c4640d48228023296a093421e824f081e05d420a807b003500de31182251abd0066005801d00aa00641f294b5079210f4264948b21ce45cc01b84dd248e1a1425684a90a6a4ad41828133226d00de9238685023652d42d884c907ca126425684a90a6a12bc95a80cb078202a418284210846038c2888f51298d00661f2800b00ae0bfca5c95211e76008c126824f02ea006c9e68019006e0b5203dc0a30781015ea5a843d07ca0f24264948b00ae03ec8c540578016014486440559ffa00741f294b5079210f426492290d0a12a425783c1082a4c4c913401d80aa405c005805500ae007403d8fc100163f64259849d290e14d406780ff07820f14200900e81ff105420e82db2025033e8088181029101ee8018fc1019e3f64259849d09961344a43853501fe0f841dd81cb1fca0bfc011811b0a7202a401e810500f60b3207fc3c7078210f407f4055803a015483c83e5027208c40d083c08463107493941a1895e4a0400892828273189c1f294b5087a4a049418011095e0f0420a840e80ab002c00e8057027208c402a83e52062438c20e83c903420f02118c3e5046212cc12d94b5290e0f0429a841507fe41d416d907684b70f94259849d099652bc37b94b5290e0f04aae8535082a0ffc211825b07260bfc011811b0f26041212dcf7305b63dea118c3e5296a0f240d0849f078214d420a83ff21fe0b6c88041a189360efc201822721fd04e6005825b07ca52d421e8139095e068424f41398dee04e202bd221003a3ff4005906307ca08c402b84b3296a521c1e083ff2435015e86c90dd083a015c1e0423187ca436c25994b5290e10f40d0c3c10a6a03fe20a840a803b007407f924082db187417b840e81ff007417c82e901fe405a07dc30101f6093207fd07907ca0bac94380fb86024cf40d981b102ea006c00c8037814600dc1e0405187ca07d200ec01d0016439c0288055290e40142a1900080ab12cc1f294b5290e0f041ff923a80a3096c801401d80aa0be4005816d00a212cc130825f01f6521caae801d01fe4d744fc918081ff3fa4a859014803b127426884cb07ca52d41e083ff08e2460417d82ff1f024b2c00e40fb80a2096c7f280af203d014600580fb00a203fa07dc00b019e3f6407d902d207208c481540fb87ca002c0fa911080ab0be40d0800b01f603fc25980551f7e4d747e44055896650bc24e84c900aa405420e8149835a0f141e04055a6ba4cf402a8fde81ff3f5c7ee80e71f6d03ee02884b301f6420c9ae907281f70f94259849d09a2132c07d8149296a098412f94870782557420e842105f63e041c940518016014481980ff207101461f2800b296a0f240fa91031d123a1420e843f080601441e041f586024cf4380824d036606c4148828d03ea05d40e4826900361f143e541a185f2002c0d090190c3a3f642598149093a098412f84cb09a2521caae8535082610f41e383e1203e0bee180933d0a6e06cc38082912abd06860d0825b896655a412d41a1a21618741f280cf03aa52d421e840f082610542138535078212bc17d91110602548c99e81b329e20a2c0f9868103410bee88a92d52a462bf217cd22120c6002c86d84b305f20bec7ff935d1ff50bee1f283c1083a486a17cc00b21b612cca4385351ffa096e1f294b504b60f0217bc42725a905b60b682eb248105b60b690e7096602b48b9811b13f241a20b6c16d04990bae1268301250d0ba60059104829312cc12682ed0292521a172d4af22550b8e00f9141004a44f2168c07100d2122c6aa42bd87ca3ff215cc01f24c90a8e12e92a4834342cc2df914e811707cc2df408384ae022c12c404f809e020a0cec1a1033907f600f85f2805b17e401641e38c36553a09fc681027d063e00280d8829b466406dc2c301b1035684981e3239e07f406a80db237503fe2a18403077e4d7206dd1db1c4603fc8ed80db076a189430780ed235e08b4aa891ca81ff183c8ed8ea523b6036c1da91a7239a063ca9191ae81b7183c0a640d583c6473c0fe91db01aa0a8c07f82b9057a1a0c06d91b501d646b215ec0db236a0fccab8915e85730ae415e8011095e127426991dc857b47842ff81f9244d0ae622184050a6a15148af832126ae52440f985ff23c103fe8ed80d501fe0a8e15180db05a2479a151c6810c1a0ea416891e281ff476c310879481ab0f0c06c82a301aa047c8ee9573235103561e1811f01aa03fc8ee42a3a38a)) (q (ReplayFast.packedGroup 6 0x31490a40cf803e49aa062c69300920294004800b2812190c03d801f25122c2413b827f0d4e12dc0628e6b012e1b2c362805d213e354c0b38561015a05a2062c6930b9501ee024818700161a4c02480a5001201ec062922904fe050402e8277161e2c2400280970c8601e414190db24563ff47a9912a81930eb405440c580f6031453e9226818b1a84917407b819201ec024827f0d26029413b8b09012e190c0048b0f062601e406280cb85b2561203cc61902ce0eb433d9585057e08cc21983f70bd601e433440c980121a4c02480a525120ea493b907f035610748588401087a08fc038806b0aaa2814326813680f701ec349860d07524a22056c457004d0296137830880af05a4143846b0ec2017c01381668093012402b8693230e09dc57791848093015c052800b003e012402b90f1015a032c06482f08197007c20e950324d102b6004801f20d5021611b88368093015c052800500ae1a4c0428129161209dc1458b0f15de012418886431cd602ae0b381d101534b3cac2408580121a4c0548b0904ee2c3c577804905da0c443218e6b0d4e025c0b395830d9607446a995850a6a0a1495a8084815302a405583e5203502a6004907e810b4094966903a80af0014054916d0152015c004800b003e02b482f90d71ff2046c90b8277010a0edc58786612422562c20e84af007a035c1e040ad8152015c00482bd20c602b4055c3c909920212054c0a900f6461a054c05701521a4c00f82b904ee498c00887370d421ac435340a980ae02a41f280ab015b1884349800b221a2c2413b8795012e1cdc88540ab80120f2403d84c9010a41fa054c07b2035021608d93d71aa612bc29a80ad03be4ad202bc05724522c2413b828b161e05ec1b7832903220d1c2bd4057803e05cc02b8085015645ea042c057003e49a400f800b02e6021405480ab21e902a61828247036606c40fb81f9038a032c08d92b50392041429a85411aa6562c26484af22ba02a4056815701ca4fa43d440cb8012007c8368b091f4a5612042c01f0156403202bc057010a002c0b980cf019602ac86240cfa30e2c2413b828b055e2c3c1948347259e15ea065c17301561a4c88b80e3105e464434d918c810b05cc0558fe680af015c04240ab961209dc587836f06520e941d18347011706942bd4085801601ec88640578012002c03d805725221a4c042908f099208e202bc693001201ec075808b22b2015c94b408b860a24140f98085296a423c21e84c91aa614d403892b5204d02161828fc502b24ad480985350c46113203dcb0904ee0a2c587817b05da0644037cd2b0361015e34d928f1ea6406a013c209004e01ba02ac005002d0136019931c80734a3401292928037088400d402d88c650cc384802d25a900de180854303764ffa00dc60d145a1d6c2c9818b053e12fa00cc6830c36182c39b801100664c740f1816f0d4e14a425f85930c921a8a00bc01b002e00648048e232035006e00b9003002e3ff400c8017201200dc80f90192a46006c7e640378032005c8048fc1003e405c80f80e7201d005e01b80170032484c7119228806f006400b8037246e388c9234037802e00dc1da8039025a002c7118dc9206e421c24e95730992348c8134039807218847118dc90c1e002c02682952ae605f40f98111087a11a444b90a4809b49f4889841d080212cc24e843d1df60f0201cc01f1c464a0a01bc01920d6005c00c8037007212646e4800b24ca498c9338125254900e61db925a806f002c01c8499009a43bc87993c90a6a00dc87a404d8072521c29a8499001649949318037806e004201cc00b00721a3c3108dc924ca4954931926727921cdc11d92c68073494c92e925f2792004429a803785b600ce05d8242802f006401b801720ce41ac1da800b206a007c307803320f612cc842849d0c321324844877f1a46422cab990288067007c8398301267a09340d881b305220a34130821d039e1ee41528278802f00dc00c8057002e48dc00f800b0066439487680e721c500ce925801f248212cc9ae923a802f013400b800b22220c04a9181f52a4a4b1c1ef8033045d005e02a807b096612742648d23010a06cc0bc817d035e092405580ad002e00e41e0408583f242d203dc01f250d015600f952300aa03ec1ef803321550136005804d24d20c0402a92c724b601ec933405780ae0ed491b4057876a015c042808b24da49c4937861d1e76317408e917e81170c049639266810b49a403dc6af00160c0499e9525049a06c4145825d038a05c417184f92782037417394a680af496c005804d24d20156a4384b3093a16a4aae8301267a03ec29b824d03621c04148828d07ce0fa413081c70fb5013687c8301258e08d201bd06300320b2401b922100160134259921b26ba48b2026d0e101ce436201bc019003b0ed4909401b88ba05b200cc01b1f82006c00c801d006e400c0058055009a3f9417f9521023652e4011824d25964ad408281c9038e07dc12f815b0b5e055c3d38df50fa101562b6901b20323724a489543203901367e88f3b04a500de7fe801b8032007400d906320ce0f941e484c9257e37248228f3b2101006e00c801d003601341db83e5006e48ea028c19104ba05c2026c3b707ca002c01b83c909924afc8c082ff2a423cec011824f02ea3c6c9e68535256a0b5200dc019003a) (ReplayFast.packedGroup 6 0x157a042c1712b0a021206bc017043d034e34780d3278e12aa069c68f09563c6c9e8853c819b0adc1d640b9800a036a059c0db232901e631080b9044202cc31080788173005c06a821126ae457c00b950b239d02ce00b80b907fa035406680b3239d033605c8621019a005c11691e4819b025475240b98c4202e4347869a818b01243148017045a037a061c017235102e600b80b5845a4772059c21126ae083c24c80950d121d6c1af87970c6a10f42358a2d079615cc26485f10b2600440af40ab848e013a054c6070c0a55b2053c45f0aca521204ac095002e183c30691dd237607548e74095812a1844053919b09660a82053c095015252f405340a98c1e18448f940a78c1a1844903409f8012466a04ac61123fd011e023806a8123476c00b920480af057425b812e809f005c8d8800d002e183c0768050801b0034024c01723750036006801b802e46c2006c0170092005c0b9804300a2047c0b98017001a006c08082ed036607cc06a804f239e477414c92c8809f175c10591ce80370094027400d8d0e005c30c800d00221cdc00d805703ba473a02bc61900221a1c39b801b095e035412084b709724334358915f0d4e09741368273256e015c827842d04c9003600b800d14fa077403bc017239d003600b80d5004a43348ee91df0122413c0bb915f00aa447403b800c80ab005c02a80d48123005c77690cd01aa00047f783e51ea6447400a915f060a1524a8183c9279a1c140d981b10e06105c20d84cd032a064c1a08254811b0834a57408b816a154405c407784fe1a1403b401580021a1413f823909e613ac0b4808d002901de11f856104c601960b480910029015614d8b4d0399014600b91da809718740d3404987fa05cc08f4043802e4762020d241246e400c2a59132802f002400b403b83b64facac48065020608dc13d8836802f010400b80950092076cac481f302f206442bd817104f600ea00ec1db000a4fac30e83b7038604f41d2808a802f002400b804900a2010a00bc017003a002c8734043802e002c8854017802e010c02a804b052a0422025c01d009648ea021c0170096010c020822b00ab012c93a40178012010c00e8089002d012e004804a809b4544180912a8097012c00e80430112007c020800b002e187c0dc8019009a08b494282a52525013692082a52495012e00480770086007400f804100aa5544940907d251608b431493c90a864a32021c009009a4954020801d0016012c04f804300a9027e02692628097027c026906b0092498c934804b054a496a025c10905260a549e4913b0096499a04fc04d003a48da045c3a301150136026809f003a01540289274813f007491d804d803a0254026805100a9013600e80950092076c1079067083a3afc84d404383b6004402681db00ca0664021931c812b01dc00e805500821894aa88079845a4a2a03bc01d248901069448041003a0144923405f876e076c315805f029601dc2f88d5f2a9a1d2ca13863c80ef18ac0ed9589014e001410183a3287e3c3202fc55d03d101460ed861f038206fc17681f302f2014412640418012012201ec11b0806010401e853b038e0bd2024c055003b002c024801d0152186c03b805f063a1ed203bc2770206002400c405f80120014914805f00f20074054861b013e1a4406b83ad1d66059c33d863d00de109c03b9319051605ec0c8817d03e6091404a870908c61c2c3344077803a02a430d867b0c7a1a442fa871500ee1c2432f80c3048a064449f90b080ef1c54a42406f82ce19ec15f405fa45201e41da804901522cac281801d07ea002c261806f1656186c1cd831500be1bbc07893190ac6155c299810d02d202cc33c812280df007403c8b2b02e601bc34882591f064c62037c079076a002c024801d01523acc59585030d220fd426180ab04d6095c03b806e8157186c37780f102ce0eb4299867b0c7a4c5c39d87150e1a043405985c880f3001400480a9003a1a440c2804900161a8403c80ab01a6033411380c48157007400580aa81a73acc3488185013e034c06bc26b040d034e30d8167075a19ec31e93170e7602ec21980f90bd64a7a066d10d290e15148c340c5a4aa50bc8a240a9803a06dc05440ab9d660c7ca21406f85da094403740a9a44e02a4944409f862a0abc98c401d813e1a1c00e827715de2c248b4828b06220c1c05f813f015502fe13b916916121a1c04b81550e9a17c4338409f803a4a240ed861f013e56249f581f3017e0216135808527a902fe10d8170803b001406680bf003a034c06680c504ee002c15e80d715060b9206bd0db096652f491540c5819a0312069d229019b02a405f83b501a602fc5958623251e033493240d38012001402480bf00f209dc34385cb005a42aa05fc0bf243602fc00590db01a602fc152922c81a702fc062c049244102fe04f80a984ee45a41768b09051606c40e280a8813f002493b80792522039c83f4079a50601263498009009201ec03c809f09f6187c13b928880f70c7c2b680be80f301240c3807b003e031403c921281933adc2649311080501e602482b904ee2c3c189827f0d26029400480c9050601e2064c2770d260124587831305da029458480c9019f01dcaa395848193012413b8b0f06262c24145958701910316349807b0092029432180c5291a033a062c07b003e))) (q (q (ReplayFast.packedGroup 6 0xe3a02dc05f002e007c8fd816324ad011602f80170d0a001c00f8085008a47ec8c0909d2272484407282c502860c14002805b0656002c80380f3016a43ba022c08500be001c00f80bd02c61844162805b026a03ec06380452432107c8b54045800a002c00f80c7000e04d41958045013a45c2022c68501e6007c0628044818f007c89e40c5803e050c4a180e32015011685c804521f102f6042805f003e02ee00b91f2810b017c04280bb0d0a0a3c07d40bb8d0a017c00b800723f6425c8c09129058a050c002805b0656002c90f8ffb01e6483486c8303016b038c4a1408580be005c04280fb05ba47ec8c08611013f0bfc04ec2d30365021602f8017010a460404e90950886002444b903e813b001c0b182c500b645d2042c68500be005c003808523f60b14002805b0656002c80080f301f644c491f90e301c6050c990408580be001c0428163058a016c07d94db0a92493a042c05f002e0b7484a405f81aa036c02f8a7d233a457c02f807d14fa027488f407d800e021202fc05f22be001c03e80858186465203ec07d2232465ca77919e80fb001c00f800d2a42021c891405f858600a68cd8007015646a2003c01d002e001c8d8801d002e00a43128025016900a6021801c800f007400b801f2376007400b91db000e189400e801701aa08449fd86930556525c0db802900fa19a402f80c71aa501f6a4b83110c4a08449fd820f003a005c11e81f102ce01f431a8e6a80bf19a433385c50c1a5062014c03f07fa06dc34980de800f007400b80d5292e0c44312821127f61a4c0db802926c2190c0038101003a005c01f80d5036e0ff434982ab04224d840008ff108da03a201fc01d002e028c01d801d807e007402f40678c4a0844107830d05a24d8462f806880bf47cc03391ff003e47cc00ec01d23f6466c901800903b6083c04f9094803b0b2c90182cb003a466a018c685096e1aa429184a8803b0b2c01880bb010a007402f40858c56076c0e081bf0256021205dc0bb059647fa018c2cb076e00c490240bb859602ea04dc451013502ee05d806723e502ee05d9551240902ee0ea92068147533406a409faa5e3afa037c61900dd01e603c80c4813b54840274089802e457a043cf3b009d020605e80da80d7005c8fd406780ce02048cd80050012021c8fd862b2b1211740359438810f002482b841d00a648249b9841d25da459a040d19b03b6480a033c0d500ce076484a81c503b602040058005212a3fdc82c8e2d082a2d24ab490d4810347ec044952d1fee38b482b406781aa019c1da800b23f6021c0409373013a10740299208813b40bc152905a810f15149e482a7205d02068fd801f207e4f2409d916280cf002406a40558e120352028c01f23e5008601080d48077005c8e24031801600ea006c017001a468a00ac01500620274028401580ce02041db8087010203ac0248015002e4474012805523b90206040803180ce021ca60856f0c3600c4351865b2691020600b809505c1019e03382d70061019e06d80090062058c09c81368063476c00b92050062019c004861b022e15bc087800b28863a040f280d280cf0c3c05e4031813e019c92391db002e00c490280090c360204145812101462e4c08b40a3a3b6005c90285350ade49dca6d90b10c22001472582171d5a3c243f0812e813f476c00b80310786481409082c50a0502068ed801700624534902809f01c22c94040928f0c2a0ad2040c4dd0101027e8ed80170062453495f92050016048488684c3251e137414b8d19134e028c9bf4087813e021c8cd80310176006490240bba57e132400283c907ca3fd2043c00b233500c601880870176183c01840bba6624812043c08701b6002405c861b0222121405d81e50e7a0c3c31e864f076a4fcc39040bb81b603bc00480b9076a044424280db0c2e02ec1fd80bd03f9021e06d800b01b6185c97f861b0012021c3208e810e221c3c089408781de02e40a8808702660a2c09e910c827f100420e907e827b007c941901b229a4b4494741339e02036a043c0db0172033424b819f010d00c68f9813d0062499416b8132806300c416b92648273002c099c0db02c6079c00c4031826600c409c413d8016036a09cc2c501b6499409bc011263a002c0194133a0d6002406d412f842601a2033c067063e09d406d8e5d07e6091c8cd804f2355034e320863d091e4fca033c61b00ce1a4430d80950c15019e348831f00ce15b4069872480f70904004807a825b013c8f6406b84025054035412981b6466a068c29709aa50bc12580a301a10496a168e9d03f9048e9e18775167104760478b09033a0ab40eb4109a162048c0b1811d0212427c84690b3020a42aa091c61913fd047600580d882130ed4084801f05de42aa088d4ff27a50426084815121610426076909f024242ac859818f03a63f32082c4b3297904060b38e6b00f903fe08090952162036407f81ff1611040600b909281ff091c076805b212a013c84c405b8d0a036407c8b0904ee016c15691690d4e2a04194874102a903ee00b90950d0a227485740f98d0a2c2413b830905660ab405f819d03ad03de1588b0881e3002406c40ed858a4254075c01701a9039600f82c524b102f673d802b02ce0aa405e40cd8552033205ec6110056041c0c640158ada4b5c13882c7017a005206fc43d150e) (ReplayFast.packedGroup 6 0x47cc0f5926880a3001c92d402f84ee45a43438b090012023c08e819d2b0a025c1a3802f017e189c0cb4045a4ca01440229237023a498a028c007008a014400b91f1025a47dc13b91f50016040c86880af2411014601e920b002e00f48f49215023a485a022c03d2426014400b805705fe002c804800903624fb40e2825d02e2064484f804521a2414c08d80750336501a02dc3ad0af5015ea6591f280a3012405c91f2807b012400e4025804a001401e8128804b00f401280db1fd5009601e8ff500a200948019009201e392ca028061056206f47f08719203d0146003803d202e001c002814c807b00f40038076807b009401e8051002e015ca85915f292e0c6c8d84057802e46dc00b91af036e525c8e6831b03460222028c04f002e07548d2403d804a00f4000805100ae005c02d91e7002e150c9e4905080b7005c8e54057802e06dc8da4051802e013c8d6403d802e3fca012c03d00a205cc06d801d00490146028805700b3005c7f7405787fa001408f4051803a47aa01ec007009e00f48f9920703aa47fa01ec00701b60014804901d03aa405a018c07516722cfc1ef843d280e38a40314029a03a403c311877f2035007e10a80288023125c0c8940103e61b6ca309406801b005408a4007800e005c0084007801a001c00f919c801b003400fc0db003e1a14167803c8053501406c8611020e51140b34027801241f200fc0072511004600391d8801b005c90180078062058c0068007005200c2003c007038a007c0068693048e06c404c82ed169d001e30e8007084e18fc244840e800f003412380590132016c0038011001a1a4c01380510c3a00c413b80830ce6015a02dc031001a099c0508d53272611fa02cc00d0012007c055919a80a30e6c1d183292911012e004805c8063003400f80ab0d262274902401f80be001c00f91ea804f012c006401f801a1a4c44e400d801a007c0038163245100960028ffc801b003400f81eb0022058c948401f801a009400f80d5002e481401382670c3a08642ae814a804b009400b803d24090096006807d2336009400891dd2a7e477a00fc0270e1201ac1338030801b00340b19246801b007c003800d23dd00e680d83e524c90046008861b0d1e00e430580170c224812008c0510ad24ff4361801080a300f401cc129000e00548af91a9004a021c8ee4011802212dc39b93310ad204340544031a9960242013c039000e489c01c803100b2009c028928b0c2a091c02d802680a3036c002806e807300c402c802701b6007c0288039052e4af4542933d05fe00142338015041900e602880270072184416281828073009c30a843703de00e2028c027006201640038051004a48aa037c4dd211e4062028c0db150a001415e4043840a084c0b3403180620b140134031800e0b240138043006207ba021c01f24d100c600f9269004e185402c8301257a0bca013c0510086009c018805080bb030406a4031802e0354384855d0296476c140803105464772028c05d00a101ae2ae808a80bb009c02c828100ba02c499e405f800e030a013c0270121016602c9143223a453400b8685059e449202ec3b7241101661fe800700b2009c897405980b20ff40f58027058a456202cc059002e449202cc3fd004e448201ec0090079014600391ea807b001401e806b002e1a1402890571fea0f949e48b0d079100f601e8029000e058c3089227248a027c8c240458c22027201ec00b0012009c022808104fa1a141d18005016e1bf43538e810d520b1401e8155021d011602c803d84fe1a14013805d04ce05a430c8679007a079c0fd403d804e099c014800b002a011401e405d89e615842564045800e0e6c1d18325288500f600b8163002a00a49048007007a0a2c8f5933d23dd00f6002800b29f2009a014c0270d0a054cac182830052005c07b8b090012001413b91fb055e2c3c018803d012e19c42ce834b089605a40b3867d008a01ec0aa83ad00de561407e934f0cd1011613b8b0f0d0a2c2404b834b002e007c004800706521cdca9680ad01fe3afc8fa403d89e608e2014c0db0051009e01e805f008a009c0a9808504fe002434280a502822c24145807b01f20014055805d2a5a449c86a80c91fed017613b8b0f05da1a1402e80a5161229f40674085815602148cd4027808a009c308816300b70b1492281ef2519009e02d801723de00f402d805f008a024c00b802724124cf4901912514fa02c614b9206804f1a1400f92bf0ada18846e492d7096e14142f587610b861c9c17692bf099200546fb80ed004e234cabe4093802e014400f816324c5016e01e804501b6016c8cd911d05264cf48ec801523bd016e0279196808b016c022807c80b7005c003805a80bf017c8e240858c22036410b94bb1c96501401e80b1055a024a02fc1b500d500f602f8017007a06d48fd403d80be005c003803d00b747ac022c00702c6489a01ec05f002e00f48b38163230900f6022805f007a058ca028e4b058a0a2c02d9245267a4a3202dc0b1033900f602d805f008a00f402cc017240500f600b8a7d224a016400b920709ba03d478a8f19083a4f240d683c90a6a14fc21f83e307ca18c401e90d280b7017c00b801f23e6016c022805900be005c003801f02c60b148bc9213227a49a4182854903662f6c0d8821d0216540c2dc814508e2)) (q (ReplayFast.packedGroup 5 0x64003809507862c2400280130056008c0f7809d009a02349434013800e186404a83c31612002c00283ad020e002413e87410c7a190433c841500263afca9c84af294e00cc9c283c1268e0f9421c80dd202e3f6401480d11fc1006e00d819102120014004901b20fe501c0088038803b002c00e401b892e002c0c686150039005e0018001280a002c145801704ba006c13b827d004a00d48fe807e806b00bc01a824b005900d612590e7020a4922012c025002e006c13e80430c2e50a200dc017004a006c15682b104de010c0838035005e00de00392832ab2453200dc01b248d00b600392408037005c1459564802f005c004800502e205fc23d4017801200940028017075a0334109927f005a00dc00d802e806f001c83c8fc103a64202016c0050012078401283ad042600dc93f81c5005a00bc01d841d00e6225a01dc00705820f2416f9272806f01c404d8068805b00941d68213003705ac01a4017805a0d5400d801705620aec94480190516025c341924502c2093a00bc1c5002e00b41a38399004a05ac0f6401b803600b600c8025008600243f392bb00da10f40128043006a00bc00294b5203100960cf8e4a8047001c0204021a55a003a00ec007005e4a0c94794c92979006e1a98347021d005e71c800e8007000400b80032406005c8fd80170036107407a401b800e47fc02992ed241200548b340038002005c901801705420ed4003802f0c3a005c8ff80051fea0f94a43939b078d00060948007239e006c00080d508c650cc023802c8003000c00d80d5003a000402a862308c6029c2ac81190bf20192001c01b0042000c11180548043006c06a804b0059006e00d91c4803b006c04491c5000e003c04a804f01aa035c02a862308c650cc2ca85750b8219b40f980228037006ca8580888037001c007804f003602548ec803723bd006e00a91d8803306a4007c019001e006c01e803b003a091c00b817301aa0084012811f000e007400b81b70c4a0a748ad80890002542c9e4904c807b007400b80a28077016400e401b8032006c00e801701aa533401d8007003a005c8e7801d002e01e406a950b0112019c00e8017024d006e00d801c801f003c00c4021803a005c010400f800e007400b91cf003a00fca858089001e007400b806701a9006600c800b235100660618007007a02cc00491eb20c6489c91480452436006420e80532459011601e90db096618744ff922b297a0ed4017403d800e4882017c049005e036c8f9402faac20144017925524c600f400a9265045245e201ec0e724d100be01e9213008a499405d802f246d0116931804500ae00548bc4057802e) (q (ReplayFast.packedGroup 4 0x841769273250e460c004800c800b003c017828b295e0754002933d0042005430a82bb0d02450c2fa914a802b4a2c8c48015252500160029249000e0aec020401d800e00bc00283e507763afc80b8005005e0f940ea901d0c2a00a200dc0370576001c94781d52505006600c808f00390066007808f04ee067406591688017000400180170022001c0059281000e002c00c811d25050066005802d001e001c30b81ef02624a0a005c00b00270424857400b800e185c00280130016023c158811d001204942fc9437087a0ed409f927680170ed4007801b0026006400584b30012005430b849d09922cfc21e81ef24f6225c841401b8026006400580050035002e00a800b21ce003c30b81ef222100660058019076a185c86092ab21f900660028019003700242598617093a400c83384c90061006600784b30c2e002404e849d05fe13247f280312089004e004800b000a406483e86170062132424e84b32215004600b800100060014009801901e242bc80c801120f9006600c8013215e0644017800520320f94a0380268033001c00c4013800e004c0cf8019812a0632009c01b0026001c04a8189042a016c00f40138036002c009802f000e500430c83b50f2a085400f8123075a002413e87412a7200cc32040138036042444e8683001e) (ReplayFast.packedGroup 1 0x400180170022002c01780190036004c003828b003a00bc0a780052482003c003933d049e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32730 : (runProg 6 (evenMask 217) (s32730,get4 s32730 0) p32730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h52 h66 h79 h98 h116 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s32730 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3716,Z6831,(R u66 (R u65 Z62 65) 66)⟩,⟨Z1177,(R Z5060 u79 79),Z7617,Z1177⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5442,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2485 112),Z6034,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z366,Z4759,(R (R Z7025 u52 52) u116 116),Z366⟩,⟨Z1353,Z5144,(R (R (R Z7818 u52 52) u54 54) u116 116),Z1353⟩,⟨(R u48 Z2048 48),Z5552,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z6224 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z628,Z4866,(R Z7269 u58 58),Z628⟩,⟨Z1484,(R Z5248 u79 79),Z1484,Z1484⟩,⟨Z2238,Z5666,Z2238,Z2238⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6397 u18 18),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z969,Z4970,(R (R Z7462 u52 52) u116 116),Z969⟩,⟨(R u32 Z1629 32),Z5345,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),Z5796,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,Z6627,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3828,(R Z6881 u58 58),(R u66 Z180 66)⟩,⟨(R u32 Z1209 32),Z5079,(R (R Z7667 u52 52) u116 116),(R u32 Z1209 32)⟩,⟨(R u34 Z1937 34),Z5462,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z6078 u52 52) u116 116),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z472,Z4784,Z7143,Z472⟩,⟨Z1385,Z5164,Z1385,Z1385⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5592,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2988,(R Z6284 u58 58),Z2988,Z2988⟩⟩,⟨⟨Z679,(R Z4904 u79 79),(R (R Z7317 u18 18) u58 58),Z679⟩,⟨Z1512,(R Z5270 u79 79),Z1512,Z1512⟩,⟨(R u112 Z2273 112),Z5696,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,Z6442,Z3154,Z3154⟩⟩,⟨⟨Z1018,Z4993,(R Z7500 u18 18),Z1018⟩,⟨(R u96 Z1647 96),Z5374,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z5831,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R (R (R Z6664 u52 52) u58 58) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3877,Z6934,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1245 96),Z5101,(R (R Z7712 u52 52) u116 116),(R u96 Z1245 96)⟩,⟨Z1988,Z5482,Z1988,Z1988⟩,⟨(R Z2785 u114 114),Z6126,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u66 Z505 66),Z4805,(R (R Z7196 u52 52) u116 116),(R u66 Z505 66)⟩,⟨Z1409,Z5184,Z1409,Z1409⟩,⟨Z2185,Z5615,Z2185,Z2185⟩,⟨Z3030,Z6322,Z3030,Z3030⟩⟩,⟨⟨Z723,(R Z4924 u79 79),Z7368,Z723⟩,⟨(R u32 Z1534 32),(R Z5299 u79 79),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,Z5724,Z2311,Z2311⟩,⟨Z3202,Z6502,Z3202,Z3202⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5015,(R Z7538 u18 18),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),Z5395,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162)⟩,⟨(R u112 Z2430 112),Z5859,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3536,(R (R Z6725 u52 52) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z320,Z4740,Z6974,Z320⟩,⟨Z1313,Z5125,Z7780,Z1313⟩,⟨Z2018,Z5511,Z2018,Z2018⟩,⟨(R u119 Z2833 119),Z6184,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z565,Z4833,Z7237,Z565⟩,⟨(R u96 Z1446 96),(R Z5214 u79 79),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2211,Z5637,Z2211,Z2211⟩,⟨Z3051,(R Z6358 u18 18),Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4942,(R Z7410 u18 18),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1576 32),Z5320,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,Z5754,Z2334,Z2334⟩,⟨(R u119 Z3251 119),(R Z6589 u58 58),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1134,Z5036,(R (R Z7559 u18 18) u54 54),Z1134⟩,⟨(R u34 Z1819 34),Z5421,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2467 48),Z5966,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3654,(R (R Z6773 u52 52) u116 116),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3735,(R (R Z6850 u52 52) u116 116),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u119 Z1184 119),(R Z5065 u79 79),(R (R Z7622 u52 52) u116 116),(R u119 Z1184 119)⟩,⟨Z1905,Z5446,Z1905,Z1905⟩,⟨(R u113 Z2515 113),Z6044,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z379,Z4763,(R Z7035 u58 58),Z379⟩,⟨Z1359,Z5148,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),Z1359⟩,⟨(R u112 Z2064 112),Z5566,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),Z6231,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4875,Z7277,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1498,(R Z5253 u79 79),Z1498,Z1498⟩,⟨Z2242,Z5673,Z2242,Z2242⟩,⟨Z3133,Z6404,Z3133,Z3133⟩⟩,⟨⟨(R Z984 u81 81),Z4974,(R (R Z7477 u52 52) u116 116),(R Z984 u81 81)⟩,⟨(R u32 Z1634 32),Z5352,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),Z5802,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z6632 u52 52) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z185,Z3832,Z6900,Z185⟩,⟨(R u32 Z1216 32),Z5083,(R (R (R Z7675 u52 52) u58 58) u116 116),(R u32 Z1216 32)⟩,⟨Z1958,Z5466,Z1958,Z1958⟩,⟨(R u113 Z2725 113),(R Z6084 u54 54),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4790,Z7151,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1394,Z5170,Z1394,Z1394⟩,⟨(R (R Z2133 u73 73) u97 97),Z5599,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2996 u114 114),(R Z6293 u18 18),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z693,Z4909,Z7335,Z693⟩,⟨Z1516,(R Z5275 u79 79),Z1516,Z1516⟩,⟨(R u112 Z2280 112),Z5703,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,Z6458,Z3158,Z3158⟩⟩,⟨⟨Z1042,Z4997,(R (R (R Z7506 u18 18) u52 52) u116 116),Z1042⟩,⟨(R u96 Z1651 96),Z5378,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z5838,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R (R Z6672 u52 52) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z287,Z3881,Z6945,Z287⟩,⟨Z1255,Z5107,(R (R Z7721 u52 52) u116 116),Z1255⟩,⟨(R Z2001 u55 55),Z5489,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2818 119),(R (R Z6146 u52 52) u116 116),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z519,Z4809,Z7201,Z519⟩,⟨(R u32 Z1418 32),Z5189,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z3034,(R Z6330 u54 54),Z3034,Z3034⟩⟩,⟨⟨Z738,(R Z4929 u79 79),(R (R Z7377 u52 52) u116 116),Z738⟩,⟨(R u96 Z1548 96),(R Z5304 u79 79),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,Z5736,Z2315,Z2315⟩,⟨Z3206,(R Z6514 u54 54),Z3206,Z3206⟩⟩,⟨⟨Z1103,Z5020,(R (R Z7543 u18 18) u58 58),Z1103⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5401,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R Z2453 u79 79),Z5870,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3569,Z6730,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4744,Z6991,(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5129,(R (R Z7786 u52 52) u116 116),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u119 Z2022 119),Z5516,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2837 119),Z6198,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z588,Z4848,(R Z7245 u58 58),Z588⟩,⟨(R u96 Z1457 96),(R Z5221 u79 79),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,Z5645,Z2218,Z2218⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z6373 u18 18),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z920,Z4946,Z7422,Z920⟩,⟨(R u32 Z1580 32),Z5327,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,Z5764,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6603,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1141,Z5041,Z7569,Z1141⟩,⟨(R u34 Z1833 34),Z5430,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u112 Z2473 112),Z5982,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3672,Z6792,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3759,(R Z6858 u54 54),Z158⟩,⟨(R u119 Z1190 119),(R Z5069 u79 79),Z7652,(R u119 Z1190 119)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5453,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6054,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z386,(R Z4773 u79 79),(R (R Z7062 u52 52) u116 116),Z386⟩,⟨Z1371,Z5153,(R (R (R Z7841 u52 52) u58 58) u116 116),Z1371⟩,⟨(R u112 Z2071 112),Z5575,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2937 113),Z6246,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z4885,(R (R Z7282 u52 52) u116 116),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨Z1503,(R Z5261 u79 79),Z1503,Z1503⟩,⟨(R u48 Z2249 48),Z5679,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,Z6418,Z3138,Z3138⟩⟩,⟨⟨Z989,Z4981,(R Z7486 u58 58),Z989⟩,⟨(R u32 Z1638 32),Z5357,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z5810,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R Z6641 u58 58),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z6906,Z247⟩,⟨(R u96 Z1229 96),Z5091,(R Z7680 u54 54),(R u96 Z1229 96)⟩,⟨(R Z1971 u98 98),Z5470,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2770,Z6098,Z2770,Z2770⟩⟩,⟨⟨Z497,Z4794,(R (R (R Z7160 u52 52) u58 58) u116 116),Z497⟩,⟨Z1400,Z5174,Z1400,Z1400⟩,⟨(R u34 Z2141 34),Z5603,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3005,Z6302,Z3005,Z3005⟩⟩,⟨⟨Z703,Z4914,Z7345,Z703⟩,⟨(R u32 Z1520 32),(R Z5286 u79 79),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z5710,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3181 u58 58),(R (R Z6472 u52 52) u116 116),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5005,(R (R (R Z7516 u18 18) u52 52) u116 116),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1655 96),Z5383,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z5845,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,(R Z6706 u58 58),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3885,(R Z6957 u18 18),(R u66 Z291 66)⟩,⟨Z1281,Z5114,(R Z7730 u58 58),Z1281⟩,⟨Z2007,Z5497,Z2007,Z2007⟩,⟨(R u119 Z2822 119),(R Z6160 u58 58),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4816,Z7218,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1425 32),(R Z5199 u79 79),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,Z5625,Z2200,Z2200⟩,⟨Z3041,Z6342,Z3041,Z3041⟩⟩,⟨⟨Z746,(R Z4933 u79 79),(R (R Z7387 u52 52) u116 116),Z746⟩,⟨(R u96 Z1558 96),(R Z5312 u79 79),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z5742,Z2326,Z2326⟩,⟨Z3211,Z6531,Z3211,Z3211⟩⟩,⟨⟨Z1122,Z5024,(R (R Z7547 u18 18) u54 54),Z1122⟩,⟨Z1799,Z5406,Z1799,Z1799⟩,⟨(R u48 Z2459 48),Z5887,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3614,Z6749,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z4750,Z7009,(R (R (R Z352 u67 67) u69 69) u79 79)⟩,⟨Z1339,Z5136,Z7796,Z1339⟩,⟨(R u48 Z2032 48),Z5531,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2861 u52 52) u54 54) u55 55),Z6206,(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R (R Z2861 u52 52) u54 54) u55 55)⟩⟩,⟨⟨Z612,Z4852,(R (R Z7259 u52 52) u116 116),Z612⟩,⟨Z1472,(R Z5233 u79 79),Z1472,Z1472⟩,⟨Z2226,Z5653,Z2226,Z2226⟩,⟨Z3101,(R (R (R Z6380 u18 18) u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4956,Z7435,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1600 96),Z5332,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,Z5772,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6610 u54 54),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1147,Z5046,Z7598,Z1147⟩,⟨(R (R Z1865 u98 98) u116 116),Z5434,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2477 112),Z6002,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3684,(R (R Z6801 u18 18) u54 54),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3763,(R (R (R Z6869 u52 52) u54 54) u116 116),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1195,Z5073,Z7659,Z1195⟩,⟨Z1928,Z5457,Z1928,Z1928⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6073,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z404,(R Z4777 u79 79),(R (R Z7112 u52 52) u116 116),Z404⟩,⟨Z1378,Z5158,Z1378,Z1378⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨Z2978,Z6266,Z2978,Z2978⟩⟩,⟨⟨Z671,Z4897,(R Z7307 u18 18),Z671⟩,⟨Z1508,(R Z5265 u79 79),Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z5687,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3150,(R (R Z6427 u52 52) u116 116),Z3150,Z3150⟩⟩,⟨⟨(R Z1014 u52 52),Z4986,(R Z7494 u18 18),(R Z1014 u52 52)⟩,⟨(R u96 Z1643 96),Z5365,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z5818,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z6650,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z267,Z3873,Z6916,Z267⟩,⟨(R u96 Z1238 96),Z5095,Z7704,(R u96 Z1238 96)⟩,⟨(R Z1975 u98 98),Z5475,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2780,Z6112,Z2780,Z2780⟩⟩,⟨⟨Z501,Z4800,Z7179,Z501⟩,⟨Z1404,Z5179,Z1404,Z1404⟩,⟨Z2168,Z5609,Z2168,Z2168⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6314,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z718,Z4920,Z7362,Z718⟩,⟨(R u32 Z1530 32),(R Z5293 u79 79),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2302,Z5718,Z2302,Z2302⟩,⟨Z3191,Z6490,Z3191,Z3191⟩⟩,⟨⟨Z1083,Z5011,(R Z7532 u18 18),Z1083⟩,⟨(R u34 Z1723 34),Z5390,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2410 48),Z5852,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,Z6716,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z300,Z4735,(R Z6966 u54 54),Z300⟩,⟨(R (R Z1305 u73 73) u81 81),Z5118,Z7775,(R (R Z1305 u73 73) u81 81)⟩,⟨Z2014,Z5502,Z2014,Z2014⟩,⟨(R u119 Z2829 119),(R Z6177 u18 18),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4828,Z7230,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1432 32),(R Z5208 u79 79),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2206,Z5631,Z2206,Z2206⟩,⟨Z3047,(R Z6350 u18 18),Z3047,Z3047⟩⟩,⟨⟨Z777,Z4937,(R Z7396 u58 58),Z777⟩,⟨Z1572,Z5316,Z1572,Z1572⟩,⟨Z2330,Z5746,Z2330,Z2330⟩,⟨(R Z3236 u55 55),Z6574,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1127,Z5030,(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116),Z1127⟩,⟨(R (R Z1814 u67 67) u97 97),Z5416,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2463 48),Z5956,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3618,(R (R Z6758 u52 52) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z357,Z4754,(R (R Z7016 u52 52) u116 116),Z357⟩,⟨Z1343,Z5140,(R (R Z7806 u52 52) u116 116),Z1343⟩,⟨(R u48 Z2041 48),Z5543,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2869 119),(R Z6214 u54 54),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z617,Z4860,Z7264,Z617⟩,⟨Z1480,(R Z5240 u79 79),Z1480,Z1480⟩,⟨Z2231,Z5658,Z2231,Z2231⟩,⟨Z3108,(R (R Z6389 u18 18) u58 58),Z3108,Z3108⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4961,(R (R Z7455 u52 52) u116 116),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1607 96),Z5340,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2346,Z5781,Z2346,Z2346⟩,⟨Z3331,(R Z6618 u58 58),Z3331,Z3331⟩⟩,⟨⟨Z1160,Z5053,Z7605,Z1160⟩,⟨(R Z1869 u116 116),Z5438,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2481 112),(R Z6020 u58 58),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3708,Z6820,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3719,(R (R Z6833 u52 52) u116 116),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u119 Z1178 119),(R Z5061 u79 79),(R (R (R Z7618 u52 52) u54 54) u116 116),(R u119 Z1178 119)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5443,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),Z6036,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z372,Z4760,(R (R Z7026 u52 52) u116 116),Z372⟩,⟨Z1354,Z5145,(R (R (R Z7820 u52 52) u58 58) u116 116),Z1354⟩,⟨(R u48 Z2050 48),Z5554,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),Z6226,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z634,Z4867,Z7271,Z634⟩,⟨Z1485,(R Z5249 u79 79),Z1485,Z1485⟩,⟨Z2239,Z5667,Z2239,Z2239⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6398 u18 18),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z971,Z4971,(R (R Z7468 u52 52) u116 116),Z971⟩,⟨(R u32 Z1630 32),Z5346,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),Z5797,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,Z6628,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3829,(R Z6882 u58 58),(R u66 Z181 66)⟩,⟨(R u32 Z1210 32),Z5080,(R Z7670 u58 58),(R u32 Z1210 32)⟩,⟨(R u34 Z1942 34),Z5463,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6080 u52 52) u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z475,Z4785,(R (R Z7146 u52 52) u116 116),Z475⟩,⟨Z1388,Z5166,Z1388,Z1388⟩,⟨Z2110,Z5596,Z2110,Z2110⟩,⟨Z2991,Z6286,Z2991,Z2991⟩⟩,⟨⟨Z680,Z4905,(R Z7318 u18 18),Z680⟩,⟨Z1513,(R Z5271 u79 79),Z1513,Z1513⟩,⟨(R u112 Z2274 112),Z5697,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,Z6446,Z3155,Z3155⟩⟩,⟨⟨(R Z1037 u116 116),Z4994,(R Z7501 u18 18),(R Z1037 u116 116)⟩,⟨(R u96 Z1648 96),Z5375,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z5833,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R (R Z6666 u52 52) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3878,Z6935,(R u66 Z284 66)⟩,⟨(R u96 Z1247 96),Z5104,Z7716,(R u96 Z1247 96)⟩,⟨Z1990,Z5483,Z1990,Z1990⟩,⟨(R Z2786 u114 114),Z6134,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z508 u73 73),Z4806,(R Z7197 u54 54),(R Z508 u73 73)⟩,⟨Z1411,Z5185,Z1411,Z1411⟩,⟨(R Z2186 u98 98),Z5616,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3031,Z6324,Z3031,Z3031⟩⟩,⟨⟨Z735,(R Z4926 u79 79),(R (R Z7371 u52 52) u116 116),Z735⟩,⟨(R u32 Z1535 32),(R Z5301 u79 79),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z5725,Z2312,Z2312⟩,⟨Z3203,Z6506,Z3203,Z3203⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5016,(R Z7539 u18 18),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1765,Z5396,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z5862,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3543,(R Z6726 u54 54),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4741,(R (R Z6976 u52 52) u116 116),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1328 u18 18),Z5126,(R (R (R Z7782 u52 52) u54 54) u116 116),(R Z1328 u18 18)⟩,⟨(R u119 Z2019 119),Z5512,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2834 119),Z6186,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z567,Z4837,Z7240,Z567⟩,⟨(R u96 Z1450 96),(R Z5215 u79 79),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨Z3052,(R Z6365 u18 18),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4943,Z7415,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1577 32),Z5321,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,Z5759,Z2335,Z2335⟩,⟨(R u119 Z3252 119),Z6594,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1137,Z5037,(R (R Z7560 u18 18) u54 54),Z1137⟩,⟨(R u34 Z1820 34),Z5422,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2469 48),Z5970,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3656,(R Z6774 u54 54),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3739,(R Z6851 u54 54),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1186,(R Z5066 u79 79),Z7634,Z1186⟩,⟨(R Z1918 u97 97),Z5447,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6046 u18 18),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z380,Z4767,Z7036,Z380⟩,⟨Z1360,Z5149,(R (R (R Z7835 u52 52) u54 54) u116 116),Z1360⟩,⟨(R u112 Z2065 112),Z5567,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),Z6234,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4876,(R (R (R Z7278 u52 52) u54 54) u116 116),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1499,(R Z5256 u79 79),Z1499,Z1499⟩,⟨(R u48 Z2243 48),Z5674,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3134,Z6406,Z3134,Z3134⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4977,(R (R Z7478 u52 52) u116 116),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1635 32),Z5353,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2361 48),Z5805,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R Z6633 u54 54),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z186,Z3858,Z6901,Z186⟩,⟨(R u32 Z1218 32),Z5086,(R (R Z7676 u52 52) u116 116),(R u32 Z1218 32)⟩,⟨Z1960,Z5467,Z1960,Z1960⟩,⟨(R u113 Z2726 113),(R Z6090 u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4791,(R (R Z7152 u52 52) u116 116),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1395,Z5171,Z1395,Z1395⟩,⟨(R (R Z2134 u73 73) u97 97),Z5600,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2997 u114 114),(R Z6294 u18 18),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z694,Z4910,(R (R Z7337 u52 52) u116 116),Z694⟩,⟨Z1517,(R Z5277 u79 79),Z1517,Z1517⟩,⟨(R u112 Z2281 112),Z5704,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3168,Z6462,Z3168,Z3168⟩⟩,⟨⟨Z1044,Z5000,(R (R Z7509 u18 18) u58 58),Z1044⟩,⟨(R u96 Z1652 96),Z5380,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z5839,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,(R Z6686 u54 54),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z288,Z3882,(R Z6946 u18 18),Z288⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5108,(R (R Z7722 u52 52) u116 116),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2002 u55 55),Z5492,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2819 119),(R (R Z6148 u52 52) u116 116),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z522,Z4810,(R Z7208 u18 18),Z522⟩,⟨(R u32 Z1419 32),Z5191,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2191,Z5620,Z2191,Z2191⟩,⟨Z3035,(R Z6332 u54 54),Z3035,Z3035⟩⟩,⟨⟨Z739,(R Z4930 u79 79),(R (R (R Z7383 u52 52) u54 54) u116 116),Z739⟩,⟨(R u96 Z1549 96),(R Z5305 u79 79),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2316,Z5737,Z2316,Z2316⟩,⟨Z3207,(R Z6522 u58 58),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1117 u18 18) u54 54),Z5021,(R Z7544 u18 18),(R (R Z1117 u18 18) u54 54)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5402,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),Z5871,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,Z6740,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z4745,(R (R Z7003 u52 52) u116 116),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨Z1335,Z5131,(R (R Z7788 u54 54) u58 58),Z1335⟩,⟨(R u119 Z2023 119),Z5519,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2838 119),Z6199,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨Z590,Z4849,Z7246,Z590⟩,⟨(R u96 Z1458 96),(R Z5225 u79 79),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2219,Z5646,Z2219,Z2219⟩,⟨Z3081,(R Z6374 u18 18),Z3081,Z3081⟩⟩,⟨⟨(R u66 Z921 66),Z4951,Z7425,(R u66 Z921 66)⟩,⟨(R u32 Z1581 32),Z5328,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2339,Z5767,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6606 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1142,Z5042,(R (R Z7572 u52 52) u116 116),Z1142⟩,⟨(R Z1843 u52 52),Z5431,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),Z5986,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3675,(R Z6793 u18 18),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3760,(R Z6860 u58 58),Z159⟩,⟨Z1191,(R Z5070 u79 79),(R (R Z7654 u52 52) u116 116),Z1191⟩,⟨(R (R Z1923 u69 69) u97 97),Z5454,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2615 113),Z6058,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z400,(R Z4774 u79 79),(R (R (R Z7089 u18 18) u52 52) u116 116),Z400⟩,⟨Z1374,Z5155,(R (R Z7842 u52 52) u116 116),Z1374⟩,⟨(R u112 Z2073 112),Z5579,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2939 113),Z6250,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4887,(R Z7290 u58 58),(R (R Z668 u69 69) u79 79)⟩,⟨Z1504,(R Z5262 u79 79),Z1504,Z1504⟩,⟨(R u48 Z2253 48),Z5680,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3140,Z6422,Z3140,Z3140⟩⟩,⟨⟨Z995,Z4982,(R Z7487 u58 58),Z995⟩,⟨(R u32 Z1639 32),Z5362,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z5815,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,(R Z6642 u58 58),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3862,Z6909,Z261⟩,⟨(R u96 Z1232 96),Z5092,(R Z7681 u54 54),(R u96 Z1232 96)⟩,⟨(R Z1972 u98 98),Z5472,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2774,Z6102,Z2774,Z2774⟩⟩,⟨⟨Z498,Z4797,(R (R Z7161 u52 52) u116 116),Z498⟩,⟨Z1401,Z5176,Z1401,Z1401⟩,⟨(R u34 Z2145 34),Z5606,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3009,Z6304,Z3009,Z3009⟩⟩,⟨⟨Z706,Z4915,(R (R Z7347 u52 52) u116 116),Z706⟩,⟨(R u32 Z1521 32),(R Z5287 u79 79),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z5711,Z2292,Z2292⟩,⟨(R Z3182 u54 54),(R Z6474 u54 54),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5006,(R (R Z7519 u18 18) u58 58),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1656 96),Z5384,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z5846,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,Z6710,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3886,Z6962,(R u66 Z292 66)⟩,⟨Z1293,Z5115,Z7769,Z1293⟩,⟨(R u119 Z2009 119),Z5498,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2823 119),Z6166,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4817,(R (R Z7221 u52 52) u116 116),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1426 32),(R Z5201 u79 79),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z5626,Z2203,Z2203⟩,⟨Z3044,Z6346,Z3044,Z3044⟩⟩,⟨⟨Z747,(R Z4934 u79 79),(R (R Z7389 u54 54) u58 58),Z747⟩,⟨(R u96 Z1559 96),Z5313,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z5743,Z2327,Z2327⟩,⟨(R Z3233 u55 55),Z6532,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1124,Z5027,(R (R Z7549 u18 18) u58 58),Z1124⟩,⟨Z1808,Z5411,Z1808,Z1808⟩,⟨(R u48 Z2460 48),Z5923,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3615,(R Z6750 u18 18),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z353,(R Z4751 u79 79),(R (R Z7010 u52 52) u116 116),Z353⟩,⟨Z1340,Z5137,(R (R Z7797 u52 52) u116 116),Z1340⟩,⟨(R u48 Z2035 48),Z5535,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6207,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z613,Z4854,(R Z7260 u54 54),Z613⟩,⟨Z1474,(R Z5235 u79 79),Z1474,Z1474⟩,⟨Z2228,Z5654,Z2228,Z2228⟩,⟨(R Z3103 u116 116),(R (R Z6381 u18 18) u54 54),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z936,Z4957,(R (R Z7438 u52 52) u116 116),Z936⟩,⟨(R u96 Z1602 96),Z5333,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,Z5773,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6611 u54 54),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1148,Z5049,(R (R Z7599 u52 52) u116 116),Z1148⟩,⟨(R Z1866 u98 98),Z5435,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2478 112),(R (R Z6006 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3686,(R Z6804 u18 18),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3764,(R (R (R Z6871 u52 52) u58 58) u116 116),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1201,Z5075,(R (R Z7661 u52 52) u116 116),Z1201⟩,⟨(R u34 Z1929 34),Z5458,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2712 113),Z6074,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z405,(R Z4778 u79 79),(R (R Z7122 u52 52) u116 116),Z405⟩,⟨Z1380,Z5159,Z1380,Z1380⟩,⟨Z2084,Z5589,Z2084,Z2084⟩,⟨Z2979,(R (R Z6270 u52 52) u116 116),Z2979,Z2979⟩⟩,⟨⟨Z676,Z4899,(R Z7313 u18 18),Z676⟩,⟨Z1509,(R Z5266 u79 79),Z1509,Z1509⟩,⟨(R u48 Z2260 48),Z5691,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,(R (R Z6428 u52 52) u116 116),Z3151,Z3151⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4989,(R (R (R Z7495 u18 18) u52 52) u116 116),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u96 Z1644 96),Z5368,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z5819,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R (R (R Z6654 u52 52) u54 54) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3874,(R (R Z6926 u52 52) u116 116),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1241 96),Z5096,(R (R Z7706 u52 52) u116 116),(R u96 Z1241 96)⟩,⟨(R Z1976 u98 98),Z5476,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2781 u114 114),(R Z6114 u18 18),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u66 Z502 66),Z4802,Z7181,(R u66 Z502 66)⟩,⟨Z1406,Z5181,Z1406,Z1406⟩,⟨Z2172,Z5610,Z2172,Z2172⟩,⟨Z3026,Z6318,Z3026,Z3026⟩⟩,⟨⟨Z719,(R Z4921 u79 79),(R (R Z7364 u52 52) u116 116),Z719⟩,⟨(R u32 Z1531 32),(R Z5296 u79 79),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,Z5719,Z2304,Z2304⟩,⟨Z3192,Z6492,Z3192,Z3192⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5012,(R (R (R Z7533 u18 18) u52 52) u116 116),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5391,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2411 48),Z5855,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3530,Z6719,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z308,Z4736,Z6970,Z308⟩,⟨(R (R Z1306 u73 73) u81 81),Z5120,(R (R Z7776 u52 52) u116 116),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u119 Z2015 119),Z5503,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2830 119),(R Z6178 u18 18),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z4829,(R (R Z7232 u52 52) u116 116),(R (R Z561 u73 73) u79 79)⟩,⟨(R u96 Z1440 96),(R Z5209 u79 79),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2207,Z5632,Z2207,Z2207⟩,⟨Z3048,(R Z6353 u18 18),Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4938,(R Z7403 u18 18),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1573 32),Z5317,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,Z5749,Z2331,Z2331⟩,⟨(R u119 Z3248 119),(R (R Z6578 u52 52) u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1128,Z5032,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),Z1128⟩,⟨(R (R Z1815 u67 67) u97 97),Z5417,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2464 48),Z5958,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3619,Z6762,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z359,Z4755,Z7021,Z359⟩,⟨Z1348,Z5141,(R (R Z7807 u52 52) u116 116),Z1348⟩,⟨(R u48 Z2044 48),Z5544,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2870 119),(R Z6216 u54 54),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z618,Z4861,Z7265,Z618⟩,⟨Z1481,(R Z5241 u79 79),Z1481,Z1481⟩,⟨Z2235,Z5662,Z2235,Z2235⟩,⟨Z3109,(R (R Z6390 u18 18) u58 58),Z3109,Z3109⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4964,(R Z7458 u58 58),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1624 u79 79),Z5342,(R Z1624 u79 79),(R Z1624 u79 79)⟩,⟨Z2347,Z5784,Z2347,Z2347⟩,⟨Z3333,(R Z6619 u58 58),Z3333,Z3333⟩⟩,⟨⟨(R Z1170 u55 55),Z5056,(R (R Z7606 u52 52) u116 116),(R Z1170 u55 55)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5439,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2482 112),Z6022,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3710,Z6821,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3721,Z6838,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1180,(R Z5062 u79 79),(R (R (R Z7620 u52 52) u58 58) u116 116),Z1180⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5444,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2511 113),Z6040,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z377,Z4761,(R Z7030 u54 54),Z377⟩,⟨Z1355,Z5146,(R (R Z7821 u52 52) u116 116),Z1355⟩,⟨(R u112 Z2058 112),Z5558,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),Z6229,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4868,(R (R Z7272 u52 52) u116 116),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1486,(R Z5250 u79 79),Z1486,Z1486⟩,⟨Z2240,Z5670,Z2240,Z2240⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6400 u18 18),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z980,Z4972,(R (R (R Z7474 u52 52) u54 54) u116 116),Z980⟩,⟨(R u32 Z1632 32),Z5347,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),Z5800,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R Z6629 u52 52) u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3830,(R (R Z6895 u52 52) u116 116),(R u66 Z182 66)⟩,⟨(R u32 Z1212 32),Z5081,Z7672,(R u32 Z1212 32)⟩,⟨(R Z1948 u54 54),Z5464,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6081 u54 54),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z478,Z4786,(R Z7149 u58 58),Z478⟩,⟨Z1389,Z5167,Z1389,Z1389⟩,⟨(R Z2130 u97 97),Z5597,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2993 u114 114),Z6288,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z689,Z4906,(R (R Z7326 u52 52) u116 116),Z689⟩,⟨Z1514,(R Z5272 u79 79),Z1514,Z1514⟩,⟨(R u112 Z2275 112),Z5700,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,Z6450,Z3156,Z3156⟩⟩,⟨⟨(R Z1040 u116 116),Z4995,(R Z7503 u18 18),(R Z1040 u116 116)⟩,⟨(R u96 Z1649 96),Z5376,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z5834,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3458,(R (R Z6668 u52 52) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3879,(R (R Z6940 u52 52) u116 116),(R u66 Z285 66)⟩,⟨Z1250,Z5105,(R (R (R Z7718 u52 52) u54 54) u116 116),Z1250⟩,⟨Z1995,Z5487,Z1995,Z1995⟩,⟨(R u119 Z2815 119),Z6138,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z512,Z4807,(R Z7199 u58 58),Z512⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R Z2187 u98 98),Z5617,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3032,(R (R Z6326 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z736,(R Z4927 u79 79),(R Z7374 u58 58),Z736⟩,⟨(R u96 Z1546 96),(R Z5302 u79 79),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,Z5732,Z2313,Z2313⟩,⟨Z3204,(R (R Z6510 u52 52) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z1095,Z5017,(R (R (R Z7540 u18 18) u52 52) u116 116),Z1095⟩,⟨Z1770,Z5397,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z5865,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3564,(R Z6728 u58 58),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4742,Z6981,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1329 u18 18) u58 58),Z5127,(R (R (R Z7784 u52 52) u58 58) u116 116),(R (R Z1329 u18 18) u58 58)⟩,⟨(R u119 Z2020 119),Z5514,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2835 119),Z6188,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨Z579,Z4843,Z7241,Z579⟩,⟨(R u96 Z1452 96),(R Z5217 u79 79),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,Z5641,Z2214,Z2214⟩,⟨(R (R Z3073 u52 52) u58 58),(R Z6366 u18 18),(R (R Z3073 u52 52) u58 58),(R (R Z3073 u52 52) u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4944,Z7416,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1578 32),Z5322,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,Z5760,Z2336,Z2336⟩,⟨Z3260,Z6598,Z3260,Z3260⟩⟩,⟨⟨Z1139,Z5038,(R (R Z7564 u18 18) u58 58),Z1139⟩,⟨(R u34 Z1822 34),Z5423,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u48 Z2471 48),Z5972,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3658,(R (R Z6787 u52 52) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3741,(R Z6853 u58 58),(R (R u66 Z87 66) u98 98)⟩,⟨(R u119 Z1187 119),(R Z5067 u79 79),Z7635,(R u119 Z1187 119)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5448,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6048 u18 18),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z383,(R Z4769 u79 79),(R (R Z7047 u52 52) u116 116),Z383⟩,⟨Z1362,Z5150,(R (R (R Z7836 u52 52) u54 54) u116 116),Z1362⟩,⟨(R u112 Z2067 112),Z5570,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2934 113),Z6236,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z654,Z4878,(R (R (R Z7280 u52 52) u58 58) u116 116),Z654⟩,⟨Z1500,(R Z5259 u79 79),Z1500,Z1500⟩,⟨(R u48 Z2247 48),Z5675,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3135,Z6408,Z3135,Z3135⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4979,(R (R Z7480 u54 54) u58 58),(R (R Z986 u67 67) u81 81)⟩,⟨(R u32 Z1636 32),Z5354,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z5806,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R Z6634 u54 54),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z187,Z3859,Z6902,Z187⟩,⟨(R u32 Z1219 32),Z5087,(R (R Z7677 u52 52) u116 116),(R u32 Z1219 32)⟩,⟨Z1966,Z5468,Z1966,Z1966⟩,⟨Z2762,(R Z6092 u58 58),Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4792,(R Z7155 u58 58),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1397,Z5172,Z1397,Z1397⟩,⟨(R (R Z2135 u73 73) u97 97),Z5601,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2998 u114 114),(R Z6296 u18 18),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z695,Z4911,(R Z7338 u54 54),Z695⟩,⟨Z1518,(R Z5278 u79 79),Z1518,Z1518⟩,⟨(R u112 Z2285 112),Z5706,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6466,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5001,(R Z7510 u18 18),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u96 Z1653 96),Z5381,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z5841,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,(R Z6688 u54 54),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z289,Z3883,(R Z6952 u18 18),Z289⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5109,(R Z7725 u54 54),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2004,Z5493,Z2004,Z2004⟩,⟨(R u119 Z2820 119),(R Z6150 u54 54),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z531,Z4812,(R (R (R Z7209 u18 18) u52 52) u116 116),Z531⟩,⟨(R u32 Z1420 32),Z5192,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,Z5623,Z2197,Z2197⟩,⟨Z3037,(R Z6338 u58 58),Z3037,Z3037⟩⟩,⟨⟨Z740,(R Z4931 u79 79),(R (R (R Z7385 u52 52) u58 58) u116 116),Z740⟩,⟨(R u96 Z1556 96),(R Z5306 u79 79),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,Z5738,Z2318,Z2318⟩,⟨Z3208,Z6526,Z3208,Z3208⟩⟩,⟨⟨(R Z1119 u54 54),Z5022,(R Z7545 u18 18),(R Z1119 u54 54)⟩,⟨Z1796,Z5403,Z1796,Z1796⟩,⟨(R u48 Z2457 48),Z5872,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3575,(R (R Z6742 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4746,(R Z7006 u58 58),(R (R Z349 u67 67) u69 69)⟩,⟨Z1337,Z5132,(R Z7790 u54 54),Z1337⟩,⟨Z2025,Z5520,Z2025,Z2025⟩,⟨(R u119 Z2839 119),Z6201,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z591,Z4850,Z7247,Z591⟩,⟨Z1466,(R Z5228 u79 79),Z1466,Z1466⟩,⟨Z2223,Z5649,Z2223,Z2223⟩,⟨(R Z3099 u116 116),(R (R (R Z6377 u18 18) u52 52) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u66 Z923 66),Z4952,(R (R Z7428 u52 52) u116 116),(R u66 Z923 66)⟩,⟨(R u32 Z1582 32),Z5330,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2340,Z5768,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6608 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1143,Z5043,Z7579,Z1143⟩,⟨Z1851,Z5432,Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z5994,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3679,(R Z6794 u18 18),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3761,Z6862,Z160⟩,⟨(R u119 Z1192 119),(R Z5071 u79 79),(R Z7655 u54 54),(R u119 Z1192 119)⟩,⟨Z1924,Z5455,Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z401,(R Z4775 u79 79),(R (R Z7101 u52 52) u116 116),Z401⟩,⟨Z1375,Z5156,(R (R Z7846 u54 54) u58 58),Z1375⟩,⟨(R u112 Z2074 112),Z5582,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2973,Z6258,Z2973,Z2973⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4888,(R Z7291 u58 58),(R (R Z669 u69 69) u73 73)⟩,⟨Z1505,(R Z5263 u79 79),Z1505,Z1505⟩,⟨(R u48 Z2254 48),Z5685,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R (R Z6425 u52 52) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z997,Z4984,(R Z7489 u18 18),Z997⟩,⟨(R u32 Z1640 32),Z5363,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z5816,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z6646,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3863,(R (R Z6911 u52 52) u116 116),Z262⟩,⟨(R u96 Z1235 96),Z5093,(R Z7685 u58 58),(R u96 Z1235 96)⟩,⟨(R Z1973 u98 98),Z5473,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2775,Z6106,Z2775,Z2775⟩⟩,⟨⟨(R u66 Z499 66),Z4798,(R (R Z7162 u52 52) u116 116),(R u66 Z499 66)⟩,⟨Z1402,Z5177,Z1402,Z1402⟩,⟨(R Z2159 u58 58),Z5607,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3018,Z6306,Z3018,Z3018⟩⟩,⟨⟨Z707,Z4916,(R Z7348 u54 54),Z707⟩,⟨(R u32 Z1522 32),(R Z5290 u79 79),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z5715,Z2295,Z2295⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z6482 u58 58),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z1070,Z5007,(R Z7520 u18 18),Z1070⟩,⟨(R u96 Z1657 96),Z5385,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z5848,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3512,Z6713,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z293,Z4733,Z6963,Z293⟩,⟨(R Z1302 u81 81),Z5116,(R (R Z7770 u52 52) u116 116),(R Z1302 u81 81)⟩,⟨Z2010,Z5499,Z2010,Z2010⟩,⟨(R u119 Z2827 119),Z6175,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z548,Z4818,(R Z7222 u54 54),Z548⟩,⟨(R u32 Z1430 32),(R Z5202 u79 79),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,Z5627,Z2204,Z2204⟩,⟨Z3045,Z6348,Z3045,Z3045⟩⟩,⟨⟨Z748,(R Z4935 u79 79),(R Z7390 u54 54),Z748⟩,⟨(R u96 Z1560 96),Z5314,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,Z5744,Z2328,Z2328⟩,⟨Z3234,Z6570,Z3234,Z3234⟩⟩,⟨⟨Z1125,Z5028,(R Z7550 u18 18),Z1125⟩,⟨(R Z1812 u97 97),Z5413,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2461 48),Z5951,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3616,Z6755,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z354,Z4752,(R Z7011 u54 54),Z354⟩,⟨Z1341,Z5138,(R (R (R Z7803 u52 52) u54 54) u116 116),Z1341⟩,⟨(R u48 Z2038 48),Z5537,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z6210 u52 52) u116 116),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z614,Z4858,(R Z7262 u58 58),Z614⟩,⟨Z1476,(R Z5236 u79 79),Z1476,Z1476⟩,⟨Z2229,Z5656,Z2229,Z2229⟩,⟨(R Z3104 u116 116),(R (R Z6382 u18 18) u54 54),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z941,Z4959,(R Z7439 u54 54),Z941⟩,⟨(R u96 Z1603 96),Z5335,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,Z5775,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6612 u54 54),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1149,Z5050,(R Z7600 u54 54),Z1149⟩,⟨(R (R Z1867 u98 98) u116 116),Z5436,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2479 112),(R (R Z6007 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3688,(R (R Z6812 u52 52) u116 116),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3826,(R (R Z6872 u52 52) u116 116),(R u66 Z178 66)⟩,⟨(R u32 Z1203 32),Z5077,Z7665,(R u32 Z1203 32)⟩,⟨(R u34 Z1931 34),Z5459,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2713 113),Z6075,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,(R Z4779 u79 79),Z7137,Z459⟩,⟨Z1382,Z5160,Z1382,Z1382⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5590,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2984,(R (R Z6272 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z677,Z4900,(R (R (R Z7314 u18 18) u52 52) u116 116),Z677⟩,⟨Z1510,(R Z5267 u79 79),Z1510,Z1510⟩,⟨(R u48 Z2261 48),Z5692,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,(R Z6430 u54 54),Z3152,Z3152⟩⟩,⟨⟨Z1016,Z4990,(R (R Z7496 u18 18) u54 54),Z1016⟩,⟨(R u96 Z1645 96),Z5372,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z5822,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R (R (R Z6656 u52 52) u54 54) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3875,(R Z6927 u54 54),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1242 96),Z5097,Z7710,(R u96 Z1242 96)⟩,⟨Z1977,Z5480,Z1977,Z1977⟩,⟨(R Z2782 u114 114),Z6118,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u66 Z503 66),Z4803,(R Z7183 u54 54),(R u66 Z503 66)⟩,⟨Z1407,Z5182,Z1407,Z1407⟩,⟨(R Z2183 u98 98),Z5611,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3028,Z6319,Z3028,Z3028⟩⟩,⟨⟨Z720,(R Z4922 u79 79),(R Z7365 u54 54),Z720⟩,⟨(R u32 Z1532 32),(R Z5297 u79 79),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,Z5720,Z2305,Z2305⟩,⟨Z3193,Z6498,Z3193,Z3193⟩⟩,⟨⟨(R Z1090 u81 81),Z5013,(R (R Z7536 u18 18) u58 58),(R Z1090 u81 81)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5392,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2428 112),Z5856,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3531,Z6720,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z309,Z4737,Z6971,Z309⟩,⟨Z1307,Z5121,(R Z7777 u54 54),Z1307⟩,⟨Z2016,Z5505,Z2016,Z2016⟩,⟨(R u119 Z2831 119),(R Z6180 u18 18),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4831,(R Z7233 u54 54),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),(R Z5211 u79 79),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z5633,Z2209,Z2209⟩,⟨Z3049,(R Z6354 u18 18),Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4939,(R Z7404 u18 18),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1574 32),Z5318,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,Z5751,Z2332,Z2332⟩,⟨Z3249,(R (R Z6580 u52 52) u116 116),Z3249,Z3249⟩⟩,⟨⟨Z1130,Z5034,(R (R (R Z7555 u18 18) u52 52) u116 116),Z1130⟩,⟨(R (R Z1817 u67 67) u97 97),Z5418,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u48 Z2465 48),Z5962,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3620,Z6763,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z360,Z4757,(R (R (R Z7022 u52 52) u54 54) u116 116),Z360⟩,⟨Z1351,Z5142,(R Z7815 u58 58),Z1351⟩,⟨(R u48 Z2045 48),Z5547,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2876 119),(R Z6221 u58 58),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z621,Z4862,(R (R Z7266 u52 52) u116 116),Z621⟩,⟨Z1482,(R Z5242 u79 79),Z1482,Z1482⟩,⟨Z2236,Z5663,Z2236,Z2236⟩,⟨Z3115,(R (R Z6392 u18 18) u58 58),Z3115,Z3115⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4966,Z7459,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1627 32),Z5343,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2348,Z5785,Z2348,Z2348⟩,⟨Z3335,(R Z6620 u58 58),Z3335,Z3335⟩⟩,⟨⟨(R Z1173 u55 55),(R Z5058 u79 79),Z7611,(R Z1173 u55 55)⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z6026,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3713,(R (R Z6823 u52 52) u116 116),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3733,Z6848,(R u66 (R u65 Z66 65) 66)⟩,⟨(R u119 Z1181 119),(R Z5064 u79 79),(R (R Z7621 u52 52) u116 116),(R u119 Z1181 119)⟩,⟨Z1899,Z5445,Z1899,Z1899⟩,⟨(R u113 Z2512 113),Z6042,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z378,Z4762,(R Z7034 u58 58),Z378⟩,⟨Z1356,Z5147,(R (R Z7822 u52 52) u116 116),Z1356⟩,⟨(R u112 Z2061 112),Z5559,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2928 113),Z6230,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4871,Z7276,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1497,(R Z5251 u79 79),Z1497,Z1497⟩,⟨Z2241,Z5671,Z2241,Z2241⟩,⟨Z3132,Z6402,Z3132,Z3132⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4973,(R (R (R Z7476 u52 52) u58 58) u116 116),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1633 32),Z5351,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z5801,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R (R Z6630 u52 52) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z184,Z3831,(R Z6898 u58 58),Z184⟩,⟨(R u32 Z1215 32),Z5082,(R (R (R Z7673 u52 52) u54 54) u116 116),(R u32 Z1215 32)⟩,⟨Z1953,Z5465,Z1953,Z1953⟩,⟨(R u113 Z2724 113),(R Z6082 u54 54),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4789,Z7150,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1390,Z5168,Z1390,Z1390⟩,⟨(R (R Z2131 u73 73) u97 97),Z5598,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2994 u114 114),Z6290,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z692,Z4908,(R Z7327 u54 54),Z692⟩,⟨Z1515,(R Z5273 u79 79),Z1515,Z1515⟩,⟨(R u112 Z2279 112),Z5701,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,Z6452,Z3157,Z3157⟩⟩,⟨⟨(R Z1041 u116 116),Z4996,(R Z7504 u18 18),(R Z1041 u116 116)⟩,⟨(R u96 Z1650 96),Z5377,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3460,(R (R Z6670 u52 52) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3880,(R Z6943 u58 58),(R u66 Z286 66)⟩,⟨Z1254,Z5106,(R (R (R Z7720 u52 52) u58 58) u116 116),Z1254⟩,⟨(R Z1998 u55 55),Z5488,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2816 119),Z6142,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z518,Z4808,Z7200,Z518⟩,⟨(R u32 Z1414 32),Z5188,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2188 u98 98),Z5618,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3033,(R (R Z6328 u52 52) u116 116),Z3033,Z3033⟩⟩,⟨⟨Z737,(R Z4928 u79 79),Z7375,Z737⟩,⟨(R u96 Z1547 96),(R Z5303 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,Z5733,Z2314,Z2314⟩,⟨Z3205,(R (R Z6512 u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨Z1098,Z5019,(R (R Z7541 u18 18) u54 54),Z1098⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5398,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),Z5868,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3566,Z6729,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z336,Z4743,(R (R Z6986 u52 52) u116 116),Z336⟩,⟨(R Z1330 u58 58),Z5128,(R (R Z7785 u52 52) u116 116),(R Z1330 u58 58)⟩,⟨Z2021,Z5515,Z2021,Z2021⟩,⟨(R u119 Z2836 119),Z6190,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z580,Z4847,(R (R Z7242 u52 52) u116 116),Z580⟩,⟨(R u96 Z1456 96),(R Z5220 u79 79),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,Z5642,Z2217,Z2217⟩,⟨(R Z3075 u58 58),(R Z6370 u18 18),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4945,(R (R Z7417 u52 52) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1579 32),Z5326,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2337,Z5761,Z2337,Z2337⟩,⟨Z3264,Z6602,Z3264,Z3264⟩⟩,⟨⟨Z1140,Z5040,(R Z7566 u18 18),Z1140⟩,⟨(R u34 Z1831 34),Z5424,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u112 Z2472 112),Z5978,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3660,(R Z6790 u58 58),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3758,(R (R Z6857 u52 52) u116 116),Z141⟩,⟨(R u119 Z1189 119),(R Z5068 u79 79),(R Z7638 u54 54),(R u119 Z1189 119)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5449,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6050,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z385,(R Z4770 u79 79),(R Z7050 u58 58),Z385⟩,⟨Z1369,Z5151,(R (R (R Z7840 u52 52) u58 58) u116 116),Z1369⟩,⟨(R u112 Z2070 112),Z5571,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),Z6242,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z4883,(R (R Z7281 u52 52) u116 116),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨Z1502,(R Z5260 u79 79),Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z5678,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3137,Z6414,Z3137,Z3137⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4980,(R Z7482 u54 54),(R (R Z988 u67 67) u81 81)⟩,⟨(R u32 Z1637 32),Z5356,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z5809,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R Z6636 u54 54),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3860,Z6904,(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),Z5089,(R (R Z7679 u54 54) u58 58),(R u32 Z1221 32)⟩,⟨Z1970,Z5469,Z1970,Z1970⟩,⟨Z2768,Z6094,Z2768,Z2768⟩⟩,⟨⟨(R u66 Z496 66),Z4793,(R (R (R Z7158 u52 52) u54 54) u116 116),(R u66 Z496 66)⟩,⟨Z1398,Z5173,Z1398,Z1398⟩,⟨Z2136,Z5602,Z2136,Z2136⟩,⟨Z2999,Z6298,Z2999,Z2999⟩⟩,⟨⟨Z697,Z4912,(R Z7340 u58 58),Z697⟩,⟨Z1519,(R Z5280 u79 79),Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z5707,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z6470 u52 52) u116 116),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5003,(R Z7514 u18 18),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1654 96),Z5382,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z5842,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R Z6701 u58 58),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3884,(R (R (R Z6953 u18 18) u52 52) u116 116),(R u66 Z290 66)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5113,(R Z7726 u54 54),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u119 Z2006 119),Z5494,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2821 119),(R Z6158 u58 58),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4813,(R (R Z7212 u18 18) u58 58),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1424 32),(R Z5196 u79 79),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2199,Z5624,Z2199,Z2199⟩,⟨Z3038,(R Z6340 u58 58),Z3038,Z3038⟩⟩,⟨⟨Z745,(R Z4932 u79 79),(R (R Z7386 u52 52) u116 116),Z745⟩,⟨(R u96 Z1557 96),(R Z5309 u79 79),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,Z5741,Z2319,Z2319⟩,⟨Z3210,Z6530,Z3210,Z3210⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5023,(R (R (R Z7546 u18 18) u52 52) u116 116),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1797,Z5404,Z1797,Z1797⟩,⟨(R u48 Z2458 48),Z5883,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3579,(R Z6743 u54 54),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4749,Z7007,(R (R Z350 u69 69) u79 79)⟩,⟨Z1338,Z5133,(R Z7795 u58 58),Z1338⟩,⟨Z2030,Z5530,Z2030,Z2030⟩,⟨Z2840,Z6202,Z2840,Z2840⟩⟩,⟨⟨Z593,Z4851,Z7257,Z593⟩,⟨Z1471,(R Z5230 u79 79),Z1471,Z1471⟩,⟨Z2224,Z5652,Z2224,Z2224⟩,⟨(R Z3100 u116 116),(R (R (R Z6378 u18 18) u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u66 Z926 66),Z4953,(R Z7429 u54 54),(R u66 Z926 66)⟩,⟨(R u96 Z1599 96),Z5331,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2341,Z5770,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6609 u54 54),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1145,Z5045,(R (R Z7582 u52 52) u116 116),Z1145⟩,⟨Z1853,Z5433,Z1853,Z1853⟩,⟨(R u112 Z2476 112),Z5998,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3680,(R (R (R Z6800 u18 18) u52 52) u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3762,(R (R Z6863 u52 52) u116 116),Z161⟩,⟨(R u119 Z1193 119),(R Z5072 u79 79),(R Z7657 u58 58),(R u119 Z1193 119)⟩,⟨(R u34 Z1925 34),Z5456,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2617 113),Z6070,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z403,(R Z4776 u79 79),Z7110,Z403⟩,⟨Z1376,Z5157,(R (R Z7847 u54 54) u58 58),Z1376⟩,⟨(R u112 Z2076 112),Z5587,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2975,Z6262,Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z4892,(R Z7304 u58 58),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨Z1507,(R Z5264 u79 79),Z1507,Z1507⟩,⟨(R u48 Z2255 48),Z5686,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,(R (R Z6426 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨(R Z1010 u18 18),Z4985,(R Z7490 u18 18),(R Z1010 u18 18)⟩,⟨(R u32 Z1642 32),Z5364,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z5817,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z6649,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3864,(R Z6914 u58 58),Z263⟩,⟨(R u96 Z1236 96),Z5094,(R (R Z7699 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨Z1974,Z5474,Z1974,Z1974⟩,⟨Z2776,Z6110,Z2776,Z2776⟩⟩,⟨⟨(R u66 Z500 66),Z4799,Z7177,(R u66 Z500 66)⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨Z2165,Z5608,Z2165,Z2165⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6308,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z716,Z4919,Z7352,Z716⟩,⟨(R u32 Z1523 32),(R Z5292 u79 79),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2301,Z5716,Z2301,Z2301⟩,⟨Z3189,Z6486,Z3189,Z3189⟩⟩,⟨⟨Z1077,Z5010,(R Z7531 u18 18),Z1077⟩,⟨(R u96 Z1658 96),Z5389,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z5849,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3515,Z6714,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4734 u79 79),(R (R Z6965 u52 52) u116 116),(R Z297 u69 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5117,(R Z7771 u54 54),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u119 Z2013 119),Z5501,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2828 119),Z6176,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4819,Z7229,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1431 32),(R Z5203 u79 79),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z5630,Z2205,Z2205⟩,⟨Z3046,(R Z6349 u18 18),Z3046,Z3046⟩⟩,⟨⟨Z749,(R Z4936 u79 79),(R Z7395 u58 58),Z749⟩,⟨(R u96 Z1561 96),Z5315,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,Z5745,Z2329,Z2329⟩,⟨(R Z3235 u55 55),Z6573,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1126,Z5029,(R Z7551 u18 18),Z1126⟩,⟨(R (R Z1813 u67 67) u97 97),Z5414,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2462 48),Z5954,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3617,Z6756,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z356,Z4753,(R Z7013 u58 58),Z356⟩,⟨Z1342,Z5139,(R (R (R Z7805 u52 52) u58 58) u116 116),Z1342⟩,⟨(R u48 Z2039 48),Z5542,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z6212 u52 52) u116 116),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z616,Z4859,Z7263,Z616⟩,⟨Z1477,(R Z5238 u79 79),Z1477,Z1477⟩,⟨Z2230,Z5657,Z2230,Z2230⟩,⟨Z3105,(R (R Z6384 u18 18) u54 54),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z4960,Z7443,(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1605 96),Z5339,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,Z5777,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6617 u58 58),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1159,Z5052,(R Z7602 u58 58),Z1159⟩,⟨(R (R Z1868 u98 98) u116 116),Z5437,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2480 112),(R (R Z6008 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3707,(R Z6813 u54 54),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3827,(R (R Z6873 u52 52) u116 116),(R u66 Z179 66)⟩,⟨(R u32 Z1206 32),Z5078,Z7666,(R u32 Z1206 32)⟩,⟨Z1933,Z5460,Z1933,Z1933⟩,⟨(R u113 Z2714 113),Z6076,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z471,(R Z4782 u79 79),(R (R Z7139 u52 52) u116 116),Z471⟩,⟨Z1383,Z5163,Z1383,Z1383⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5591,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2985,(R Z6274 u54 54),Z2985,Z2985⟩⟩,⟨⟨Z678,Z4903,(R (R Z7315 u18 18) u54 54),Z678⟩,⟨Z1511,(R Z5269 u79 79),Z1511,Z1511⟩,⟨(R u112 Z2269 112),Z5693,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R Z6438 u58 58),Z3153,Z3153⟩⟩,⟨⟨Z1017,Z4992,(R Z7499 u18 18),Z1017⟩,⟨(R u96 Z1646 96),Z5373,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z5826,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R (R (R Z6662 u52 52) u58 58) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3876,Z6933,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1244 96),Z5100,Z7711,(R u96 Z1244 96)⟩,⟨Z1978,Z5481,Z1978,Z1978⟩,⟨(R Z2783 u114 114),Z6122,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z504,Z4804,Z7186,Z504⟩,⟨Z1408,Z5183,Z1408,Z1408⟩,⟨(R Z2184 u98 98),Z5612,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3029,Z6320,Z3029,Z3029⟩⟩,⟨⟨Z721,(R Z4923 u79 79),(R Z7367 u58 58),Z721⟩,⟨(R u32 Z1533 32),(R Z5298 u79 79),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,Z5723,Z2310,Z2310⟩,⟨Z3201,Z6500,Z3201,Z3201⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5014,(R Z7537 u18 18),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5393,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2429 112),Z5858,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3533,Z6723,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z310,Z4738,Z6973,Z310⟩,⟨Z1310,Z5122,(R Z7779 u58 58),Z1310⟩,⟨(R u119 Z2017 119),Z5508,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2832 119),Z6182,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4832,(R Z7235 u58 58),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u96 Z1445 96),(R Z5213 u79 79),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2210,Z5636,Z2210,Z2210⟩,⟨Z3050,(R Z6357 u18 18),Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4940,(R (R (R Z7405 u18 18) u52 52) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1575 32),Z5319,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,Z5752,Z2333,Z2333⟩,⟨Z3250,(R Z6582 u54 54),Z3250,Z3250⟩⟩,⟨⟨Z1131,Z5035,(R (R (R Z7556 u18 18) u52 52) u116 116),Z1131⟩,⟨Z1818,Z5420,Z1818,Z1818⟩,⟨(R u48 Z2466 48),Z5964,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3653,Z6771,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z365,Z4758,(R (R (R Z7024 u52 52) u58 58) u116 116),Z365⟩,⟨Z1352,Z5143,Z7817,Z1352⟩,⟨(R u48 Z2047 48),Z5550,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2892 u116 116),(R Z6222 u58 58),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z622,Z4864,(R Z7267 u54 54),Z622⟩,⟨Z1483,(R Z5247 u79 79),Z1483,Z1483⟩,⟨Z2237,Z5665,Z2237,Z2237⟩,⟨Z3121,(R Z6394 u18 18),Z3121,Z3121⟩⟩,⟨⟨Z967,Z4969,Z7460,Z967⟩,⟨(R u32 Z1628 32),Z5344,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z5788,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z6626,Z3337,Z3337⟩⟩,⟨⟨Z1175,(R Z5059 u79 79),(R (R Z7612 u52 52) u116 116),Z1175⟩,⟨Z1873,Z5441,Z1873,Z1873⟩,⟨(R u112 Z2484 112),Z6030,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3715,Z6828,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32730 ok32730)
