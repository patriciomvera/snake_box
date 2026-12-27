import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298122867041077215256) (lf 57349) (lf 57349)) (node (lf 104465954168998) (lf 8043744285419708792884) (lf 104465954168998) (lf 104465954168998)) (node (lf 16980353181) (lf 81370840383508) (lf 16980353181) (lf 16980353181)) (lf 3473689)) (node (node (lf 1812111379) (lf 8043681221830785957916) (lf 1812111379) (lf 1812111379)) (node (lf 12819292335) (lf 91270269943822) (lf 12819292335) (lf 12819292335)) (node (lf 8389533805) (lf 1125990074984235044) (lf 8389533805) (lf 8389533805)) (lf 3195219)) (node (node (lf 34636696870927) (lf 7822194198753371848744) (lf 34636696870927) (lf 34636696870927)) (node (lf 61028197523471) (lf 74770146246664) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513849524) (lf 1062958370959196230) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 9371630615761105649680)) (node (node (lf 90673421238059478307602444) (lf 918834391085056044) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311441748167) (lf 409612) (lf 119311441748167) (lf 119311441748167)) (lf 139105067180221) (lf 9371648634557661675544))) (node (node (node (lf 4764852231) (lf 8855148809891132719132) (lf 4764852231) (lf 4764852231)) (node (lf 16711622839) (lf 981896881167351884) (lf 16711622839) (lf 16711622839)) (node (lf 14967038159) (lf 409622) (lf 14967038159) (lf 14967038159)) (lf 3473695)) (node (node (lf 46732801187861) (lf 9371927859933582409756) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548473) (lf 11006148641) (lf 1548473) (lf 1548473)) (node (lf 1648379043718479918) (lf 1098969576328986662) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3408225)) (node (node (lf 1319069) (lf 7822230227550390878248) (lf 1319069) (lf 1319069)) (node (lf 5436416017) (lf 8781316786604770230280) (lf 5436416017) (lf 5436416017)) (lf 135805995245751) (lf 7527028265980833103888)) (node (node (lf 16040452263) (lf 8855337969871575646252) (lf 16040452263) (lf 16040452263)) (node (lf 5973286937) (lf 108856348950542) (lf 5973286937) (lf 5973286937)) (lf 115457138711704186097745982) (lf 7379472332187444281368))) (node (node (node (lf 110512261177481) (lf 8043555121041219354652) (lf 110512261177481) (lf 110512261177481)) (node (lf 137451705696443) (lf 9298113878533520130106) (lf 137451705696443) (lf 137451705696443)) (node (lf 1827025) (lf 4966465562) (lf 1827025) (lf 1827025)) (lf 3227955)) (node (node (lf 84628054252200188107210760) (lf 6862999530218191224862) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 126457663258823) (lf 606241) (lf 126457663258823) (lf 126457663258823)) (node (lf 111225898279995991999184976) (lf 134148204068914) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3277175)) (node (node (lf 161631296618535) (lf 7600977385056530694184) (lf 161631296618535) (lf 161631296618535)) (node (lf 1522266157712302098) (lf 9127215112) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 1153058410180837560) (lf 9371720687753653223440)) (node (node (lf 11879702673) (lf 9371756733043346669614) (lf 11879702673) (lf 11879702673)) (node (lf 67626072694859) (lf 851982) (lf 67626072694859) (lf 67626072694859)) (lf 2105597) (lf 7379508360984463310872))) (node (node (node (lf 43433863667727) (lf 900819991501799452) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058221) (lf 9372081008709192351820) (lf 12685058221) (lf 12685058221)) (node (lf 958573) (lf 108862657576996) (lf 958573) (lf 958573)) (lf 3211591)) (node (node (lf 10404369013426501148690) (lf 8043681222930297585694) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 181425459003467) (lf 16778215457) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846315731) (lf 134154512400466) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 89462576903014139050622984) (lf 7527055302971760164908) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 134704470319253) (lf 3355557900) (lf 134704470319253) (lf 134704470319253)) (lf 1144052860663513274) (lf 7822320286348798918672)) (node (node (lf 64325255864357) (lf 7527172400960118521908) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369947) (lf 90169885884436) (lf 8389369947) (lf 8389369947)) (lf 3326217) (lf 7822257240352062128152)))) (node (node (node (node (lf 872488965) (lf 6198817663272125448220) (lf 872488965) (lf 872488965)) (node (lf 1107989974287311014) (lf 9372080995515052818484) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8523604059) (lf 1098959680724336660) (lf 8523604059) (lf 8523604059)) (lf 3277083)) (node (node (lf 3422740499) (lf 9298077833243826683932) (lf 3422740499) (lf 3422740499)) (node (lf 9371806279240076607646) (lf 10805379086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 139104396091597) (lf 11140481062) (lf 139104396091597) (lf 139104396091597)) (lf 3342675)) (node (node (lf 86441664369572614550798350) (lf 819750800967712808) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 122059751022790) (lf 945830694041534472) (lf 122059751022790) (lf 122059751022790)) (node (lf 205617131085910) (lf 130849266532426) (lf 205617131085910) (lf 205617131085910)) (lf 7822122127965194256400)) (node (node (lf 15906218149) (lf 1144014372453990444) (lf 15906218149) (lf 15906218149)) (node (lf 135804116164807) (lf 851980) (lf 135804116164807) (lf 135804116164807)) (lf 139104664395965) (lf 6420223625954293252120))) (node (node (node (lf 1122313) (lf 6641584557038233780252) (lf 1122313) (lf 1122313)) (node (lf 12416524441) (lf 1144030865799495764) (lf 12416524441) (lf 12416524441)) (node (lf 14966972575) (lf 14093533206) (lf 14966972575) (lf 14966972575)) (lf 3227943)) (node (node (lf 116560313417877) (lf 7822176178857304195102) (lf 116560313417877) (lf 116560313417877)) (node (lf 1515681) (lf 90166933094433) (lf 1515681) (lf 1515681)) (node (lf 132507192058031) (lf 852018) (lf 132507192058031) (lf 132507192058031)) (lf 3514795)) (node (node (lf 29140078370853) (lf 837769597523804200) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948559) (lf 74773770190856) (lf 16174948559) (lf 16174948559)) (lf 9372063017957968363734) (lf 9371702673355143708688)) (node (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 90164919828494) (lf 16711885015) (lf 16711885015)) (lf 140204578889919) (lf 7895981166252251250712))) (node (node (node (lf 109962438246537) (lf 8043564128240474112028) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094124061) (lf 8855419042361449857082) (lf 4094124061) (lf 4094124061)) (node (lf 2105565) (lf 14093533210) (lf 2105565) (lf 2105565)) (lf 3391797)) (node (node (lf 972878685320454292) (lf 981884784928833566) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 57729259986953) (lf 14093918290) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192107217) (lf 13288407110) (lf 132507192107217) (lf 132507192107217)) (lf 3473785)) (node (node (lf 100617059377319) (lf 9371864816135868874792) (lf 100617059377319) (lf 100617059377319)) (node (lf 133055269994707) (lf 115457848393736) (lf 133055269994707) (lf 133055269994707)) (lf 68727731871803) (lf 819754097892032528)) (node (node (lf 16174686381) (lf 7822257252446690033710) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608357357961242) (lf 16509747214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847) (lf 7896017195049270280216))) (node (node (node (lf 9961593105864873598982) (lf 1135007172125491228) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16980091037) (lf 9298140915524447191126) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 130852890460196) (lf 16040911047) (lf 16040911047)) (lf 3457353)) (node (node (lf 51129237069845) (lf 9298113863140357341214) (lf 51129237069845) (lf 51129237069845)) (node (lf 12249124504285802504266) (lf 137449758998632) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727329169461) (lf 15972810856) (lf 68727329169461) (lf 68727329169461)) (lf 3473791)) (node (node (lf 92919941079177) (lf 819754099771080748) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269854716052) (lf 81367216062476) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 2072701) (lf 6198808653873847435288)) (node (node (lf 93091568025198314593337364) (lf 9298059832039456702516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820701) (lf 9932521492) (lf 6241820701) (lf 6241820701)) (lf 3408145) (lf 7822320290746845429784)))) (node (node (node (node (lf 2483134469) (lf 819742004069253148) (lf 2483134469) (lf 2483134469)) (node (lf 3825639449) (lf 963872587053187130) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 213014) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 5570453523) (lf 8043735265026314502172) (lf 5570453523) (lf 5570453523)) (node (lf 466993) (lf 9932382228) (lf 466993) (lf 466993)) (node (lf 138554573168844) (lf 115459861659686) (lf 138554573168844) (lf 138554573168844)) (lf 3359063)) (node (node (lf 122058542678175) (lf 7822203205952626606120) (lf 122058542678175) (lf 122058542678175)) (node (lf 1712209) (lf 666607513118081032) (lf 1712209) (lf 1712209)) (node (lf 140204444672231) (lf 1126034055449444456) (lf 140204444672231) (lf 140204444672231)) (lf 6862900443329807499280)) (node (node (lf 1062952877965025444) (lf 7896044227642150830124) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5973401685) (lf 16509747212) (lf 5973401685) (lf 5973401685)) (lf 9445872513899808129212) (lf 7527028270378879615000))) (node (node (node (lf 40133852274697) (lf 7895963154052764991516) (lf 40133852274697) (lf 40133852274697)) (node (lf 33539064487963) (lf 7822320309438543102010) (lf 33539064487963) (lf 33539064487963)) (node (lf 778321) (lf 16375513110) (lf 778321) (lf 778321)) (lf 3424553)) (node (node (lf 47830836371475) (lf 6862963501421172195358) (lf 47830836371475) (lf 47830836371475)) (node (lf 47834058006599) (lf 11141128230) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773452495) (lf 16509747250) (lf 140203773452495) (lf 140203773452495)) (lf 3285391)) (node (node (lf 3557072901) (lf 963870387090407464) (lf 3557072901) (lf 3557072901)) (node (lf 14027432081) (lf 90169080578056) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445950812216) (lf 6862963493724590800912)) (node (node (lf 7583703087) (lf 8043744281021662281772) (lf 7583703087) (lf 7583703087)) (node (lf 14564368537) (lf 409614) (lf 14564368537) (lf 14564368537)) (lf 9445881521099733975230) (lf 6862972505321892069400))) (node (node (node (lf 24740957921293) (lf 7527082315773431414812) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107765) (lf 9298113886230101524552) (lf 8389107765) (lf 8389107765)) (node (lf 2105553) (lf 16778215450) (lf 2105553) (lf 2105553)) (lf 3350935)) (node (node (lf 50029859676187) (lf 7822257243650597011486) (lf 50029859676187) (lf 50029859676187)) (node (lf 118761216090310) (lf 2105448) (lf 118761216090310) (lf 118761216090310)) (node (lf 9445818464107209818288) (lf 14093533258) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3244411)) (node (node (lf 126455515512999) (lf 9371873823335123632168) (lf 126455515512999) (lf 126455515512999)) (node (lf 64327135158293) (lf 134149546344456) (lf 64327135158293) (lf 64327135158293)) (lf 1702429936633724986) (lf 7896017190651223769104)) (node (node (lf 168228769128466) (lf 837769598329110580) (lf 168228769128466) (lf 168228769128466)) (node (lf 122060556427474) (lf 129749620686862) (lf 122060556427474) (lf 122060556427474)) (lf 3318163) (lf 837769596450062360))) (node (node (node (lf 44531361898509) (lf 7600896313666168111132) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341883) (lf 88520619204628) (lf 8523341883) (lf 8523341883)) (node (lf 15503777959) (lf 891802893152731172) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 85837127663781805736280084) (lf 9298140884738121613342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15839396045) (lf 74770146230280) (lf 15839396045) (lf 15839396045)) (node (lf 139104664576181) (lf 130857722298476) (lf 139104664576181) (lf 139104664576181)) (lf 6346364587667236257808)) (node (node (lf 828759099802173576) (lf 7600869300864496861228) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 65427317907539) (lf 1071938082556772364) (lf 65427317907539) (lf 65427317907539)) (lf 114852675792889672658419804) (lf 819740904289173528)) (node (node (lf 103915996881045) (lf 8043699249423435006004) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853205) (lf 9932718100) (lf 14832853205) (lf 14832853205)) (lf 3522833) (lf 7896125281440327368728)))) (node (node (node (node (lf 2617319431) (lf 7600770212876601507868) (lf 2617319431) (lf 2617319431)) (node (lf 8120639513) (lf 981894682144096328) (lf 8120639513) (lf 8120639513)) (node (lf 14967070935) (lf 90164919828502) (lf 14967070935) (lf 14967070935)) (lf 3522845)) (node (node (lf 46731190542357) (lf 9371909845535072895004) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 1318934) (lf 1564861) (lf 1564861)) (node (lf 1957999) (lf 134151559610406) (lf 1957999) (lf 1957999)) (lf 3490139)) (node (node (lf 270365) (lf 819754099502645288) (lf 270365) (lf 270365)) (node (lf 5436465169) (lf 81372987424776) (lf 5436465169) (lf 5436465169)) (lf 136905775440055) (lf 6346436645261274316816)) (node (node (lf 91277957943850287122137102) (lf 7600959372857044434988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973385289) (lf 81367216062478) (lf 5973385289) (lf 5973385289)) (lf 69827243663455) (lf 9371702677753190219800))) (node (node (node (lf 79791760605864921497911300) (lf 6862963500321660567580) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 67623924949019) (lf 7822347331036307374138) (lf 67623924949019) (lf 67623924949019)) (node (lf 729121) (lf 11006148634) (lf 729121) (lf 729121)) (lf 3506477)) (node (node (lf 1253401) (lf 7379481342685233922078) (lf 1253401) (lf 1253401)) (node (lf 1468220762757849094) (lf 10805379122) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1080995317645164718) (lf 137447141359666) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3482023)) (node (node (lf 12080971941) (lf 7600959370658021179432) (lf 12080971941) (lf 12080971941)) (node (lf 8855378520966094717072) (lf 9002749773083725561864) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1153058410315284696) (lf 7895981161854204739600)) (node (node (lf 7583703081) (lf 7379508373079091216430) (lf 7583703081) (lf 7583703081)) (node (lf 1794139) (lf 137447141163022) (lf 1794139) (lf 1794139)) (lf 1056893) (lf 7822203197156533583896))) (node (node (node (lf 43431850270727) (lf 8043591149838238384156) (lf 43431850270727) (lf 43431850270727)) (node (lf 12685107381) (lf 8043735291414593568844) (lf 12685107381) (lf 12685107381)) (node (lf 1982694) (lf 91270471270436) (lf 1982694) (lf 1982694)) (lf 3473729)) (node (node (lf 50031738707987) (lf 9150422816960100646942) (lf 50031738707987) (lf 50031738707987)) (node (lf 118761216090248) (lf 15973228654) (lf 118761216090248) (lf 118761216090248)) (node (lf 16846332147) (lf 16375513162) (lf 16846332147) (lf 16846332147)) (lf 3416479)) (node (node (lf 22542605918217) (lf 9371909852132142661672) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308438262711230484) (lf 945830695518486536) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139105067229371) (lf 954863186225037328)) (node (node (lf 29140480991253) (lf 963870387895713844) (lf 29140480991253) (lf 29140480991253)) (node (lf 137453853434066) (lf 81367216078868) (lf 137453853434066) (lf 137453853434066)) (lf 3482023) (lf 963870386016665624))) (node (node (node (lf 96767761850504) (lf 9150422815860589019164) (lf 96767761850504) (lf 96767761850504)) (node (lf 12819325111) (lf 9127862280) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642313) (lf 1125990074983989284) (lf 66528037642313) (lf 66528037642313)) (lf 3391821)) (node (node (lf 120958896832669) (lf 819749701456068648) (lf 120958896832669) (lf 120958896832669)) (node (lf 1695823) (lf 74773770108936) (lf 1695823) (lf 1695823)) (node (lf 139104664330421) (lf 134156391448686) (lf 139104664330421) (lf 139104664330421)) (lf 7379382255796850196496)) (node (node (lf 12483674284) (lf 8855247897879028072492) (lf 12483674284) (lf 12483674284)) (node (lf 65427317907527) (lf 11006148620) (lf 65427317907527) (lf 65427317907527)) (lf 114852675792886373586534460) (lf 7822122132363240767512)) (node (node (lf 1098981675520925844) (lf 7896161325630509187124) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832804045) (lf 134150351650836) (lf 14832804045) (lf 14832804045)) (lf 3326231) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 155653) (lf 9371909843336049639448) (lf 155653) (lf 155653)) (node (lf 1107989974287311014) (lf 9298122882434240004148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1826911) (lf 9002956945263654748180) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 3422724115) (lf 9298059818845317169180) (lf 3422724115) (lf 3422724115)) (node (lf 12819292319) (lf 1318926) (lf 12819292319) (lf 12819292319)) (node (lf 7584194637) (lf 9003083054849314373668) (lf 7584194637) (lf 7584194637)) (lf 3227987)) (node (node (lf 52228882915343) (lf 7895981175048344272936) (lf 52228882915343) (lf 52228882915343)) (node (lf 100949364644900102929432590) (lf 9126920200) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982617780) (lf 1071965570348154950) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 5829873768000938803216)) (node (node (lf 11879686309) (lf 954863188104085548) (lf 11879686309) (lf 11879686309)) (node (lf 135804250415315) (lf 13288128524) (lf 135804250415315) (lf 135804250415315)) (lf 139105067049149) (lf 6862900447727854010392))) (node (node (node (lf 2617434119) (lf 9150296715071022415900) (lf 2617434119) (lf 2617434119)) (node (lf 12416622761) (lf 1135019268498227276) (lf 12416622761) (lf 12416622761)) (node (lf 17114587351) (lf 6979731478) (lf 17114587351) (lf 17114587351)) (lf 3490079)) (node (node (lf 46732801122309) (lf 9372080982320913285148) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548465) (lf 11007172644) (lf 1548465) (lf 1548465)) (node (lf 1648386740299874350) (lf 13288128562) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3440993)) (node (node (lf 1319065) (lf 7896017203845363302440) (lf 1319065) (lf 1319065)) (node (lf 7583965201) (lf 9002677715489687502856) (lf 7583965201) (lf 7583965201)) (lf 140204310323415) (lf 7600815242275805528080)) (node (node (lf 16040583343) (lf 9150485875051465343020) (lf 16040583343) (lf 16040583343)) (node (lf 8120901657) (lf 3355656206) (lf 8120901657) (lf 8120901657)) (lf 115457138711701987074490430) (lf 7527046284777389129752))) (node (node (node (lf 110512261243017) (lf 9297933718055750565916) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548349) (lf 9371900854828492554298) (lf 1548349) (lf 1548349)) (node (lf 1826977) (lf 115454224252954) (lf 1826977) (lf 1826977)) (lf 3277107)) (node (node (lf 84628054252200188107194376) (lf 8043591150937750011934) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 126458200129735) (lf 1318986) (lf 126458200129735) (lf 126458200129735)) (node (lf 111225898279995991998988336) (lf 137447141605426) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408249)) (node (node (lf 1324083581899038726) (lf 7822338313941447966760) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1522266157846519826) (lf 1098953083654127624) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 2056315) (lf 6641611572038928285712)) (node (node (lf 16174686383) (lf 900819992709759022) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 15838576654) (lf 50033349713947) (lf 50033349713947)) (lf 2105593) (lf 7527082313574408159256))) (node (node (node (lf 9961448981879765196806) (lf 918834390011314204) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16980091061) (lf 9298122900026426048596) (lf 16980091061) (lf 16980091061)) (node (lf 892965) (lf 11006459940) (lf 892965) (lf 892965)) (lf 3260743)) (node (node (lf 1286173) (lf 8043699237328807100446) (lf 1286173) (lf 1286173)) (node (lf 181425459019851) (lf 16778535034) (lf 181425459019851) (lf 181425459019851)) (node (lf 1126035163149394130) (lf 135254024044626) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3383707)) (node (node (lf 89464347826477860678565896) (lf 7600842279266732589100) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1098999269854716114) (lf 114700) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144052860663316666) (lf 9371846788543219826704)) (node (node (lf 33538661720085) (lf 7600959377255090946100) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869853) (lf 7748371182666264117268) (lf 6241869853) (lf 6241869853)) (lf 3211535) (lf 8043618169236979400728)))) (node (node (node (node (lf 1409359877) (lf 6346391615862070296604) (lf 1409359877) (lf 1409359877)) (node (lf 135252682399910) (lf 900822192269885498) (lf 135252682399910) (lf 135252682399910)) (node (lf 6376087583) (lf 1125981278891212820) (lf 6376087583) (lf 6376087583)) (lf 3293467)) (node (node (lf 5570224147) (lf 9371864809538799108124) (lf 5570224147) (lf 5570224147)) (node (lf 516153) (lf 135250735710222) (lf 516153) (lf 516153)) (node (lf 139104396091565) (lf 91264431570982) (lf 139104396091565) (lf 139104396091565)) (lf 3391829)) (node (node (lf 86441664369572614550765582) (lf 7379481348182792060968) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 130855844044998) (lf 1071931485486956552) (lf 130855844044998) (lf 130855844044998)) (node (lf 140204444672243) (lf 1062964968028962898) (lf 140204444672243) (lf 140204444672243)) (lf 8043483056850111528976)) (node (node (lf 15906349229) (lf 7379535393577343860780) (lf 15906349229) (lf 15906349229)) (node (lf 1108007568621101266) (lf 15838576652) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445872513900345131228) (lf 6641584554839210524696))) (node (node (node (lf 13745036271623) (lf 6862945485923151052828) (lf 13745036271623) (lf 13745036271623)) (node (lf 16711622825) (lf 981902378725490774) (lf 16711622825) (lf 16711622825)) (node (lf 17114587295) (lf 851990) (lf 17114587295) (lf 17114587295)) (lf 3260711)) (node (node (lf 954862087519273109) (lf 8043537107742221467678) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450145) (lf 1125990077601628196) (lf 1450145) (lf 1450145)) (node (lf 140203907735759) (lf 15838576690) (lf 140203907735759) (lf 140203907735759)) (lf 3539297)) (node (node (lf 29139809902597) (lf 900819992307105832) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027448465) (lf 1062924286098063368) (lf 14027448465) (lf 14027448465)) (lf 9372058511608756486326) (lf 6420241635954756255760)) (node (node (lf 3288719405) (lf 7822347323339725979692) (lf 3288719405) (lf 3288719405)) (node (lf 14564384921) (lf 1125990074983677966) (lf 14564384921) (lf 14564384921)) (lf 140204578824415) (lf 9371720692151699734552))) (node (node (node (lf 109962438312073) (lf 819754098697338908) (lf 109962438312073) (lf 109962438312073)) (node (lf 8389107771) (lf 9150566947541339553850) (lf 8389107771) (lf 8389107771)) (node (lf 1810593) (lf 851994) (lf 1810593) (lf 1810593)) (lf 3424565)) (node (node (lf 972878685320454280) (lf 7379535385880762466334) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12101460473106039095304) (lf 852001) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507192107185) (lf 129755660517446) (lf 132507192107185) (lf 132507192107185)) (lf 3506553)) (node (node (lf 127005338443943) (lf 7896134297435675148328) (lf 127005338443943) (lf 127005338443943)) (node (lf 133055538430163) (lf 9127657480) (lf 133055538430163) (lf 133055538430163)) (lf 69827243499579) (lf 7379508356586416799760)) (node (node (lf 11879653521) (lf 8043618181331607306286) (lf 11879653521) (lf 11879653521)) (node (lf 104576584825608357357895706) (lf 16778215438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227907) (lf 8043591147639215128600))) (node (node (node (lf 1187857) (lf 1144014371380248604) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 9372081014206750490710) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015)) (lf 3490121)) (node (node (lf 33537051025421) (lf 8043744273325080887326) (lf 33537051025421) (lf 33537051025421)) (node (lf 100344827939109294114947084) (lf 1126029660020228204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104933028083) (lf 16375513192) (lf 139104933028083) (lf 139104933028083)) (lf 3506559)) (node (node (lf 97318121808009) (lf 6862999537914772619308) (lf 97318121808009) (lf 97318121808009)) (node (lf 1761367) (lf 9932275724) (lf 1761367) (lf 1761367)) (lf 68727732084845) (lf 6346382606463792283672)) (node (node (lf 93091568025198314593222676) (lf 9371846808334429126708) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389369933) (lf 945837291111596052) (lf 8389369933) (lf 8389369933)) (lf 3440913) (lf 9298059816646293913624)))) (node (node (node (node (lf 2483200005) (lf 6862900449926877265948) (lf 2483200005) (lf 2483200005)) (node (lf 8120639541) (lf 981886985562701882) (lf 8120639541) (lf 8120639541)) (node (lf 8523604047) (lf 6979534870) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 1220629) (lf 9298113862040845713436) (lf 1220629) (lf 1220629)) (node (lf 1056825) (lf 9933168660) (lf 1056825) (lf 1056825)) (node (lf 138554573168812) (lf 11140923430) (lf 138554573168812) (lf 138554573168812)) (lf 3424599)) (node (node (lf 122058542678175) (lf 7895990182247599030312) (lf 122058542678175) (lf 122058542678175)) (node (lf 5436465229) (lf 6051198663690790535176) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672215) (lf 9003083094431732973676) (lf 140204444672215) (lf 140204444672215)) (lf 7379409277394614468624)) (node (node (lf 1433647) (lf 8043618180232095678508) (lf 1433647) (lf 1433647)) (node (lf 5973401673) (lf 16778215436) (lf 5973401673) (lf 5973401673)) (lf 9445872510601273245884) (lf 7600815246673852039192))) (node (node (node (lf 40134926016521) (lf 8043537106642709839900) (lf 40134926016521) (lf 40134926016521)) (node (lf 67624059232283) (lf 9298059835337991585850) (lf 67624059232283) (lf 67624059232283)) (node (lf 761945) (lf 16509747222) (lf 761945) (lf 761945)) (lf 3457321)) (node (node (lf 10256524826167014998022) (lf 7527046288075924013086) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 47833655336967) (lf 91266444738593) (lf 47833655336967) (lf 47833655336967)) (node (lf 140203773452463) (lf 16778215474) (lf 140203773452463) (lf 140203773452463)) (lf 3309935)) (node (node (lf 99517413531813) (lf 1144014372185554984) (lf 99517413531813) (lf 99517413531813)) (node (lf 16174948553) (lf 7305649318299359805448) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445145505848) (lf 7379472327789397770256)) (node (node (lf 3288703017) (lf 8855419034664868462636) (lf 3288703017) (lf 3288703017)) (node (lf 16711885001) (lf 115454224252942) (lf 16711885001) (lf 16711885001)) (lf 9445881521099197104318) (lf 7379481339386699038744))) (node (node (node (lf 42333143965709) (lf 7600869292068403839004) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009373) (lf 9371900862525073948744) (lf 4094009373) (lf 4094009373)) (node (lf 1712289) (lf 135247849914394) (lf 1712289) (lf 1712289)) (lf 3375425)) (node (node (lf 50031738724379) (lf 7896044219945569435678) (lf 50031738724379) (lf 50031738724379)) (node (lf 114362699792520) (lf 15839010924) (lf 114362699792520) (lf 114362699792520)) (node (lf 1153054011731607728) (lf 852042) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3309947)) (node (node (lf 126456052383911) (lf 7896161319033439420456) (lf 126456052383911) (lf 126456052383911)) (node (lf 12544308438262711230546) (lf 135249057988616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204713140467) (lf 9371756716550672252944)) (node (node (lf 1378133375302656018) (lf 900819993112412212) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1126021967399051474) (lf 130849266532366) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326211) (lf 900819991233363992))) (node (node (node (lf 82209907429036952849072140) (lf 7822257242551085383708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228243487) (lf 137449759055994) (lf 4228243487) (lf 4228243487)) (node (lf 8121098345) (lf 90166933405732) (lf 8121098345) (lf 8121098345)) (lf 3260747)) (node (node (lf 85837127663781805736280076) (lf 9371927861033094037534) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129757137731789) (lf 9126903816) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104933028053) (lf 134156257230956) (lf 139104933028053) (lf 139104933028053)) (lf 6420151563962208682000)) (node (node (lf 828759099802157192) (lf 7822230229749414133804) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 65426781003847) (lf 1107966880112607244) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672658419772) (lf 6862891440528599253016)) (node (node (lf 134702859460773) (lf 9298077846437966217268) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853197) (lf 115458653700116) (lf 14832853197) (lf 14832853197)) (lf 3211543) (lf 8043699234030272217112)))) (node (node (node (node (lf 4764803079) (lf 7822131141761518780444) (lf 4764803079) (lf 4764803079)) (node (lf 12416639157) (lf 1144024268729729096) (lf 12416639157) (lf 12416639157)) (node (lf 14967070927) (lf 91262820859926) (lf 14967070927) (lf 14967070927)) (lf 3359007)) (node (node (lf 29138736029701) (lf 8855419025868775440412) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564857) (lf 10805379094) (lf 1564857) (lf 1564857)) (node (lf 69826572574799) (lf 135251071254566) (lf 69826572574799) (lf 69826572574799)) (lf 3539291)) (node (node (lf 270361) (lf 7379508369780556333096) (lf 270361) (lf 270361)) (node (lf 5436448841) (lf 7305577260705321746440) (lf 5436448841) (lf 5436448841)) (lf 136905775308983) (lf 6420223621556246741008)) (node (node (lf 16040468655) (lf 7822320301741961707564) (lf 16040468655) (lf 16040468655)) (node (lf 8120901717) (lf 9932275726) (lf 8120901717) (lf 8120901717)) (lf 69827243663423) (lf 6420241640352802766872))) (node (node (node (lf 79791760605869319544422404) (lf 7379472334386467536924) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 94905178124558541550665754) (lf 8043708259921224646714) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194915959185433296928) (lf 945846087204503578) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506479)) (node (node (lf 13745439023113) (lf 7527055295275178770462) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393167559) (lf 13288128545) (lf 118211393167559) (lf 118211393167559)) (node (lf 1144045712428351662) (lf 1071972167417741362) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506545)) (node (node (lf 12081004709) (lf 7822320299542938452008) (lf 12081004709) (lf 12081004709)) (node (lf 1728595) (lf 9076536749378697986056) (lf 1728595) (lf 1728595)) (lf 1153058410315284664) (lf 8043555114444149587984)) (node (node (lf 7583703057) (lf 7527082325669036064814) (lf 7583703057) (lf 7583703057)) (node (lf 67626206978075) (lf 13288128526) (lf 67626206978075) (lf 67626206978075)) (lf 1056889) (lf 9371729699350954491928))) (node (node (node (lf 25840603766799) (lf 9297969746852769595420) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107373) (lf 9298113888429124780108) (lf 12685107373) (lf 12685107373)) (node (lf 893033) (lf 747687703063347236) (lf 893033) (lf 893033)) (lf 3506497)) (node (node (lf 10404224882845128286226) (lf 9297996769550045495326) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 50033081294923) (lf 15972966510) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662547) (lf 16778215498) (lf 16443662547) (lf 16443662547)) (lf 3441021)) (node (node (lf 57727112241189) (lf 6641611587432091074604) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704738771155) (lf 8707809033486695284744) (lf 134704738771155) (lf 134704738771155)) (lf 139105067032763) (lf 1144014370574942224)) (node (node (lf 64324987412517) (lf 1144014372990861364) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 9932292116) (lf 1810525) (lf 1810525)) (lf 3514795) (lf 981884784526180376))) (node (node (node (lf 114361021759633) (lf 9297996768450533867548) (lf 114361021759633) (lf 114361021759633)) (node (lf 12819325103) (lf 74773770280968) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642281) (lf 9224317882944665042980) (lf 66528037642281) (lf 66528037642281)) (lf 3457357)) (node (node (lf 17044242358287) (lf 7379472340983537303592) (lf 17044242358287) (lf 17044242358287)) (node (lf 61028197556295) (lf 1071931485486940168) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863572) (lf 135256305746036) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7526956208386795044880)) (node (node (lf 59926403915789) (lf 9150395803058917769260) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426780905495) (lf 90164919828492) (lf 65426780905495) (lf 65426780905495)) (lf 139105067245805) (lf 7895909108658213191704)) (node (node (lf 9002857885867424645268) (lf 8043735278220454035508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980353237) (lf 135249863294996) (lf 16980353237) (lf 16980353237)) (lf 3375385) (lf 9298113859841822457880))))) (node (node (node (node (node (lf 155655) (lf 9298140881439586730008) (lf 155655) (lf 155655)) (node (lf 135252682408119) (lf 9371909858729212428340) (lf 135252682408119) (lf 135252682408119)) (node (lf 6376087639) (lf 9224317874148572020756) (lf 6376087639) (lf 6376087639)) (lf 3522841)) (node (node (lf 5570207763) (lf 7822338307344378200092) (lf 5570207763) (lf 5570207763)) (node (lf 17114325175) (lf 1056782) (lf 17114325175) (lf 17114325175)) (node (lf 68727060930637) (lf 9224443983734231646244) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)) (node (node (lf 52231030431771) (lf 9371720700947792756776) (lf 52231030431771) (lf 52231030431771)) (node (lf 131405666967751) (lf 891787497707782152) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 1098987168515031110) (lf 2023543) (lf 2023543)) (lf 6641530507245635469328)) (node (node (lf 15906250925) (lf 963870387358842924) (lf 15906250925) (lf 15906250925)) (node (lf 122609976631495) (lf 606220) (lf 122609976631495) (lf 122609976631495)) (lf 139104664527069) (lf 8043492068447412797464))) (node (node (node (lf 4764917767) (lf 9297870667660967264284) (lf 4764917767) (lf 4764917767)) (node (lf 12416622745) (lf 1144026467752984652) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 137447141163030) (lf 14967038111) (lf 14967038111)) (lf 3522847)) (node (node (lf 98966516727957) (lf 819747501761691678) (lf 98966516727957) (lf 98966516727957)) (node (lf 1548449) (lf 891802890870751265) (lf 1548449) (lf 1548449)) (node (lf 140203907735783) (lf 606258) (lf 140203907735783) (lf 140203907735783)) (lf 3473761)) (node (node (lf 1319057) (lf 8043591156435308150824) (lf 1319057) (lf 1319057)) (node (lf 14027448525) (lf 9076464691784659927048) (lf 14027448525) (lf 14027448525)) (lf 140204310323383) (lf 7822176171160722800656)) (node (node (lf 131404458746023) (lf 9371846803936382615596) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564384981) (lf 213006) (lf 14564384981) (lf 14564384981)) (lf 140204578889967) (lf 7600833261072361553944))) (node (node (node (lf 92369178460297) (lf 6641611578635998052380) (lf 92369178460297) (lf 92369178460297)) (node (lf 4094124085) (lf 8043744288718243676218) (lf 4094124085) (lf 4094124085)) (node (lf 1810649) (lf 13288128538) (lf 1810649) (lf 1810649)) (lf 3309875)) (node (node (lf 101715094446217) (lf 837769596852715550) (lf 101715094446217) (lf 101715094446217)) (node (lf 126458200178887) (lf 1056842) (lf 126458200178887) (lf 126458200178887)) (node (lf 111225898279995991730552880) (lf 1126030756914511922) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3424633)) (node (node (lf 161630893957126) (lf 7896125290236420390952) (lf 161630893957126) (lf 161630893957126)) (node (lf 120410953392339) (lf 108860778528776) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483) (lf 819750799357100048)) (node (node (lf 11879686313) (lf 918834391219273774) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694811) (lf 15972810766) (lf 67626072694811) (lf 67626072694811)) (lf 2105585) (lf 7600869289869380583448))) (node (node (node (lf 9961593097067841052678) (lf 954863187030343708) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12684992669) (lf 9371909876321398472788) (lf 12684992669) (lf 12684992669)) (node (lf 958501) (lf 115459727441956) (lf 958501) (lf 958501)) (lf 3342663)) (node (node (lf 15944730714125) (lf 8043708244528061857822) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 1126008769299300422) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 137453047332946) (lf 2007157) (lf 2007157)) (lf 3408255)) (node (node (lf 97318121824421) (lf 7822203208151649861676) (lf 97318121824421) (lf 97318121824421)) (node (lf 990910679573217428) (lf 81365337014284) (lf 990910679573217428) (lf 990910679573217428)) (lf 1135045111048782010) (lf 9298113855443775946768)) (node (node (lf 64325524299813) (lf 7822320306140008218676) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820749) (lf 91269397528596) (lf 6241820749) (lf 6241820749)) (lf 3244303) (lf 7527172385566955733016)))) (node (node (node (node (lf 2483101701) (lf 6420178592157042720796) (lf 2483101701) (lf 2483101701)) (node (lf 1515577) (lf 918836590779400250) (lf 1515577) (lf 1515577)) (node (lf 6376054863) (lf 91262015455254) (lf 6376054863) (lf 6376054863)) (lf 3326235)) (node (node (lf 3422773267) (lf 8043708243428550230044) (lf 3422773267) (lf 3422773267)) (node (lf 516145) (lf 81372517711892) (lf 516145) (lf 516145)) (node (lf 132507057627309) (lf 108862791794726) (lf 132507057627309) (lf 132507057627309)) (lf 3424597)) (node (node (lf 12751995039) (lf 7527055300772736909352) (lf 12751995039) (lf 12751995039)) (node (lf 130856783577295) (lf 1107960283042791432) (lf 130856783577295) (lf 130856783577295)) (node (lf 136905775538391) (lf 1071986461069115496) (lf 136905775538391) (lf 136905775538391)) (lf 6198817656675055681552)) (node (node (lf 130304007577765) (lf 7527109346167288709164) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568621101254) (lf 15972810764) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445872513900345131196) (lf 819747501359038488))) (node (node (node (lf 13745036271621) (lf 7527028272577902870556) (lf 13745036271621) (lf 13745036271621)) (node (lf 16711622809) (lf 1144031965311123542) (lf 16711622809) (lf 16711622809)) (node (lf 778333) (lf 15838576662) (lf 778333) (lf 778333)) (lf 3309863)) (node (node (lf 17044108140551) (lf 9297915704756752678942) (lf 17044108140551) (lf 17044108140551)) (node (lf 9445588753034933305504) (lf 1157562554194542628) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 140203907735727) (lf 15972810802) (lf 140203907735727) (lf 140203907735727)) (lf 3211631)) (node (node (lf 3557105701) (lf 918834390816620584) (lf 3557105701) (lf 3557105701)) (node (lf 14027432137) (lf 9127018504) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 6641602564839673528336)) (node (node (lf 3288719401) (lf 7896161321232462676012) (lf 3288719401) (lf 3288719401)) (node (lf 14564368585) (lf 11140382734) (lf 14564368585) (lf 14564368585)) (lf 140204578824383) (lf 6641611576436974796824))) (node (node (node (lf 900812294652559497) (lf 6862999529118679597084) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094074925) (lf 9298140900131284402234) (lf 4094074925) (lf 4094074925)) (node (lf 1777873) (lf 15838576666) (lf 1777873) (lf 1777873)) (lf 3506485)) (node (node (lf 7969822190145161560200) (lf 7527109338470707314718) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 99135754527527676485877768) (lf 1319016) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1153054011731837136) (lf 130855172161606) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539321)) (node (node (lf 127005875314855) (lf 8855364989270316662824) (lf 127005875314855) (lf 127005875314855)) (node (lf 133055538446547) (lf 129751499767816) (lf 133055538446547) (lf 133055538446547)) (lf 1702429936701104218) (lf 7527082309176361648144)) (node (node (lf 16174686377) (lf 7600959373956556062766) (lf 16174686377) (lf 16174686377)) (node (lf 138003542139091) (lf 108858631045134) (lf 138003542139091) (lf 138003542139091)) (lf 3260675) (lf 9297969744653746339864))) (node (node (node (lf 9346855575561) (lf 7379535384781250838556) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341807) (lf 9372081016405773746266) (lf 4228341807) (lf 4228341807)) (node (lf 16577781959) (lf 135250937036836) (lf 16577781959) (lf 16577781959)) (lf 3539273)) (node (node (lf 51129237069837) (lf 8855419026968287068190) (lf 51129237069837) (lf 51129237069837)) (node (lf 12249124504285802504204) (lf 1126030759531855982) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136905641320661) (lf 16509747304) (lf 136905641320661) (lf 136905641320661)) (lf 3539327)) (node (node (lf 101716168319113) (lf 7379508371979579588652) (lf 101716168319113) (lf 101716168319113)) (node (lf 65426915254355) (lf 891794094777597964) (lf 65426915254355) (lf 65426915254355)) (lf 68727732084797) (lf 6420169582758764707864)) (node (node (lf 101716973625493) (lf 7822338320538517733428) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241755165) (lf 81370840186900) (lf 6241755165) (lf 6241755165)) (lf 3457297) (lf 9371846792941266337816)))) (node (node (node (node (lf 1006706695) (lf 7379409283991684235292) (lf 1006706695) (lf 1006706695)) (node (lf 3825541145) (lf 954873084379824200) (lf 3825541145) (lf 3825541145)) (node (lf 6375989279) (lf 129749620047894) (lf 6375989279) (lf 6375989279)) (lf 3473693)) (node (node (lf 46732801122323) (lf 9371900838335818137628) (lf 46732801122323) (lf 46732801122323)) (node (lf 1056817) (lf 88520618754068) (lf 1056817) (lf 1056817)) (node (lf 131957301805228) (lf 129753513033766) (lf 131957301805228) (lf 131957301805228)) (lf 3359067)) (node (node (lf 1318945) (lf 9297942731852075089960) (lf 1318945) (lf 1318945)) (node (lf 5436465225) (lf 6124985639985762959368) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672183) (lf 9224471044914414518380) (lf 140204444672183) (lf 140204444672183)) (lf 7526983229984559317008)) (node (node (lf 61026049777679) (lf 8855274919476792344620) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120901719) (lf 6979928076) (lf 8120901719) (lf 8120901719)) (lf 69827243729007) (lf 7822176175558769311768))) (node (node (node (lf 40134926082057) (lf 6641602571436743295004) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576115739) (lf 7822338323837052616762) (lf 34638576115739) (lf 34638576115739)) (node (lf 1056861) (lf 16778215446) (lf 1056861) (lf 1056861)) (lf 3391789)) (node (node (lf 10256777027746147745798) (lf 8043555122140730982430) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1468220762757857351) (lf 1125991177113255974) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 140203773255855) (lf 1126008766681628722) (lf 140203773255855) (lf 140203773255855)) (lf 3375473)) (node (node (lf 98967590600869) (lf 8043618178033072422952) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399313) (lf 738665110645800968) (lf 14027399313) (lf 14027399313)) (lf 113643749955257345633878072) (lf 7527046280379342618640)) (node (node (lf 3288702993) (lf 9150666019036560490540) (lf 3288702993) (lf 3288702993)) (node (lf 14564270233) (lf 6979731470) (lf 14564270233) (lf 14564270233)) (lf 9445881518900173848766) (lf 7527055291976643887128))) (node (node (node (lf 42334217707533) (lf 7822230220953321111580) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107757) (lf 9298140907827865796680) (lf 8389107757) (lf 8389107757)) (node (lf 9445732885817342951584) (lf 1099008059235991578) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408193)) (node (node (lf 50029859659795) (lf 8043618172535514284062) (lf 50029859659795) (lf 50029859659795)) (node (lf 118760746303624) (lf 17248911468) (lf 118760746303624) (lf 118760746303624)) (node (lf 1153054011597390000) (lf 15838576714) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3375485)) (node (node (lf 126456052433063) (lf 8043735271623384268840) (lf 126456052433063) (lf 126456052433063)) (node (lf 12544200349672429731860) (lf 137448081276936) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140204713140443) (lf 900819990696493072)) (node (node (lf 168229171781650) (lf 918834391621926964) (lf 168229171781650) (lf 168229171781650)) (node (lf 137453853442267) (lf 137447141605390) (lf 137453853442267) (lf 137453853442267)) (lf 3350935) (lf 918834389742878744))) (node (node (node (lf 82209907429036952849072136) (lf 8043618171436002656284) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341871) (lf 738665108095639560) (lf 8523341871) (lf 8523341871)) (node (lf 7584161833) (lf 1071946878650236964) (lf 7584161833) (lf 7584161833)) (lf 3293515)) (node (node (lf 85837127663781805736230924) (lf 6420241649148895789096) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15839494349) (lf 891787497707765768) (lf 15839494349) (lf 15839494349)) (node (lf 139104933028021) (lf 135255768875116) (lf 139104933028021) (lf 139104933028021)) (lf 6641512492847125954576)) (node (node (lf 1433773) (lf 7896017206044386557996) (lf 1433773) (lf 1433773)) (node (lf 47834326425623) (lf 180236) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658288700) (lf 7379400274593406222360)) (node (node (lf 134702322458773) (lf 9371864822732938641460) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353243) (lf 9932963860) (lf 16980353243) (lf 16980353243)) (lf 3277079) (lf 9298077831044803428376)))) (node (node (node (node (lf 1543626759) (lf 7895918118056491204636) (lf 1543626759) (lf 1543626759)) (node (lf 12416639145) (lf 954875283403079756) (lf 12416639145) (lf 12416639145)) (node (lf 17114587355) (lf 11140382742) (lf 17114587355) (lf 17114587355)) (lf 3408159)) (node (node (lf 46730922074117) (lf 9150566931048665137180) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564849) (lf 1318938) (lf 1564849) (lf 1564849)) (node (lf 69826438094895) (lf 137450094542886) (lf 69826438094895) (lf 69826438094895)) (lf 3318163)) (node (node (lf 270353) (lf 7527082322370501181480) (lf 270353) (lf 270353)) (node (lf 5436448785) (lf 7748299118475156291592) (lf 5436448785) (lf 5436448785)) (lf 140204310421719) (lf 6641584550441164013584)) (node (node (lf 131403519221927) (lf 7896107278036934131756) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973385241) (lf 1745010702) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186634747966) (lf 6641602569237720039448))) (node (node (node (lf 92919001391241) (lf 7527046286976412385308) (lf 92919001391241) (lf 92919001391241)) (node (lf 16845873339) (lf 7896161328929044070458) (lf 16845873339) (lf 16845873339)) (node (lf 1827037) (lf 11140382746) (lf 1827037) (lf 1827037)) (lf 3522863)) (node (node (lf 48932092846101) (lf 8043564129339985739806) (lf 48932092846101) (lf 48932092846101)) (node (lf 127008023060679) (lf 13288874054) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 1108000964973576242) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 1368103) (lf 7896107275837910876200) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 9224110701968642834440) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302812229816) (lf 8855211853688846254096)) (node (node (lf 11879702701) (lf 7600869301964008489006) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 606222) (lf 52232909840411) (lf 52232909840411)) (lf 1056881) (lf 819754098428903448))) (node (node (node (lf 43432789811215) (lf 9371756723147742019612) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107357) (lf 9298122895628379537484) (lf 12685107357) (lf 12685107357)) (node (lf 958569) (lf 747687705076613156) (lf 958569) (lf 958569)) (lf 3522881)) (node (node (lf 10404368998033204142098) (lf 9371783745845017919518) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1486237360290627659) (lf 16375513121) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846348531) (lf 14093713490) (lf 16846348531) (lf 16846348531)) (lf 3506557)) (node (node (lf 57727112241161) (lf 819750801236148268) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206611) (lf 1107960283043528712) (lf 134705007206611) (lf 134705007206611)) (lf 140204578660539) (lf 8043618164838932889616)) (node (node (lf 64324987412501) (lf 7896044232040197341236) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869909) (lf 81368826691604) (lf 6241869909) (lf 6241869909)) (lf 3547567) (lf 1144014371111813144))) (node (node (node (lf 936845490254913672) (lf 9371783744745506291740) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12819325087) (lf 1318924) (lf 12819325087) (lf 12819325087)) (node (lf 62129453998121) (lf 1071946878650482724) (lf 62129453998121) (lf 62129453998121)) (lf 3359055)) (node (node (lf 34636696870935) (lf 7527046293573482151976) (lf 34636696870935) (lf 34636696870935)) (node (lf 43435743043599) (lf 1107960283042775048) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863540) (lf 137455329034356) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7822104113566684741648)) (node (node (lf 11068532865974057410596) (lf 9371756731943835041836) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 103367511432038939215151174) (lf 1125990074983677964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139105067245757) (lf 8043483061248158040088)) (node (node (lf 135802102669479) (lf 9298113875234985246772) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 137448886583316) (lf 14832803997) (lf 14832803997)) (lf 3408153) (lf 9371900836136794882072))))) (node (node (node (node (node (lf 141838207991812) (lf 9371927857734559154200) (lf 141838207991812) (lf 141838207991812)) (node (lf 135252279746726) (lf 9371927873127721943092) (lf 135252279746726) (lf 135252279746726)) (node (lf 6376087631) (lf 1071938082557460500) (lf 6376087631) (lf 6376087631)) (lf 3244315)) (node (node (lf 1812127763) (lf 8043699236229295472668) (lf 1812127763) (lf 1812127763)) (node (lf 17114325151) (lf 108862456250382) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930605) (lf 9224471005331995918372) (lf 68727060930605) (lf 68727060930605)) (lf 3293523)) (node (node (lf 86441664369572614550798358) (lf 6641611585233067819048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 131406606491847) (lf 74771756859400) (lf 131406606491847) (lf 131406606491847)) (node (lf 69827109511255) (lf 129749620686922) (lf 69827109511255) (lf 69827109511255)) (lf 6862891436130552741904)) (node (node (lf 12684992677) (lf 981884785868357676) (lf 12684992677) (lf 12684992677)) (node (lf 135804653068499) (lf 14093533196) (lf 135804653068499) (lf 135804653068499)) (lf 139104664527037) (lf 6346436649659320827928))) (node (node (node (lf 4765048839) (lf 9371657643955939688476) (lf 4765048839) (lf 4765048839)) (node (lf 16711622837) (lf 963886880704348244) (lf 16711622837) (lf 16711622837)) (node (lf 17114587343) (lf 606230) (lf 17114587343) (lf 17114587343)) (lf 3211559)) (node (node (lf 116560313385109) (lf 7527028273677414498334) (lf 116560313385109) (lf 116560313385109)) (node (lf 1515697) (lf 945846087204503585) (lf 1515697) (lf 1515697)) (node (lf 132507192058063) (lf 14093533234) (lf 132507192058063) (lf 132507192058063)) (lf 3490145)) (node (node (lf 1351717) (lf 9371756729744811786280) (lf 1351717) (lf 1351717)) (node (lf 14027448521) (lf 9126985736) (lf 14027448521) (lf 14027448521)) (lf 140204310192311) (lf 7895963147455695224848)) (node (node (lf 1071961176731410598) (lf 7822338316140471222316) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14564384969) (lf 11006148622) (lf 14564384969) (lf 14564384969)) (lf 140204578889951) (lf 7822194189957278826520))) (node (node (node (lf 109961364504713) (lf 6862972507520915324956) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094124077) (lf 9298122885732774887482) (lf 4094124077) (lf 4094124077)) (node (lf 1810641) (lf 606234) (lf 1810641) (lf 1810641)) (lf 3326259)) (node (node (lf 828750302635262088) (lf 954863187164561438) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1646665) (lf 14093533217) (lf 1646665) (lf 1646665)) (node (lf 111225898279994892218925104) (lf 1126035154961088562) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3449251)) (node (node (lf 161631296610310) (lf 8043699242826365239336) (lf 161631296610310) (lf 161631296610310)) (node (lf 1089990970954121427) (lf 9127411720) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 69827377979451) (lf 7379481334988652527632)) (node (node (lf 11879686289) (lf 954863188238303278) (lf 11879686289) (lf 11879686289)) (node (lf 67626072629275) (lf 16375513102) (lf 67626072629275) (lf 67626072629275)) (lf 3195139) (lf 7822230218754297856024))) (node (node (node (lf 9961593105863934074886) (lf 981884784794615836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16980091053) (lf 9372081013107238862932) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 11006705700) (lf 16577847527) (lf 16577847527)) (lf 3424585)) (node (node (lf 33537051025429) (lf 8043735266125826129950) (lf 33537051025429) (lf 33537051025429)) (node (lf 59928551710733) (lf 10805379146) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 15838576744) (lf 68727597867061) (lf 68727597867061)) (lf 3441023)) (node (node (lf 101716168335525) (lf 9371729710346070769708) (lf 101716168335525) (lf 101716168335525)) (node (lf 9003002018649834406036) (lf 81365605449740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144052310303523002) (lf 5829873772398985314328)) (node (node (lf 64324987297813) (lf 7896107282434980642868) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 747678906970325012) (lf 8389369941) (lf 8389369941)) (lf 3293455) (lf 7600959361861928157208)))) (node (node (node (node (lf 1409392645) (lf 6641539521041959993372) (lf 1409392645) (lf 1409392645)) (node (lf 3825639465) (lf 954865387798429754) (lf 3825639465) (lf 3825639465)) (node (lf 8523604055) (lf 3355656214) (lf 8523604055) (lf 8523604055)) (lf 3375389)) (node (node (lf 5570256915) (lf 7896161312436369653788) (lf 5570256915) (lf 5570256915)) (node (lf 1056831) (lf 88520618557460) (lf 1056831) (lf 1056831)) (node (lf 139104127393965) (lf 11140677670) (lf 139104127393965) (lf 139104127393965)) (lf 3539285)) (node (node (lf 14899478687) (lf 7600842277067709333544) (lf 14899478687) (lf 14899478687)) (node (lf 130856783569094) (lf 1125974681820708872) (lf 130856783569094) (lf 130856783569094)) (node (lf 136905775538359) (lf 1099009158747635816) (lf 136905775538359) (lf 136905775538359)) (lf 6346391609265000529936)) (node (node (lf 130304812884133) (lf 7822257251347178405932) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777753) (lf 16375513100) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124) (lf 7379454317788934766616))) (node (node (node (lf 22541666230281) (lf 7822176177757792567324) (lf 22541666230281) (lf 22541666230281)) (node (lf 1531963) (lf 1144034164334379098) (lf 1531963) (lf 1531963)) (node (lf 778329) (lf 15972810774) (lf 778329) (lf 778329)) (lf 3326247)) (node (node (lf 47830836387863) (lf 6641602572536254922782) (lf 47830836387863) (lf 47830836387863)) (node (lf 1630279) (lf 11140382753) (lf 1630279) (lf 1630279)) (node (lf 132507191861423) (lf 16375513138) (lf 132507191861423) (lf 132507191861423)) (lf 3244399)) (node (node (lf 2751766533) (lf 954863187835650088) (lf 2751766533) (lf 2751766533)) (node (lf 16174948557) (lf 738665109035188232) (lf 16174948557) (lf 16174948557)) (lf 113643749955258445950943320) (lf 819749699845455888)) (node (node (lf 3288719377) (lf 9371900847131911159852) (lf 3288719377) (lf 3288719377)) (node (lf 16711885013) (lf 91264431472654) (lf 16711885013) (lf 16711885013)) (lf 140204578693311) (lf 819750799893970968))) (node (node (node (lf 15944059559941) (lf 7379508363183486566428) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094074909) (lf 9371927876426256826426) (lf 4094074909) (lf 4094074909)) (node (lf 1777825) (lf 16375513114) (lf 1777825) (lf 1777825)) (lf 3522875)) (node (node (lf 32437673631771) (lf 7600896314765679738910) (lf 32437673631771) (lf 32437673631771)) (node (lf 12101532535098593320968) (lf 1056872) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1153054011731837104) (lf 134153707094086) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3219847)) (node (node (lf 100067236446375) (lf 9298086847040151207976) (lf 100067236446375) (lf 100067236446375)) (node (lf 1744981) (lf 130851011411976) (lf 1744981) (lf 1744981)) (lf 1702428837122097210) (lf 7822230214356251344912)) (node (node (lf 16174686353) (lf 7822320302841473335342) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967399051474) (lf 6979928078) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3293443) (lf 9371756720948718764056))) (node (node (node (lf 26939175854093) (lf 7527109337371195686940) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341791) (lf 10805583886) (lf 4228341791) (lf 4228341791)) (node (lf 16577781927) (lf 137449960325156) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 51131384569883) (lf 9150566932148176764958) (lf 51131384569883) (lf 51131384569883)) (node (lf 14765654221) (lf 74768267182088) (lf 14765654221) (lf 14765654221)) (node (lf 139104664576213) (lf 16778215528) (lf 139104664576213) (lf 139104664576213)) (lf 6198790635077291409424)) (node (node (lf 828759099802173604) (lf 7527082324569524437036) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 65426915254295) (lf 945837291111350284) (lf 65426915254295) (lf 65426915254295)) (lf 68727329366109) (lf 6641530511643681980440)) (node (node (lf 134702591025317) (lf 7896125296833490157620) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369885) (lf 108861583835156) (lf 8389369885) (lf 8389369885)) (lf 3490065) (lf 7822338305145354944536)))) (node (node (node (node (lf 1543577607) (lf 7526983236581629083676) (lf 1543577607) (lf 1543577607)) (node (lf 8120639529) (lf 963880283634581576) (lf 8120639529) (lf 8120639529)) (node (lf 8523603999) (lf 11006148630) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 29139004497941) (lf 9298122869240100470812) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788214909369626001440) (lf 1125988427461771284) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138554371571884) (lf 130853024677926) (lf 138554371571884) (lf 138554371571884)) (lf 3391835)) (node (node (lf 270367) (lf 9371729708147047514152) (lf 270367) (lf 270367)) (node (lf 7583965263) (lf 666607514997129224) (lf 7583965263) (lf 7583965263)) (lf 136905775440087) (lf 8043492064049366286352)) (node (node (lf 11142328850567662002190) (lf 7527172396562072010796) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5973401625) (lf 130849266532364) (lf 5973401625) (lf 5973401625)) (lf 69827243728991) (lf 7895963151853741735960))) (node (node (node (lf 79790579942186610048679940) (lf 819749700650762268) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 67624193450011) (lf 8043699252721969889338) (lf 67624193450011) (lf 67624193450011)) (node (lf 1056857) (lf 137447141605398) (lf 1056857) (lf 1056857)) (lf 3457325)) (node (node (lf 10256777031044682629126) (lf 6862972508620426952734) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1468220762355195910) (lf 1318962) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1144046262788341934) (lf 115454224449586) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3457393)) (node (node (lf 11544101029) (lf 7527172394363048755240) (lf 11544101029) (lf 11544101029)) (node (lf 16174948497) (lf 8781388844198808289288) (lf 16174948497) (lf 16174948497)) (lf 136905775554777) (lf 7822194185559232315408)) (node (node (lf 3288670225) (lf 819754099905298478) (lf 3288670225) (lf 3288670225)) (node (lf 16711884953) (lf 135247849472014) (lf 16711884953) (lf 16711884953)) (lf 1056895) (lf 7600842268271616311320))) (node (node (node (lf 42334217805837) (lf 7896017197248293535772) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1126034055449444378) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 50031738740763) (lf 8855274911780210950174) (lf 50031738740763) (lf 50031738740763)) (node (lf 972891882211819656) (lf 15972810785) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577896691) (lf 15972810826) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 1384489) (lf 9371900844932887904296) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400632852) (lf 8707754990291166740488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139105067229403) (lf 918834389206007824)) (node (node (lf 1482805) (lf 954863188640956468) (lf 1482805) (lf 1482805)) (node (lf 137453719216338) (lf 81365605466132) (lf 137453719216338) (lf 137453719216338)) (lf 3449251) (lf 954863186761908248))) (node (node (node (lf 82209907429036952849055752) (lf 8855274910680699322396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341855) (lf 747672307484598280) (lf 8523341855) (lf 8523341855)) (node (lf 8121032777) (lf 1098968476817113124) (lf 8121032777) (lf 8121032777)) (lf 3342667)) (node (node (lf 990895282853224596) (lf 6641602578033813061672) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 129757137731789) (lf 945830694041518088) (lf 129757137731789) (lf 129757137731789)) (node (lf 136905641074869) (lf 137454792163436) (lf 136905641074869) (lf 136905641074869)) (lf 819738704729014288)) (node (node (lf 1532077) (lf 8043591158634331406380) (lf 1532077) (lf 1532077)) (node (lf 65426781003799) (lf 213004) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672121417788) (lf 7526974227183351070744)) (node (node (lf 1098981675520925860) (lf 7822347327737772490804) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853149) (lf 129752305074196) (lf 14832853149) (lf 14832853149)) (lf 3293463) (lf 9371864807339775852568)))) (node (node (node (node (lf 2617368583) (lf 8043492070646436053020) (lf 2617368583) (lf 2617368583)) (node (lf 12416639129) (lf 963882482657837132) (lf 12416639129) (lf 12416639129)) (node (lf 14967070879) (lf 91264431472662) (lf 14967070879) (lf 14967070879)) (lf 3440927)) (node (node (lf 46732801155093) (lf 9298140883638609985564) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564833) (lf 747687700647411745) (lf 1564833) (lf 1564833)) (node (lf 1648386740367253582) (lf 1098969576328740902) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3375457)) (node (node (lf 1319071) (lf 7600869298665473605672) (lf 1319071) (lf 1319071)) (node (lf 7583965257) (lf 666607518621007880) (lf 7583965257) (lf 7583965257)) (lf 140204310421687) (lf 7379454313390888255504)) (node (node (lf 12819226791) (lf 8043681230626878980140) (lf 12819226791) (lf 12819226791)) (node (lf 8120901705) (lf 180238) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186634616894) (lf 819749700382326808))) (node (node (node (lf 110511187435657) (lf 7822194192156302082076) (lf 110511187435657) (lf 110511187435657)) (node (lf 16845889723) (lf 8043735281518988918842) (lf 16845889723) (lf 16845889723)) (node (lf 1827033) (lf 409626) (lf 1827033) (lf 1827033)) (lf 3195187)) (node (node (lf 84628054252200188107210772) (lf 819754098831556638) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023109831) (lf 13288611910) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856946281) (lf 1126015363751493682) (lf 62129856946281) (lf 62129856946281)) (lf 3252619)) (node (node (lf 1324083581899038726) (lf 9371846801737359360040) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1522263958689046546) (lf 91268592222216) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 1153058410315055288) (lf 9150359758868735950864)) (node (node (lf 11879702697) (lf 7822230230848925761582) (lf 11879702697) (lf 11879702697)) (node (lf 67626341195803) (lf 14093533198) (lf 67626341195803) (lf 67626341195803)) (lf 2105599) (lf 6862999526919656341528))) (node (node (node (lf 43433863553039) (lf 837769596718497820) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091067) (lf 9298140910026889052236) (lf 16980091067) (lf 16980091067)) (node (lf 860197) (lf 11006263332) (lf 860197) (lf 860197)) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 7600959365160463040542) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 181424653697099) (lf 16375881844) (lf 181424653697099) (lf 181424653697099)) (node (lf 16577880275) (lf 129756465823826) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 57727112224777) (lf 7379481350381815316524) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330785941) (lf 9076861008551869251592) (lf 121510330785941) (lf 121510330785941)) (lf 1144052860663513306) (lf 7600959357463881646096)) (node (node (lf 31339638464533) (lf 8043618184630142189620) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869901) (lf 81367216111636) (lf 6241869901) (lf 6241869901)) (lf 3211529) (lf 7527109335172172431384))) (node (node (node (lf 1543675923) (lf 7822320292945868685340) (lf 1543675923) (lf 1543675923)) (node (lf 17114325179) (lf 1056780) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 1107975676206317604) (lf 1941613) (lf 1941613)) (lf 3457359)) (node (node (lf 52228882915351) (lf 7600833269868454576168) (lf 52228882915351) (lf 52228882915351)) (node (lf 61028197556239) (lf 74768267198472) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117027414004367540) (lf 108858631077958) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7895891089861657165840)) (node (node (lf 11068532865974057410572) (lf 900819992575541292) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 103367511432038939215052822) (lf 11140382732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067180253) (lf 9297861658262689251352)) (node (node (lf 135802505322663) (lf 9371900851529957670964) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353229) (lf 891794097059708948) (lf 16980353229) (lf 16980353229)) (lf 3424537) (lf 8043744270026546003992))))))
set_option maxRecDepth 524288 in
private def p19712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fa060c11b018115d62dc85748af316e42bc45718b7215c2261c5bd0985193e32f864e8c7b197c31e46198cbe1862335c6a90d311946354866a8c471aa431140078ca2001a323c6510c8d1836328860c8bf319442fc45e18ca21782305c69d0c1517de34e85f68cff1ae433f467b8d7219ea31bc6b90c6d1a4e36386928d1b1b1c34646678d8e199a34bc6d90d2d19e636c86788d2b1b8c34a46098d6218222efc6cf0bbd10ee355843a8d3f1a9421d46838d4610ea32dc6a10875196634f843a852f196c14b45d38cb20a5a003c5d3000d171e2e38006820f045c0834109822e042203ac11d00e9042e08b810a8227109408945bf8b7e368a2e1c5c30d05071e09281c69b3304946cf4d8f8246363a6c9c2511b25293e08e8a4e9aef0f8c6cc4d6f8b7a35da1fbc12107ed0fe619683f89abb088c6ae4079824a01e203ec12500f901ee092807a81f3048407c44d38b8a134a268c5c509a1133e2e284ce899b171426641b98b7a06e2066c1230199032609180c88b2717042c945418b8615022dac5bf0b6914fe2e1853e8a7b170c29e453b8b8614ea29cc5c30a71044608f81108b6716fc2d945b18b7e16c22c8c5c10b21163e2e0858e8b1b17042c6458b8b82162a16ac12505a918c636386308cbb0a5c21d8d6f0cb9341e22f84631a0d194e3298296861f0a5c32f865c800b0dcc1e0830f000a346e1718d4f06850c3e1b983c11a350c2e1878441061536ee26d84588bab009c2ea4db981220cfa6a6c4e108b119d60108d1a8aa315446a686748b9b17340034db79a3218fa6dac3c5068536ce03481468bcf1a742f346c186f60ae22e5c5cb000d1afe35886c08d5f1afc3574d219a420b8a6d8c5950aa136be1e382e28b9f001c2e7862c8947165435f86af094536b6012837b0cc30ae400386610d9e171a6d5c59509451ab636786ac95ab116c56a4da980ba017c45e466d8232026410a80c28c0b030c166866d0c09369e01881b500a236226d2c4ef08b1071e0e3807a9b4710742da40c5818a029a16ac337039e01f2169c2d3089a0b526d0c32d07e61152262c5bd0989044e09181129b3f0cd403d457784ae15da179c43d08820bca6cec3a708420c9c22a42ed86360bb26c1c1170626018421d8d830215366e1cc82ca9b33046412480d301e1365e1cb80af017d365608e805307da03d26c9c5b907ce13a42bc4d9189b60d841a545ed84320e8c21d85ed017d363e1d580c88bab17540a24163842e058a336c65f0cd935fe04c83e91afd17be35485ee949f06ec191807290fb0fbc12b857901e21b7430bc6a90c2d209e26b84588c4b1894450887d01ae209a312cd8f11ba034452745dd8bba189269ecd3d098d363e06980cf11e5184608c86109b1b0e6c08c821901321846061861101e1362e36d85d78bae1a341ac46338d7218ca6bfc11b1afd17fe36385fe8caf195c14b4d898236030c03b8d878bfe1b1c2f546038d52180a6c2c1b1098d360e30d869e9b0310ec2f6c5ff0d8e1a8a2ecc5d90bd9186e371861a9aff030c30880f49afb05a409c4d7b8c56190c0e845f18bba17c26b0c1191ac135e60f586490bf9184630886d90bf91ade2ec86b68cd31ae43344d7783760c8c2634d7584ae0fbc29a85790d861b5e36c86d69ae717743024d2d812234b2421c3430d0b001c34286b10b9918be23482c48bab18bc2ea82b6907316fc213845487ef0fdc07c425584aa092c123884284ab20e412a887a926724cc07a46a788761a9c1ac4d718876350c6b4869e9a4f06fc0a481708dc31b8437186d481ef048407b425d8242097413c82ac955b0a0469349cd89b2116246fc5c515590fe61fc82ee89ab171426a46558caa0a5a45cc8df00be017445c48df91be016c4e64d6b9ad60a5a087c11f021d35be2ee86aa9a4f052410045f39a4e17ca362c5d70d8924ce21d86110db21a82484c93304ea24221aac3dd06a918d636c863486ab10141c8833d08760d54353c6a10d171b6434545db8bb61a9c21d4309887e0c226b6c2971a8635ae3298d698dc61b826b3c6cf0be5192636c86489acb07ac14b86490db21952341c3b30a7d181e07086830d7e181a556c33309a92aae5558aad0559358e09981729ac303d40f586130c971b1c3254d5f89ba11626aec13304c207da6adc47108b1031e09180c69ab307b46abc1670271354e0528d530151355623881549a6734cc2f94d53876209f26a8c46b08b1032e09183b5019509f609180ca821b047c13e810c8c4f34cc3134d4f8ce21a0a6a6c69d0da5352e68b866e9a9311a422c406980d2179631486bf0bc9351e233845898fb11a463e4d458cf61ae430a45a38b6e104c2d14d438b6e168a6a0c6d90c2134fe2de84c51a7b0a5c35b86b90cb11b4635f86d08d231b8c348467d8dc619f269dc1f5027534e631585f58d6217d206fc08101bd174600385cf8ba2173a69bc62f057217562ea86648bc71b3c2f145c98b92051a69ac34305721984699c6cf0d0119c635f867081bf039406f46878d3a1a1a698c6b10d0934be01381449a5b0d0c0ea8d2b8d0e1a743224d29803e06540a34d278d9e18fa692c1450b93189c2e4863f03a9348e68b863e8c871ac432142e185c2348600386710d7e172a68fc69d0ce9347617d8d1b85c60ae43378d198d9e198268bc6cf0c4d11f6047834283730c7c0dc847d0989) (ReplayFast.packedGroup 6 0x1d7452687e3149629242dc825704320e8c0dd83230d7a17c46b9830f020203f474bca4f01ca02fa11bc125023e045411982370f0a033c47788f10e2e3a5c4764e99824a0454090812310ea227c44e870b0efa226c11982371d2f16e410c83a303760c8c18786bd8d9a1af4298856b09853a3644e80cf11dd2b5606783ef11e11e1608f812102461e14067877c955b16ec10c83a315aa14ca51dc44b054a150c2c88125023e048422982ab0c4a39742a2875d14762ab40dd8e94955b048443a844b054a150c2c88a4d07de095c08f88d5082e09dc2db811508a60aac556830f0dda350c2828e8d1d2b13545244e8d822a048c3f181250eba113c15483230cba0e8c29f8a4a955b047c46a841704ee048c3f181250eba16dc22782a9022a08641088a131496277c7498a49064614fc74685050a3628fc6a18a4507222ab2749c4530556135251dc44b054a150c2c8811f0242189472e85450886114c155849909a2292424d830d14753a4603a85d90ba5397608f81210a96151c7064545823e04842a28e0b9c16236a2a8c239078e36bc2ca8550956731ac53dc35117c129de6da8e5c82bf057c53d815b14ed057e0ac815f15653a3e1c9840d08753a3611384f70a813a2e04680069d1302444214e87804e001a6dac2c3064e0b12059c003000203ec05946079b6a0f143034e8589b215ec2b24e83894e0ca42694e81802a0bfc6904e7f885616c2696c3771a5939f62ff86569cf7105c13b81089cf3095c2ba4e778106367a0e0c32b0381088e111821b02a539d61308263092d012e022804b066a071a739c02105fa1982738c1bb06461312737c21907460304736cd8700e9042e02d8273021539ae18e83e50d05349e10e8d269cd30eb41d282c29ccf10f4223830c831b063c0c682ac9bb339146ec84d291bf237c6ec84d49ccb11c471882c5074e0b62731c1c31c6639147184e6188de357a72fc375067d170620080f6844b170411281388b8301146cc85c09cbb0b641614e5b850e10ac0884e5987ea16426c2c46b1b09395e0c484948383070403d455d883a15742d84e558ac6394e2b384d90b2539462138e4f850a16c2726c1c309a938ee20c8e3a9c97062424b4e499bfe15d2723c13b044604da0b6c16d0271391619984d29c8705a409b8261027139060c382a30276098c7174e3f87820d0a17ac32506190bc617a844705e100ee05d803a9a370f0468d4d4f86e6353a2fcc5f9016938f623584ba9c770e9c6d04e3985fe0b8a12dc1c504b60ab271bc125024605a40224e358926125413183ff0b1d38ce19484af0386134a718c471058138be24b8e2d892638ae19784d29c5310940874e27816e0ae42fcc5f90cc9389623385a50a51361625b84bb1b0a0542711cd171a5d38860448e1f8b9e05126f9c3a90a7d10e621984370872151c1388df29c3b08ac2a04e1b812e0e5c05f42138426139c29845278846149a70cc42505060442293c2850a4e16c270bc3b7045a033270ac3b70191384e4e685929c230edc2a048298f16248404c88289c1f13c422c4ded89ba351a224c4491bd936862248da09b3b11246ce425d8892097222ac44908a90ab622482ac9c1b381c4784e0b81a221ea704c157027122d66b485a09163202c45a80d311612b4610c83a30a661314364c6b70d9117561bd85d4889311245684e07949a033c44f4ad58d8a1a0a46ec54511b917160188d888b8305a40254451820e177421d444995aa17142e0845108920bbc2484e0582d204da6f1c1571bc5380e0ad8dda86c70d141b14e01832a007c0a14dff8dae196a2f0c5e10cc91ba635b86e89bfb05a40a8467f8cfe1ba22f4c6790bd137ee110853e9bf3047434f86830bb217fc03a8291018508a60218229019937de16c84410715081614082049beb02440e84df38aea1b5c32a4df180be01d26f7c08903a903762e6860901b937b613081bd055937ae04481d09bd3118422d8cea9bcf116c6644de5865e13526f1c1d70271378635f862a9bbf1b1429a4ddd88b633726edc0230289376619482c09baf09d46b5cd6b0b41375611181709ba70d3c1a04dd188b62f026e7c2fb0d51373632185cc9b97021c003420b844214f2103c20b0536081a1afc35f069537261dc836b1b8f13841a64dc5802a2e7a6a7c3c31a9d370e342833e9b83008c0a34dbf843219726dec1db03a1369e16482b69b4702d42fa85cc9b3f174432281d09aaf07bc6ab41f183e204ea6cdc40104d203da0cec46b033a05940a84d97804a0ada6c6c09118bd361619481cd09a9360e550865c9aff0f0c16082c305f20dac6a7c2e31a9e1b8a6bac469139935861398d82955b176c37546d983ae04ea2f9c0210db1027600080a3013a07442f980b492670b9c16f487d83aa191c33b46e3878611f236cc2fd05711b3e35b869e8c0b0e8430246c7823224ca360c3211b4d17b608d85ec8d73093c6b046b18b7235d2355c21d15591aa601286c08d4b0e746bf46a387d23632350c11910f919b61ce866c8d3b0c6c6cd46998236365a176c3e505d915de2dc85768cbf16f46c245358b7614d2299c5bb0a6514be2dd852e81e7046407940f1823203c207ac11901e9167e2db859e8b4316dc2d0459d8b6e1672298c5bb0a6115ce2dc857280ef047403b4073823a01ca260c5bd0981131e2de84c68187046c06140bf8236)) (q (ReplayFast.packedGroup 6 0x1d7408f88d5020203f41398e6f1396284c014802f1a4e24d2074c0ff064606ec32e829701d203b42f78603149e03ec05f40ff8376041408180ff052e17bc3018e9683f708c407281230fc60484092875d023e235411b844f086207ec10a8211126a284c4ef8e9309ce29243128323082e387409187e3024221d408f88d5022a139427b84f5147e381c1f4839d1c9108c6072811f11aa08dc09082a508a6112c15585bd0b6e16e45398a490c4a381c26884a51c2507ee0728437086207ec09187e3024221d4092875d023e235411b844f0552045414b86550c061b5c1458935005e19b451f82310a810a2e0728437086207ec092875d046e3a4c1458323149110de08f88d5024209dc31284e7142510c609080e510ea047c46a82a50896093c12b89df11c2381a145c1230fc6048443a811f11aa113c08a82970caa180c36b8e1d046228fc1f4839d0132197407f80be846313942798e0707de15d20fdc1250eba06ec7498a4881cb08dc092811f022a04843c28231019e092438b80e5085e10dc219839d072e0e8c47388eb11de058c0c8862503f60a2c2b5830e8517113c08f8215042222ac46184f71c3907ee22782a9023e1bb436f859f0a0a14f427284f30ad9064622782a90a2614fa0b1c11f024209c446484e70c49039608f8231019e049438b82490f0a08dc1548121054a0a2c455802f036e08542188625090223b419188c909ce23bc23d80e51b1201dc04980970bd6230c36286310a6a058c272812703f5039610a81b7005e047c09082a50556014407288b10186064430081270c66058a240c125023e1c5c08a84530556134425586cd11ca22f418c8da904da29bc74844318f0a0854092811f019e1c5c0db802f0492045422982ab0b6e09c4433830f052e039437685ef00ee10c419185a111da1264268428b823e08c406781250e2e1e1411b811502420a94225889d09020a2c10c8211119223bc4618e9311da0c8c27386250a2a141428d88eb081e167c37585db15aa238627a85928a2b113c154853e89cf113c15485150a7d120611880cf023e08dc09084e704da09c445e88c90c4a052436688ed109223c4446848111b30aa414f8202890316942408aea911b110c14f888c9093110c152844b053e16442c988490b6a14944e6488d8b6a16cc26e85648d9b114c15584ad09a1139e11880cf024a047c38b84e70ad706ec44644e78462033c44e811f049208dc2278115061e1b7c2b588c309ce23bc70e84e509ea2b542b6c57511e1139e11880cf023e045444e82491d2623b418786df0d9a0a9422584e70b2613942b6456b822a08c4067889d0492195c2ff8785012e15ac06144e7846209240678237023e048456a88f10aee15d4273848709ca230c6ae88b0913b047c2de888d9d2623b22b5c231023e033c3c281250e2e00c44708029089e114c16c42318f0a0aa4092811f022a0484152844b0556048c40f870b04de15ac44f859309ca08c427a84f310b202ac44882450422027c1ce8a7110ce20cc749889b0376195c2ff864b018607ac014812702e5219e01781b70adf39f4061423188960a94090856b113e164c08f881f04de1e1422982ab113a135444d856f048e0914118884110b2219c419847b1571219e15282ab026606422b7c121024a1c2c0dd83a3043216ec27281150add082609e8208909312cc4e6459d9ca616422b7c30f0d9a15b623985348ad7047c090881f04de1e14125856b113a15a410c83a30ada158c2dc8121024a1c2c221811508a60aac14f84d5113606ec191830f0d9a15bc2998d3f0a0a12642da456f82420aac22984d508e6226a2b6c5b902420494385811f103e08dc221811508a60aac14f8aeb0ada16c431284170ade135444d81bb097e35aa2b7c11f0242207c20b85b9024a1c2c08a859d113606ec191830f0cba1b342b785348b3b047c090881f082e16e4092870b022a114c15584d10932168437386eb0dda1b141878535035e15bc42485db095e0c64446456d8a0a08dc57585b902420494385811508a60aac26a8ae9113606ec23d8487061e20cc42086cd0a62084c2728d5d10b115ae12585b90ad2047c090881f04de04943858785046e113c154811508a60aac2b585630c4a2bac26a853f0a822ba444d850509ca12fc0dd859d0dca1bb436b830f0aea08441f3885909ee22422b5c569089e110c154829f0ad616c429e84d90ac915ae090851510cd08de221829f0a8628ec2d885b308ce08dc147c50b08b108de51d844b054a150c2c8811f024208dc14780d701a61524412428f8a86110c14f85b10a0a16cc092812110f20a3c2b6856b01a21c1c191831910ee12ac438456d89860e8c10c844b054a150c2c887830b720efc1dd8125022a048422982ab0bb61b2c26a85310ada197435e80d10e0e06ec43b46bd824a047c38881bb11ad0a3e22582a50a8616443c184c308860a7c2d984990b62141435e828e90f3047c09088d901a221e23c1c11f0242382a35ec125024215ac06882730e0e211c19184ad10ed15ae092811f0e220c8c18c88d70956233a261c11f0242048c3b980d10f050a3e146828b051e0efc1dd811f022a048422982ab0746176c36586bb09aa14c42b584c311ae034443b42378a86110c14f8a3b0b6612642d8850508960a942c88125023e045422982ab0246135474c823711aa) (ReplayFast.packedGroup 6 0x351c26941fb8556114c07f84d71a8e134c52481230fc6047c46a82a908de145c0b78a45126a02bc23a8a9a834f110c14f85b10a22209a080ca9d0202292a0ccca9d023e0484706419184e2167a0a4c3c31d1104fe0c482ab053e069c0bc4105831205e2081c0cf10b1040608f81211d1903fe56f845d159903f6237845881db119c41340eb89be0e241a640e5874636fa06cc5950a110356018898a815b0854433402d805a15242a388f2805b237446a402b953a113c1548125023e045409082a50896048c11b80e50056035c06987670e063a4c41085bd064602b406a8499005a189407582710b22168441286e51ad20f8412586d70cb215d41d184e50a82208a016c0d5093202b409080e50056035c092811f01a61c0c7498821064616f406c8115054a112c07f802d01fa39c435d85db07c20f7441280ed103503f6072802b01ae034c07f80d5015a0484092811f0e063a4c41083230b7a08dc22782a9022a0a9422580fd0a0a16942c88aeb104a0f8412584870cb61a0c45886d70d8a15d42728541104611ec10988091aba203a07ec121023e113c154853f08e6208a016c121024a047c38183230376048c3b3844f055211a42358467096612c429f880d1032208c02f8a8b150e2a24540847908f6009c71185d50b8e00b473740d5823e0484072802b01ae034c221829f01fa03542da85251021035609080e50056035c08f80d31d26208411b82a50896395406a40fd815a0484072802b01ae049408f80d30e063a4c4108323037616f40918767046e113c15482a5089603f42c9882507c2092c080862504e2040c1cb83a3103a208c29e850d08b1040e08f812302421d9c22781150cb219746b482190b3e204441185050415040622582a50b26223207fc121023e048c3b38397074620740c8882281fb02b409080e50056035c092811f01a61c0c7498821064606ec2de81230ece08dc08a84e501fa20941f0824b0aea1b742ed839d072e0e8c40d881d104613dc0c8880f0c4a084421c40fd88960a944e68590815b039401580d70242047c0698443053e1014204881d0c4a041409080e50056034c06b811f080e20642048625054a112c25880ad04960914412880f1c1e164a056c02b01ca035c069811f024210243128407103212d4406826d096212640918767080a20740c88823043210bc09287031d26208419181bb0b7a036411b844f022a114c69f829708f217bc301881505760b5c0a480290a4e2b9403b80c302aa0ad40078ab51d0e1992015c125023e114c155802b0e2203fc74980e5098602b443c83a3022a047c090802b10260f8c07e81010c4a10242ed86bb0d960864092871111ae040c29a84611add040e08f802b01ca02b443c847311ad040607284c3015a21e408f81210056204c1f18443022a114c155829f0202040c26885b511ae14142398aac8207114c15584d5023e00ac24c80fd01ca130c05688790746048440983e3022a04042ed86bb11ae1af423984c4820303940568879023e00ac221829f080a0ef420388d3119e040446b813f096206640a481030b6105262d281488333047c15d88cb08f22b9a0a4c44f08860e3209fc443053e04162da85230207147422c410188a60aac25584d0815b03f408f802b01ca04840808103015a101420488d30322189207ec11f0056114c15585bd01f9040e08f802b01ca130c22782a9072e234c29f851b1189040608f81250e22114c15580ff864603f2056c0e5023e0484015881307c604542ed865b0dba1a2c05640fd89aa235a056c0e5023e0484015881307c6130c11b844f055202b42728540815b047c0908813054a112c73c88db0b2613cc468809906b100ae152844b015a1674015812101ca03447498877015a08dc2b180d595d62bb425f8ae88057049409080e501a21c1c74988770646047c05686250b6e00ac20584c3046e113c1548115054a112c24c85a10dd603ac2c8878307c2176c1d1887901aa1502075c2a50896395206ac4e50dca1b5c375811502420f842ba85db04a20e7442684f710e502b609080e501a2114c15580ad09aa21da056c02b0242039406880eb01fe040424c812502420344383884700b60c8c0dd85bd01aa102c2618115074603f42ed8659087618ec35d861b0be20664262810b00ea11ec0568ddb005a173a07ec121089e114c07e8469151211e4168886c81ff0394068812108860a7c07f40eb81ca03442218121053e03ac07fc5b50b66141426e80ff10f2040c07e852510bd040e07284c307460864092812101a21c1c19185bd08160454152844b0bb61b2c29884e50b26159207fc12101a203fa075c12502420344383840b0986126425984b510e2017407e80eb020321e407fc4e710bd03ae1d180ea81fb0484152844b07c20f7443d887301db36942c940eb824a04843838323037616f4227811508a6176c32c843b0d7619f42f884c5060601d423c82af00520b5c436402b824a048407280d10e0e03542618237023e0a3413b810101fa09cc312884710be1b34273887710f20c8c737802b005e00b42e8882b0c5a21240a4813f111a2ad42d288d881cb039422982ab1d2a048c07287e303f6292c1d182190462048443a81250eba047c46a82a9022a0aac0dd832301da03a4127825301ce03ac4ef89931b1200a40178d63126903b609187e3024a))) (q (q (ReplayFast.packedGroup 6 0x76c6f5447587860b821a0c6850681039608d80e4842716f410940ad823a02b2239c0231c41113e0128e26813b020c04e44398236181221bc11b155910c618a8e8e844b05a411243e1823a39aa1ecc46909710f5e0478606877f0e8436043bd8b7617b21ddc2111c350bae2dc86a0832313d40c841238456048a077c3a301dd087e10f80c885af137471242bb834238f215ac02702850aae1f78576855311c41624287850e39fa146c47105850a2e1d98e1c84e708b4708426d845a385212ac27f0ab908a61da8228846f0ee41b5834c8467062409d423184ce0fec2c841fb87b210f41eb41b586f60ada0ccc39f08f214ca0c8c263044e058e2c784450a8104fe1fa858e82470ebc2a0411584be15642c741018362131207fcbcd17a60bec5e740ef843214ca074c0c306b21a2c2fe40e78a960642016c3ef0af100ae54e802b024a047c08a8121024603fc2728e85027e00b408085bb046207ec46a87e30eba058c1d18625082e03a4129824f01de039c12b899313be293427c848f147e28dc2eb8e6a81d300b408f81fb11aa048454e802b01fe3a140b1862504ee04fc08081230fc608641d181250eba08c42dd84e508fe04540748993036a014432b85d30d8a18dc29a845f030103a601681fb022a2a7408f88d5024a1d7411881230fc604fc08085bb0432048401580ff1d0a058c3128277074603a4524841709ca11fc245848d033228dc1f78579063a37fa0fdc231027e00b408085bb005603fc74284e5153a11fc092811f022a048422982ab0f0a033c12482190e2e058c3128271046607ec11b81991cba2b5473c86d50dbe134c6b4830f093206bc2d088bd082638cc4724237953a00b408a802b08fe04fc080823104921e1410c8125023e033c38b812101fe3a140b1862504e208cc0fd85bb0912122c47188b100a606d42e9817f8c6e05fa119c5bb08e606ec1918d3c846304fc01681010b7600ac07f8e8509ca2a74092811f022a048409188750e161df440f83a30432058c31284170462091c12582451082227c42c848f091613e444381fb112239ac2398dde846308c408f8121005a207c54e802b01fe3a140b18625082e21d4137813f0202048c3be82190746049438585bb09ca11fc08a8233036a06ec12a884103f606642468573110e1b5c18e83eb0cb508ce2dd811508a60aac32b86530d8a35a429a85a108e612641364231823e048454e802b01fe3a1401681630c4a21d440f826f027e0404091877d04320e8c2dd84e5022a114c15582330472397411b823104aa195c362853508e609b626981fa84ab0484092870b10ea2a7401581b50376210424581fa846f048c090877d09de13c444888590156027c5474231805a048409f8101089e114c22c8469046211dc168888084632a74016812110ea08e455c416388860a7c0d3402d805603fc7428a9d0886047c090829f005a058c2a58625034f16cc07685b0805b00ac07f8e8515c6047c090802d1026102c0928707153a130c09f8879074616ec015847f022a0f1c1dd81a710de0c7432d867905d1069e54e83bb023e048401688130816049438384c3027e21e41d185bb01fe1394015847f022a069c36186cb0dae176c1918877091212343c182550af1069e0168a9d098604fc43c8219074600ac07f8e8509ca110c08f8121053e14c429a850508e616c443b862509121512016ca9d098604fc43c83a30b7600ac23f8125023e045406883e30e2200b43c18163078e0efc0d388cd0912235c239821386461b3c6b741a7863a014c32d867905d5058e01580ff1d0a2b8a016c11f024a2a74068871107c6130c09f887904320e8c2dd802b01fe3a14272847f08860454090845305560a7c12b85790d621b5436d86dd08e635a436288d70a62134c28284990b62189401684090b42176c13a8319116e38cc467413f805603fc7428a9d023e048409f8163034e1894109854515c5084e08f8121153a00ac742816304260344261812309e613d405588d1013208c2109ca9d02c6130c0158e8509ca11fc08f81210246069c312821309e613d40558873109a027c118ca97078e2a52109c11f0242204c13b840b089e0aa43c1854507c2084c2b8416380563a142728a9d08fe113c154811f0242034c06b81a70c4a152c204827102c62094125857304271b546b4859f0417141429f4163823e048c090876709e613d4055881b101e027c54b413f889e0aa429f8a9d027e082c0fd85bd0f0a00ac07f8e8509ca049408f8115024208c406782490e2e058c0dd81a70c4a08dc72e823909e613d447388c3013208441094237823e048454e802b1d0a033c0d3862502c60924282878509ca11fc11b819915aa15e436a8d690b3e103c464851b11d508de08f8121024613cc27a80ab11ce026454b423181fe141454e813f041607ec2de878500563a1423f82a9024a047c09082a505560a7c385881f034e06ec1378625082e08c4574859f08be1b943768aab0dae08dc1238189108108de2728115024215cc187889f042213d442c4231823e048454e802b1d0a069c312881f04de1e1427281150466397411c84f309ea224442c8211013e084e32a864903d1082e07f820b0a2907ee08f81211136033c476413f889e0aa429f81fb01fe135c6a3802b08b211bc09f41fb81fe145426b81fb08b1082e22982ab09ae) (ReplayFast.packedGroup 6 0x79e21c81d903ce330221ccc0903b62fb21dec09f01850de620383130d2d06661cb865a81ab0e3c21f844d02360dac06a8097013225dc4b9896d12f210141d785bd08761a0c4bd8d730d8a199c10c847903320ef4060837b059903562268379087200a406a807d08910356014838f089a046c20284430876186403e8d7701aa1cc2221c0b90b7a26544da80d3075e02ac5464439871e046c21c8405088610ec2de8293132a112e0698610888718646b98d77018608444b54439871e10fc4c9897704221844067845287a306ec03a4379871e046c2dd821907a2030c30185ff0d961a0c202899f136611e40cc837908710f46296836b071e10fc22683bd823600a403e83d1088611241f18405089616ec32d8d41077a025c4b680310e590ef61de80af01e2114e08888b08897268c018873e8893267c018873a8887110c4d083230e65110e018831f0e790f464ce80310e7101a600f8dc101f601a20a3c023028e34e405b434785fe1ab417142dd85ba2cbc59c81dd16250b7616e8b4303ce2c5a16ec1db03b22c8a16dc09105fa346a15acd37056900ae0158448833700ac0cd42ad805621c2140c02b05010a7e0158814820700ac081425b805618da0c6c02b031905de0158e3a824b00ac12d41218056368208fc02b1b390376015883881b700ac22a406580560ab201bc157006d013e2708346805700ac229844b05dd00ae06e804f02ee00aa027cab7153a2a6406e8a83024a03ec08f80650e2a29f40908817009e15cc33b8ac307720b7402f81751175019654c829f01ba2a0c54e80fb003a2b0c53e8ab70112110c092811f08960b9c5698189154600442e385e301b6014c03282db05fe0bf438b8ad9157a0f44152c4691a99036e54c801d0b9a182406d40dd94fa037454c8a8301f62a7206ec7030549036e07d80db111a0372381c125023e0484381881700a21c52381c125023e048402b80550e0513761e384dc8e1f0ddc42142a5824a047c09088b31016014c38740dd803a03ec06e429f88860a94225829f04820f5401548bd812e1fa22bac46d104d00e62ba8038916f16dc32e48ad85fe1a12455c90b0e3600c43c4489f922a253c03088ac8ed720d43b5809f107d22762708d5083a737340e945758bbe171a26ec0870ae912e626e84b8913700d437e470781121c1a389c74700c21c4a446c3b9045e00aa440c22b038b07140b8487b88420e2a43ac875019121e629f8df3075e0d2243bc58d1cb2086c2c8487587560ec41a441cb839601f2438c3a507f61152437c2630b1d21b620985b70376126c6b64867864a0bbc17883ff09251a5e16d83df0cb61a5c1e5430385620c0a374c49b098a1ba42d04849865e0bba423c4db0a01179619e83c880c717940314183958e2a441a88adc82d7060c0b5813687fb007c2e8435d88e206f210dc35d1035040e10d8102834715ec7428561083a0fc41e840a7827604dc0eb81570a89029605280a707fa03e2070c08701c1066e0d1819a904b2094415c82b07860f1466d482b99ca0f1c668482598a231241e08c468d5b19bc3568daa9047324464c835117c920760b2881c903f091440f4821880203e240fc20f0ca520760c181369037136c1a542818502070c1564819876614e240ac3f1074a106422a4813876e08b429f481183ea04e2407c1d7101b3824239480988da31fa2f7c4151ac1084e08e82128077002c01d4225854e0892292c46b0a4901ce2f780728fc7068423581508337066c1564785839a237a3c1c4d91ab51d9e2bd855e8ebb062469d47119b9615da303c0910c0d1c2e13e844501f11c1e0118d9e83f3098c0fc46df8af6125a367c1890d9b15ec249463b89b218ea360cd7901851af60e881d70272055c69746b18dae15e207ec4d701f91a8613c82408d1706242ae468587860b8a1ebc0fb07ad16fe22b857b1d0a1584717829d0b7d19f600f86758b9e34a22eac57b0baa3a12324cd171a5118ee2bd85008c6f17b46ac82ac8c67062409b40e181f60382312ce350275182e11c8dee8c03007407d86010b99181e1e282390aeb007407d85750b9918166b986ec8c0317d405b45ed830e07c20dece37037917ae28f8458846317743764223846213f20dece431bfa05a47028153027206f414082230559175e1968e648893088c22445d58abe174e13f85b48077005c01d459d802a3a2a2c9c01f1d1514d629a81d48aef0f0c34486770dc60dac16282f905c515d630480e08ae700747454571844215022b6c2fd0ce9159e33d869e821b0f640868e5b0acd035e05b80d703a915ae5bc85638022003c5f0455d9716003c5fb455b9726003c5fe45599ae61b7a2a4c4771a46380a2a2cd7b028914d6070860b0c890d6e1bd844e8287064c0a1434186b60d1a10ec155043a054215bc373056d01261e18340808b0124022453186ea365a292c1a102a9012606380c9076a012228ec3a506c9146e1b582a8858f0b1c1b5828c8a2b022c1ba80251a6913de017874a820709e415640d181a2040c40780d31185040e06b810281a321344ef80d1118113be2238e671cc9130e2ad84c289cf097c2e044c384be163a1b4c43d087e0da225fc447089a0da225cc5a50abd12ce4ec88bf015e1ef21ecc41f021d0c1618284c907b112c61fa858a891f34cc05a448783420542240c08b1cbd11ee1d7853888ef)) (q (ReplayFast.packedGroup 6 0x424310861b0bb2196414a80748083090c134826704c620d412f896b019600fc4b6804101e2024c21f821f12d10106190896b106a032c21f8403087a04643078619008235a434a8043115e01744b880dd084225f44ba85b7072610ea02cc43f005200c413e879c807f09a41338263106a097c4b582a1048600fc068872d053e036c065836d01e203cc049805312de016401480cd0d8a0da42c382f680b3090c131826704be25ac1348835023200fc068872d053e036c065836d01e203cc029896f00b2100c151807112fa10ac06e88af12e209bc08483190c42176419181af12f2256c256837e80e3090c131826704be25ac1348835023200fc068872d053e036c065836d01e203cc029896f00b2100c2db8071083e106c0bb88af12e225d473d83170632186c4bd865907220e5c4b981078f3a13cc13940718486098c133825f12d609a441a8119007e0344396829f01b6032c1b680f101e6014c4b78059080625dc2a5807107920bcc1fc85870b0225cc1a88c5680e3099c12f826312d609c4151869b0cd617c437583230b4225e424c837e80b3003c06d840300e2041c457841f085610a4212897712fa25c44ba82710a9601641d2869b0c9e39dc11d410781b6100c137805d12e2047c06e841b12ea25f44bb85b70a960e9434d86950cd6177432c86eb020e0dbc2cf43a587920cf41fc897286db25ac41a80db0196100c3078d690c361a540208043115e09bc02e810712e2047c06e841b12ea25f44bb854b0b3e0ddc1e440438806107c215842912ee25f44b882710795010630786950c3635a430c896b106a032c2018119008625d402088af083e10ac214897712fa25c42db82710a96167c18c83c906da10ea14fc26304ce09a441a825f12d6090c14c843f07660e9c1da829f12f625d43ce821907490eb624484d4874b1cec07886130bfe1a640db4229845203c21d1c02900f908a606781b7822222ba068c2a31b31032e06780d3115e107c4bb4043880625ac2128419115e0344020c26f021100fe134826704c620d412f896b0542090c151844507fe0fec1fa896f12ee034c1d186130c2a17fc2ec8043008200fc0654041906a25cc3ce807d0052010433688f6808720d44b7822912d625dc069872d00a60c7402180ab16cd010e0658029008601dc0db88f68453024c36280cd045200a401f88f70e5a014c18e81b700ed0e8e07980f100a6024c362872d007e033214fc3ad076a1b12090c26704c6016c18b897104be25ac1378269106a033c15183db08660fa41f1897312ee106c14f80db12ea0ec41d6879d12da02bc10c81070c3e17fc0608029006201f4396405b84ce097c131896b04de09a441a80cf05321104226805b07da0f8c4b7897702420cc4197832512da1cb44bc897108f2017408486210d6e39c424c849b12fa15542d9405b8622099c12f826312d609a441a80cf0b760464150824300b6187430d8d410cb203c41ca83a30126188c4ba405b8622111c4b5826f019e16ec08c810900b6350432d839f072a25b44ba811f066a25c402e872c80b725ac13780cf0212041c18885bb0232090c07980f10126016c3ce80e5074602ec037869f0e5a19a419b833512f225b423c82ce86f325ac06785bb0232090c4b9839b0cb610ec6a085dd01e2024c02d86c4862f099c12f826312d609bc1348835019e16ec08c824305460c5c4ba83a506f2183c6a08d690c361a54084805d0e5a01f401485a312e60e6c351865b0f3a0c5401f896c8b47099c12f826312d609bc1348835019e0a7c1568977084625f41e5c54b0b420bfc1e543a584c6099c18b897504d220d41f485a3074a25ca1bcc26304ce0c5c4ba825f12d609a441a80cf0542090c078809306f2363c362437984c6099c18b89750b760a8414f82ad12ee108c4be83790746188e6c7879c86f3099c12f826312d6152c1378269106a033c08c82a30c460de42d0896f0932126c4bc837f8912134218bc26704be098c4b5826f04d220d406785bb02320a8c1ca873f0c360dfc32c831706261aaa1bfc2a304c6099c134883504be25ac067826f0e7e187c349839505320fa41f1897312ee168c21f83b1075a1e744b680af05620dfc282850712fa15542d845a384ce098c134883507c625dc1ed85a301b5188e08c86eb0bb60c6438145a384ce097c131896b04de09a441a80cf0546106420e897512fa141c39e85a30dd6188c39fc10900ba1c0a39ec26704c60a8c24c849b09a625e229ec4f30a791cee06780d3115e25dc398c41f02211c5e24482f68d5725bc4bc84891bc9016e4b5826f019e0a841518109019209b4226838f076a25ec4b689690e0616ec4b5826f019e045c121805b0642256c32d8d4101e601bc32e82170d5623da38ac31b0cb6350407980530e0701ec39646c58d8a1e7404c89728d8b028404b87a6835f016c0d780748d5b1ab4362888507ba221a362c3df07ca2242356c3e907da0f8c52c469787c2199c34e4637914a1e34057893086071034181461187e218261a283d28a27144c6f943d19b26027c1f384e91b150c8e19183d0877b08441de42cb8cce0b2a2e2c09f0b89030605780c08b8b0c8410885c48bc7195431a81808ae702440478c408a5b023c421445582b62cfa229c15b16291126649845f18b109261248253049e25aa221c33d15920d5221ccab318c9) (ReplayFast.packedGroup 6 0x9a441a80d307c616f422684410622111c08c829900b235dc049805b12f60e7c23c85db0cb21aec34a8e710932126c4be85b30a8615f402183c880b7099c12f826312d609a441a804112ee01646bb8093007a00fc1928971080e0cc439683e30b7a1134188844702320a8412184f30a7a144c1b385050a1a25f4138849b10ea21b46b880bd0f3901661338263008225dc01e803f064a25c4203832d12da09a441a83e30b7a1134188811904be25ac150860f1a8235a432d839f12f614f4289850501ce25f201fc26704be098c4b58269106a01044bb80d307c600f41888243053225bc01f8405080e102c4ba8971115e0cac193872d12da014c0dd80f30c2a1764089807700621e7201fc26704c600fc4bd829904c6099c01e844100b606da021c33b06cd010601e844d088e09a41338263106a097c4b5803f12f601042a185810afa15544be827100b225bc1f6804306c625d202cc31106620cb4192872d12da25c40dd847908261ba2020c26704c600fc4bd803d08820c44223829900820cc419683250e5a25b44b881bb073e11e402c858b08fe131c1e786b506760d143488975056210341be85050a0e16c44be405984ce098c01f897b007a0104196896d08f20cc439681bb064a25c4220831104d220d408c825f12d60a841218299034e36944be8271093634fc10b896911ee0534100404184ce098c01f803d0882111c134883512de0fb402086090b0e099c131897b007a110414c89750086069c4be4043872a16f401e8311088e09a41338263106a046412f896b04e2141c20781b91ae211e424d896d064e25c2020c267097a00f422384950b1500fe01e844d0542010a01ec26304ce09a441a82a1007a0fa44b9803f12f60ebc021403f84ce098c1348835007a0f8c4bb842d0532048439888ae807b09a41338263106a097c4b582a1053200fc4b6804100b201744bc807112fa032c06d858307f616241fa85b30a8225dc24c897b08f2040401e89708197099c131807112fa00fc4b6805d12f20c7c0208269106a097c12182a30532032c1d483b712ea1e7406a85550b62144414740cb84ce098c0658973071e01c44be803f12da01744bc831f00820164134883502320a644bd847901ba176c21d86590d961aec30c869501de25d408485b30b62126428284c5052214ca084c26904ce098c41a825f12d6150c2aa897701a61792077c26904ce098c41a825f12d6090c14c83ab0f3a1b140558d7701de15544bb40dd84ce098c038897d00820a6406e84990b6616d42a9855512ee10144ba852308b103761338263007e25b402e897912f611e4065807112fa0104134883504be25ac12182a3053203744ba83ab0f3a1b1405580ef0aaa047a077c5b11816141407786c317da350411c80f081bb099c1318299080a10444bb88af0aaa0a1c2d984670bd625a2065c26704c601c44be803f12da01744bc831f00820a6415683af01ba0ec44ba897b0aaa1e7423c85b30b6212642828ad1086e06c4206895b096a25c2038c26704c601744bc8041007e25b403880db01960ebc4bd847902ed032e020807101b60e3c1338263007e25b402e8979063e0164134883504be25ac1218299021225ec23c80cb08fe16040e0840f12ea0eac3ce86c50156302c2cb859901de1b2426041c188fe04642ed82130d761cb4260865f0936256c0e0897082130e3c08c83a9076e25d4362840f01cb10ec30c822880e301641338263007e25b4134883504be25ac12182a307fe0fec1fa896f12e625dc1cc80708197099c131803f12da0e7c020805904d220d412f896b04860a8c06580db07fe0fd44b7807112ed032e133826302ee097c4b58271007e25b41cf805d12f20c7c02c8269106a046412182a3088a06e44ba83ab0f3a1b140728417019622ba072c21902321a0c07285ff0376042406141b9881e141c2ed86eb0d96167c297854309ca162a0bbc26704c600fc4b6805d12f20c7c02083fb055a036c4ba83b1081e141c21b879c820312641338263007e25b402e8979063e010402c8269106a097c4b582a104860a8c06d83ff07f625bc4b9839900e225f425a895b02021aec30b86511aee0b3c04986c50052033208fc97312d620d44bb80d312da25e418f879d0d8a03546bb89750c2a0ea435b897b1ce21a8c084c3a30e5903761338263007e25b402e8979063e0104134883504be090c1518299055a25d41d880d50f3900f64b98399063e046420385db08761aec30c81b91ce235dc47b872d0d8a00f40e5405d8082099c131825f00ba25f406e84ad02f1037615182990b661604268405d84ce098c151805d075a25ba02ec26704c6017420b840f01a322bc4ba80cb9c3225a202ec26704c600fc4b6831b0082097c4b5827100ba25ec1cf805904d220d408c86591ad2032c24c8d430a0e25d44b482ad06f2386445740cb8546134a038c11901a6102438a405d84ce098c15082a309a613542c3853b1a8e143c4b4405984c6099c2de85b70b7625e44be897b05460a8426984d5094a161c22c850b0a75010e27985408083098c13380410e5a0a8c03d404184c6099c12f896b04d220d40658403007e25b408c82a106420164020879d0742010c457842b085210944be897112ea16dc15882cb0d05010e21f8403087a09bc021805d12e20374210897d12ea16dc05784508087)))) (q (q (q (ReplayFast.packedGroup 6 0x275c4328499144e06040bf8982830304643f487fd0fde1f8418d85b7081e0fb41388d7082ff287404b821107da015c07a86130bfe1a6408888c6827f05fc42e8851109e16dc207820b027d05fe4ed83e90b6e103c1058d430dca35040bf809901ea015c4ea417f8f861f0402b81c081e716dc20780f2827f0f94079c31b1ae102fe0b184d3022a122c13981910b1e04fc22283fb080238742a08135017e26144b480ab01e620fc420876b067a05fa079c6c502fe260c19e8986817f0454244848b027e163c1ed83fb0802072c106829b026a02ac21e80f3123202fc4198831105e1da419e809f02ff2f8c60181db17d502fe1268057125e028407a86130bfe1e341ce80bf022218da079c1150912122c09f858f07b60fec20081cb026a02ac24c847f03660804079824d025205fc02b81810c72185c07a80a1012e1f5a0bfc12908722192079c84b0b6e083414d85050232094c02b817f01e603d4120820b04260c3c04c86ed13f610246a142138f96034c3df417f82fe1852100c0ab13b606cc09482011142225444c8781067a027c5f14201849a015c0c086390c2e03d405080970ff9072e09a8981015624b443189d50252287c5108a1d01420cf45f1416385460a9c0b1411589aa0a8c2c640d180a21ae202cc0590a7613ac22c4059854e0a84106822d044e08ac11084d509a61224245849908b204d427588190a7211141c783a9075e163c08a85430aa613842ab81cb00b203444ed8a1b144a28bc51487dd145a07de18d809f0885034608d87dc80b307dc068820100b2046c3c687d70fb604a419e8aa680b3093420785b700b206cc1098a13141a283c3e8831b013e0d52109c5b704e222d440f40598b6e084c2d086eb0dda0c3c0d58059042f085c1ef83e512a9085e4a383dd128501662db85db00b20c6c4a08e331219084e13889288403103c2db820b0b421bac1098201124a24741ef831b0bb5084e08d87bc840306cc100820b84e22742100c40f0b6e1684376830f048e2742068c5b7126206cc0688a0113de1f244ee840907be0c6c08d8271048e1972068c1b3142228ac3ec82710812046c06841f7942e274c49581b30252286450a840f067a2a9c505827101a1072e4c481f70d5a20dc4bf86c5049204640e587a9120626c44c880350895072e2db840f13020c6c0e586830f4e24042ff8035018507de4bf85b703ee1ea44d68903135226c44ba811b006a0f9418d84091b020ef20fbc9810b82024c4c181cb863616dc3cf898702360d520e0c31b03060bb41f285668377089c27a81f6837309dc2cf41af8d8a06ba0dbc4d90ecd06c60fa8d3b1022220427f41af89fe385c3b540e9873a03a20d3c2c310f60b020ccc373067d05de13283f682b30ee42b64125834a361414281548247048c58c800916d5048e007800b15e504866e88bc2823f113418441139046056421c41098366093414b4107889a1114177410384f60492080c11b033103be12c810281bb119c06e40e78d5236dc6f740e584b21a8206ec5a5096d033e06780f081ab0c840d740d18b6e09142a58d6a819b106c18640cb84f2049205ec321074200c410880971b1101c66fc8293052a39b4061405d847e019202dc4db06c20d22016c2570059016620983150bb5010e08c83ef1bfe0aaa020c1cd1c8900fe1cc86a6807b099c1318269054220d401e844d007e010c1338263007a0164396803f12e60cdc4bc85bd0532090c150825f12d609a441a804107d20c4408c805b0876186439d80f080b7099c131803d00b21cb4195805c80b300fc01e826304ce09a412f896b0542090c14c805900b601c44b6832700b901c614c8243054209a4131826704be25ac01e803f00b2016c41a897307d21cec07886150cf601c44bc80bd12e20c944b7805309060bb205ec26304ce103420a80d080e3090c134826704c620d401f897307d2097c01e8059053225ac39d80f10c2a19ec309868d0542016c0208329065e25c44b78413080e014c4be897705da0d642aa847f09ca12c202ec97108261034203897d12ea25dc2aa852712d1016e41a804112e60fa422083110232016c4bc85bd01c9016e41a897307d20c44197896f00a629fc3634059854220d4226804381260324362404192e61134217839907360e741c8896d12f61e744ba832d064e0cd4199851312de25c4396897912fa09c424d80411b2a024c6c740418c1e35a41058d42807f00f41338263007e25e4199896d00820e7c1d0810712f50106134826704c620d401e803f12f20cbc4b783ed065225c419b872d066625b422083110232090c02080931b2a185430c85d9008610ec2188413080e25d44be89770aaa1842021c26904ce098c41a803d007e25e4197896f066e1cb4029833312da0c442dd829512f601dc2798123006623da020c2990486098c133825f12d609a441a803d062200fc4bc83370e5a0cbc4b7805307da1134199896d00820ca44b88447023212fc1b284f312f616ec21d8431080e25d41a289768083186439d80f2807f00f4226831104d2099c13188350232097c4b582a10b7a01044bb83e3007e0cc419683250e5a25b44b88407008625d42188393056218643418d770cce024c02c82cd08f212fc279897a80b300a401880cd0f39010e1338263008225dc01e803f064a25c4203832d12da0cc4396825f12d6) (ReplayFast.packedGroup 6 0x103c13a831b07ca197205ec11d02361bd437886f902522aa453a82c902ba2a941468a9e80eb058c08a804f027e045c409810b017e0a9c0e78df30a7e14ec222843f00ea047408d86ee80eb13940e781c303920a9c15181a9053a05fc05e807505ca0c6c06a817b08fe132c2da80c10306249c47b85b7081e015403b418383060642060c6ef0182103c394418380aa060a0c8c3e5063624143c385b7081e027c01f418387ca0c6c2e282ed0f3219e42db840f0cb50356481879712460354393407583520a8c0e481c3039e02f403a8717128901d60e781c303920a9c15181a9053a05fc0bd848909962474486879111fa1c842da8211013e09341908949077e01d441683f7042d05ee09a84cd0b22126425284a708d211ac2a181b902f6241c48f892703061c720bdc543032206e40bf817b120a23d438c82750062168430283bc832306e43c987990f121bbc0c1c31500be09d4181867f0b4105ee126804d02fe08440c189510e520ac401885c516ae05ec59941838372150c0be8203121105f62db8d6a817b05fc3ca8911124224044a98211049a02f44a18489099a164424c84a5094e150c4ab81b90b6e375a05ec72500620c844908211120201546c480bd0126366c41740bf809e204c09f811502c6042c0bf811709aa134c74184890916126425284a908d204d40be8445087e0ea40c180bf1286255c3ca8911124224044a9831b0b6e09d420781ab0422093418780750dda085c2d0854307a902fe409813f030605fc08b80bf123a24343c8894111fa25244a28211013e06ac18a824d0b6e09d403a865707d224b42ff882d04421a6413488a70506019205fc31b07ca06440e089591206244c491894b0b6e09d420980be83830f9418d81bb056223fc4a8890f123e09340d5821100e906ee664845f18c106e6206840f12a106461f2831b0f161e4c3c387990f121e5c20981ab049a16dc13a82b10d061974630868d03be07841ac418382361e4c3cb82b1157505f6409813f022e14fc29c8dfb05420834272858501b624b40c1817d02361e320c1c5b7086a255c4938799013e03a455f82c9159d05f618d840302fe05f41f2803f012603dc414809f01421da20bec403121224444908901049a06ac0be865c82ff0e641d0879482fb0f944974163809e0ecc2e182a709a611a41684115809e045c0e684d509a6122c23581148217013c08b88130f1e246c08d8211021624dc2448de51c9a13340d482a30392242c24c84a5094e23ec49f8939049a16dc13a86531ad20ffc2c884130227150c2d0410b809e204c3c7813f12760e7408d811707ca042c26a84d31d06122c25284a9022504fe279847a822f089c27a853a822b08ac09d816e822723ec49c893f1216246c3c78413062616dc13a80bf8356084405f410b853a06a415381c90386073c0e68df30a7e170c48588fb127a10fc1c783b712361c7c3c78211049a047418e8075127e03d625285b480eb16dc13a840f0cb9013e28285110a2e119c237846d0a32134c26681a90392070c0e781cd08fe1224027819102c604d4272853709e6161416880db080603d403a892b125a24bc089810b0b6e2ac456d8917032a2a12089c117023a2b5c386871b0e521274214872282170f9418d8403022501d620184e5026a06a403a810a822700fc049826c81470c6c1cc83e5007e078c32e4095849a04a46c1407787ca0e6403b407580ea1d244ed896913aa27644e9811d0b6e0f9418d8055072201de34f867b05d901d61078077130a26044bf89890e5e25741c883e5063600cc2db811d04ea1a5c1f0869f1ae200fc32e82b30c62176404a80a303c6058433a807480ef083c126812900ee16dc08989c513861d141f2831b0732047432e8c690b3631ba03bc75b14362894190803300aa0bb42f48076822716dc13a81130eaa1d5c1cc83e50636360a089c2750b6e047432a863502f9042e5148983143a271c3ac89d70b6e0934094805504ea047410785e281eb013407a810b00b2260c4eb811182522cc2085c11102161cbc3a48755025200d4598410b805e042a088c7af0f7a1f5437b879f0fb21f4c3ee8275041e0f9418d811d049a0e4445b410b966211545a540f5925e1e341ce80c111f224b448c892b01ab01542e240c1873a046c38e87210e521c7c04f83e5063616dc35340bf849a1972027c467099a134c0e681cf03860a9c28c85170a2214142bd82730a820e3c1d783b3009e02fc21f829d022102fe2a189c7017e22a431b89570e4a105c0dc8231021502fe02c87d7144e28543ac88c7042a03046c380d480b3016444d876080b300cc01787e8809f119c26684d3039a073c0e181c90a3211bc28b8059054e15ec2a083af0afe130c02783b304e6013421f82a3053a04dc0dd88210156044441180bf01ea044c31b8b9f032a30ba07ac2dd169e12cc0ca8afe817f013405f82dd136d02fe08988aa80b3119c26981c3039205e201ec0591abe0164282819108b2135c26f850d0a16143c139811508fe1224245816309a6126405f829904860a8412f82690a8210fc1c783af076602ac0bf803d01ea04fc050809f0ef503d60c180f5014204fe5f48bf917e6076c09d8a7a81eb218443183e5063621ac2db840f1ae209c442f403d830609a412f8243007a04fc4f788570f92279c1f2805701320bb46a280f482ff)) (q (ReplayFast.packedGroup 6 0x1dc50240bf900601de19e8ce280a302f404a80bf00a2201c1e88a0680a301546c986d50db635a42ff8d4300a201da05fc0bd006629b203ac1cd09a608ac139853b08ce351c2878074817b0f741f383e514bd01de20787fe80ab01543e487cb067a2b1c03b40558236015418d89d280ab16dc02a8d7108122802019c0bd1a861b9c2ff80bf02360144019831b13d102fe400804d100a0cf45638054817b10242078a68815b282452b8a6b023607da04ac09513ea1fdc0518a60812b288c04a89f10fe6028e02885591b2502562048d430dca1b5c6c989d480fb2214447889501e621fa03ac1cd09aa134c0e3807480ef1f0c3e080f30f9d01d60e6804700e305c40b9818d034a055202fc857112e0f443bd40598f0221741e888a280af13a405082ea80ab103c019404f809e01541f383e911110156027888507de296a027c3e507d60fb4449404d8fea0c6c3f5403d8392122c26a40358b4e16ac29f82a709a500ce2db8d70805f00f40278117027e04540b18075006613542698e8308fe12242458499094a12a42358135005e015408d8215074200d402c804d00ae25bc4be897312e20c6c1f2805f1ae619b4061817d1069015e08b813f00e200d41d082150236015c03b85b704ea01f44d389ab0636104c04a865d049e091441f84e7131d02561f68d9b107d01f62db811b00a2180c14b824f048a01f441e84e7131901f604f83e501d207945f04077935e027c5fa8be502b62f8202bc13f022e204c03e404d88fe016408b813f00e200d402683a1042a046c09f81171026015c4f689ff13ee0c6c2db8275082601f404a865d04a601da04ac3ed00ef366c42a4057806a0e8410a811b08fe04fc08b881300ee17f42ff867900ae01f6055807384d2208202bc07d13ea0bb402b807280fb042c129807280ef00d41d082150236045c33680c3012601ce6cd885310ba214413a85b707ca0c6c209805f0d061a7c31e86670cf61a7417482fd032d016608b813f006a0e8410a811b00b201cc4e089bf137626f42db831b07ca104c34180770bfe015c061817d108901ce01a804d8252013459840598742046c02c4071806a0e8408d81b3035a01664b2896112c6256c4b3805106360f946b9805e80ab204c02a81b3035a1e6a02ac13f022e204c02a87b90f5a1eec3da879b0f6e0e6410785b706360f94209809500e201dc13880570f5e1ec43b6822104b9015609f81171026013402c815f00aa04a43d180730f4d01563e387c306360164038807302521f3c3e285b7082601dc02a807d0de901ce1f2831b07321e743d587a5041e16dc13a84130146079432e407195422abc0ad8aca805f0454027811700661354245813502c604fc24484d308d612a42528e8300ea204c017804d9026013202fc5b7082610ea026c07b009901461ce83bc805f01444f287c1137227ac4f189e1073a046c2db831308260f9421d85f1005e0b543a5402f835a00bc6f8405180a20b54039899b0e6626944af8999132e0e7404f802f00be0c4c20983e500e101ce09480599662319c0ae8c5880a31ecc3d087ed0fce1f9413a85b700a20b5437c4051862606b4107811d00be01540398108806701d40b18115009e04fc08b881308ae0a740d482a3054e07240e181cf1be614fc29d8135009a111421f838f09ca02f407a803300a202fc10780590f661e843f6824d0252042c325817d03d5016606080ad00b1030606a80c101a21cca06ac20f14a6273c4cd824d02522854085863104120582068c3bd0bf617fc6b480c1133a26944af840f0b6e09d41f08113132d0306107824d0252030205fc0f513ca1f044f3874b13d6103c2db817d005e085406185ff07c21c5c4f0405189ca014402c80bf09ee1f0205fc20f015a1e8437c8775025202841f480d0815b083c017809f0ec61d1c39985b704ea09340948d6480a3139402886f90e9603543994051815602b405f89e50f82213c10a825300a21a9205fc129162602fc43f809f0ee902fe05088bc815b02ac3d0896d134a257c0d7883b0b6e09d412780ac8067013c14e82a70a7e10fc07a853b09ca0e3c2228163022a204c0e7804d022e072409a8df300ea04fc22b80bf006603dc0bd80ab02221224265857b15e605fc0d78b1882ff0154094805116762cdc59e8595111504460558457099a11ac0bf8111035d05fe58f8453162505ee02782a70a7e111415180f881ef01d40278813022e04fc0b182a71be604540e48135039e013429f8445087e0e3c29d84e5017e0a8c22b80f701f205ea0bec0931b3505ee01981c915e61c5c4b7805110a103de01981c9039e04d402680bd01ee2bcc02a8053106903de019832103920a8c0d480f701260d240bd87c712e6085402a8d8882f70c841f28b5315e629e45a486a700aa0dc44ba40bf853a03d40e481cf017a070c15180bf042a00d40bd80d50ea61d3c3a18751081e09d40be80930132366c382417d8b6e030c01f85fb0e9a35a4089417b8e6e1cb439587390e82027c1de85b7081e09d42fd8d69007e1cd4089c489099a164424c8112807f0c6c1f2803e821716dc13a865681ab0854126812901821b0404980971b361c22060c09f1af20ef205fc1cf0386072415181a9053a1bfc37a86fd0de21bcc107824d017e126425284cb0e02164420782750a8605f205fc4cd0b6a122438086fb0b6e) (ReplayFast.packedGroup 6 0x3724690417d890e14940d08785018612da0bdc3cd06bd05ce00e81db1b3d05c600e8d9e8077178401d416f80fe020c607400585f600120b6c12d1b3d059e251862882cb312c22f8c3881cb0414072813a82c70be428d41618602065402c415f9b3e17440eb862d0272055c0a241598312029a0aac1ed02d905461e6821a823b119c2d282d7075e0472014c329005104fe1a2851c826b117c66940ff81fe04d468482fd1a0504d618082ff19fd04a621080da824b0f041e38c428227109c089411f88d636ea08ec5290ae214aa02ac56500aa157a08dccb30b2a32b208cc3750ad9045e11c807c822b117c5a540e981d2313a089c51f1c9d044622f8c16821f377466f410b9bd233da084cdc11bc21422081cce70203117467940f781ee00440048b3081ef2de40068af281eb05940b3806481e7312c078c45b189903a622e8c4a81c7118c68540d788b62e2a06ac45b1711034e1b985f281a330ac067c45d1861032e5c98b77078e2e12061c5271ca20b12060c36b02b102fe714810f08520b1205ec01116c502ee0cf8064815f36e46958df4815b068c01a402f80fe00ba051c46b0249028604386008127023c23a4049811e0122034c09300d1026600d8da6812f023406b409581121af203ec08d0a6901ee40e825a80ef398c016407588c62f0a038c2e707820b82034c0130ad5017e19484ba80b3009c15a405797d20d44653405387723472028c1d91b3d00d626c857b0c7613ec113803504c2014c0e48065047e0142018c9390e4600c43c940518af6136402840558846174a029c57b00a618ec26c84fb044e14fc083849080a715ec31d803504c2136427d822700a601942d4823f0ac1014e0c2803480a315842d685a909a6113429f40358dbe00d402a81b6806b1b7c2bd8493065e136427d863b006a0fcc20e80db0a6e014c22c40358dbe15ec249832f044e1364742825904fe0194265803500a2175201ac43f006901562bd8493065e0fcc17740538af6124c12a84a50b7d01462888458809f10641c6844507a9013604783c31d01011e0ff81fd00c9010e0ca8068807f022c387403383ea02a2017c37b002e02ec16485f9036900b62388150805308ac01481cd09a600b41db83b3039a04ec0b9807b008d00b6115802e80530734269822b005a00a41c7802f9c3a03b429f402d8456170c076828a8053073426a848d08fe134c115802f00ea139401480330a0218ec22b84d709b614fc6f98445087e204c038803f0156013c01689fd13da1f1c4f289f910aa16e412b857902360c6c36e85db081e10344ff84ab13ed00b60e684d5091a134c23f804d005a01443fe87fb0fd21de43fc87ef0fc216dc2a3840f0636010a028c1cd09aa123402784d3093211fc028824500aa296c5288a671126298c18d85b7081e025c363805300f61d9202ac2450af21b5436d8d690bfe192c02a8a65111e151c04b8bfc80ab015444a82710a8e103c2d04055848a084404b83bb05d607a41bb8239180901460278873148628d451e8a411462093c2db840f0af20c6c36b8100805b013c0e684ab095a0a1c727802d024e1f5c0288a35147a29044688a39139202bc2dc85ee80a30914028864d0c96185c36d857911d2224c04b80ce80a30914108805103d5013624c804d1c9e2fec3eb8051812e2192026c48d009a1de40c087f8809b1234027811b009a025c5fd404d912a01f41388872807f00cc280822b0196040c22b803e806708ac27683af1a8e14fa014c07509ca073426a848d08fe08ac017834f0a0218ec22b84d709b6204c29f8df3088a10fc01980710052040c065803f9c9600b60aa816e80530d3c0e680ab009e0144016803f00521f7c3fa805701a60f4c3f94029805a0d3c055804f007e01543f8802914b900fe050824f007e00a40268a4706b22ff402f8be8809b02841278119009a28cc02c8357180a2fac02fc68f047218640784059867a0f4c52a405581420d645f9868f06ee35cc1dd404d8636015201fc0a1023200fc026880100ab2a4c353837117e500fe0508054805b04641a7804f007e1f0c3e687c10f9216e4016831b0db61b742ed868d06e20d4a01fc34f009e026401f834f0156015450482871c9e12cc5ed403f813204641a7804f0b6e01644f989e91406103c01f4059813201566c5802c80a30d3c02781cd00be014472780590b6e103c02a885110b6213c3b7884d0636092c358810080ab16dc02a811b013e00a4444803f110500a604f82111b26094405186db0052192c0b9812703d501562db834f009e1ddc3ba877f0ee60c6c6c9854715c237fa028c77110d20f444254033845601d401781cd09aa0d3c28084d7102600cc135818d02e601440234033845601d401781cd09aa0d3c28084d70a7e10fc31d80331c9e0152038c26501f1015601781cd09aa01d41a7850108ae135c1158df30066015429f84d3023e12ec0c5828080ab0a341034033845601d401781cd09aa0d3c28084d70a7e10fc2228df31026136c22b863b006616c414c83cf00aa08ac29f8445087e0f3c40980f9069e02ac5fd8071013e20943be4071904a216202ac34f01c602ac5fd80a1013220943e54033887e11140e684d5091a134c1e9803280a3073403d4033893211fc0388029017a02540288055006602b405f405580ee01542048d930dc2350a03bc0bf0146))) (q (q (ReplayFast.packedGroup 6 0x804057811102de07f4610416f803e17443168d29185d04461008109015e05bc044811082df007c0af816e838b04e40e2813a84030a9404d41039bd2040a0fec08d182a116c609409b813607f461041ff89b635220fec09b028b05140f0c08d182105160578109003e1744316801f1b3e378c0a240eb98621184616409b83fa0784057809b01d60ee40be8cac813702bc0f0809b03fb02bc38381d7101a04220f5ccaf08ba32a20f0c0af0212046c00f81e10222173c0d58dda83c30424057811b08d236ec65784611955046e4078706821302bc084811d174e02bc084811d18be02bc084811b023a07aa08dc2a502130784058cca908be317a04dccb1184232b408d82ff032a042433e80b1013507860f081ed836a2e9a0f0c1e7015e07846dd846908be07ae60b80890cfa31a20f0c0af055e07b40fe8c7d03d607820fec01f02c205b20f6cdbb03cd07ae64082ff02cf06540b38d2883cf077c0d1c46503d505f671c86490cdd05ce11c8bca82df19f465640d988ba2fe2057c0d9022202ba0adc1a317bd04466108087187d036605780d9022202bc046808918250446044847108ba36ec61840d9991202bc044817c815f056c05780c388e23532057c15b015e11c426f8458815f056c05780c301b211c46dd40d988ba2f1a061cbc1015f030c00a815b01b2044400e8471037a02ba088c01d0221036623880d9037a2d2a061c15b08e205cc6dd80c281cb117467e40c38186039422d816f08ba34520b7c0070cee05bc22e8d1305fe36bc62a40c388e236ec061845f08ba321a061c0070cee030c0f682ff03cd07b622e845f1905030e06182f903cf36bc0b2417382b611c406c8dbb03ce05cc2308d1082e7079c23f80070cee17440b9816f19d105ce35982ff00ea36bc629859502e5079e67380e588e220740c480e51bb21892072c18903420394292415b82b62eb20d5c1570c65056e0d5815b03b311b46af41cb83b2324a0adcc8902b630720d5c1ab003a30720d5c4490356324c0038677032e35d40e581d988b632520e5c57b192e01d41728e4a832f065c64941ab9912324c0cb8dbb08d2326c64e8c9705fe154461e419788ba32620c9c45f192505c60ec817082fb306c0468c0c82e7120c24f415b993a2eb40ad8c3c82df11c40be409b803e36ca045c08b013504fe26d8196810302040b7412d87e204fa08ec1270025036608e812d192632a40b9838919de0dac6158bc1003a173435f8ced01b233a20b9c2a905f205940bf8cee825b04b408ec161023a308a0b0c08d02c904b60b0811f02e60dac1c4812d1846330c5da801d0186172c0b282f90ce236ba096c0c302ca0be40c2812c818711a429280c3057505ce0c98cc3186e32045ea81731a21064e15482f9195206160b2817f847221f46d7416188d231742328dbb1941056e11c84dc825b30dc0508bd481832f0417f8ce8815f3714593409d811e030204dc001013a02bc6dc809b091d027e1bb80230e0e368c04f8dc2823b021c0b240dd86ee376c31386e281b711745c740cf88e604b4383403b807614c2009c01302c9030600386770d0901d617f82de8027004c0da405f85f605fa02ccd910182016a028ce0102c218b41b58d1f069a0ee471c401380ea072c00981ab00a2061417e808d09c2016407d8043089e0dac1a4805b00be0474674854919f1017e676854919f5016617e812b185630cc0ad80cf06d60e1c1c1816100b2036c61781930b4a119c02f80dc819f30ac02d80ce830b0bf40f381c880a301d40098051002207fc1528b7500862e32028c0130396023400f807500a201d40e581ab011a007c2e38d170b9a190c00f8d29028a118c6de815b03da0a9468781851a1907b668081851a0905b62e38d1702da05120d5c1c30355079e04681f680870bfc02141ab8026072c046801f00ea0144046801f0b8e345c69481451b3e056c0ec81e717fe35d4603405185fa05fa009c1cb011a007c03a8013184e03ec6698e030a9218b42fb80b706d6016c66c40138026023400f85c71a2e01443838e0303d901460288bdc8027004c5f8417b99921174667412b89c205ea03ac1b5025606ac03a41f781f60d6a095c075025600440fe82fd078614545ba41e98602010c613412b80ea07a40fb819108d20f0c0088b810256357c5c8412b802204ac23e837716e904ae34486470d02345c0008145025637d20ffc011170507de0fe807483d301d40fe81f7002207a20fec01108be2e520fbc8ad0cde345c0978e0083db076460041e988be2e5a071c45f179d02b626c80ac80eb07a4071807508c62e2a03ac075003e341c049845f19cd024e173809283d306a40da808f003e0ff4316813503d211946758e03186107ae22f8cea83d300d41a7804883cb119466c41e3803e002403682c902ba00e2042c08501162f620f0c80918e1077e633845d18d5076e22d8c2c839f32ac22d8ca88397117c65441c988be30aa0e1c0130385038e22f80e28387117c5fa41c188be33b20dcc08d01022e620ccc34f033106de1b9852c835f117c0d741b588be2f020d9c019003e2c0a0d7c011171106b66f38cca835700445c341a988be33720d1c08d0102021c5ec419787020d020c8c45f1991062e0ca8346830b0d8401a40539b22014c02d418386e639ca029c36b00a506061e08d2082c7058c71f417f8cc2) (ReplayFast.packedGroup 6 0x30e061804102ca000c624809101e6056400f8ba48187030c0208c3c818701041ae81648083010465280dd018601042b9813518c600466138023002103760208135191e0d7463140c38082000c66840638472018a05fc23903a9010605f80df018601045d8835d191203746568469003e32a4047845d0aee32bc003875d00c10376456866f1a2e037206fc041039d030e0208003194d03061178d1702860412020c0c101f6038c05f80c308da037c6bf80af01da010206fc0bf01c603ec06080c301be11b46bf804101da11b42bb816f0b2501066af88270c66062411980411c69037e2368d5f07862eb464e82390aee18340708c1c8187037c5e0808d018611a422e8577178e191c6ba817303a9030e06180df07862f14319818902d608cc0ab81d71bea18fc3228641015e345c68f86d102821a14717849d0ad215ec2a68bca81bf030c00f808d02b103760d58e0081872eb464d80c3192e11a41e185770c1a065c6ba8c9d0eba2dfc11c80df17c9030e1e1808d022e22b464e8673032e34c46e980348183030c09080c101da040a060c46d011a051c06e845b19de03040bf40dd811a33c467b82ff02fd030e07d80e3017e04840e5801f011a040c0b3815f018620440ab80dd010d051e4e6810281f7038c05f800301f6324209fc45d19c103ee0018bbf003e02340ac810e81c70d7405fc00301c607ec415813f016202fc6378ba700d6305a05fc195017e07b423685770c1a064a05fc1b5028e11a405f8207039203ec4644195800633945df8ca700d630a209fc00301c620ac238813f18de319462f8ba7047215dc30680e1182d04fe00180e3105604fc05884710aee18340f6819380de08e407081c8828f01bc059845f19da045c5e0413f800606a208bc2ff0aa1038e06d80e308d227340f340e381c62e9c63481e7115a1e0c337864918b1038e08e81930f06079a06dc00301af337422f8c64816702cc67440cd81ae2e22061c1fd00f902de06d8ce88167117c63440a181062f5a043c1db185501be0718c6e80c733bc22d8cf68007000c08b401399aa118466c4003800611a46dd8086802305640c540038022000c6528c2719ae34a431586430c5a17dc0ca8ac1158a04f46f7808903a209146238b85002603ec11a800f00c60024059814700de0e5c108856e802300440018c8f023e021a008c011010f000c0be40118186000c647801100060d74050836b184e311c0438ca4814311c41548a771b6a033409f408781f6021c00e80b71ace18fc05040c38186000c647418b99a6116c66a417d99a605c622e8cd88023000c6318003002207fc0f2411780062ef2071c45f19dd004e0448cd70cfa323a008c00318c6000c0088013194a05940018c270006038c0468003003a174432280a18c16336a009c0030186045c0b28003002205f400e80870ba218b40b880a106d6004a0b8cc5b1a5231d2009c17d003a1744322801302e2322c02d8477193d00465c2801118c505c608e8c8b02e22f9a0becbaf00262ea208bcc190026307a021c0430016003c57d410183b2062a06cc0d917e9036e22e8cf880ab0154005800f15e1015658b800916d1010e5b880091641000e001804300aa01865f4800f1701000e02a804300d2036c1ae806100fa000c000811680fb2e240078bf480c32f940078b7e8087010c030817d03d5018606d804306ba05f402a816f032d010e03084e11ab60184152805500fa01540b28101023a31a40218c1681b7080406d40638002018c6e0420180c2138402a8d5b02ee02f40548043040200246a48b4e840335245c6406180c2137c236845883fb116c2ae4117814e116c34540bd965a00245bb40a9967e00245bf40698ac601a45b5400d98be00345a04061817a018408b835d175a01545d881fd0006000405380a9015d07f65b1800f1735045e03080db80aa032e5b18009160502f602a806100fb02f45d3406181b6308406581fd01b6015408b8c1d0006000461a8c1104720f1c0ea85c900fa19140308d1f1b5d07f606d817700a90766005800f15dd062e588800916c905de5ba8009164d036e06580db02ee0d746448cb3196232a461f83c7031632b422e81ff195d05f60548d3a82ef036c02a80f1968200245c040db8196036c07880550ab6000c00080a702de02a61b08d9103ea05dc05440f180aa000c00080f102b2059e67a845b19d903c602a806b000600040b784db02b235240788ce90182059a0b7c0030002054e0538189020505165aa8009172504c65a98009172104be2308b5081cb039457e800f16490396004800b16e5036e06d8c9d08e233bc6dd80e481b7032c06d806b06ba30f208bc169044a11c46fe820502a5036e0358b2d00aa00245bf84711b76036c5c440cb80aa032c08b8c168237000c000812f0262151208bc01116e9032e02a80cb18be00445c040cb8196042463740cb80222e4c0b280cb022303ec08b410982ca01ae07d823900d5040662c801116fd01ae1e3807c80ab01ac02a8b9e80ff01fc5cd40af978e026e22e8bc080d702bc084811b00aa2ec2033cde902022f4202ac09b03b20154610814500ab02bc100809b02220424270845902de32b4270801f05fe06540be8d29077218b43148dc7069601542f38d1f0d5e0e1415f82bd055a019c03a84a100d60b9425e833882df007c04481588223)) (q (ReplayFast.packedGroup 6 0x9c02bc18900ad01ce667804116a1015e36c8072809301d4008845d00fa015c024808303ba040c039801f008206ca024c011012a006402440578022117403e80270092020c0ee808c8093015c0248ca6803f007c5dd4095994601045a04049809230fa049c00f170901d60f58083000601d466780271bd20564679407583d6020c00881dd08ba01f403a808d80e6040a03ac027003e000c5dd40738c66055c05a40678016003c57a40238046019c58e4071889a0322036cb1b00122db2035c01101b1019e011800f15ed018e1e28c4680bf0ae407f8099160602ac5a34051971e003c5fc404d9706003c5f740138af6004c01a4023801600245b7401388ce12e42d283f1025a017c1b2401180260044011800300b605ea009c0110026008c02d81ea8027009c011801100b6034404a8d1f0026022403340138022008c02d802700a20564009804d012e042a02dc5ed0eba21dc1b081f5108d014604481e0809b31340538b76806f133c18583388047008c01b875d023500de0878023804601cc0e78023802200dc0aa816b0bda008c0c4875d0c6604ec0ab8e3500a6066c082822f012202bc00f8d248047024400880f3010e040c011881102ae018c69240378bda00440d9804d194e2efc6728b49170e3124046806d001208e42e381d30bbe075c0528139017200da026c05103660044412805b16822e040788bb1187e03dc6528843022e01341b582f90c5e32b202dc011104a04f402d81890eba18cc09d80751c69016e0d9801100b6051405e81770222032a02dc05b0272055c2398c2d184e30440498b7480b7075c0fa870701d501460288b4117022ec465180f703c632a2028c1b3002202444128159012206cc0088071002204f4035805100b6051405e80b302ed01ae00880eb0026042c08c806b188902d62e380c103a501c65818b6317962f0c0388bbc816704c411c80b281570bf417f8ccc814f03b46234075839a375202dc09102bd00ce01980a480a7134c715844710de392a028c1f5102234ec26b81c5036208ac11140338e16354a008c051002204ac2f680f90066000c667800308ba3322028c051002204ac2f680f903d600ce1b0803280a30044270807500a237b4013813d00b6040c0ac808d01d101460138051178a014c057405180b2040c05b863302ae0142033c15900cd01d60088d4d09c204f4669807500b605c203ac46719ae311c0f48bbc80b70d8402d81f509fe06c40628df2802300440e780738eba07aa008c01100e601045a480191bba042466f401180e60044020809100ea06240d980a680eb024403a80410366057a03ac04101562bcc5a682e7016a01d458140b5969e35d409740ab80120332008c091002101ce0398cc908ba333c3ae811480e702ac3ae8073021d02ae08d8073815613643ae881103ea055c043802700e502ae048802702a501ce6ed862d0c5617dc343864301220dd405a84810686075405c834f077208bc05580730ac9046e09f8cdc822b116c665410982b2023462440e188b62d6a04ac62d0c8a0252038c00900e1020600181a6804b0284040401d804a0072006c12701c100065d3800118ca050c08d8c61001a31a40b28c631a52352c456400d83be35d46318001008204540068c6f0212305a08ac469003e0454003857702c9046e08d8001800631840a080011bda0594058808d18da318c17e81f7182d050662f8c6f18c60bf40a08be1010606120a1c03918b1048626484af1cc900160028b0681670ddc1eb4039816200e40598ba68073048401c80b30002047c0ef414180b2079a090c0b3024200e46378c6518c60b6c1ba8c16818700840614121807202cc000889d007202cc08dc16518ca318c1e18119182d02ce0d780b3036902160428ca681ef329c0478c3e816702c40b0811b01ee00e409a81430165046e01c81210072068c413811a824311bc08dc1350352060c0e040f7823e068a076c2fd1265028604680a0810302040ad40db85fa008409040c385fa0602050c089014102fe00d8afe812f0bf46d7406f8042006c5874039812e318404b8c5f0082000c04b80ed007201bc06d80c30c8a02fc0b2406f8072025c06d8ba9023605943038c188073000c04b806f175631ec5be8b3d01ee321463c8015001202443f1815702ca00e4163814881ef00240018c7b028231e2061c3c11a3e1a1c0b182e2812f064407080b080730054036803880df02c40378c61174e036c06180f708e20594598859d0aee025a08dc11b166901be0378190803b007400b8b04816702cc0e081c905f636b20b7c003032101be2a1806e82db00946cf4147996a373c612414388de209c0d14141809a059203bc47100ee07346ec409798e611743c18c7680d3000c630405f875e14a2000cc6900be025c631800103ce014c034405f812e050462f8c39011a318c60b802500bd050663182fb18be31bc0b2808d02fd048673982371a41025e6348c5f182e31945d3802506020dd415c86630c8617d40448d35012e30e208dc00916f5045e0048d20813b0bec04e41159b1a319207dc3c3023103b604680911875038e1e281b681c3038406180db0122045400c80de81c3112406180f701b6117c03781651782181c0e4406f83461e0c03740df823605b2020c041018630fa03acd291a9601d206ec00f013d022e1bb808b013d) (q (ReplayFast.packedGroup 6 0x1e00280070006033c0074007801200440078007036a01640d140118386003e001800b000100260b78003001601a2003c01b000500160088003801e005c40e80191aae00240108003139a012c0028071026d001601a800f0032005c0048021000627342388d57103a012c26c80050056061c0ba8065021a004c0a680070271004e6ab84d9002a008c0a78289026616bc27f84fd0aaa00540918037055a371c009402390f2048c0094021802e003c00c8d57005605a40228136801300cc00c4003801e005c00c8d57103a00240c38065033e0014015800302ae04e4016800783ae001a001c017001e00646ab802b018e2074004818700ca067c03c8035000a133c01280030616005409182f105a6171c68c801309b621dc01788790072009c27e802100be04cc15889410062227c4a684851699004e0878087031603cc0b383c3007d002600780350026000e23880030011004e00b813b03ae001401580078246073c04380290359001600b800f0032355c01a8025005620740028189009a08cc02b803300c638142b484f909e2075c1178d5b002a00ec2e886d3007a008c0098006807b0d24027881a8077010c01d80e500aa040418080e6800f001c0e98665198a331c0a38cb88027004c2a74023804617440e986d3197e32f465d8cb7024a36c200cc0350032040a01ac00f002e20740d08525006a04ec0778178806b003c23581a1043a005c40e8187031200d403240198056003c00b881d031201340288232801300642268008806703f40074025804a00ae00780171ab200ac00b800f0bda35f4019402b802e07d40158102806b028c007402b802e003c40e81890eba00ac11980351c8e018c02b805304f2149201bc2f100f20b4c01b4035802e003c0c4875d006a391c02e40399c520f641a640178072003e61e8c8f001e005c5d680fb1839003e0078c90802f005c646400f800632345bf800f09b6065a007cbad191e065c02c803d001e036a01ec05917ca020c644401780063244647801708da00f200bc017183900f664d803d1879005e0208b3f002e000c6488c8f01521c4461e4027800606b200dc00b0035007601380de802b005400e403d83961414644833b007a08bc11c8c9d015a065a01ecc9b19120f0c6968c1c804322e4389875e802b008400a8b44801f003c5f2403b80ce01b2014c08902d9006e09a8c62801329dc6fb8080800b0024002809b178e00bc01c4009807a00a4004401989de11c4732830d087e04a453b4005800a2eea004c077007200ec72b400581362f1c07e803901362f1c6ab82af007a00a4039875d0312015c09d8005003208bc0eb80090196074a002c01b00de2c2c584800516190026157802900e600f45dc8b0117662d845db801b0012038c5d1403d807205a4319403b88e2016c17a8421087e29da01ac1890c4900a6057802917762f0408f803908d606f401a803d02ae2c0c5cd8bbf00762e7a01ec633007100d601c8189007234ec057402b9ab206340248136805300e40ce8d5b000600d423581bd005600b46aa83051cca0c1c08984b7005201840838a770a420e2a014c1bd1cca000c0c78133007a011c01484e30a0639a416c808080c300ac23580351aaa00e46ad81bd060a3994183849700c20a3429084971ab6000c09d838b1cea13c4222858e80c300ac18280391ab600d423581bd05b2111409d84f110dd00ae01c846b037a00ac03081210929018602d84af10cd016e2eb8e308057069401c846b0056018201ac06b177e00d43c180ae806b2ec47308bbb007211ac0de809117922c0c00d805b056e02bc33180351a620662039cbbb1cc22efc5e48bc5177a0bec6a78ba480b70b245e0402f80d6016c0058bad005e35f4702816903de0112017c00b175a01ac02d802f08de36ea017cbc900062eec5818b9b178200bc5cf403b859200ea038c14b02f1007600e80bf174101ae057806b00722f0422d807d178501ae5d6800b023a0002031c81d0096015a030c1390276063c07a4057903a015c0828e410175017640e807b0096067c082405783420412026c1891c5a392a025c23d00b90116022804b00e2071a024c0f5031a07c200fc00b02c9006603f81b91739004e1e08062802302c4005c00b027a012402080190025002e008800b17de009c0088013003e11fc050807300e9007e008800b17d1004e005801117ee0044005845b17e9002e00580130082012409e8019831218cc09d8dd5039a07cc14e81bf0d9a0904082400b803e004c02081cf0006013402b800b0032020c0af405781062d7457c8b2901ba2d62026c1cf0106013400c800b02ba387a026c01f002601040e7808300060384026800f08b62cac04f8b5e809b020c57e808b15dd007e00985750091004e0308083002600440268cc9022a007c02b40619946004e03080130126020c03a818a80c33294009c06b0026020c013815880270044030806b004e02346538013195a027461f4013802201840428e870cca329c0248bb10186034c6598cb109b2004a046c04909b600440308bb1004a036a03ec1890d9e054442486de80d7073c03580110aba020c013815e80d703540e7800f01063a1c33b80ed1ba10126024806a80e705642ae40519c8e07e2024c17d0092014403e801900e501f60248caf0106054a028c01100a232bc041810300eb) (ReplayFast.packedGroup 1 0x1800b000200140078007011e000c00e800d0011001e00380030016035a007c01f00050026001800b0375001e00381c9001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19712 : (runProg 6 (evenMask 217) (s19712,get4 s19712 0) p19712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h27 h34 h50 h66 h69 h75 h77 h85 h89 h98 h116 h117
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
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
  have good : Claims4 f s19712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5045,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5638,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2390 112),(R (R Z7266 u101 101) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3436⟩,⟨⟨(R u1 Z411 1),Z5152,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 Z1603 96),(R Z6118 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u50 Z2745 50),(R Z7556 u116 116),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3699⟩,⟨⟨Z738,Z5320,Z738,Z738⟩,⟨Z1996,(R (R Z6737 u71 71) u89 89),Z1996,Z1996⟩,⟨(R Z2997 u114 114),(R Z7782 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4750⟩,⟨⟨Z1121,(R Z5445 u27 27),Z1121,Z1121⟩,⟨Z2217,(R (R (R (R Z6982 u34 34) u70 70) u89 89) u98 98),Z2217,Z2217⟩,Z3193,Z4920⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5069,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1446 96),(R Z5675 u27 27),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2432 112),(R (R (R (R Z7343 u34 34) u75 75) u89 89) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3464⟩,⟨⟨Z478,Z5186,Z478,Z478⟩,⟨(R u96 Z1648 96),(R (R Z6361 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7620 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5345,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2048 48),Z6760,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3041,Z4790⟩,⟨⟨(R u85 Z1187 85),Z5469,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2260 48),(R (R Z7059 u71 71) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3235,Z4956⟩⟩,⟨⟨⟨Z186,Z5097,Z186,Z186⟩,⟨(R (R Z1515 u77 77) u89 89),Z5736,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2474 112),(R (R (R Z7436 u77 77) u89 89) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3557⟩,⟨⟨Z590,Z5236,Z590,Z590⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z6537 u34 34) u98 98) u101 101),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2861,(R (R Z7720 u89 89) u116 116),Z2861,Z2861⟩,Z3855⟩,⟨⟨(R (R (R Z958 u17 17) u27 27) u51 51),Z5382,(R (R (R Z958 u17 17) u27 27) u51 51),(R (R (R Z958 u17 17) u27 27) u51 51)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z6829 u34 34) u89 89) u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R Z3104 u116 116),Z4812⟩,⟨⟨(R u96 Z1235 96),Z5520,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2312,(R (R (R (R Z7131 u34 34) u71 71) u98 98) u116 116),Z2312,Z2312⟩,(R u112 (R u96 Z3306 96) 112),Z4981⟩⟩,⟨⟨⟨Z320,(R Z5128 u27 27),Z320,Z320⟩,⟨(R u96 Z1556 96),Z5816,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7522 u34 34) u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3644⟩,⟨⟨(R Z644 u5 5),Z5272,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6565 u34 34) u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2936 113),(R (R Z7751 u34 34) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3880⟩,⟨⟨Z1010,Z5422,Z1010,Z1010⟩,⟨Z2172,(R (R (R Z6890 u70 70) u71 71) u89 89),Z2172,Z2172⟩,(R Z3153 u117 117),Z4861⟩,⟨⟨Z1322,Z5608,Z1322,Z1322⟩,⟨(R u48 Z2351 48),(R (R Z7205 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3359,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5057,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1411 u75 75),Z5652,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2404 48),(R Z7280 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3446⟩,⟨⟨(R u1 Z420 1),Z5163,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1624,(R (R Z6146 u71 71) u116 116),Z1624,Z1624⟩,⟨Z2774,(R (R (R Z7578 u34 34) u89 89) u98 98),Z2774,Z2774⟩,Z3706⟩,⟨⟨Z748,(R Z5328 u27 27),Z748,Z748⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6741 u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R Z7804 u101 101) u116 116),(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z3025 u27 27) u51 51) u57 57)⟩,Z4761⟩,⟨⟨(R u85 Z1128 85),(R Z5453 u27 27),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2229,(R (R (R (R Z6995 u34 34) u70 70) u98 98) u116 116),Z2229,Z2229⟩,Z3203,Z4938⟩⟩,⟨⟨⟨Z141,Z5075,Z141,Z141⟩,⟨(R u96 Z1456 96),(R Z5692 u27 27),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3501⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5201,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1653 96),(R Z6377 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2820,(R (R (R (R Z7691 u34 34) u89 89) u98 98) u116 116),Z2820,Z2820⟩,Z3763⟩,⟨⟨Z894,(R Z5352 u27 27),Z894,Z894⟩,⟨(R u112 Z2064 112),(R (R Z6773 u75 75) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3046,Z4798⟩,⟨⟨Z1201,Z5475,Z1201,Z1201⟩,⟨(R u112 Z2274 112),(R (R Z7087 u71 71) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3250,Z4960⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5110,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1522 32),Z5743,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7446 u34 34) u77 77) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3564⟩,⟨⟨(R Z614 u75 75),(R Z5253 u27 27),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1828,(R (R Z6543 u34 34) u98 98),Z1828,Z1828⟩,⟨Z2869,(R (R (R Z7735 u34 34) u98 98) u116 116),Z2869,Z2869⟩,Z3862⟩,⟨⟨Z967,Z5389,Z967,Z967⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6841 u34 34) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3115,(R Z4826 u27 27)⟩,⟨⟨(R u96 Z1242 96),Z5535,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2318,(R (R (R Z7135 u34 34) u71 71) u98 98),Z2318,Z2318⟩,Z3320,Z4985⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z5136 u27 27),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1561 96),Z5855,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2613 113),(R (R Z7527 u34 34) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3656⟩,⟨⟨Z678,Z5296,Z678,Z678⟩,⟨(R Z1945 u34 34),(R Z6670 u116 116),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2965,(R (R (R Z7755 u34 34) u98 98) u116 116),Z2965,Z2965⟩,Z3884⟩,⟨⟨Z1018,(R Z5431 u27 27),Z1018,Z1018⟩,⟨(R Z2188 u98 98),(R (R Z6906 u70 70) u89 89),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3158,Z4905⟩,⟨⟨Z1330,Z5615,Z1330,Z1330⟩,⟨(R u48 Z2361 48),(R (R (R Z7238 u34 34) u89 89) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3393,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5061 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1425 32),(R Z5657 u27 27),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2408 48),(R (R (R (R Z7297 u34 34) u75 75) u77 77) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3452⟩,⟨⟨(R u1 Z426 1),Z5173,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1636 32),(R (R Z6193 u34 34) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7590 u34 34) u98 98),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3716⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5333,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z2030,(R Z6748 u75 75),Z2030,Z2030⟩,⟨Z3030,(R Z7841 u116 116),Z3030,Z3030⟩,Z4773⟩,⟨⟨(R Z1147 u70 70),Z5458,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u48 Z2243 48),(R (R (R Z6999 u34 34) u70 70) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3208,Z4943⟩⟩,⟨⟨⟨Z159,Z5082,Z159,Z159⟩,⟨Z1472,Z5710,Z1472,Z1472⟩,⟨(R u48 Z2458 48),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3510⟩,⟨⟨Z525,Z5211,Z525,Z525⟩,⟨Z1770,(R (R Z6411 u34 34) u98 98),Z1770,Z1770⟩,⟨Z2830,(R (R (R Z7695 u34 34) u89 89) u98 98),Z2830,Z2830⟩,Z3823⟩,⟨⟨(R u50 Z903 50),(R Z5357 u27 27),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u112 Z2071 112),(R (R Z6796 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3075,Z4802⟩,⟨⟨(R u32 Z1210 32),Z5494,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2281 112),(R (R (R (R Z7118 u34 34) u71 71) u89 89) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3260,Z4968⟩⟩,⟨⟨⟨Z261,Z5118,Z261,Z261⟩,⟨(R u32 Z1532 32),Z5772,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2484 112),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3613⟩,⟨⟨Z622,Z5261,Z622,Z622⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R (R Z6548 u34 34) u98 98) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2890,(R (R (R Z7741 u34 34) u98 98) u101 101),Z2890,Z2890⟩,Z3869⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5396,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2146,(R (R Z6845 u34 34) u98 98),Z2146,Z2146⟩,(R (R Z3131 u53 53) u57 57),Z4832⟩,⟨⟨(R (R (R Z1278 u17 17) u27 27) u57 57),(R Z5587 u27 27),(R (R (R Z1278 u17 17) u27 27) u57 57),(R (R (R Z1278 u17 17) u27 27) u57 57)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7158 u71 71) u116 116),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3326,(R Z4991 u27 27)⟩⟩,⟨⟨⟨Z357,Z5140,Z357,Z357⟩,⟨(R u32 Z1576 32),Z5887,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2617 113),(R Z7533 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3665⟩,⟨⟨Z694,Z5305,Z694,Z694⟩,⟨(R (R (R Z1973 u70 70) u98 98) u101 101),(R (R Z6720 u70 70) u89 89),(R (R (R Z1973 u70 70) u98 98) u101 101),(R (R (R Z1973 u70 70) u98 98) u101 101)⟩,⟨Z2979,(R (R Z7759 u34 34) u98 98),Z2979,Z2979⟩,Z4736⟩,⟨⟨(R Z1040 u116 116),Z5435,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2201,(R Z6913 u70 70),Z2201,Z2201⟩,Z3179,(R Z4909 u27 27)⟩,⟨⟨Z1350,Z5620,Z1350,Z1350⟩,⟨(R u112 Z2375 112),(R (R (R Z7249 u34 34) u98 98) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3399,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5065,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1432 32),(R Z5667 u27 27),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2428 112),(R (R Z7312 u75 75) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3458⟩,⟨⟨Z472,Z5182,Z472,Z472⟩,⟨(R u96 Z1643 96),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2787,(R (R Z7594 u34 34) u98 98),Z2787,Z2787⟩,Z3739⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5340 u27 27),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2039 48),(R (R Z6754 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3034,Z4784⟩,⟨⟨Z1173,Z5465,Z1173,Z1173⟩,⟨(R u48 Z2253 48),(R (R Z7042 u71 71) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3225,Z4951⟩⟩,⟨⟨⟨Z164,Z5091,Z164,Z164⟩,⟨Z1485,Z5725,Z1485,Z1485⟩,⟨(R u48 Z2467 48),(R (R (R Z7401 u34 34) u77 77) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3533⟩,⟨⟨Z565,Z5225,Z565,Z565⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6510 u89 89) u116 116),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R Z2836 u117 117),(R (R Z7711 u89 89) u101 101),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z3830⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5374,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2079,Z6803,Z2079,Z2079⟩,(R Z3099 u116 116),Z4807⟩,⟨⟨(R u32 Z1219 32),Z5511,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2295,(R (R Z7127 u71 71) u89 89),Z2295,Z2295⟩,(R u48 (R u32 Z3280 32) 48),Z4972⟩⟩,⟨⟨⟨Z307,Z5122,Z307,Z307⟩,⟨(R u96 Z1546 96),Z5797,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z7491 u34 34) u98 98),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3617⟩,⟨⟨Z637,Z5265,Z637,Z637⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6554 u34 34) u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2924 113),(R (R (R Z7745 u34 34) u98 98) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3875⟩,⟨⟨Z992,Z5407,Z992,Z992⟩,⟨(R Z2162 u34 34),(R Z6863 u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3138,(R Z4842 u27 27)⟩,⟨⟨Z1315,(R Z5592 u27 27),Z1315,Z1315⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z7177 u75 75) u89 89),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3335,(R Z4996 u27 27)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z5145,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u96 Z1599 96),(R (R Z5991 u34 34) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2645,(R Z7545 u101 101),Z2645,Z2645⟩,Z3672⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R Z5315 u27 27),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1977,(R (R Z6725 u70 70) u116 116),Z1977,Z1977⟩,⟨Z2991,(R (R Z7763 u34 34) u98 98),Z2991,Z2991⟩,Z4741⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5439,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2206,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2206,Z2206⟩,Z3184,Z4914⟩,⟨⟨(R Z1356 u89 89),Z5632,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2385 112),(R (R Z7254 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3430,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5046,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1408 u89 89),Z5641,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2401,Z7275,Z2401,Z2401⟩,Z3437⟩,⟨⟨(R u1 Z414 1),Z5155,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1604 96),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u50 Z2746 50),Z7561,(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3701⟩,⟨⟨Z739,Z5321,Z739,Z739⟩,⟨Z2002,(R (R (R Z6738 u34 34) u71 71) u98 98),Z2002,Z2002⟩,⟨(R Z2998 u114 114),(R Z7783 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4751⟩,⟨⟨(R u85 Z1122 85),(R Z5447 u27 27),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2218,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2218,Z2218⟩,Z3194,Z4926⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5070,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1450 96),(R Z5678 u27 27),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7347 u75 75) u89 89) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3465⟩,⟨⟨Z479,Z5192,Z479,Z479⟩,⟨(R u96 Z1649 96),(R (R Z6362 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7688 u34 34) u89 89) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5346,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2050 48),Z6761,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3042,Z4791⟩,⟨⟨(R u85 Z1189 85),Z5470,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2261 48),(R (R (R Z7071 u71 71) u77 77) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3236,Z4957⟩⟩,⟨⟨⟨Z187,Z5100,Z187,Z187⟩,⟨Z1519,Z5737,Z1519,Z1519⟩,⟨(R u112 Z2476 112),(R (R Z7437 u77 77) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3559⟩,⟨⟨Z591,Z5242,Z591,Z591⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R (R Z6538 u34 34) u98 98) u101 101),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2864,(R (R Z7722 u89 89) u116 116),Z2864,Z2864⟩,Z3859⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5383,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6836 u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3105,Z4813⟩,⟨⟨(R u96 Z1236 96),(R Z5522 u27 27),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2313,(R (R (R Z7132 u34 34) u71 71) u98 98),Z2313,Z2313⟩,(R u112 (R u96 Z3309 96) 112),Z4982⟩⟩,⟨⟨⟨(R Z321 u5 5),(R Z5129 u27 27),(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1558 96),Z5841,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z7523 u34 34) u98 98) u101 101),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3647⟩,⟨⟨Z671,Z5280,Z671,Z671⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6566 u34 34) u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2942 u89 89),(R (R Z7752 u34 34) u98 98),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3881⟩,⟨⟨Z1015,Z5423,Z1015,Z1015⟩,⟨(R Z2183 u98 98),(R (R (R (R Z6891 u34 34) u70 70) u71 71) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3155 u117 117),Z4867⟩,⟨⟨Z1324,Z5609,Z1324,Z1324⟩,⟨(R u48 Z2352 48),Z7208,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3384,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5058,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z5653 u27 27),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7282 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3447⟩,⟨⟨(R u1 Z421 1),Z5164,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1628 32),(R Z6162 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2775,(R (R Z7580 u89 89) u101 101),Z2775,Z2775⟩,Z3708⟩,⟨⟨Z749,Z5330,Z749,Z749⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z6744 u71 71),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z3026,(R Z7818 u116 116),Z3026,Z3026⟩,Z4763⟩,⟨⟨(R u85 Z1130 85),Z5454,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2238 u75 75),(R (R (R Z6996 u34 34) u70 70) u98 98),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3205,Z4939⟩⟩,⟨⟨⟨Z146,Z5077,Z146,Z146⟩,⟨(R u96 Z1457 96),(R Z5693 u27 27),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2437 112),(R (R (R (R Z7356 u34 34) u75 75) u98 98) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3503⟩,⟨⟨(R Z511 u66 66),Z5203,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1655 96),Z6398,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2821,(R (R (R Z7692 u34 34) u89 89) u98 98),Z2821,Z2821⟩,Z3764⟩,⟨⟨Z897,(R Z5353 u27 27),Z897,Z897⟩,⟨(R u112 Z2065 112),(R Z6774 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3051,Z4799⟩,⟨⟨(R u32 Z1203 32),Z5481,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2275 112),(R Z7094 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3251,Z4965⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z5115 u27 27),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1523 32),Z5744,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2480 112),(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3566⟩,⟨⟨(R Z616 u75 75),Z5258,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1840 u34 34),(R (R (R Z6545 u34 34) u98 98) u116 116),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2870,(R (R Z7736 u34 34) u98 98),Z2870,Z2870⟩,Z3863⟩,⟨⟨Z969,Z5391,Z969,Z969⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z6842 u34 34) u98 98) u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3121,Z4828⟩,⟨⟨(R u96 Z1244 96),Z5537,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2319,(R (R (R Z7136 u34 34) u71 71) u98 98),Z2319,Z2319⟩,Z3321,Z4986⟩⟩,⟨⟨⟨Z353,(R Z5137 u27 27),Z353,Z353⟩,⟨Z1572,Z5862,Z1572,Z1572⟩,⟨(R u113 Z2614 113),(R (R Z7528 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3658⟩,⟨⟨Z679,Z5298,Z679,Z679⟩,⟨Z1948,Z6686,Z1948,Z1948⟩,⟨Z2973,(R (R (R Z7756 u34 34) u98 98) u116 116),Z2973,Z2973⟩,Z3885⟩,⟨⟨Z1027,Z5432,Z1027,Z1027⟩,⟨Z2189,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2189,Z2189⟩,Z3163,Z4906⟩,⟨⟨Z1333,Z5616,Z1333,Z1333⟩,⟨(R u48 Z2362 48),(R Z7241 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3394,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5062,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1426 32),(R Z5658 u27 27),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7301 u75 75) u77 77) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3454⟩,⟨⟨Z459,Z5176,Z459,Z459⟩,⟨(R u32 Z1638 32),(R (R Z6195 u34 34) u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7591 u34 34) u98 98) u116 116),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3719⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5334,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u48 Z2032 48),Z6750,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3031,Z7843,Z3031,Z3031⟩,Z4774⟩,⟨⟨Z1148,Z5459,Z1148,Z1148⟩,⟨(R u48 Z2247 48),(R (R (R Z7000 u34 34) u70 70) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3210,Z4944⟩⟩,⟨⟨⟨Z160,Z5083,Z160,Z160⟩,⟨Z1476,Z5715,Z1476,Z1476⟩,⟨(R u48 Z2461 48),(R (R (R Z7360 u34 34) u75 75) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩,⟨⟨(R Z533 u27 27),Z5213,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1774,(R Z6425 u116 116),Z1774,Z1774⟩,⟨Z2831,(R (R (R Z7696 u34 34) u89 89) u98 98),Z2831,Z2831⟩,Z3824⟩,⟨⟨Z920,(R Z5362 u27 27),Z920,Z920⟩,⟨(R u112 Z2073 112),Z6797,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3077,Z4803⟩,⟨⟨(R u32 Z1212 32),Z5499,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2285 112),(R (R Z7121 u71 71) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3261,Z4969⟩⟩,⟨⟨⟨Z262,Z5119,Z262,Z262⟩,⟨(R u32 Z1533 32),Z5773,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2485 112),(R (R Z7477 u77 77) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3614⟩,⟨⟨Z628,Z5262,Z628,Z628⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z6550 u34 34) u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2891 u116 116),(R (R (R (R Z7742 u34 34) u98 98) u101 101) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3871⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5397,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z2157 u34 34),(R (R Z6846 u34 34) u98 98),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3132,Z4837⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R Z5588 u27 27),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2344 u77 77),(R (R Z7159 u71 71) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3327,(R Z4992 u27 27)⟩⟩,⟨⟨⟨Z377,Z5141,Z377,Z377⟩,⟨(R u32 Z1580 32),Z5951,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u50 Z2639 50),(R (R Z7540 u101 101) u116 116),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3666⟩,⟨⟨Z695,Z5306,Z695,Z695⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R (R Z6721 u34 34) u70 70) u98 98),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2984,(R (R Z7760 u34 34) u98 98),Z2984,Z2984⟩,Z4737⟩,⟨⟨(R Z1041 u116 116),Z5436,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2203,(R Z6915 u70 70),Z2203,Z2203⟩,Z3180,Z4910⟩,⟨⟨Z1351,Z5623,Z1351,Z1351⟩,⟨(R u112 Z2376 112),(R (R Z7250 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3424,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5066,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1440 96),(R Z5671 u27 27),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2429 112),(R (R Z7321 u75 75) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3460⟩,⟨⟨Z473,Z5183,Z473,Z473⟩,⟨(R u96 Z1644 96),(R (R Z6270 u75 75) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2795,(R (R Z7595 u34 34) u98 98),Z2795,Z2795⟩,Z3741⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5342,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2041 48),Z6755,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3035,Z4785⟩,⟨⟨(R u85 Z1178 85),Z5466,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2254 48),(R (R (R Z7043 u34 34) u71 71) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3226,Z4952⟩⟩,⟨⟨⟨Z165,Z5092,Z165,Z165⟩,⟨Z1489,Z5727,Z1489,Z1489⟩,⟨(R u48 Z2471 48),(R Z7404 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3542⟩,⟨⟨Z567,Z5226,Z567,Z567⟩,⟨Z1796,(R (R Z6533 u34 34) u98 98),Z1796,Z1796⟩,⟨(R Z2839 u117 117),(R Z7714 u89 89),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z3831⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5375,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2083,Z6804,Z2083,Z2083⟩,(R Z3100 u116 116),Z4808⟩,⟨⟨(R u32 Z1221 32),Z5512,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2305,(R (R (R Z7128 u34 34) u71 71) u98 98),Z2305,Z2305⟩,(R u48 (R u32 Z3283 32) 48),Z4978⟩⟩,⟨⟨⟨Z308,Z5125,Z308,Z308⟩,⟨(R u96 Z1547 96),Z5800,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z7493 u101 101),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3618⟩,⟨⟨(R Z639 u5 5),Z5266,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1873,(R (R Z6555 u34 34) u98 98),Z1873,Z1873⟩,⟨(R u113 Z2927 113),(R (R (R Z7747 u34 34) u98 98) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3876⟩,⟨⟨Z993,Z5418,Z993,Z993⟩,⟨Z2165,Z6864,Z2165,Z2165⟩,Z3141,(R Z4848 u27 27)⟩,⟨⟨Z1316,(R Z5597 u27 27),Z1316,Z1316⟩,⟨Z2348,(R (R (R Z7178 u34 34) u75 75) u98 98),Z2348,Z2348⟩,Z3337,(R Z4997 u27 27)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5146,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u96 Z1600 96),(R Z6005 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2646,Z7551,Z2646,Z2646⟩,Z3675⟩,⟨⟨Z735,Z5317,Z735,Z735⟩,⟨Z1989,(R Z6727 u70 70),Z1989,Z1989⟩,⟨(R Z2993 u114 114),(R (R Z7766 u34 34) u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4742⟩,⟨⟨Z1114,Z5440,Z1114,Z1114⟩,⟨Z2209,(R (R Z6951 u70 70) u101 101),Z2209,Z2209⟩,Z3189,Z4915⟩,⟨⟨Z1359,Z5633,Z1359,Z1359⟩,⟨(R u112 Z2386 112),(R (R Z7255 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3432,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5049,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5642,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2402 48),Z7277,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3439⟩,⟨⟨(R u1 Z415 1),Z5158,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1605 96),(R (R (R Z6131 u34 34) u71 71) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2748,Z7563,Z2748,Z2748⟩,Z3703⟩,⟨⟨Z740,Z5326,Z740,Z740⟩,⟨Z2009,(R Z6739 u71 71),Z2009,Z2009⟩,⟨Z2999,(R Z7784 u116 116),Z2999,Z2999⟩,Z4755⟩,⟨⟨(R u85 Z1125 85),(R Z5448 u27 27),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2226,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u101 101),Z2226,Z2226⟩,Z3201,Z4932⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5071,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1451 96),(R Z5679 u27 27),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2434 112),(R (R Z7352 u75 75) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3467⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z5196 u27 27),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1650 96),Z6365,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2818,(R (R (R (R Z7689 u34 34) u89 89) u98 98) u101 101),Z2818,Z2818⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5347,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2058 112),Z6762,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3043,Z4792⟩,⟨⟨Z1192,Z5472,Z1192,Z1192⟩,⟨(R u112 Z2269 112),(R (R (R (R Z7072 u34 34) u71 71) u77 77) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3248,Z4958⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5102,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1520 32),Z5738,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7444 u34 34) u77 77) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3560⟩,⟨⟨Z605,(R Z5247 u27 27),Z605,Z605⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R (R Z6539 u34 34) u98 98) u101 101),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2865,(R Z7729 u89 89),Z2865,Z2865⟩,Z3860⟩,⟨⟨(R (R (R Z960 u17 17) u27 27) u51 51),Z5384,(R (R (R Z960 u17 17) u27 27) u51 51),(R (R (R Z960 u17 17) u27 27) u51 51)⟩,⟨Z2110,(R (R Z6839 u34 34) u98 98),Z2110,Z2110⟩,Z3108,(R Z4814 u27 27)⟩,⟨⟨(R u96 Z1238 96),(R Z5523 u27 27),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2314,(R (R (R Z7133 u34 34) u71 71) u98 98),Z2314,Z2314⟩,(R u112 (R u96 Z3310 96) 112),Z4983⟩⟩,⟨⟨⟨(R Z322 u5 5),(R Z5131 u27 27),(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1559 96),Z5842,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7524 u34 34) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3651⟩,⟨⟨Z676,Z5287,Z676,Z676⟩,⟨Z1924,Z6598,Z1924,Z1924⟩,⟨Z2946,(R (R Z7753 u34 34) u98 98),Z2946,Z2946⟩,Z3882⟩,⟨⟨Z1016,Z5424,Z1016,Z1016⟩,⟨(R Z2184 u98 98),(R (R Z6901 u70 70) u75 75),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R Z3156 u117 117),Z4887⟩,⟨⟨Z1325,Z5610,Z1325,Z1325⟩,⟨(R u48 Z2359 48),(R (R Z7217 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3385,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5059,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1413,(R Z5654 u27 27),Z1413,Z1413⟩,⟨(R u48 Z2406 48),(R (R Z7294 u75 75) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3449⟩,⟨⟨(R u1 Z423 1),Z5167,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1629 32),(R Z6175 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2776,(R (R Z7588 u34 34) u98 98),Z2776,Z2776⟩,Z3710⟩,⟨⟨(R (R (R Z771 u71 71) u75 75) u77 77),Z5331,(R (R (R Z771 u71 71) u75 75) u77 77),(R (R (R Z771 u71 71) u75 75) u77 77)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6746 u71 71),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z3028,(R Z7833 u116 116),Z3028,Z3028⟩,Z4768⟩,⟨⟨Z1134,Z5455,Z1134,Z1134⟩,⟨(R Z2240 u75 75),(R (R (R Z6997 u34 34) u70 70) u98 98),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3206,(R Z4940 u27 27)⟩⟩,⟨⟨⟨Z152,Z5079,Z152,Z152⟩,⟨(R u96 Z1458 96),(R Z5697 u27 27),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7357 u34 34) u75 75) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3505⟩,⟨⟨Z517,Z5206,Z517,Z517⟩,⟨(R u96 Z1658 96),Z6400,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2822,(R (R (R Z7693 u34 34) u89 89) u98 98),Z2822,Z2822⟩,Z3820⟩,⟨⟨(R u50 Z898 50),(R Z5354 u27 27),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u112 Z2067 112),(R (R (R Z6783 u34 34) u77 77) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052,Z4800⟩,⟨⟨(R u32 Z1206 32),Z5488,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z7097 u34 34) u71 71) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3252,Z4966⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5116,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1530 32),Z5745,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2481 112),(R (R (R Z7448 u34 34) u77 77) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3569⟩,⟨⟨Z617,Z5259,Z617,Z617⟩,⟨Z1843,(R (R (R Z6546 u34 34) u98 98) u116 116),Z1843,Z1843⟩,⟨(R Z2887 u116 116),(R (R Z7737 u34 34) u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3864⟩,⟨⟨Z971,Z5393,Z971,Z971⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6843 u34 34) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R Z3126 u53 53) u57 57),Z4829⟩,⟨⟨(R u96 Z1245 96),Z5543,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2327,(R (R Z7139 u71 71) u116 116),Z2327,Z2327⟩,Z3323,Z4989⟩⟩,⟨⟨⟨Z354,Z5138,Z354,Z354⟩,⟨(R u32 Z1574 32),Z5868,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2615 113),(R (R Z7529 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3660⟩,⟨⟨Z680,Z5303,Z680,Z680⟩,⟨(R Z1950 u34 34),Z6698,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2975,(R (R (R Z7757 u34 34) u98 98) u116 116),Z2975,Z2975⟩,Z3886⟩,⟨⟨Z1029,Z5433,Z1029,Z1029⟩,⟨Z2192,(R Z6908 u70 70),Z2192,Z2192⟩,Z3165,Z4907⟩,⟨⟨Z1347,Z5618,Z1347,Z1347⟩,⟨(R u48 Z2363 48),(R (R Z7242 u89 89) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3395,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5063,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1430 32),(R Z5665 u27 27),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2410 48),(R (R Z7302 u75 75) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3455⟩,⟨⟨Z469,Z5177,Z469,Z469⟩,⟨(R u32 Z1640 32),(R Z6202 u101 101),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7592 u34 34) u98 98),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3733⟩,⟨⟨Z777,Z5338,Z777,Z777⟩,⟨(R u48 Z2035 48),Z6751,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3032,Z7847,Z3032,Z3032⟩,Z4775⟩,⟨⟨Z1167,Z5460,Z1167,Z1167⟩,⟨(R u48 Z2248 48),(R (R (R Z7010 u70 70) u101 101) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3222,Z4945⟩⟩,⟨⟨⟨Z161,Z5089,Z161,Z161⟩,⟨Z1478,Z5718,Z1478,Z1478⟩,⟨(R u48 Z2463 48),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3528⟩,⟨⟨(R Z536 u27 27),Z5217,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6446,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2833,(R Z7704 u89 89),Z2833,Z2833⟩,Z3826⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5368,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u112 Z2074 112),(R Z6798 u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3078,Z4804⟩,⟨⟨(R u32 Z1215 32),Z5503,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7122 u71 71) u89 89) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3262,Z4970⟩⟩,⟨⟨⟨Z263,Z5120,Z263,Z263⟩,⟨(R u32 Z1534 32),Z5781,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2487 112),(R Z7480 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3615⟩,⟨⟨Z631,Z5263,Z631,Z631⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z6552 u34 34) u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2892 u116 116),(R (R (R Z7743 u34 34) u98 98) u101 101),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3873⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5398,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z2158 u34 34),(R (R Z6847 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3134,(R Z4839 u27 27)⟩,⟨⟨(R (R (R Z1280 u17 17) u27 27) u57 57),(R Z5589 u27 27),(R (R (R Z1280 u17 17) u27 27) u57 57),(R (R (R Z1280 u17 17) u27 27) u57 57)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7162 u71 71) u116 116),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3328,(R Z4993 u27 27)⟩⟩,⟨⟨⟨Z378,Z5143,Z378,Z378⟩,⟨(R u32 Z1581 32),Z5973,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u50 Z2641 50),(R Z7542 u101 101),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3668⟩,⟨⟨Z697,Z5313,Z697,Z697⟩,⟨(R (R (R Z1975 u70 70) u98 98) u101 101),(R Z6722 u70 70),(R (R (R Z1975 u70 70) u98 98) u101 101),(R (R (R Z1975 u70 70) u98 98) u101 101)⟩,⟨Z2985,(R (R Z7761 u34 34) u98 98),Z2985,Z2985⟩,Z4738⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5437,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z2204,(R (R (R (R Z6922 u34 34) u70 70) u75 75) u98 98),Z2204,Z2204⟩,Z3181,Z4911⟩,⟨⟨Z1353,Z5624,Z1353,Z1353⟩,⟨(R u112 Z2377 112),(R (R (R Z7251 u34 34) u98 98) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3427,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5067,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1444 96),(R Z5673 u27 27),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3462⟩,⟨⟨Z474,Z5184,Z474,Z474⟩,⟨(R u96 Z1645 96),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2807,(R (R Z7596 u34 34) u98 98),Z2807,Z2807⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5343,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2045 48),Z6757,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3037,Z4786⟩,⟨⟨Z1181,Z5467,Z1181,Z1181⟩,⟨(R u48 Z2255 48),(R (R (R Z7053 u71 71) u75 75) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3233,Z4953⟩⟩,⟨⟨⟨Z184,Z5093,Z184,Z184⟩,⟨(R u85 Z1501 85),Z5732,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2472 112),(R (R (R Z7413 u34 34) u77 77) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3543⟩,⟨⟨Z581,Z5230,Z581,Z581⟩,⟨Z1799,(R (R Z6534 u34 34) u98 98),Z1799,Z1799⟩,⟨Z2840,(R Z7716 u89 89),Z2840,Z2840⟩,Z3832⟩,⟨⟨Z936,Z5376,Z936,Z936⟩,⟨Z2084,Z6805,Z2084,Z2084⟩,Z3101,Z4809⟩,⟨⟨(R u96 Z1229 96),Z5513,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2310,(R (R (R (R Z7129 u34 34) u71 71) u98 98) u101 101),Z2310,Z2310⟩,(R u48 (R u32 Z3284 32) 48),(R Z4979 u27 27)⟩⟩,⟨⟨⟨Z309,Z5126,Z309,Z309⟩,⟨(R u96 Z1548 96),Z5805,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7495 u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3619⟩,⟨⟨(R Z640 u5 5),Z5267,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6557 u34 34) u98 98),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2930 113),(R (R (R Z7748 u34 34) u98 98) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3878⟩,⟨⟨Z999,(R Z5419 u27 27),Z999,Z999⟩,⟨Z2168,(R Z6872 u116 116),Z2168,Z2168⟩,Z3147,Z4854⟩,⟨⟨Z1317,Z5602,Z1317,Z1317⟩,⟨(R u48 Z2349 48),(R (R Z7180 u75 75) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3339,(R Z5001 u27 27)⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5147,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u96 Z1601 96),(R (R (R Z6062 u34 34) u70 70) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2647,(R Z7553 u116 116),Z2647,Z2647⟩,Z3680⟩,⟨⟨Z736,Z5318,Z736,Z736⟩,⟨Z1990,(R Z6729 u70 70),Z1990,Z1990⟩,⟨(R Z2994 u114 114),(R (R Z7767 u34 34) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4744⟩,⟨⟨(R Z1117 u21 21),Z5442,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2210,(R Z6958 u70 70),Z2210,Z2210⟩,Z3191,Z4916⟩,⟨⟨Z1395,Z5636,Z1395,Z1395⟩,⟨(R u112 Z2387 112),(R (R Z7256 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3433,Z5041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z5050,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5646,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2403 48),(R Z7279 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3445⟩,⟨⟨(R u1 Z417 1),Z5160,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1608 96),(R Z6134 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2749,Z7565,Z2749,Z2749⟩,Z3704⟩,⟨⟨Z747,Z5327,Z747,Z747⟩,⟨Z2020,(R (R Z6740 u71 71) u101 101),Z2020,Z2020⟩,⟨Z3005,(R (R Z7803 u101 101) u116 116),Z3005,Z3005⟩,Z4757⟩,⟨⟨(R u85 Z1126 85),(R Z5449 u27 27),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2227,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2227,Z2227⟩,Z3202,Z4937⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5072,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1452 96),(R Z5687 u27 27),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2435 112),(R (R (R (R Z7354 u34 34) u75 75) u98 98) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3500⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5199,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1652 96),Z6373,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2819,(R (R (R Z7690 u34 34) u89 89) u98 98),Z2819,Z2819⟩,Z3762⟩,⟨⟨Z883,Z5351,Z883,Z883⟩,⟨(R u112 Z2061 112),(R (R (R Z6769 u34 34) u75 75) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3044,Z4793⟩,⟨⟨(R Z1199 u71 71),Z5474,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u112 Z2273 112),(R (R (R Z7085 u34 34) u71 71) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3249,Z4959⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5104,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1521 32),Z5741,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2478 112),(R (R (R (R Z7445 u34 34) u77 77) u98 98) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3561⟩,⟨⟨(R Z612 u75 75),(R Z5251 u27 27),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1818,(R (R Z6541 u34 34) u98 98),Z1818,Z1818⟩,⟨Z2866,(R Z7732 u89 89),Z2866,Z2866⟩,Z3861⟩,⟨⟨(R (R (R Z962 u17 17) u27 27) u51 51),Z5385,(R (R (R Z962 u17 17) u27 27) u51 51),(R (R (R Z962 u17 17) u27 27) u51 51)⟩,⟨(R Z2130 u97 97),(R (R (R Z6840 u34 34) u98 98) u101 101),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3109,Z4816⟩,⟨⟨(R u96 Z1241 96),(R Z5525 u27 27),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2315,(R (R (R Z7134 u34 34) u71 71) u98 98),Z2315,Z2315⟩,Z3319,Z4984⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z5133 u27 27),(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1560 96),Z5852,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2612 113),(R (R (R Z7525 u34 34) u98 98) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3654⟩,⟨⟨Z677,Z5293,Z677,Z677⟩,⟨Z1934,(R (R Z6606 u101 101) u116 116),Z1934,Z1934⟩,⟨Z2959,(R (R (R Z7754 u34 34) u98 98) u116 116),Z2959,Z2959⟩,Z3883⟩,⟨⟨Z1017,Z5430,Z1017,Z1017⟩,⟨Z2185,(R (R Z6902 u70 70) u77 77),Z2185,Z2185⟩,(R Z3157 u117 117),Z4904⟩,⟨⟨Z1327,Z5611,Z1327,Z1327⟩,⟨(R u48 Z2360 48),(R Z7219 u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3388,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1424 32),(R Z5656 u27 27),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7296 u75 75) u77 77) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3451⟩,⟨⟨(R u1 Z424 1),Z5172,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1631 32),(R Z6190 u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2780,(R (R (R Z7589 u34 34) u98 98) u101 101),Z2780,Z2780⟩,Z3715⟩,⟨⟨(R (R (R Z772 u71 71) u75 75) u77 77),Z5332,(R (R (R Z772 u71 71) u75 75) u77 77),(R (R (R Z772 u71 71) u75 75) u77 77)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6747 u71 71),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z3029,(R Z7837 u116 116),Z3029,Z3029⟩,Z4769⟩,⟨⟨Z1139,Z5457,Z1139,Z1139⟩,⟨Z2242,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2242,Z2242⟩,Z3207,Z4942⟩⟩,⟨⟨⟨Z158,Z5081,Z158,Z158⟩,⟨Z1466,(R Z5701 u27 27),Z1466,Z1466⟩,⟨(R u48 Z2457 48),(R (R (R Z7358 u34 34) u75 75) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3506⟩,⟨⟨Z519,Z5209,Z519,Z519⟩,⟨Z1765,(R (R Z6409 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2823,(R (R (R Z7694 u34 34) u89 89) u98 98),Z2823,Z2823⟩,Z3821⟩,⟨⟨(R u50 Z899 50),(R Z5356 u27 27),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u112 Z2070 112),(R Z6795 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3073,(R Z4801 u27 27)⟩,⟨⟨(R u32 Z1209 32),Z5493,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2280 112),(R (R Z7099 u71 71) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3253,(R Z4967 u27 27)⟩⟩,⟨⟨⟨Z258,Z5117,Z258,Z258⟩,⟨(R u32 Z1531 32),Z5746,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7450 u34 34) u77 77) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3596⟩,⟨⟨Z621,Z5260,Z621,Z621⟩,⟨(R Z1844 u34 34),(R (R (R Z6547 u34 34) u98 98) u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2888 u116 116),(R (R Z7738 u34 34) u98 98),(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z3868⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5395,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2136,(R (R Z6844 u34 34) u98 98),Z2136,Z2136⟩,(R (R Z3130 u53 53) u57 57),Z4831⟩,⟨⟨(R u96 Z1247 96),Z5544,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2342 u101 101),(R (R (R Z7146 u71 71) u101 101) u116 116),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3325,Z4990⟩⟩,⟨⟨⟨Z356,Z5139,Z356,Z356⟩,⟨(R u32 Z1575 32),(R Z5883 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2616 113),(R (R Z7530 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3663⟩,⟨⟨Z681,Z5304,Z681,Z681⟩,⟨(R (R (R Z1972 u70 70) u98 98) u101 101),(R (R Z6715 u70 70) u75 75),(R (R (R Z1972 u70 70) u98 98) u101 101),(R (R (R Z1972 u70 70) u98 98) u101 101)⟩,⟨Z2978,(R (R (R Z7758 u34 34) u98 98) u116 116),Z2978,Z2978⟩,Z4735⟩,⟨⟨(R Z1037 u116 116),Z5434,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2199,(R Z6910 u70 70),Z2199,Z2199⟩,Z3175,Z4908⟩,⟨⟨Z1348,Z5619,Z1348,Z1348⟩,⟨(R u48 Z2364 48),(R (R Z7248 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3397,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5064,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1431 32),(R Z5666 u27 27),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3456⟩,⟨⟨Z471,Z5181,Z471,Z471⟩,⟨(R u32 Z1642 32),Z6230,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7593 u34 34) u98 98),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3735⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5339,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2038 48),(R Z6753 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3033,Z4779⟩,⟨⟨(R Z1172 u21 21),Z5464,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2249 48),(R (R Z7023 u70 70) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3223,Z4946⟩⟩,⟨⟨⟨Z162,(R Z5090 u27 27),Z162,Z162⟩,⟨Z1482,Z5720,Z1482,Z1482⟩,⟨(R u48 Z2466 48),(R (R Z7387 u75 75) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3531⟩,⟨⟨(R Z538 u27 27),Z5224,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R (R Z6494 u34 34) u89 89) u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R Z2835 u117 117),(R (R Z7705 u89 89) u101 101),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3829⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5373,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2076 112),Z6802,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3081,Z4806⟩,⟨⟨(R u32 Z1218 32),(R Z5509 u27 27),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2287 112),(R (R Z7126 u71 71) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3274 32) 48),Z4971⟩⟩,⟨⟨⟨Z267,Z5121,Z267,Z267⟩,⟨(R u32 Z1535 32),Z5788,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2512 113),(R Z7487 u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩,⟨⟨Z634,Z5264,Z634,Z634⟩,⟨(R Z1869 u116 116),(R (R Z6553 u34 34) u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2921 113),(R (R (R Z7744 u34 34) u98 98) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3874⟩,⟨⟨Z989,Z5402,Z989,Z989⟩,⟨Z2159,Z6851,Z2159,Z2159⟩,Z3137,(R Z4840 u27 27)⟩,⟨⟨Z1307,(R Z5591 u27 27),Z1307,Z1307⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7173 u75 75) u77 77),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3333,(R Z4995 u27 27)⟩⟩,⟨⟨⟨Z379,Z5144,Z379,Z379⟩,⟨(R u32 Z1582 32),Z5977,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 Z2642 50),(R Z7543 u101 101),(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3670⟩,⟨⟨(R Z720 u77 77),Z5314,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z6724 u70 70),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2988,(R (R Z7762 u34 34) u98 98),Z2988,Z2988⟩,(R Z4739 u27 27)⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5438,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z2205,(R (R (R (R Z6936 u34 34) u70 70) u77 77) u98 98),Z2205,Z2205⟩,Z3182,Z4912⟩,⟨⟨(R Z1355 u89 89),Z5625,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2378 112),(R (R Z7252 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3428,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5068,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1445 96),(R Z5674 u27 27),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2431 112),(R (R Z7324 u75 75) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3463⟩,⟨⟨Z475,Z5185,Z475,Z475⟩,⟨(R u96 Z1646 96),Z6349,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7609 u101 101),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5344,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2047 48),(R Z6758 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3038,Z4789⟩,⟨⟨(R u85 Z1185 85),Z5468,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2259 48),(R (R (R (R Z7058 u34 34) u71 71) u75 75) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3234,(R Z4954 u27 27)⟩⟩,⟨⟨⟨Z185,Z5095,Z185,Z185⟩,⟨(R u85 Z1507 85),Z5733,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2473 112),(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3555⟩,⟨⟨Z588,(R Z5235 u27 27),Z588,Z588⟩,⟨Z1808,(R (R Z6535 u34 34) u98 98),Z1808,Z1808⟩,⟨Z2841,(R Z7717 u89 89),Z2841,Z2841⟩,Z3854⟩,⟨⟨(R (R Z957 u17 17) u27 27),Z5381,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z6808 u34 34) u98 98),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R Z3103 u116 116),Z4810⟩,⟨⟨(R u96 Z1232 96),Z5514,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2311,(R (R (R Z7130 u34 34) u71 71) u98 98),Z2311,Z2311⟩,(R u112 (R u96 Z3300 96) 112),Z4980⟩⟩,⟨⟨⟨Z310,(R Z5127 u27 27),Z310,Z310⟩,⟨(R u96 Z1549 96),Z5809,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R (R Z7512 u34 34) u89 89) u98 98),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3620⟩,⟨⟨(R Z643 u5 5),Z5269,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6558 u34 34) u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2933 113),(R (R Z7749 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3879⟩,⟨⟨Z1005,Z5421,Z1005,Z1005⟩,⟨Z2169,Z6876,Z2169,Z2169⟩,(R Z3152 u117 117),Z4860⟩,⟨⟨Z1321,Z5603,Z1321,Z1321⟩,⟨(R u48 Z2350 48),(R (R Z7191 u77 77) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3352,Z5003⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5150,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1602 96),(R (R (R Z6063 u34 34) u70 70) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2734,(R Z7555 u116 116),Z2734,Z2734⟩,Z3684⟩,⟨⟨Z737,Z5319,Z737,Z737⟩,⟨Z1993,(R (R Z6732 u71 71) u75 75),Z1993,Z1993⟩,⟨(R Z2996 u114 114),(R (R Z7770 u101 101) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4745⟩,⟨⟨(R Z1119 u21 21),(R Z5444 u27 27),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2214,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2214,Z2214⟩,Z3192,Z4919⟩,⟨⟨Z1404,Z5637,Z1404,Z1404⟩,⟨(R u112 Z2388 112),(R Z7259 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3434,Z5042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19712 ok19712)
