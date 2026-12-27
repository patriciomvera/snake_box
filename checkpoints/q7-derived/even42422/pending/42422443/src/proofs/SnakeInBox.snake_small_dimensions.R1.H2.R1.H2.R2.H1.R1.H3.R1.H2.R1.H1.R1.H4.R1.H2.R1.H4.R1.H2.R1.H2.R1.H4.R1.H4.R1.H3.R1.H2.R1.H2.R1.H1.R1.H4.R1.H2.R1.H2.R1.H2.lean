import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s23372 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107214597963828) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 136347495596084) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843409) (lf 7748461248061741924360) (lf 1843409) (lf 1843409)) (node (lf 17249018073) (lf 9002947965552190685254) (lf 17249018073) (lf 17249018073))) (node (node (lf 11476770955) (lf 1008923977362178134) (lf 11476770955) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 1135026961187029076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769417) (lf 7231871355800711905300) (lf 66526963769417) (lf 66526963769417)) (lf 17248952513)) (node (node (lf 14563860617) (lf 7896026211044618059816) (lf 14563860617) (lf 14563860617)) (node (lf 68723839311917) (lf 846766896274964516) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 8117414159328276348964) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 1400995) (lf 9297996777246626889772) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 122608700719172) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 7674692312553558081592) (lf 7584211023) (lf 7584211023)) (lf 3449251))) (node (node (node (lf 1089541) (lf 107214598111286) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 981884780365381686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089990970954113218) (lf 7969930263337716285448) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329366109) (lf 9002983996548232970314) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1155205) (lf 7084306414808068325404) (lf 1155205) (lf 1155205)) (node (lf 66524816023607) (lf 1004384089891045384) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 7969876226739257507860) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 6107389979) (lf 1008898681950765096) (lf 6107389979) (lf 6107389979)) (node (lf 864795044787617948) (lf 1004417077253636134) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315693605) (lf 9002920925262728740900) (lf 7315693605) (lf 7315693605)) (lf 3457353)) (node (node (lf 1368103) (lf 1135001672419442732) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 1004421478118785104) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7852679251) (lf 7969930289725995352120) (lf 7852679251) (lf 7852679251)) (lf 138551552344099))) (node (node (node (lf 13221601413) (lf 927848738507571264) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1008911876090396736) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 7969732107153134878732) (lf 64327672078421) (lf 64327672078421)) (lf 1007727)) (node (node (lf 5570207763) (lf 85767544537116) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 1004396184787566604) (lf 16711688377) (lf 16711688377)) (node (lf 16980386013) (lf 8117540251321749930004) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 8265123222106065813544) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441906360) (lf 1004410480989077554) (lf 140750441906360) (lf 140750441906360)) (node (lf 2023655) (lf 7969876236634862157862) (lf 2023655) (lf 2023655)) (lf 3408215)) (node (node (lf 3825541157) (lf 9298140892434703007788) (lf 3825541157) (lf 3825541157)) (node (lf 14832771269) (lf 134155384815724) (lf 14832771269) (lf 14832771269)) (node (lf 112434676543674628493180980) (lf 7969930291925018607676) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1116999920441557020))) (node (node (node (lf 40134925950981) (lf 113262784577614) (lf 40134925950981) (lf 40134925950981)) (node (lf 64324987412517) (lf 1080981565829988424) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 882782500026875916) (lf 119311441748167) (lf 119311441748167)) (lf 8658067553)) (node (node (lf 10182981059645553156100) (lf 774711499716657192) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126003273486385306) (lf 1004403881905946644) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 106389051217826615441096736) (lf 7305712384087305895972) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3195187)) (node (node (lf 221207) (lf 1080958476085526572) (lf 221207) (lf 221207)) (node (lf 11953868501719538221060) (lf 1004423675531460664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136355549839528) (lf 891806191956049962) (lf 136355549839528) (lf 136355549839528)) (lf 3162467)) (node (node (lf 10994736873683535806474) (lf 1135012667535654964) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297862) (lf 7969732104954111623176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 9002920942854914785348) (lf 16712130743) (lf 16712130743)) (lf 1135014319756378152)))) (node (node (node (node (lf 155659) (lf 113262784528436) (lf 155659) (lf 155659)) (node (lf 7315234853) (lf 1008926169741606964) (lf 7315234853) (lf 7315234853)) (node (lf 50033618231379) (lf 8117414143935113560072) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 8117540278809540624454) (lf 2056315) (lf 2056315))) (node (node (lf 13624500363) (lf 1008926174237950042) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 1135043453861691476) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007638) (lf 7305712375291212873748) (lf 136354476007638) (lf 136354476007638)) (lf 3195139)) (node (node (lf 14564139157) (lf 8855274917277769089064) (lf 14564139157) (lf 14564139157)) (node (lf 68723570810909) (lf 1004413778584485924) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 7674728330355460833316) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 29139809902597) (lf 7896071249239915102252) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453701) (lf 1004418178912763974) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974511) (lf 7305793459875714990136) (lf 1974511) (lf 1974511)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1080971125167358006) (lf 4630585349) (lf 4630585349)) (node (lf 103365704188044) (lf 981886979388637242) (lf 103365704188044) (lf 103365704188044)) (node (lf 8929206034056095482002) (lf 8117540244724680163336) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 8117540284307098763344) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537246853) (lf 8855193845887406506012) (lf 10537246853) (lf 10537246853)) (node (lf 66524279119913) (lf 1004403881100640264) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 7748524305053594992660) (lf 68725718605909) (lf 68725718605909)) (lf 3277077)) (node (node (lf 14698127515) (lf 7896134297435675148328) (lf 14698127515) (lf 14698127515)) (node (lf 1135011022429847708) (lf 122606687453222) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 2007269) (lf 7969939285930133831716) (lf 2007269) (lf 2007269)) (lf 3342667)) (node (node (lf 88859811120682653817520134) (lf 963864884029325356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519692063694914) (lf 1004421478253002834) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 8117540271112959230008) (lf 16846332147) (lf 16846332147)) (lf 878304192388087836))) (node (node (node (lf 1105927) (lf 1008913531800387648) (lf 1105927) (lf 1105927)) (node (lf 837769598262853778) (lf 8265123235300205346880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610133) (lf 747674511205515276) (lf 64327403610133) (lf 64327403610133)) (lf 2105583)) (node (node (lf 12013707411) (lf 963856087936303132) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1004410478438940684) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 6936723459416915230756) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227943)) (node (node (lf 103914386186381) (lf 9150593959243499175976) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 1004418177570586674) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7969885243834116915238) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 10920724715757726105608) (lf 9150666019036560490540) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 120960239354052) (lf 630578721870413832) (lf 120960239354052) (lf 120960239354052)) (node (lf 1135043461982863588) (lf 972880880853516348) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107213658423336))) (node (node (node (lf 9740205152082650513412) (lf 1080977173353726030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325524332597) (lf 1135039055815114824) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061472918) (lf 7969939272735994298380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034753)) (node (node (lf 1237139) (lf 8043555127638289121320) (lf 1237139) (lf 1237139)) (node (lf 35738222026797) (lf 1004413777510744084) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890961617) (lf 7231952429390097743908) (lf 123709890961617) (lf 123709890961617)) (lf 3424565)) (node (node (lf 1826971) (lf 819749695013699628) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 1004411581171810364) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960523) (lf 9002983978956046925866) (lf 7449960523) (lf 7449960523)) (lf 3244397)) (node (node (lf 102815948431499) (lf 119852807815220) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071978770998051014) (lf 8117315064743311228936) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515448) (lf 8117513256112264724548) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878307491996762156)))) (node (node (node (node (lf 1597573) (lf 123158389325876) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 1135030259721961524) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033483997203) (lf 8117450172732132589576) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980599003) (lf 9003002008747719229510) (lf 16980599003) (lf 16980599003))) (node (node (lf 1206988891270258698) (lf 1135026965952036954) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1107986675685277846) (lf 8855446079352376918102) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357961242) (lf 7748461254658811691028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326211)) (node (node (lf 118759605059732) (lf 7896071247040891846696) (lf 118759605059732) (lf 118759605059732)) (node (lf 139101174472891) (lf 122606553235492) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 9002893903664964468772) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 9150449846254446313516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 1099000917913403462) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 9002893914660080746552) (lf 1974385) (lf 1974385)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 927848738104918074) (lf 4630683653) (lf 4630683653)) (node (lf 1949866) (lf 105558754000960) (lf 1949866) (lf 1949866)) (node (lf 48933972369429) (lf 9003001974662858768392) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153060609606975708) (lf 9002984000946279481426) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14026907785) (lf 774704902646890524) (lf 14026907785) (lf 14026907785)) (node (lf 106115288719529) (lf 1004418174752014344) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767837) (lf 7969903248337021779988) (lf 53332555767837) (lf 53332555767837)) (lf 3391773)) (node (node (lf 14698111115) (lf 981877083783987240) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1004406082405629994) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 9002983975657512042532) (lf 16443547813) (lf 16443547813)) (lf 3490127)) (node (node (lf 8486322021408760414342) (lf 1116987273641623596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 1099000918718709842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 7969876248729490063420) (lf 2007157) (lf 2007157)) (lf 89620667334684))) (node (node (node (lf 11208302727) (lf 113262784528456) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286643) (lf 9298239982621621616704) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 7969822179145682452492) (lf 64327135043605) (lf 64327135043605)) (lf 2056415)) (node (node (lf 12013756563) (lf 8265123215508996046876) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1004421473555382284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 6936741473815424745508) (lf 778327) (lf 778327)) (lf 3162411)) (node (node (lf 121508719730837) (lf 837764092583641132) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 1099000916571226162) (lf 1614019) (lf 1614019)) (node (lf 16712081639) (lf 9002956955159259398182) (lf 16712081639) (lf 16712081639)) (lf 3318163)) (node (node (lf 12416524455) (lf 1116992771199516724) (lf 12416524455) (lf 12416524455)) (node (lf 120959836651660) (lf 9002677715489687502856) (lf 120959836651660) (lf 120959836651660)) (node (lf 138554908754148) (lf 7748524331441874059332) (lf 138554908754148) (lf 138554908754148)) (lf 107213658587176))) (node (node (node (lf 1122437) (lf 119857706909780) (lf 1122437) (lf 1122437)) (node (lf 33538661720085) (lf 8265105228598277226574) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106603593) (lf 9002983962463372509196) (lf 48934106603593) (lf 48934106603593)) (lf 17249050873)) (node (node (lf 12282159251) (lf 9297933724652820332584) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 1004423673115541524) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 828752498637864996) (lf 843877) (lf 843877)) (lf 3277113)) (node (node (lf 6509830173) (lf 8043600165833586163756) (lf 6509830173) (lf 6509830173)) (node (lf 43435608825863) (lf 122608163848252) (lf 43435608825863) (lf 43435608825863)) (node (lf 15772246187) (lf 7969876243231931924530) (lf 15772246187) (lf 15772246187)) (lf 3441009)) (node (node (lf 15771984011) (lf 138546787188788) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192783) (lf 765686710691774472) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710125068344) (lf 972885278900027460) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 981891932693938220)))) (node (node (node (node (lf 1204363) (lf 136347495456820) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 864791188845625398) (lf 103915460059301) (lf 103915460059301)) (node (lf 102158438002440724053245970) (lf 7969885227341442498568) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727732084845) (lf 7969939306820854759498) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11610988683) (lf 1117024662070427760) (lf 11610988683) (lf 11610988683)) (node (lf 35737953558581) (lf 9298239996915272777818) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 846758101054357524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227913)) (node (node (lf 1946378259) (lf 9298023796645367906344) (lf 1946378259) (lf 1946378259)) (node (lf 106115557073053) (lf 1004406082137194534) (lf 106115557073053) (lf 106115557073053)) (node (lf 8929278100447367282850) (lf 7969885242734605287460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293511)) (node (node (lf 1026915284316102818) (lf 981879282807144492) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 48933166948361) (lf 122609103372362) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194321) (lf 9002902921859335503928) (lf 16175194321) (lf 16175194321)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1008913531397734458) (lf 11074084997) (lf 11074084997)) (node (lf 7583834157) (lf 927847081992372288) (lf 7583834157) (lf 7583834157)) (node (lf 64327135158341) (lf 6272631652368769122316) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609204125884) (lf 9003002018643323879512) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1704072) (lf 8855211860285916020764) (lf 1704072) (lf 1704072)) (node (lf 136901614297257) (lf 1099000913752653832) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218715) (lf 7969939277134040809492) (lf 139103322218715) (lf 139103322218715)) (lf 3178789)) (node (node (lf 33537050976269) (lf 8043744278822639026216) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543137) (lf 1004423674591936554) (lf 4362543137) (lf 4362543137)) (node (lf 7986798663) (lf 846767996659007526) (lf 7986798663) (lf 7986798663)) (lf 3277139)) (node (node (lf 22542605918217) (lf 8855401020266358947884) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027415693) (lf 1099000919121363032) (lf 14027415693) (lf 14027415693)) (node (lf 66528305913909) (lf 891816087560699964) (lf 66528305913909) (lf 66528305913909)) (lf 981891931620196380))) (node (node (node (lf 13356032135) (lf 123158389325896) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834789) (lf 123151745450056) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 7674692288364302270476) (lf 65426781003847) (lf 65426781003847)) (lf 1153058960071049438)) (node (node (lf 46732801187861) (lf 774711498374479912) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393259) (lf 1004392886789505044) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 7969759141945038684196) (lf 1827031) (lf 1827031)) (lf 3326251)) (node (node (lf 990895282651873420) (lf 94563637559340) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 1004413779926663224) (lf 1613893) (lf 1613893)) (node (lf 1117024664420122792) (lf 846770195682263082) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3473761)) (node (node (lf 11342749833) (lf 105558753935412) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556295) (lf 6936714436824497684488) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 9002902928456405270596) (lf 8121147447) (lf 8121147447)) (lf 963877533915988008))) (node (node (node (lf 2885787659) (lf 131954482479188) (lf 2885787659) (lf 2885787659)) (node (lf 93089501971846011145191444) (lf 1117010363385823316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526426882121) (lf 7748371182666264117268) (lf 66526426882121) (lf 66526426882121)) (lf 17249018097)) (node (node (lf 14429905047) (lf 963862685005807656) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977645) (lf 1004396186398179364) (lf 35738221977645) (lf 35738221977645)) (node (lf 942183) (lf 7453331372673524531236) (lf 942183) (lf 942183)) (lf 3506491)) (node (node (lf 352291) (lf 9297978762848117375020) (lf 352291) (lf 352291)) (node (lf 47834057990151) (lf 1004417079266902084) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 7969903264829696196658) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3309941)) (node (node (lf 4094009387) (lf 117653516222516) (lf 4094009387) (lf 4094009387)) (node (lf 1712335) (lf 9002812823478508863496) (lf 1712335) (lf 1712335)) (node (lf 17249018101) (lf 7969903275824812474438) (lf 17249018101) (lf 17249018101)) (lf 1080971124496269356))))) (node (node (node (node (node (lf 155653) (lf 107215269134388) (lf 155653) (lf 155653)) (node (lf 59926403964941) (lf 138546787287092) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974481) (lf 7969822176946659196936) (lf 1974481) (lf 1974481)) (node (lf 17249018041) (lf 7969939304621831503942) (lf 17249018041) (lf 17249018041))) (node (node (lf 13624254603) (lf 1080981571400237142) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1080987063388209236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 7748380189865518874644) (lf 15101272279) (lf 15101272279)) (lf 17248821441)) (node (node (lf 14564139159) (lf 8264961092519480180776) (lf 14564139159) (lf 14564139159)) (node (lf 68723839311901) (lf 1004406082002976804) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 846766897147379748) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 1466531) (lf 864785691287486508) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 1099000917779185732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 7969840217733447778360) (lf 7449927759) (lf 7449927759)) (lf 3506553))) (node (node (node (lf 872488965) (lf 927848737836482614) (lf 872488965) (lf 872488965)) (node (lf 103365704237220) (lf 1008906378532257846) (lf 103365704237220) (lf 103365704237220)) (node (lf 981902380672499858) (lf 7969939270536971042824) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329366077) (lf 9003002010946742485066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11611119757) (lf 756690504942682140) (lf 11611119757) (lf 11611119757)) (node (lf 66524279136297) (lf 1004392885984198664) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 8117450179329202356244) (lf 53332555817045) (lf 53332555817045)) (lf 3244301)) (node (node (lf 10537361555) (lf 1080956277062434856) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730668) (lf 1004418176765280294) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564549) (lf 7969930278730879074340) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 10846928731713944436742) (lf 8043708252224643252268) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 1004423677142073424) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 9002947957855609290808) (lf 7852679219) (lf 7852679219)) (lf 878296495806578716))) (node (node (node (lf 11074183301) (lf 107215269298240) (lf 11074183301) (lf 11074183301)) (node (lf 32439284441139) (lf 1080969471202066496) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 738667311950757900) (lf 51133264076821) (lf 51133264076821)) (lf 115457138689183988937637950)) (node (node (lf 5570453523) (lf 1116978477548339228) (lf 5570453523) (lf 5570453523)) (node (lf 16711622825) (lf 1004400582834143244) (lf 16711622825) (lf 16711622825)) (node (lf 15101304989) (lf 972858890620960788) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 85837127663781805736230924) (lf 8855419032465845207080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17181450428) (lf 1004411580500721714) (lf 17181450428) (lf 17181450428)) (node (lf 1892551) (lf 8117450189224807006246) (lf 1892551) (lf 1892551)) (lf 3424599)) (node (node (lf 2751766537) (lf 8855446056262632734764) (lf 2751766537) (lf 2751766537)) (node (lf 14027366541) (lf 6936606350433440595976) (lf 14027366541) (lf 14027366541)) (node (lf 112434676557187076642734132) (lf 936852083834486844) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 1135014318951071772))) (node (node (node (lf 1188972292462395396) (lf 963883583041880142) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64324987412501) (lf 1117010363385823304) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 7969885229540465754124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067521)) (node (node (lf 85771907383428) (lf 7600833269868454576168) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126002723126591642) (lf 1004406080929234964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106390194929471084095537184) (lf 7969795170742057713700) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3227955)) (node (node (lf 221199) (lf 1116987273641361452) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 122607895412792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 936842188229836842) (lf 1925227) (lf 1925227)) (lf 3309923)) (node (node (lf 90068884532266470469812234) (lf 113254932742196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999913480378728646) (lf 738665112927502344) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16577650871) (lf 7969930296323065118788) (lf 16577650871) (lf 16577650871)) (lf 107213926858796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086916660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094009357) (lf 1117012562409111604) (lf 4094009357) (lf 4094009357)) (node (lf 63227757764691) (lf 846751503984590856) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389615707) (lf 972886378411655238) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 1008926176385433690) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 8265123247394833252438) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 7969795161945964691476) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 14564139145) (lf 864783492264230952) (lf 14564139145) (lf 14564139145)) (node (lf 68723570745373) (lf 1004418176631062564) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 7748515306650433257508) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 29140078338053) (lf 8043645201829859950636) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964805) (lf 1004421477447696454) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958123) (lf 7674728341350577111096) (lf 1958123) (lf 1958123)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 1135014320695902262) (lf 2483134469) (lf 2483134469)) (node (lf 16040419495) (lf 1008908577555513402) (lf 16040419495) (lf 16040419495)) (node (lf 51133264076883) (lf 972852293551194120) (lf 51133264076883) (lf 51133264076883)) (node (lf 114852675792889672121417788) (lf 972891875969794128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11611119757) (lf 774704901304713244) (lf 11611119757) (lf 11611119757)) (node (lf 66524816023593) (lf 1004406080123928584) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 7969885233938512265236) (lf 51133398294557) (lf 51133398294557)) (lf 3293461)) (node (node (lf 12550627475) (lf 8043708250025619996712) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898615964) (lf 1099000915765919782) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1876165) (lf 9002956954059747770404) (lf 1876165) (lf 1876165)) (lf 3359055)) (node (node (lf 12282306727) (lf 981879282807242796) (lf 12282306727) (lf 12282306727)) (node (lf 12175256455500754599946) (lf 1004423677276291154) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 972878681830260792) (lf 16443662547) (lf 16443662547)) (lf 878307490923020316))) (node (node (node (lf 2617319431) (lf 1080971125838446656) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 9298140903429819285568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 7231889365801174908940) (lf 64327672045637) (lf 64327672045637)) (lf 2105567)) (node (node (lf 14161191059) (lf 981870486714220572) (lf 14161191059) (lf 14161191059)) (node (lf 94902964506261946789871642) (lf 1004411577950584844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 7969741127546529169444) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 121506572230797) (lf 9298167911833444024360) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1004421476105519154) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 891803992932794406) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 101716168335525) (lf 9298239971626505338924) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280788394124) (lf 6051198663690790535176) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1135043461982863588) (lf 9002983988851651575868) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878301994170105896))) (node (node (node (lf 1188989886728839172) (lf 1117005970372755534) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 31339638464533) (lf 963883575726997582) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 9002956940865608237068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657969249)) (node (node (lf 1237127) (lf 8264916056523206393896) (lf 1237127) (lf 1237127)) (node (lf 35738222026781) (lf 1004417076045676564) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942040) (lf 7305739405685070168100) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506485)) (node (node (lf 1826967) (lf 7600878308063751618604) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1004413780195098684) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 1098971775352274986) (lf 8255266891) (lf 8255266891)) (lf 3309933)) (node (node (lf 129205167038635) (lf 123151745351732) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 747672312182259720) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 945863681135755332) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 94568939323436)))) (node (node (node (node (lf 1138823) (lf 131954482479156) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 1117024657037197364) (lf 59927477723173) (lf 59927477723173)) (node (lf 63227623530515) (lf 882780301003620360) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980598971) (lf 1098987168515063878) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887652997285959254020) (lf 1080987068958376032) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107986675685179542) (lf 9298167937122211463254) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104576584825608357357895706) (lf 7969822183543728963604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3350935)) (node (node (lf 118759605059720) (lf 8043645199630836695080) (lf 118759605059720) (lf 118759605059720)) (node (lf 103916399599773) (lf 1099000915631702052) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925315) (lf 7453376408669798318116) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 9298023798844391161900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 1004418179181199434) (lf 48933166964745) (lf 48933166964745)) (node (lf 8657969261) (lf 7674737348549831868472) (lf 8657969261) (lf 8657969261)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 107214866645050) (lf 4630814725) (lf 4630814725)) (node (lf 1949862) (lf 1080969471201968192) (lf 1949862) (lf 1949862)) (node (lf 51132995625029) (lf 1098953083654602760) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606975676) (lf 9003002015344788996178) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1147016) (lf 7600833263271384809500) (lf 1147016) (lf 1147016)) (node (lf 12953526455) (lf 1004421473286946824) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 9002920916466635718676) (lf 68725987057693) (lf 68725987057693)) (lf 3440925)) (node (node (lf 14698373275) (lf 1008898681950863400) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 1004411579963850794) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 9003001990056021557284) (lf 15369543845) (lf 15369543845)) (lf 3211601)) (node (node (lf 1384489) (lf 1135001672419541036) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 1004423677678944344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 882808888305942588) (lf 68727597867093) (lf 68727597867093)) (lf 107212853379100))) (node (node (node (lf 13355786375) (lf 13086916680) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 963883575726948424) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 828739304498331660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023663)) (node (node (lf 14161240211) (lf 9298140883638609985564) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 1004423672578670604) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 7231889378995314442276) (lf 778319) (lf 778319)) (lf 3195179)) (node (node (lf 121508719730829) (lf 864785690750517292) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 1004406083345154104) (lf 1630403) (lf 1630403)) (node (lf 16711983273) (lf 972868786225610790) (lf 16711983273) (lf 16711983273)) (lf 3375457)) (node (node (lf 11342766217) (lf 1116994970222805044) (lf 11342766217) (lf 11342766217)) (node (lf 120960239304844) (lf 6272631650169745866760) (lf 120960239304844) (lf 120960239304844)) (node (lf 138555110105316) (lf 7969885260326791331908) (lf 138555110105316) (lf 138555110105316)) (lf 927848736896958504))) (node (node (node (lf 11342520453) (lf 119859854393428) (lf 11342520453) (lf 11342520453)) (node (lf 64325524299813) (lf 8855401038958056620110) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426882133) (lf 6936714443421567451156) (lf 66526426882133) (lf 66526426882133)) (lf 17249050865)) (node (node (lf 14429642899) (lf 92363808997416) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 122605479493652) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 9002839860469435924516) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 6510092321) (lf 8264961094718503436332) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 1099000917242314812) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792478765) (lf 9002893911361545863218) (lf 68726792478765) (lf 68726792478765)) (lf 3457393)) (node (node (lf 8633913990596238000266) (lf 963883575726948404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 7231925392399170682888) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130805) (lf 9002983993249698086980) (lf 16712130805) (lf 16712130805)) (lf 1008900885470511148)))) (node (node (node (node (lf 1597579) (lf 136352529055796) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 864791189650931766) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438020455122562727954) (lf 891787500258377736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727732084797) (lf 8117513259410799607882) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1155211) (lf 1135039060579942512) (lf 1155211) (lf 1155211)) (node (lf 31339772813353) (lf 9298240000213807661152) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 9002857866071852417044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449)) (node (node (lf 1946378251) (lf 927833887450136616) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472877) (lf 1004410480183771174) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 891802893421166628) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 8412490009117514285188) (lf 1008900880974020652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 1099000918181838922) (lf 48933703852041) (lf 48933703852041)) (node (lf 140753663541456) (lf 7969903268128231079992) (lf 140753663541456) (lf 140753663541456)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 1116999922454822970) (lf 13221568645) (lf 13221568645)) (node (lf 7583834153) (lf 8855365002464456196160) (lf 7583834153) (lf 7583834153)) (node (lf 46734814781461) (lf 6936714439023520940044) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056891) (lf 1098997064119713880) (lf 1056891) (lf 1056891))) (node (node (lf 13959790728) (lf 9297933718055750565916) (lf 13959790728) (lf 13959790728)) (node (lf 16711622839) (lf 1004384090159480844) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 8117513229723985657876) (lf 16980353243) (lf 16980353243)) (lf 3195173)) (node (node (lf 85837127537679366701088780) (lf 8265105207707556298792) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8657575993) (lf 1099000916034355242) (lf 8657575993) (lf 8657575993)) (node (lf 7986798631) (lf 7305793449980110340134) (lf 7986798631) (lf 7986798631)) (lf 3342675)) (node (node (lf 3825541159) (lf 9298122878036193493036) (lf 3825541159) (lf 3825541159)) (node (lf 14832722117) (lf 122610311331932) (lf 14832722117) (lf 14832722117)) (node (lf 68727329169461) (lf 7969903270327254335548) (lf 68727329169461) (lf 68727329169461)) (lf 1008895937198424092))) (node (node (node (lf 891803995751907463) (lf 131954482479176) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 33538661834773) (lf 131948912214088) (lf 33538661834773) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 7969840193544191967244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2105473)) (node (node (lf 10182981059645553156114) (lf 6715389554328785485864) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 102816351084699) (lf 1004393986301149204) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 765702103854563364) (lf 1827023) (lf 1827023)) (lf 3211569)) (node (node (lf 270363) (lf 963864884029063212) (lf 270363) (lf 270363)) (node (lf 46734143692805) (lf 1004417078461595704) (lf 46734143692805) (lf 46734143692805)) (node (lf 131956832239784) (lf 7969876238833885413418) (lf 131956832239784) (lf 131956832239784)) (lf 3490145)) (node (node (lf 12416524425) (lf 963875879145439284) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929465358) (lf 7231862342004387381256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896951) (lf 7969903274725300846660) (lf 7986896951) (lf 7986896951)) (lf 1008913530189774888))) (node (node (node (lf 5033271307) (lf 136352529055828) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593337364) (lf 1135024762163740756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 7969732111551181389844) (lf 53332287332425) (lf 53332287332425)) (lf 17249018081)) (node (node (lf 10134659209) (lf 1116985074618105896) (lf 10134659209) (lf 10134659209)) (node (lf 35738221977629) (lf 1004400584444756004) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 7674692301558441803812) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 417827) (lf 7084387488397454164012) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 1004418178778546244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590572) (lf 7969939293626715226162) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3252619)) (node (node (lf 3020251149) (lf 119852807913524) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353743) (lf 7231952413996934955016) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114393) (lf 9002920943954426413126) (lf 16712114393) (lf 16712114393)) (lf 1116987276527599660))))) (node (node (node (node (node (lf 90119) (lf 4832264227) (lf 90119) (lf 90119)) (node (lf 4094009381) (lf 1008923970718318644) (lf 4094009381) (lf 4094009381)) (node (lf 16175079633) (lf 9002839845076273135624) (lf 16175079633) (lf 16175079633)) (node (lf 16711884985) (lf 8117513257211776352326) (lf 16711884985) (lf 16711884985))) (node (node (lf 11476885643) (lf 1117010368419266646) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 1117015860944044116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 9002758786880050085908) (lf 16711885015) (lf 16711885015)) (lf 3162371)) (node (node (lf 12416360585) (lf 7896044225443127574568) (lf 12416360585) (lf 12416360585)) (node (lf 33538661785629) (lf 1004410480049553444) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 9002857874867945439268) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 1351717) (lf 7600923344060025405484) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1004413780866187334) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 846777892263657528) (lf 16175194343) (lf 16175194343)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 107214598209590) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 1135007169977679926) (lf 95119165653132) (lf 95119165653132)) (node (lf 1089988771729391762) (lf 8117513223126915891208) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329235005) (lf 7969939310119389642832) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286285) (lf 7895963154052764991516) (lf 1286285) (lf 1286285)) (node (lf 35737953542185) (lf 1004393985495842824) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057755) (lf 882786898073387028) (lf 68725987057755) (lf 68725987057755)) (lf 3293453)) (node (node (lf 10537361547) (lf 1116985074618269736) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 1004421475300212774) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 936838889694953508) (lf 7852564517) (lf 7852564517)) (lf 3244363)) (node (node (lf 10847144912192706764834) (lf 8265069181109560524844) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 58829979639883) (lf 1098992666072973375) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 7969939296925250109496) (lf 7718199347) (lf 7718199347)) (lf 107212853116956))) (node (node (node (lf 13221666949) (lf 963877535526600768) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 1135012667535818816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 9002749775282748817420) (lf 64327403610181) (lf 64327403610181)) (lf 2105595)) (node (node (lf 10134659219) (lf 8855274910680699322396) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780456) (lf 1004403881369075724) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103322218653) (lf 9002983966861419020308) (lf 139103322218653) (lf 139103322218653)) (lf 3162407)) (node (node (lf 86322065875085) (lf 9298140890235679752232) (lf 86322065875085) (lf 86322065875085)) (node (lf 17181450424) (lf 1004413779524010034) (lf 17181450424) (lf 17181450424)) (node (lf 1892519) (lf 882796793678037030) (lf 1892519) (lf 1892519)) (lf 3473751)) (node (node (lf 31338833158153) (lf 9150593961442522431532) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832771213) (lf 7231754255613330292744) (lf 14832771213) (lf 14832771213)) (node (lf 139104933028083) (lf 945859283089244220) (lf 139104933028083) (lf 139104933028083)) (lf 774711505823563816))) (node (node (node (lf 1188989884648439812) (lf 981897981551394894) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33538930286629) (lf 1117015860944044104) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 891789699281633292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658034801)) (node (node (lf 1237015) (lf 774711500521963560) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1004410478975811604) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 801730900873592868) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277107)) (node (node (lf 188431) (lf 1135001672419278892) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 1099000916973879352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742795) (lf 8117540263416377835562) (lf 7315742795) (lf 7315742795)) (lf 3342691)) (node (node (lf 12550774955) (lf 5637734452) (lf 12550774955) (lf 12550774955)) (node (lf 1071978771065200842) (lf 9002749773083725561864) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2039929) (lf 9002947964452679057476) (lf 2039929) (lf 2039929)) (lf 878301994438541356)))) (node (node (node (node (lf 1106053) (lf 117660831105076) (lf 1106053) (lf 1106053)) (node (lf 7315365933) (lf 1135026961187029044) (lf 7315365933) (lf 7315365933)) (node (lf 47834460741651) (lf 9002857859474782650376) (lf 47834460741651) (lf 47834460741651)) (node (lf 8389615675) (lf 9002983994349209714758) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206980094170578948) (lf 1080983770423492698) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 100617327796375) (lf 9150566962934502342742) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 7231952420594004721684) (lf 51133398278219) (lf 51133398278219)) (lf 3285391)) (node (node (lf 101165137297544) (lf 7600923341861002149928) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115557187757) (lf 1004421475165995044) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892547) (lf 7969876235535350530084) (lf 1892547) (lf 1892547)) (lf 3227973)) (node (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1004423676470984774) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 7748515317645549535288) (lf 1958119) (lf 1958119)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 878307492936286266) (lf 4630618117) (lf 4630618117)) (node (lf 1392806) (lf 1135009369000935482) (lf 1392806) (lf 1392806)) (node (lf 48933972369477) (lf 9002983960264349253640) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067245757) (lf 8117540285406610391122) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5301723147) (lf 6715389547731715719196) (lf 5301723147) (lf 5301723147)) (node (lf 11511056563710617616424) (lf 1004410478170505224) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 68725718605853) (lf 9002902902068126203924) (lf 68725718605853) (lf 68725718605853)) (lf 3326229)) (node (node (lf 14698111123) (lf 8855364989270316662824) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 1004400584847409194) (lf 532543) (lf 532543)) (node (lf 1876133) (lf 8117540260117842952228) (lf 1876133) (lf 1876133)) (lf 3440975)) (node (node (lf 11342766215) (lf 1008900880974118956) (lf 11342766215) (lf 11342766215)) (node (lf 12175328513094792527882) (lf 122609640243282) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 9002983986652628320312) (lf 16443662515) (lf 16443662515)) (lf 107212853280796))) (node (node (node (lf 4764803079) (lf 1116999922857476160) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376418857106) (lf 9150593972437638709312) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 765688909715030028) (lf 51132995510293) (lf 51132995510293)) (lf 2056439)) (node (node (lf 12013723795) (lf 1008892084881096732) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 1004413776973873164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 747687705345048612) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 103914386137229) (lf 9298239969427482083368) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 1004423675128807474) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 936839989206581286) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 11342766245) (lf 9298276000423524368428) (lf 11342766245) (lf 11342766245)) (node (lf 114362766885004) (lf 6567707497755597504520) (lf 114362766885004) (lf 114362766885004)) (node (lf 138555110105330) (lf 990895279363031100) (lf 138555110105330) (lf 138555110105330)) (lf 878307491728326696))) (node (node (node (lf 1122439) (lf 1135020368882270286) (lf 1122439) (lf 1122439)) (node (lf 64325255864357) (lf 981897974504915022) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 8117540246923703418892) (lf 1777753) (lf 1777753)) (lf 8657969217)) (node (node (lf 1499287) (lf 8855211866882985787432) (lf 1499287) (lf 1499287)) (node (lf 68723839311931) (lf 1004418175557320724) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 7674674287159932289060) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359031)) (node (node (lf 14899429526) (lf 819749695819005996) (lf 14899429526) (lf 14899429526)) (node (lf 47834058006599) (lf 1004418178241675324) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 7969822200036403380274) (lf 7181262891) (lf 7181262891)) (lf 3342701)) (node (node (lf 12550758539) (lf 131948912115764) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 9002758780282980319240) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872496543863466033208) (lf 9002956971651933814852) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 107213927022636)))) (node (node (node (node (lf 1204359) (lf 136347495333923) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1135039055815114804) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026216531) (lf 9002893888271801679880) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846119099) (lf 7969930299621600002122) (lf 16846119099) (lf 16846119099))) (node (node (lf 1206988891270258692) (lf 1117015865977405536) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1107986125593821334) (lf 9150593986731289870426) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825607806998102042) (lf 9002839851673342902292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178761)) (node (node (lf 118759605043336) (lf 8265006128515753967656) (lf 118759605043336) (lf 118759605043336)) (node (lf 139100906021037) (lf 1004400584578973734) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 7674737337554715590692) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 88255274414894044026257412) (lf 927836086473392172) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 1004421477716131914) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194641) (lf 7748524324844804292664) (lf 7584194641) (lf 7584194641)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 963877535123947578) (lf 9463472261) (lf 9463472261)) (node (lf 4362444841) (lf 1116998268757803072) (lf 4362444841) (lf 4362444841)) (node (lf 64327672045651) (lf 7231790286609372577804) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153060609606779068) (lf 1098993765584830546) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13959790728) (lf 774704903452196892) (lf 13959790728) (lf 13959790728)) (node (lf 136902151184567) (lf 1004423672310235144) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 7748569341049868779540) (lf 68725718556701) (lf 68725718556701)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 1116985074618368040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575929) (lf 1004413778987139114) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 1098968476817391652) (lf 1892455) (lf 1892455)) (lf 3162451)) (node (node (lf 2751782949) (lf 8043744281021662281772) (lf 2751782949) (lf 2751782949)) (node (lf 14027415749) (lf 122610042896472) (lf 14027415749) (lf 14027415749)) (node (lf 68727597867061) (lf 9002893916859104002108) (lf 68727597867061) (lf 68727597867061)) (lf 963877533110681628))) (node (node (node (lf 11208417415) (lf 117660831105096) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 117653516222536) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 7231970430594467725324) (lf 48934106587207) (lf 48934106587207)) (lf 2023647)) (node (node (lf 14161436819) (lf 9298167905236374257692) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 122604942622732) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 7305676355290286866468) (lf 1843423) (lf 1843423)) (lf 3244331)) (node (node (lf 846763051944411276) (lf 94562832252972) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 1004410481391730744) (lf 1663171) (lf 1663171)) (node (lf 16712081577) (lf 7969822195638356869162) (lf 16712081577) (lf 16712081577)) (lf 3408225)) (node (node (lf 101716168319113) (lf 105557948629044) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523139655) (lf 6567779555349635563528) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 8117459212916736180292) (lf 2023543) (lf 2023543)) (lf 107213658685480))) (node (node (node (lf 1384585) (lf 123156241842260) (lf 1384585) (lf 1384585)) (node (lf 64325524299797) (lf 981902372551442516) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287348809) (lf 7231862348601457147924) (lf 53332287348809) (lf 53332287348809)) (lf 17249050849)) (node (node (lf 12282159239) (lf 927833887449972776) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 1099000914557960212) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 7231970443788607258660) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 303139) (lf 8855256905078282829868) (lf 303139) (lf 303139)) (node (lf 47833655336967) (lf 1004411581708681284) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930605) (lf 7969885250431186681906) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 1417261) (lf 1008919572671742004) (lf 1417261) (lf 1417261)) (node (lf 1513271052884099144) (lf 7305712368694143107080) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712130777) (lf 9003002007648207601732) (lf 16712130777) (lf 16712130777)) (lf 1008913530458210348)))) (node (node (node (node (lf 1597587) (lf 138551552344116) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 100061195862070) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020456222074355730) (lf 9002902895471056437256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926889558125) (lf 9002956974950468698186) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537246853) (lf 1135043458626453624) (lf 10537246853) (lf 10537246853)) (node (lf 66524279136309) (lf 9298276029010826690656) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 7305793440084505690132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217)) (node (node (lf 3959660571) (lf 92364614467624) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 1004411579695415334) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 9002902910864219226148) (lf 7852630117) (lf 7852630117)) (lf 3375433)) (node (node (lf 1026913085091496068) (lf 1080958476085690412) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12101460469257547055112) (lf 1004418179583852624) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1990771) (lf 9002920936257845018680) (lf 1990771) (lf 1990771)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 1135014320964337722) (lf 10000375941) (lf 10000375941)) (node (lf 167130062749736) (lf 963875879145603136) (lf 167130062749736) (lf 167130062749736)) (node (lf 64327135158293) (lf 7231862344203410636812) (lf 64327135158293) (lf 64327135158293)) (lf 1056887)) (node (node (lf 1204243) (lf 864776894657495068) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 1004392886252634124) (lf 12953526441) (lf 12953526441)) (node (lf 14832853149) (lf 945837292856688660) (lf 14832853149) (lf 14832853149)) (lf 3227941)) (node (node (lf 85837127663781805736280084) (lf 8855401018067335692328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 1004403883919212594) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 7453367402570055188518) (lf 6912794663) (lf 6912794663)) (lf 3424597)) (node (node (lf 2751782921) (lf 8265123224305089069100) (lf 2751782921) (lf 2751782921)) (node (lf 13624713357) (lf 1098999263142838335) (lf 13624713357) (lf 13624713357)) (node (lf 112434676557187077582389332) (lf 909830486070214716) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1008913529384468508))) (node (node (node (lf 1122313) (lf 136352529055816) (lf 1122313) (lf 1122313)) (node (lf 64325524299827) (lf 136347495596104) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 846753703007846412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8658067577)) (node (node (lf 10182981059645083369476) (lf 6862963506918730334248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126003273486450858) (lf 1004396185324437524) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843297) (lf 9002776810074652622884) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 270359) (lf 981879282806980652) (lf 270359) (lf 270359)) (node (lf 55530236715013) (lf 1004418177973239864) (lf 55530236715013) (lf 55530236715013)) (node (lf 136354878750888) (lf 882798992701292586) (lf 136354878750888) (lf 136354878750888)) (lf 3514795)) (node (node (lf 828755251310133384) (lf 1080969471201902644) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929432590) (lf 7305649318299359805448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986667575) (lf 8117477227315245695044) (lf 7986667575) (lf 7986667575)) (lf 1080971124227833896))) (node (node (node (lf 5033517067) (lf 138551552344148) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 1008926169741606996) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 738671709997269012) (lf 66526963769429) (lf 66526963769429)) (lf 17249018049)) (node (node (lf 14563860629) (lf 819747495990444072) (lf 14563860629) (lf 14563860629)) (node (lf 68723839311925) (lf 1004403882979688484) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 7748479277853414228004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 1351843) (lf 837764094328520748) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1004421477313478724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314358828) (lf 8117540267814424346674) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375481)) (node (node (lf 7315234859) (lf 123151745450036) (lf 7315234859) (lf 7315234859)) (node (lf 16174948559) (lf 7305739390291907379208) (lf 16174948559) (lf 16174948559)) (node (lf 16712114361) (lf 7748569368537659473990) (lf 16712114361) (lf 16712114361)) (lf 1116999921515298860))))) (node (node (node (node (node (lf 155655) (lf 13086818356) (lf 155655) (lf 155655)) (node (lf 3020201997) (lf 1117010363385823284) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 7969840191345168711688) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 9002956972751445442630) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13624369291) (lf 1135024766928781398) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 1135030259721961556) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 7231925398996240449556) (lf 16711950553) (lf 16711950553)) (lf 3187075)) (node (node (lf 14563844233) (lf 8264979106917989695528) (lf 14563844233) (lf 14563844233)) (node (lf 68723570810925) (lf 1004411579561197604) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 7305793448880598712356) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 29140078370853) (lf 864785692092792876) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 1004417079401119814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 9002857885863061717048) (lf 16175194319) (lf 16175194319)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1008913531129298998) (lf 2483101701) (lf 2483101701)) (node (lf 103365704237196) (lf 8265123229802647207990) (lf 103365704237196) (lf 103365704237196)) (node (lf 1089990970752647314) (lf 9002956938666584981512) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68726792364093) (lf 9002956978249003581520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1417357) (lf 8264898035527627112476) (lf 1417357) (lf 1417357)) (node (lf 66524816023605) (lf 1004400582565707784) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555816989) (lf 9002893894868871446548) (lf 53332555816989) (lf 53332555816989)) (lf 3326221)) (node (node (lf 12550643867) (lf 927833887852838952) (lf 12550643867) (lf 12550643867)) (node (lf 9298023808194401632412) (lf 1004423674323501094) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 9002947946860493013028) (lf 6778560549) (lf 6778560549)) (lf 3260747)) (node (node (lf 10847144904496058220550) (lf 8855364991469339918380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829979607051) (lf 1099000918584492112) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577896691) (lf 9002956965054864048184) (lf 16577896691) (lf 16577896691)) (lf 878301993364799516))) (node (node (node (lf 13221798021) (lf 981891934036115520) (lf 13221798021) (lf 13221798021)) (node (lf 92487031319405306755432466) (lf 9150548936441364922432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 6936723446222775697420) (lf 48933972254741) (lf 48933972254741)) (lf 2105591)) (node (node (lf 10403094675) (lf 9298023790048298139676) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1004406080392364044) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 9003001981259928535060) (lf 16980353181) (lf 16980353181)) (lf 3211559)) (node (node (lf 121506572230805) (lf 8855446054063609479208) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 1004417078058942514) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 9002893904764476096550) (lf 16040911047) (lf 16040911047)) (lf 3490135)) (node (node (lf 3825541129) (lf 9298167914032467279916) (lf 3825541129) (lf 3825541129)) (node (lf 14832672909) (lf 7969624018563054534664) (lf 14832672909) (lf 14832672909)) (node (lf 139104933028069) (lf 9002956967253887303740) (lf 139104933028069) (lf 139104933028069)) (lf 774711499381112872))) (node (node (node (lf 9740205152082650513412) (lf 1008919579315667022) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538930286613) (lf 1117024657037197384) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 936825695555420172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658034785)) (node (node (lf 5838921751) (lf 7895981175048344272936) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026805) (lf 1004411578487455764) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471083827036192) (lf 6936804524210208047140) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3309875)) (node (node (lf 1269911) (lf 7084369473998944649260) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 1004410481660166204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 972870985248866346) (lf 7315742763) (lf 7315742763)) (lf 3178861)) (node (node (lf 11611234443) (lf 117653516124212) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065200838) (lf 7969741112153366380552) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13872528070710259515480) (lf 7969939303522319876164) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 878304193461829676)))) (node (node (node (node (lf 1204357) (lf 119859854393396) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 1117015860944044084) (lf 7315234829) (lf 7315234829)) (node (lf 63228026200147) (lf 7969876220142187741192) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255135803) (lf 990900776921169990) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206988890263601156) (lf 1117012567442522202) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1107986675685277862) (lf 9298140915524447191126) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 67626072694859) (lf 7674674278363839266836) (lf 67626072694859) (lf 67626072694859)) (lf 3293443)) (node (node (lf 118757323341960) (lf 864783493069537320) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115557187741) (lf 1004423674189283364) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892515) (lf 882795694166409252) (lf 1892515) (lf 1892515)) (lf 3260741)) (node (node (lf 88255274414894044227608610) (lf 8855301941074556616748) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933703852103) (lf 122608834936902) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958095) (lf 7969876246530466807864) (lf 1958095) (lf 1958095)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 107214866546746) (lf 2483200005) (lf 2483200005)) (node (lf 15973302438) (lf 8265123232001670463546) (lf 15973302438) (lf 15973302438)) (node (lf 64327403610195) (lf 990866692060708872) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664395965) (lf 972892975481421906) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5301723143) (lf 7084324429206577840156) (lf 5301723143) (lf 5301723143)) (node (lf 11511308765289750364200) (lf 1004411577682149384) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725987057749) (lf 7748542319452104507412) (lf 68725987057749) (lf 68725987057749)) (lf 3375389)) (node (node (lf 12550627467) (lf 963862685006069800) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1004403883382341674) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 972867686713983012) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 12282290311) (lf 1080958476085788716) (lf 12282290311) (lf 12282290311)) (node (lf 12175328519691862294538) (lf 1098993765584617535) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 7674728343549600366652) (lf 16309182643) (lf 16309182643)) (lf 927848736091652124))) (node (node (node (lf 4765048839) (lf 1135014321366990912) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 9298167925027583557696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 6936804511016068513804) (lf 64327672045589) (lf 64327672045589)) (lf 2056431)) (node (node (lf 14161207443) (lf 1134992876326518812) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 1004418175020449804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 9002758795676143108132) (lf 778331) (lf 778331)) (lf 3424553)) (node (node (lf 121506572181645) (lf 819749693805723692) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 122607492759602) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 7969939287029645459494) (lf 15503777959) (lf 15503777959)) (lf 3490139)) (node (node (lf 101716168335497) (lf 100061195714612) (lf 101716168335497) (lf 101716168335497)) (node (lf 120960239353996) (lf 7969660047360073564168) (lf 120960239353996) (lf 120960239353996)) (node (lf 136355885498596) (lf 1098981670956924988) (lf 136355885498596) (lf 136355885498596)) (lf 92363808899107))) (node (node (node (lf 11342520455) (lf 117660831105108) (lf 11342520455) (lf 11342520455)) (node (lf 64325255864341) (lf 1008919572671791182) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 972854492574449676) (lf 53332287348821) (lf 53332287348821)) (lf 8657838145)) (node (node (lf 1761431) (lf 9150359772062875484200) (lf 1761431) (lf 1761431)) (node (lf 33539064504349) (lf 1004421474092253204) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909264) (lf 7969822192339821985828) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424567)) (node (node (lf 4362346525) (lf 7896026213243641315372) (lf 4362346525) (lf 4362346525)) (node (lf 56630151028807) (lf 1004421476776607804) (lf 56630151028807) (lf 56630151028807)) (node (lf 16846250155) (lf 846774593728774194) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 15772115115) (lf 136347495497780) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 7969759126551875895304) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872528070710259286072) (lf 8117540277710028996676) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 107213927120940)))) (node (node (node (node (lf 1597575) (lf 136350381572148) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 1135043453861691444) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757748243) (lf 7748524298456525225992) (lf 63227757748243) (lf 63227757748243)) (node (lf 2072701) (lf 9002947967751213940810) (lf 2072701) (lf 2072701))) (node (node (lf 10537246859) (lf 1135030264486920288) (lf 10537246859) (lf 10537246859)) (node (lf 1515577) (lf 9298167939321234718810) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 7969840197942238478356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529)) (node (node (lf 1269787) (lf 8855301938875533361192) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1004403883113906214) (lf 139100906021021) (lf 139100906021021)) (node (lf 1597603) (lf 7748524313849688014884) (lf 1597603) (lf 1597603)) (lf 3260743)) (node (node (lf 774711505958748292) (lf 94563637723180) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120437257) (lf 1004423676739420234) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577380161132323242064) (lf 7969885253729721565240) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 981891933633462330) (lf 10000343173) (lf 10000343173)) (node (lf 7583670313) (lf 1135012667535720512) (lf 7583670313) (lf 7583670313)) (node (lf 51132995624981) (lf 666609717912698892) (lf 51132995624981) (lf 51132995624981)) (node (lf 1139548161054572732) (lf 990910672525819992) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1704076) (lf 7895981168451274506268) (lf 1704076) (lf 1704076)) (node (lf 12416639145) (lf 122604674187272) (lf 12416639145) (lf 12416639145)) (node (lf 15101305051) (lf 9002947938064399990804) (lf 15101305051) (lf 15101305051)) (lf 3522845)) (node (node (lf 1286173) (lf 1134999473396285480) (lf 1286173) (lf 1286173)) (node (lf 4362575905) (lf 1004418177033715754) (lf 4362575905) (lf 4362575905)) (node (lf 7449927751) (lf 7674692302657953431590) (lf 7449927751) (lf 7449927751)) (lf 3227987)) (node (node (lf 31338833174565) (lf 8265105209906579554348) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832771275) (lf 1098997064119550015) (lf 14832771275) (lf 14832771275)) (node (lf 66528306045013) (lf 7969885255928744820796) (lf 66528306045013) (lf 66528306045013)) (lf 981874339434151964))) (node (node (node (lf 13355901063) (lf 119859854393416) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864371) (lf 119852807913544) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 7305757406889440149516) (lf 65426915254343) (lf 65426915254343)) (lf 1958111)) (node (node (lf 1220629) (lf 9298239962830412316700) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 1099000914021089292) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 7674611236765148987428) (lf 1827035) (lf 1827035)) (lf 3309867)) (node (node (lf 990878240020267148) (lf 927836086473228332) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 1004411580903374904) (lf 1728707) (lf 1728707)) (node (lf 136355549855972) (lf 828755797172748330) (lf 136355549855972) (lf 136355549855972)) (lf 3440993)) (node (node (lf 12416524453) (lf 927847081589604404) (lf 12416524453) (lf 12416524453)) (node (lf 61028331806791) (lf 6789140484234552836104) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121147479) (lf 891820485607211076) (lf 8121147479) (lf 8121147479)) (lf 963862690173468712))) (node (node (node (lf 1006739467) (lf 123158389325908) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 1008923970718318676) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769431) (lf 7305649324896429572116) (lf 66526963769431) (lf 66526963769431)) (lf 17249050817)) (node (node (lf 14429642887) (lf 92364614303784) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1004393987374891044) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 7305757420083579682852) (lf 876647) (lf 876647)) (lf 3440955)) (node (node (lf 319523) (lf 9150404810258172526636) (lf 319523) (lf 319523)) (node (lf 56630687948871) (lf 1004413780731969604) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144620) (lf 9002902918560800620594) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277173)) (node (node (lf 3020251173) (lf 1117005965339246644) (lf 3020251173) (lf 3020251173)) (node (lf 16174948559) (lf 7969795155348894924808) (lf 16174948559) (lf 16174948559)) (node (lf 16712130745) (lf 7748542346939895201862) (lf 16712130745) (lf 16712130745)) (lf 1080958479508570156)))) (node (node (node (node (lf 7158066364012550996100) (lf 878307492667850806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 1116992771199664182) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953375891) (lf 7969903241739952013320) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926889492541) (lf 8117540281008563880010) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11610988677) (lf 6346436651858344083484) (lf 11610988677) (lf 11610988677)) (node (lf 35737953558569) (lf 1004379691844468744) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 7748515297854340235284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 6107144219) (lf 963862685005971496) (lf 6107144219) (lf 6107144219)) (node (lf 139100905906333) (lf 1004413778718703654) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 7969903257133114802212) (lf 7315693637) (lf 7315693637)) (lf 3424585)) (node (node (lf 1026915284114751620) (lf 1116987273641525292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039095304) (lf 972891874627551295) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7986913395) (lf 7748569360841078079544) (lf 7986913395) (lf 7986913395)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 107215269199936) (lf 11074117765) (lf 11074117765)) (node (lf 167133283975208) (lf 981890277923520576) (lf 167133283975208) (lf 167133283975208)) (node (lf 51133264076869) (lf 7305649320498383061004) (lf 51133264076869) (lf 51133264076869)) (lf 1007735)) (node (node (lf 3422724115) (lf 85766739230748) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184553) (lf 1004393985764278284) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103053766813) (lf 9002956945263654748180) (lf 139103053766813) (lf 139103053766813)) (lf 3260709)) (node (node (lf 85837127663781805736280076) (lf 9150548923247225389096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953551032) (lf 1004406082942500914) (lf 12953551032) (lf 12953551032)) (node (lf 1958119) (lf 7748515307749944885286) (lf 1958119) (lf 1958119)) (lf 3359063)) (node (node (lf 31338833174537) (lf 8855419034664868462636) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722061) (lf 1099000919389798492) (lf 14832722061) (lf 14832722061)) (node (lf 112434528969722038816768052) (lf 9002920938456868274236) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1080971123422527516))) (node (node (node (lf 40134925950983) (lf 138551552344136) (lf 40134925950983) (lf 40134925950983)) (node (lf 29140480991253) (lf 1008923970718318664) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 7969876222341210996748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658067569)) (node (node (lf 83418980840616371454885892) (lf 7084324435803647606824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003273486450842) (lf 1004400583371014164) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106390194929471084095537232) (lf 7231925407792333471780) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162419)) (node (node (lf 270351) (lf 1008900880973856812) (lf 270351) (lf 270351)) (node (lf 11953940565910847266882) (lf 1004421476508172344) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136355549855912) (lf 7969885246033140170794) (lf 136355549855912) (lf 136355549855912)) (lf 3539297)) (node (node (lf 1400875) (lf 1116998268757737524) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 7674584199774221926408) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130775) (lf 909834884116725828) (lf 16712130775) (lf 16712130775)) (lf 1116999921246863400))) (node (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 1117012562409111636) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426865737) (lf 9002749779680795328532) (lf 66526426865737) (lf 66526426865737)) (lf 17248952545)) (node (node (lf 12416376969) (lf 819747496795750440) (lf 12416376969) (lf 12416376969)) (node (lf 35738221912093) (lf 846766894127480868) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 7969840206738331500580) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 1368227) (lf 8855274919476792344620) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 1004423676336767044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 9002983983354093436978) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 24741897609229) (lf 131948912214068) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 7674674271766769500168) (lf 16175079633) (lf 16175079633)) (node (lf 136905641107641) (lf 7969930297422576746566) (lf 136905641107641) (lf 136905641107641)) (lf 1135014320024813612))))))
set_option maxRecDepth 524288 in
private def p23372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3a165c32f05950b3e19782ce85a30cbc1684495899e1252248c4cf09211176268845c88b7134422d445f89a2117a1eec4d307b90eae1a683aa875f0d341d743a9869a0ea220dc34f0835138e26684e289bf133426f44e1899a138269fc1731a7d00ee1a8803a9dcf05fc77a4eb9814a3b9a2d7c52b1d71067e0be819e832f05f40cb41e38ada078a06ac5af01a939de1a48e769d0714847414e8980a63a2274ec32f1d3906660be81989d370d2c74d4f298a56395a727c4bf1c9d39662968e58833b05f40ce43e989b60fa224bc4d7092d0ece1aa83b28ba7060c2e943e389b60f8a1f0c4db07c10f9e26d83e688430d5c21041b182fe06c20f9c18103e509260c182488497060c125442986ae10a2211c35708450e161a9838488d71364235446989b211a2233c4d908cd093e0c1824e849b060c126438386a60e0a1bfc35306fd0e061a98380884f0d5c213446389b2118a232c4d908c913ae26a84ea893f135c24f449b89ae126a24cc4d70931127626b849c89db1354276438786a60e1a77ec2bb1e393bce1ab8ef28a2f145c77e4f278a623ad2767c17d1d9d39ce26c8e728afb05fc2be4f2581ca03b40778f2513a115260d8854904613c9650385dd050930c661883649e4703046a846ab8ea21aac06e46cf8f021b3a3a3c75d0e8d1bbe3c086ee9e4316fc1b28f1f8e221de2642c0bf1aa132066408c849d9b3b343bc438780b2153c1c3436586920d920cdc0110a0a066a78ec5e11e3703b41484d3f899a19bc2714c83990610bc2248445193d320e641843d08723282641ccb908a2379a640cc811906114469f4c81887a10e46404f1982de0bac08e813c9bd310f46f44f17826205b278ac66709a23c4420487490e961e643c787530e823b1c0ae845c9e271d7c09e86b78e0e1ada788c1210c1e10242484f0f8c260b72273c4cd09cd0da623e8473127500ee01d83689e1b136426a84889e1715142ae4f098246007a783c7570eff1e043bf4f05899a05c425884e29e07243c488840912253c066538df3086237b2719ccc71bea10ec7194eff8c8e19343184d51869200c406e8c3106c932166428d510876351a6dacaf5176210ec5c14c9b9936371c21d8db49dfb143400b81b09df7059c08646d98df61b6277cc16b021915362a68ef49def3bdc219842b1a193bde694843f1a153bd602881b09de7135c26c84208a9b15342a48658848b05ec1224ef1886210ec607442586ae032c2124eef8c260b7a776c35708491a6e3a8869a9dd703b41494ee986a6150c1c14de59bb237841ea8de49dcf0c5c2638ee29dcb184c1704ee3824e0562770c65d0b6a18a276fc0a3016d377e2b3856d1bbd3b762c6858b0a310d861a483608da3080c3684edb9cca1a7a76cc65f0c510b8e2d485ad05c53b5e0168ed09dab059c08741e382f201f40f14ed382fa087c0cf4ed18a3e0d9a368c51f0ace0d240bc8079005a078c36883668e231d443884ecf8a66011c0ce46a98d520372766c7510d55065e01f8196833f00fc0cf4ecb8c5e1732618c7130d5b1bec3564c25984a30c421c8c109c9b153c7264ec981b204f2763c47d09c53b1634183429d870c74760c67706853afe331833c9d7b0d2428f83629cc714747314ebb9cca1ae275cc52d1a1d34262ca8d088bef17dc30186589d6f01f40f046df8f0e1b7a75ac17d0086067206ac0d508510a0e19882829d6700a41b180651d631a5c3854eaf8a5a066a756c02906c53aae296821b007e066a754c4d901e6007c091816c82771334272813b1d4f1d54752c78f0d61066e0be819a9c9b05fc72642b58cfa0ad41a24ea3823e124a1f2c4db07c93a86381875b8eba1d6a74fc03d018a007a74ec60f02420b3a742c4fd1d0a15ea74dc53d009e0df274cc1b90322019c74bc6bb0d2f1e2434b4e958b12166a749c14d01c53a4602680689d1f184c32c4e8d8ed21af2745c6870e113a2628284ff07053a1e2bb84fd1d0b1d9c3c387609d0705d4015821503293a060588da09cff0d8c2bd8e7b8e1a1da63bd87688da339ec3684e7d8bc603e414847238e4639ee3c387089cf303ec0b64e778a4600c4228836681bf10f406080de9ceb149413b81949ce7178c07c84669ce3037c354c6bf0ede1aa2737c5f30bf21962736c3f71cd7161c2cd4e698b1208ca0ccc52d033113be26a84ee8c7317d430086588afb15140e8828b00aa06c22bcc57d09e615e2063c5650af5031606380c502d90f962c783e48c6f18dc3228638952b060c54a4e6789b60f92366ce5102d91a4e34986cc8e331d4438c4e5d9cba1b4238ac7870e451a1e34387149ccb1e1c3684e638c4615ea39cc0ef02d91a3634687388dcb1a343724e618a663952363c6c70f121b8272fc57b0e4639763c387669cb71e243634e598a5214ac68846d38d8e1e2436946c58f0e1b1272bc35106d11b8e37186d58ef61b5272ac17d033d394e04e815681e703cc07b801e81eb03d4078801e9ca303ac074801e9c9f1844094849a9c9b01640d84e4b861e0d0a724c6f30f321e2a2e9c0c9049501ce0378073003d17362e985030b99391e104820703ee3132722cd2f041e3102721ce43085610fc6c64e439b1e10cc6d24a95819216b4125419182ea0642546c645024e0b7a545ca8d08fa11cc5454a8d952a11bc5464e41807a038a71fc349088e0d8271ec1730679) (q (ReplayFast.packedGroup 6 0x19042cb4f3988ea0db42ee80e708bd38fe306811d096619840b887530eaa1bcc752877705a204fc3158e3f00f2159c2bb87671e6f39940f04f33814e017c74cc07501651a0e02f8a010d060caa500c401140d1a0e34186b693a7079411847958e921aba35bc2bd0689196e35b879485970fac05b405f80be274c47d82cb11860c7479989de8597196c5078a0100be274c339865b059528062588a0093a73a644e989df00be23ec799c4031e61124e09084929e6308d476f89629d333a644e9c9d300be1a0474a49ef8afe166a4e9c40300bd196e32d83ff00bd13b626084ec8cb7017c33f8e9500bf23ec5098f3100be284c47d8319046e258a030c1290939017e50988fb1e623ccc50788c302e2017c324865b142623ec33b8a17096627bc1f984e513a615d44b180611e6b08641184f3380be284c47d86831e6308ec4ef4f158c16124a4e9c2e50eaa1ddc315860d13a608dc186896280bf23ec5098f1500bd3cbe507858587e627ba02fca1300be061447d8585142d39f673e83da940f029c05b45858cbe08dc11d896313be029c18c80b711860fac2008a0f096605c403084e480bf23ec02f8585063a0c7c50389de9e4300e40ce4e7d87460f422c2c05f1cfa128447d8f151426100c2c24e7f9d4e04fa73ec05f11863c8416549f7823e04fa165ca0f11f63c5450989ef1cda27dc1f682ca93a33a8427242cb91f63c5450982cb12c608d473f89df06220d142c482b30462151478581b10a02004c0f942cb9e2a284c507817105ca0c6c18a89df13a619bc08e84e50ea61d543af85890de63a9438282311e320cf40ef80d7052e0a7c16589d1048203b473e84890221161647d8f151426166c32785850c6214a42ae45c39e3e170a796c58106da0f72790c7450982017a78ac23b046e277c18d896280bf017c50b8f15141e12bc5004f1580be3aa62508745880213b202fca171e42277c02f89ef11f61d14503c23512c51d1633182e51036205c0518f15141e05cc3a287570ebe1c7c382874f038e08ec50985891d2a02cc11883eb07fa01c403681e713ee3aa450384751e570db41cf4f2180be0c64790896311f608dc5098f25880602da790c3191036205c0a4809d02a6025c7288197161e05b278bc10b09dd3c562008ebe80bf017c74cc9df06563a641924eb3823e182c20484909d333a6447d405f80be0d1274cc23b142620560f285db8b1208c210fc58f0461017e4618a1700be277c10f82e502de0a5c50b8663067a1c0c3ad89ef0bb6283c3a2c4e507d61d122edc8fb102a042c2ed80b8902b23ec27785db84761014509405f9186285c02f821f896a280202fc05f043e02cc1cec0391d65017e461839d141e05c450b866105660a5c47d805f08da042c271806112c608dc5098247880602e202fca170cc227444f788fb05ca017c12385db102a258c73f88198a8a3b9a40ac1710cc20184272874587e60fb45098e6b13ed176e5f08bdf072a0e3c5ed8bdd0a56150c2ae424782e2285c33088fb07d613940308963046e100c50940618eaa3a943a986f305ca0c344e9811d0c1a0b4409f81df0116089202fc17100ba06f402f8061048e138c1cd84e4848f0cc440c88150eae1d543778ea51e4a043c06b813d02c2047408c811b05020a1434785db0dce091a1cec39d043e1004277810b0175087e10f8196873b0acc4e889ef1e2a1004277846d021604242418a0701ce17745e585cd14022f9474c845117b611743a28721073a14ac1b685611cda27da78ac05d080202e2788c40109dd3c06346870e9deb182c2484ed18eee1d52763c0a502ad3afe26184ec9d6f1c4434846d98db21d8a759c52d03393ab63b08752941704a450543e78b0e0f9a751c5231e413a665e5843d17c939fe11b8e69142539d6006801501c538fe314851d0c5538f61a48e7e8a9305fc2a4479f8bae3c522a6c17f0a9904ee0b8813a8f3b0d24759479b804e3a623cccc831e011e3e3338ec68f1b135c78b4789899e3c423c3c32d1d7d1e061a48ed08ef70d2475647758ada3ada3aec4cf1d451d460178e7483c305e40f043b1869a0ec2272c4cd09c90df61a5837c850b0cc414241a982ee06a20d2c1770349069e0bb81a6834705dc0d143ad869a0eb2140c33105010b3619782cc832705d40c9418f82ea063a0cac1750329091e0bd82468e9f0cb471e433d865a0cf21b1c34906c51c1e0188e3e86bf0d241af436786920d9a20cc34f08310dee1a5837a883b0d3c20e4493899e124a1edc4d307b51c1638387048d6b1d7435a47318eba1cc237dc75d0e9d002e37d800a8d871bec36146a78df61a9a34ec6fb0d391a3e3a8868e8d4b1d4435247738eea1dca397c7750e5d1c863ba87208e7b1e0439e46e98f021ba23a1c7810e851c7e3c0871e8eef1e3c3c6474b8f1e1d2a37ac78f0de91d863cc87608e931e643a4473f8f321cfa395c7990e551bce3cc86f28ddb1e64376476f8ede1dda378c76f0de11c963bd87248dbb1dec36e46a38ef61a8a399c7890e651b6e3c486da89fb1e1c27e46858f0e1a1239ac7870e69190e3cd86428f2f1e7c32147658f3a190a3b0c7970c8513f63b084fc8ec71d9427e46918ec613f2005c69100151a3e347800a8d171a2c00546898d12002a342c68500151ac60b884cd09ca1d543c786b1023a04f43c6860d0c521d4c3cc86f304c6) (ReplayFast.packedGroup 6 0x3fe606584229fef2b3c56180d586ae03527facacb070e2afa33ac0530701131633a84c509d5232e25288ca8c2b185409982e09f97159428f8fca9d7f0ffc75f4ff385820d12747c6731d1d3fc615b82929fdf013c0d34bd58a8a3f925e6c2150ea12f2e5e6826104c62f2a5e6cbcd04ee2f5272bc07b1cad39c61088e709fdb184424b4e7184e204e473881949fd701ec0474fe98252127a7f3c07b0aca0eb27f2c28703611a260d48e5b0d113d7e2f18f5e9fc700cc0ca4e5f80f6159472f83ac978b00ac0138bc49fc313d40ca4f019e020d9a7efc1b503213f4672d86ba8d8f1b7c35c41a59fa21ae40c984f509e2091436381a49fa31b1436f8fd09fbb17fc7654fdb8186169420d4fa99f5206527ecc5670af53f5e38287849fab17f42e74fd38a4600c47e9871306cd3f4e05f80dd8d5a0372355c0bf00621aaa349c6930e253f460d284f904893f3e36281a69f9b159c2bb4fcb86ce39ec2bb4fc98096018a7e3c43b06cd3ea67d486c09f8b08540c84fc3831e3a3674685769f83395c0c84fbf818203727dec3c501653eee31080c69f73074c0894fb78092018a38cc71903253ac675883649f5f00a47d74fb583221c66360871106c51a4638c86908db315b436c81e2990b11446424f7f805e07147bf4faf9f5e0d927d9c5ab08493ec61b18faf8e261a740344fad8ada0eb238bc68d0e2d3a5e74b81909f57014c1c24fa98e220d9a72bcfa1011d14ce02385331cad3b3606e8ecd0b7d3e9e3b586a5011d024e03c80929f4b01e40474fa38bf6044a7d0c6a30d793e7e0228f4c9f3b01147944e41829e3902354c02f0d513e6e29485ce8dcf169406184188d531aa40c946ab848a1aac3734f99808a395a7cbc46d021d3e56297803a9f2723dc14f89d89f2314ac01d4f8f807214c40ce43e787fa0f9a3c3c2fd0f0d3e3617680e70bba090c14c82830f0e1bb437e4f8b80660d7c79e8190845f06040bf822e9b4718343154c8f991e368c13b8cec91f723ec00f4f89880a19fc2774f879e0e17c27c2c0ef021d3e0e05281589f03009c0e2852504da3dfe0348e9703253df6025802900d23dee7588360893704cc30a849a942719845094f798cf613aa092c12502463d960388f6489db19d427642bf857e3daa7bbc2331e8619247254f75896604fa7b9c6ef0ded3dc668181c318151bd637a86429edf1b0c3b14f6d8a4e0d927b5c67d06893a7e04081811d3d3da60b8811f094e39fe73f84e28ac305c42b04e459c8a08241038c6e9ebf03e423540d38bae17aa067c0d3019e05b276cc60b09523b627adc12702d93c7e09382e08b7b148c1b18f1f0b791cb6073872c9dcb0c5c7724eef824e3bba4b1c5ad0b9d158608e860f094e0b444b1813e8abf157c27f85609ea706bc1194f4f8b1e08ca7a3c56f03e53cc6305862a9e5f08b40f680f48e5f1cbc3ac4ee381560c4c7714ed184863a72124c0c904913b1607c84689427138c768862889330d5c1aa84988e5b177414145858b0a1cb236bc12d02d90ac615883450c921b5a4efc65b027d258e35a86f88f2b1e5409f46b189661ac247dc1e70461230e08f8490903706ac11646d7835608ca2a7c54f00b20e12186c30d1ea51a0e04782cb8d4e1c4a05dc68f0dad017e02f868314263d7c4ef80bb07d60b2c05388c285970b2c05d46838176206c4ef82390d06258a40dc0bb00be3b1479741c99da2138a05dc1c9103602ec4ef8f3111f63c2603a80b88177072402f8f5f067e0d0c05d8a130c92258c11b88fb1ed202e250bc0ed0221206e0e4805f10363b044ef80bb1187258c11a823911f63d1c509481b942e230c0e4805f0176258c185881b1b86082467d8c598a5a067a40dcc59041e370a05dc1c900be029c05d881b073a08a2507c13f0d6a1c0a505cf3d06c9206e0ec8228902f14b40eb8eb48dcb1cfc3a984e68393100c20081c88d171b9434546cf823a3d3a0e4ca0f1426017c40d8817039205c40b988c313be029419f8343057a192447d823712c602cc118810500e201b40f38f0902a907265098f5b118602940e489df04763a6447d41c99eb6230c0528a0f0cd6017c19f8ec30686285c3248a0b09ca1d5c36781c912c608dc47d80b31ed3073c1194f5b9eb6277c11d823911f6258c7b3c0a71d313d6e507805f1d82285c7aa87571eb6258c36781c89eb7017c19f82371eb53d3e17b8f4e8393029c02f83430c920cfc14b8229030a0af447d80b3046601740d081c89ecb01b400f4ee5824e3b927b1c6470c9a18d27b0c72b07b53d7e34083429ebb010c72a4f5b857a23ea7acc7030eb6139a7a8c1271ea1282e02f84a1094a282c0ac4f57823a0bac09f4e3f85ee38fa7aac4b30cc213927a9c3430c92274a7a8c1e513a6193c1704f4f8c1a0b427a3cf4701713d362978e568e73136439c4ebf8cfe3afa37fc7770dfd3d2e27383a11e931c843ac4f4783a639a27a2c6731cd916163a1845e80bf161402f8f41814a3a62799c67509821d122c2c5851e66284c33984031d293cce02f8f3312c608e44ef8f410d6d3d0e11682330b1607ca7a0cf3312c6161433b823913bd3cfe293803306be064c79ec6c30e253cee1ff8e948d07029c1654585942e230c02f8683141e3ccc4b1832b0b0a284c3b9c6810d6d190630a849e8b0b161417284b30aea19840b884e50eaa1d643bb87730c56))) (q (ReplayFast.packedGroup 6 0x8e42ba8237068624623b5c52b19ea1dac0ed8bd9005225944e5899d20d218841cb8fcb1a0233ec1db8cf892cb165467d8bd909fe25944d08399071a33fc67b83df06fe118467e8439136525962ca8cfb0c423ef4680476b8c921dac4e5895191e208ec1a189928ed714ac14b86490c3a18844a890610ed60fac20089c30e9e05cc4e8476b99ea02dc680851b01160efc0528cf9117215940b78577067a1dac38187110d6a39dc0a149518a5633d43248343117b165467d86211a02254411d88bd11b125463108d0112a622f62dd83c5076e30ec67c802d14e522ae4b2899305f622ec312c0a501650b2635086db04790a26327864920da14a43198289068214b46788d35066a09a4164862503f2418c66d858f0456413c4ea89d7142a0fbc0588d248c4b33c469a826912a50b268368529051214b467883350c920d043278633059207e466d822b199a06ec3128916859333c469a8269066a19241a08952851341b432786490c6614b41448c2f059208e450a42c9a0da22f48314289a0da193c3248633059214b469a855303b6140c61789e10cae2544455896505f609d412e88bb18fa0a2467249518c9e19243198950985f19241a149e1932626442da8952917b22f44f08305014a231a45ec30b060e029445e4289824e174c144816c91570bf418180b3014a22aa164c64f0c9218cc83682c90a5a2854312d0630c9208dc0528c2e8593193c324863320da14b4725906d059208ec31288f0859314ac687906d0c920b24666834311be06f45f1858f0abe1814697898307163a2468d42c98c920d0c46f82c90abe18146978399130541b62968d029b0f01d4827498192c216d41538d8692a3254483682fd05ce2602836c97b05e2264a4a8c96512a20bb41a18952a03f407c033506b85ce0d0c46f406b80521c4c34e806aa0d316ec4b04a15942a0c1c180834313b9285650a82f906862942833c58f0a8d41966198d1aa0c7418c106820b1885418e61d820f1a0530ce1ef8e88985f08e41a1891906162282312c2fd11b10b766198625185d0b2627f864917c601447f2822b05ba339466d906306860b2411d897a981b23c444f830311bd302660686211811392e4e5906312c20bf4184898f1c9622e2831c9cb12fe0bb4830c343131d3f0e31189ca85bb193c11582dc9ca7009c72946d98a423f0a1a6c34d0db123ee11788fa9c7b147c71e4fc780623f1a738c02b1ce13e2e2938f8a9eff09ac7bf4f7582e23dd23cfc4770f3d1ac617886b0a0b7111482d504782e2411a7d4c5271f5140ee253903a9f8b00ac7e24bcd82ea2f3282fc02d06cd031e28f80c69ea30c4c7a84f2d87de3cb2759c4ab1d651e3e266878ea037149c80d505d84064172829c1d320a53fc634083449eab03b47f84bc580662f1276bc1711ea93abe1a48ed68eeb05e43ba475182ea1d423a7c66f0e9d00e601c8eae9c9f135c727505d80f2159c0f0505b8a460e641b250598086415e0a880e2a0ab03140714ec58bc63b12829c5290bf63c2a828c5d90505413e29681dca09b0204118472f89ca1cbc1ee504b8ce2184430386590a523b72757c1d91d5d412628685050aad3a5e74b83970722374a74bcc190712303a2a3c547070503de26c80f702d935de6bb8c8b04b231ea6bbc27104b6338a644cc8904c2097c6564c89991209dc6bb439d83b20e72729c1b91d2e018a0b3c1671ca5411e25384e281a711dc0695045848609ea18dc31b1d81394e0ab8e53012e39427d4c0331f51410e04081f2a083192432786308f1b1e347b286d789ae1b5a7f9c67d1fe540fe74c8075013a025c81ece51021911262188449088e2e0c2d58b7aa077047c81b503982e204f281bc171027d3d5e0b78f569ff73fec56440d38cce034a81acb9b01122cea819c5a30489158e13b826315f5020e2b1856501062e52818c4550dcd40be4978477126540b62d685ca9f273e4c57d8271167d3e4e12f825b1605273e7c989ce8887110c21b8ba89f2f05ac7cb501189b2136c808502b81ae40a60b5810e9d773aec0f15027928e0fb4496502589b2136c5a183871629408e06b8110a043136426d8b57070e2c5a7fac4d909b63fd20e7c1cf1dcd407e3628694a03b40741298265167d40765a9825916791c6e34e871a8e3300cc38c501b80660d8a041c4d709b6020c1d9501995d2022456e4a9b95da035456f48d79536235a3cdc04b0f352a6e2538a9aa02f0f5439b5015826e185c264500182a2135426b9000a027042457e501195ee0e1c583500f85960d8a806c4d909b62cac1c38b908197136426b80caa0072c9c1c38b8c807714bc01d9002a01712347ed50098b5a03241265007820a2d827f1c5271fc5401604982cb0f011d962f3877f0ec91cde027853d06f51c9678385ee875f159439b868d0e4a1c3c1d780010f01400e77c85ff8bfe3c32467c4d909b619d206ec0dd0e2515c626a84d7119e2a042538a868113135c26d80890ae20eca800c62f099102be2d6824c815b02b405786849fff14c40cf4f7d89b2135c06a4a6183723df2529ca5314c12a462f88f0709bd0236032808d0d461a62539c78114e30b2c7f54a6189aa136426d8a7115220fbc52f4a5389b2136c52984d909b629cc1f68a6094a70fc41f98a529ffb10b47fc8ace8197032c2144ff989b2135c7fc4ffb88722b3a2d5c5ab1de5) (q (ReplayFast.packedGroup 6 0x310a54ccbe303fa2f4a541c20f03fa30e2521c6490d6d26ee5e58be4932308ac69281fd19ad1e0e5218c45150518764dd822c884b3cbc32b816c858b19bc7b442858a5a0a14162842500ea13fc324842503ba154c29589c9133a1e0c5eb8ce915320e5c1ef8cec884b157c2c786490ca614a42958607134e140c27f899d090a26e41bf89af06da341c2128d1c858b0b1403a861c92f319742da85ea8c3b0b1414280910c3a157a4bbcbdf1875187616082e50abe163c4d3898f052e194c302899d13ae25dc4e1817307da187423a8ccd137125de3248f10918f15f40b645af8576153461d42c58c920b1435b8c3e858b02443c282850a5a024427f858f058a14ac302899d15fe03dc77481af1c990b162828657058a02cc076816d029201fc19088c7025606bc29dc0a1003d0a1629686490b5e0a141a280750a52192432989530b1e157c4eb8607090a041c5398c7719d609bc68e42858b5e19241a280910a5a16bc172865317ba154c0ee82850a7606ac4bc897705322642142c553050a33c25eec52d0b5e163c29585290a0613fc3248653185e157c303848506fe29cc54c8bdd1a0e347421281c711c9254e46c823b12a52a666748a9917ad16be2d78ccf857a30fe160855e8da71b4c0d34c3b8cae08b407f89bb02d92f7e32786570c920acc2a64bdb85963aba463cc3b04590a2e14581b08b5f024429685af0f0b076c29488c68b5f14ac2948653185e157c2c7860517b616bc2ca89d70f0a02c46668a731a3230fc6838d1d088a00b475787130d4e3fac0008d13026e0edc820832a8f0b3424691838b1a2916be2d787851a5d2f6e617852b09fe333c2ca8bdf19ca03dc57fcaff19ba2f6c1c58bdc99bb0e4c66e40f7845a163c1bf8ee900263d0c16b80f699cb163c61786530afa0f7c2348aff14e62f7466ec3991a0d2f7e5ef8d090732348a667c5af17c60e646974ccd81fe11a2622c1730c390f7e1ef8059070530ee16b8f42985f260c11d88e095ff2f84686838d1a310a162c9852b19d214a467981b30a3607745eb8c2f0b1e06b41428ee907321114675804d1f5d17be026838d0c310a160d0858f035a2bfc77485d919d617bc1c68285130530be5eb81dd133e0e342c781ad1dd233aa580c0591dd12bfe2c781ab035a3ba44b48a99871a33aa212c451087231dc2128d1694e7260411d898513060db44c4498191c626044704a519db63e9251dcf2b142b3d2427349e18e120df6343837c8f0b0e541c590651a490a163be87850dda1c14142815d067926ee16b80851e8526061b688e692f30a74153896692cb394446bc0810459231e0b38e98917b16e44d7478392c20a9c3c1453b80be254c1508573129d059e282864f0cae192405c853b02cd1e0e35b898e8ed734fc30fcea10e9d18763378f590e9d14ee1e28630866f264411d88ee8647013430c42c98c1e3ab20b3c323065605340a981671eb50a26052832a8123193c324828901220b2410681fd0a5a418c6738cd10a5218cc11583371b0e08340fe8cd120c608ac66481bb0b1e14ac67a85291a0a193c3248633129a24b43108d01077e0f1467c8cfb07aa33dc4918ee9072e014c5ec4337841a16544b28cfb0162413a164c649051202441a0864f0a5a0b244c78337066a14a43198fc319e50cde3248341131e193c294863313960cdc47685531302272219bcce70c920d044c782a512c10b2632480910682193c32985950b2614ec29486330592264c4a88335066e154c67689cd1342187c30e872589021c94273461f8bae17644dd897901f206ac14942c98a52165431386231a6633cc6938e59066a0f141db8c451a4200b430f81b305923faa30fc8df1fd606ec34f8ccf1cca08ac82e8cdc8b3f131c071453b8c9202441a0864f0ca6339c29486330a7625444c98553139a0a844bc857383563d5229dc52b19ea14a4682853b0c4234042ca8cfb078a3a6229dcd050c920d0445e40918a520a5c32786490c6614b429d820d0ae602444e5861f0c4e188c6998e5903b6154c5f289c9133a0e5c1cc8d271a6217c4274878313861d6c26f40918c9e1924319852d0a7615cc15e864f0c9218cc296853b0ae6167c31181db012102562ec85ee812308344554001812a0004048459f8b2616542b9820d052e349c72c81db0aa62f942cf8993139a268419b83990be21e0c3ad84e70c3b10044e3459f8ae6076c2ca8d270c4e3ef46994573841a1924725820d0c9225443118e5906861654324820d12a2188c69386271a6615cc17e823b11b115ce1e28401076e31144c6855f130634840168feb0c0a1a9c698871308f63aba29dc52d0c9e192431982970a02146c27f86571a0a14ac67a876b03fa418c66890430b1e08ac664853b0366076c6178bd9009615cc2cf8a69072e0e3467d8cf71dd2015c0b68f5b02662a641e2840111ae34022cfc6211a02167c30cc0291f61167e1e2839719f515ce2ca82390aea33ec51b83c508020ee41cc838d014a34045278cff19ee231c253837f14961184099849e8a7719241a1864912ca14ec4a6823514a114ee324896503fa33441158cc902ee163c107852b19ea0d245808aff0a3615fc2b9861d0c42186468083bf19f2278411a80a5115205bc19e87030dfa1ad43b081430b3e14ec75b8e7693c3245c51d81bd078a2f6467d83d519ee275e0298ee892cb) (ReplayFast.packedGroup 6 0x2464489865f0c16047c79887930df612442418f0281eb025c04880a50246046c07a82350287061c4ee414197e208ac5f540f58122025c0528123023607dc10482051152251c28286570136028436680a10136022c282864f0cae19240a0854d00a203d400f816d0dae04ac4a185611211050605c83c3027e248a08dc58f03ee082411c82370236141432b809b014205040d086cc828305040588d63045635320a0c4ff01720f0c485813f17d603dc6a2838d1a9504fe27f822b07be2fc46ae838d1ac1048e2c781f7041208146ac822b1a7206d40918947115204fc32786490c6a3734259894c827f0f145f28dc2824708e408d89151142370c1e2864f0c9218d46e684b31231046e11c8cd4813b06145e58bd104be2fe204bc09d012d0466324834312ee0d1204ec649187e0d1204bc0910232070404b809d131e029445c811b1e66272a08dc16f011619243318303067a1c0c35a8745094212dc09f811f137d027604b8f33012204640e08141012e08ec2c7898502b6264c05288af065610040a18d80812f050404881190382022c28285030cae194c04e898f138605cc337811b084a0b9404b874f11721c0c24e875b0d6a34fc81d846d137e412c4e4847d135d046e4c7858f134e06d40e089cb05020b943a787030eb602941bc409d8476263408d82e505120f6c04bc50509fe195c04b809d02920c5c0b681230295046e11d858f130a0fc40da81c1066e264c052811b115d05060a0864908023c5c05c41638c0a157a0a0c091023207040458163083e263c4e181730cde109417286b1067a22e438186b5093a05044b080d9135d127625889ae884b193c32486330c6a16c42e384a1135e272423e8f870f1d107e11d898d066e0b9435883db915e05c42c7898507e219ac04585050cae026c0508987096213943aa8e511d4a05b408b9036866f163c4c283f10cd6193c32486330c6a16c42e384a1130e0cdc23e8a9082c7024408c81b50382058c4c789c3139605cc337858f134e0a04172833d0e061d6c358837991723b5c1f6899c850319bc0b989cb0116141432780a511720c0c259833d0e021c0c37786b51eae3dd44bf8161022e0b7c17080a1048208ac140842512e9058e0da823b131a264c05288af0656163c4c283f10237046c0a1c30912a5046e76b87551d4a1d4c395808b0c9e15fc7ba903b02c6045c08e898b07b625ec30a83a3045612741e28d368233024432488ed02860d1408c8f33012223b43248143068a046447880a5113e303419588ed0b1e238c08d815b87de30ba08dc64911be05bc754808b08021d144fb83c71b5e12dc35786b511ca23a43a487931db2182c08f8439092104662c788e311be19b404588eb02e6046408d889f17a630e43aa8ea511be254c17d88e501b2050208dc50509fe195c04b809d0246046c0a4831702da052e6668f428237141427f864f0cae192431a814b02da33344b241198b1e238c47583f111be05cc33687c7011605d4282851b0c9e15fc47880a5113e30342598ed70bde1d4c3aa802f0e563a940c8903b1eea1ae44748163022e046408d872f07b61a141d1804906f2127c473841f013614ea0a1c08b0122187c052889f153223ac0a18f3311e1050e46c8649066623b428d814303221af436e823c82873aa41a182e5052e00bc16088ef0c7e05060a0815b028518fe2da865f0d661ad43bf87931dc218fc2f44a998116187c04880a5113e19241a182e502e22a6418888dd023a0b044778bd3206e3a943aa878f11c92a66045889f0c920d0c172833311da146c47881710b1e08f447186db07e21aec2f7802f0321187e14b88ed0116192446f866d0b1e238c30f82e50d62227c0b7833d0e061d6c35a8a9918730fc42728bd389622392358c50509fe195c0a4809d0d6225940b6461f97a623b446f866d052e022c32480a5113e05bc17d833d0e061d6c35a8a9911be227c0b7858f11c619b4327864907e2187c27284a10c692f4e4a988ec953323ac4fbc745096e12844fb88e88247195c07a8f5b02da3d0c09181af003d187e44f88df12a2303430f8ed6932308247238207045631223bec2050412081c62e46b18cae0a2c0b645ef89663b5c75381428b5f1df42f443838cc21ac2142c05920cd02460488075070501ce095807281230e0c2d78285012217bc32b86490ca614a42968785045618742af816d0202181a2f7c3830b5e0a1404885050cae192401a8345016217bc296852b0b1e08ac4c88c391466275c5e946cd8c3a1b322f7c22d0c3a02043664383816616bc32483450b5e0a1463b81b3209e0e0c27f83df0a5a14ac28d822b153230e42f78c3a870714b429589910366146c27f858f035a08ac1c18a99187230ec1cb832299ab24341f88914999b01540d84c77850a02442828657146614ac29680b9150613fc11583df153230e41c68c3a97a70e2461d4a838c3a05b405089648f0b2a0c5e945af8f0a02440ed85af0abd310e68e8c7704c6338261ccc391a1d30ee66a81fd1a3516be32786570c9216ba61cc1fd19a51e1604882850a5a30e432486b701220a14296878518711c9633387249873157c30280b918720b04519ca33047208dc4854c398a5613fc57f83df01ed28ce491823514652f968138922851701541454bdf97c206f46654bdd9a5e07f466c4bd7809618625e9ccdb03f6)))) (q (q (ReplayFast.packedGroup 6 0x7260e48da287bb0db42ee83dc8a7707dc1048d6689ff0bf43b544bf9c8e1e12030c4bf00c113b678984e0893b039c22e442591ae3d0a20fcea709c50f7e7539036813b02744dd43dd8b0a0f721edc3db1336163c1f789a487b70fcc1f8858f13290de617c8c44866f19bc4e8874e85bb19ac27342858cd6137a0b3ca3906da28f20a0cc891885048e4a782fb1159039617d8c44812305941ee407786da322200ac50700ee01d428380770c921adc283809100ee005410481f7024608140a085290aa63a6414280e514ce27b40b3864f0c92373c31985b514d1039614b82090c9e195c324857f047228d415b80b90cca28644ea83eb0b2e17643b886ef0efe17a413085b520a228dc07286330c3a05b2144c3ed18890a16283809100ee00540a082090b1e08140d985050cae02e4541852b0a3613fc69c8c0b1b66009c025838d0732018c6dc8dc90d3a0dfc2308713078a37141b384331b99050610481f703a2048e2c7818503ba14a429581a1035a08ac6b581410a8e355c0918f81009a358211fc03306cd048e27f8bf1024635746b1838d07be358211ec2db02d90056283807700ea0052024c0d102d90056283807700920b0c00a89c9047a141c03b81b30122146c11f86db0d76063c0c888bd006614a42958c14847b005428380770366024428d802703221af436e823e809300542838077036602440c2851b0c920d140ee898f0a56154c4e481ab047e25d436d82a10d760644013803317f5005602480b907d6141c03b80151d31012602480b281ef0bec3b540498a0e02440c2807703ba06b428385050cae026c050801f018a141c282903c802b0a140488077017207442a981b3047a164c16e84010a0208b4821852b0a52193c324862501420f143188015182a304431089cd138e22ec24081711e9500562c7852b0a52140c28d84ff0cae00cc0c886b90d821af436287110ed21e0419b809705123ba407b8049002a015c0d3816d09ee04cc2bd84271812189c612433797da112c5f44289983a111414442dd80ee07442a981b30122146c01381910d821af434d87110ed21004280822d20860ee429585290a3602841e282dd1f92351c69e8fbb1a850b762c78529071a0e643c08337051314142818653051212244b2873908d604cc0958426851338342258e08847b074411681df017214ac29481b30a3613fc327864905120504609803303221ae435e86c50dba025c11e8c1b066603dc6058633078a0b7445542898b1e146c01381910d821c4434d852b078a0a246a2804b1ca50a26294851b071a0d9c14483379f6e3ba2144ce0f0896384a142c07701720744295852900ee06cc048851b0b1e0a14144864f0c920f1408c8c110c62305431089a08513009c3cd81910d821a6c3888067009201342a3877b1a750a16142811918250a163cd81191a890a0631989a082bf3f440c7415b8066064a0a1cfcf0d71048e1cb8142823300cc7da40978a7a3fba03bc09700ee0464059411b8eb61cc426f84e70942057c73e4077812e024403b81b51322024403b81c3012e056c4c7858f0296270c059866f02e6269c4ce83ed00da151c08d81231371056e0e1823b0166163c4c2814b131a0fc4335857f185e01b42a3811b14e6262423a8f2b0e3a1c84395875907ba057c2734077812e02442c78077041223b44718c2f016601740a588eb07e2237c0b9866b016e30cc08d88e7024711d451d411b8a0a140c32b865301de1e3423580cf084d01de04b80910b1e01dc72382070efa08ac30e811b0166052c0918a328297100405b4123925a2f946338c3318ca0db439c893c82371df4723822b040e08e4059858f121a187448583ef18ce30cc632836d0e72244203bc14b012e024447688df0236048c44f816f0166163c28d8657185e02dc2008c3311d601dc115861d02da1ce4473898108ea040470540778b1e238c61783ef11be19b432786570c9215fc626822d1ac200ac2a68a7303223b14360846d0d4a139c047875300ee01ec7b041238166163c28d8137000202dc6268c330456319430e873914e5046e2c788df11da146c091889f050200ac0c886b90d821b14352808f000a02cc0ad811b034e14f44eb8db88247163c47188df11da146c3248137000202cc05b8c5d024630cc1158c65185e31241b8853d034e1b1435c818f05fa41ac4a88eb911b9052e04b80910a36193c32b864903be07dc11688ed016615340a5889f01ea0a04172864f0c92195c2a688df0cda163c4718505185e0a141f78c6518ce29cc20080f91d8a23ac2368f690f1a23a2140c89f11be31740adc2fb12a503d601580f51f49052e2c785050a36195c09b80b7186600046328a7301f204940b6412391be193c78f88dd18ba0b9c4a940018056000407acfa10321025e0488097041207dc07a8123036a070c08c8140828714ac6ae4123812e03d404881f7041219241a1834512ee028404d86490686141432b80b907861b3428d84ff034208ac1ef8123028235741918d6081eb024404b80f5046a08dc0a1411b9ab208ac69c40f581ea025c0488209040a192408d891701160294200874509da22a425084b7129a05bc4a18663023e277c798411b812e0244102820901ea192411c811a827f04fc6eb83931be104fe1c683991c15048e295813e82370294200874509da228427784a1096e) (q (ReplayFast.packedGroup 6 0x8245dd47c7818202fc5a68f7d17551bb670684391c051b4e2938399023116be03c85af09e613c436981e08b5f06440a186b909ee3cda0a1c14303210a7614e82430bb2183432e85b50b5e1bb437987c68f9b1f3437b48c389521e223a5c4ab11851d063a5874082b3028c0ac437f82e239fa098c54306fd04b6098812c934b074c2af46ff8a52155a36ec6290dfe1b724d0c5290ba119062a18faa825b04b400f4133826619024cfc4bb092d2676339859a933716941224637898e18da4cac06d0225264e2938fde808f011c7304991833200e42968f5d03ae0452234c48508d1139633584e4866f05cc19b498f8bc219624bcc3fd12f1262600a859a930b261413b8261190d0b6616c8f46930b31d41318cde93071424280855c92ff2fdc5fa838b17e515362a6887d113a16e440e454d8a9a21ec2da880a918f231c734454d8b6615324bdc21912ed25e677480591cd125de0eb81988b5315140d845a78b52169c32c497583a23c2a4b7c5fd1d9525ae29885d092d319e474a496796be05b24b2c2bb1dd525862f0857292b719c431843cf88060f3a234c5df08d101060208f2892af142c2818556829702940a547818f0236624a9c52d1eb92546117801f00a208ca4a7c35506a20f424a6c0ed02190c1e1aa835107910c0618389d5060227c2183c2f9060e28da4a3c50f0a0e155a4a1c47110f51fae3f587ed003d18de18f8636859f0c641a142838e021bf437786f3059e0a0a33dc4870cf613ba070c5270876030435440db81c2000c06d493d8a86156a0b1c1d102c5245e0e189168f3f128c3cf492d8052416a48bc5211f890186308806091bb0c5c77748ad922e22b4532846f14c50a8e46e892d05460aac50c492d943e0a7c51a49259a8206dc68649198cce138a456c91708fa22b248bca5914ba11dc52a4915816208a2489c913042a080c66949139896080461e490d9106223420488789213014c2a348ed8f32320c223842d197d1c662938718916723b44598c7e91db10e42288c788b87148c01884510b8523764858925054223f229fc53f0a5a156a450c17302e2228246bc07d1f59231679e8fe28b87170c1b148bd9fc6149c0198a0a9177323464a8439192122e6060843b1aa122de45b84510876369a45bcd91087a3632459c43b1a5517062d085c09163342c63a843d1a2122be21c8fca915b11cc52f446b891203bc23548ab9ca2044a035c06b0ef522a6454842d088a38d2454ce3b087238ba3c2c1830f09227e01884511d451ff606784228ff732ec21c8ca28fef047c25390388feb123442b40f583fe03d23f9c1e701320892397c0a70799088e0f283150445093e397824e8f9b1ba482247c7a0a20b3e0b082ce8f4716cc23e84af14251e6e7eb89788f27013c0d4478f823e17c2273c17309cd1e16397801e8f0330141c68d908efb149c08c47718cd2025669f8f0701291b662b286d88e8b0d541a8873f88060f320e4c4b303911cbe32b80cd009101ce09780728e5728541cf471d806600bc65046dd8cd20cf236dcdef18520e34704413f827e30aa36bce971842378c1c68dfe8d77028c0594181830205f411246b38d761acc36b847710a91aee35d88948daf120435946cd88ea28d235dc88508ea2172359c88108f2216230cc51f0c3117c60b782fb141e17c2358c2fb05ce2312336c83f0f5a0bec403465b80fe05b2048c5d706da024422f463f84861cb21bcc3ed06f1189e7248da285931334164904689370d5c24d8890883f12cc20f8f7483fb07f4668461b8c36212c11a87dc8c3708dc11c87cc8c2b121c7c445f182de0bec19e458582fe05f40ee45618e021dfc2b0455383862f9a27fc4af09fd03de15380f688b70bec3d143db896a154a177c11d05de3b2216ec17f03060a3a140c4d11d66182c09dc74b0c85048e2f881230c7a16243fc87f70275067e32e85b30bd5059665e842d1949048e31e81230c921852091c5f1002a048c3f987f5050204ee2c6858f0cae3a6403a82c30c360dfc04d80a11ca20434062801f035a016a091c13b0be2048c23d848108ea26c430d85848247188409d83db0be2005431e80750ca6163c31f812302e60b743ab87430c4a186c0b28f3912ae039445941658c4e0a644ad40e585320392091c07502e60b743a9872b0eae1d0c2c786250c3619ac327819f12d622b44b781231d3202e4796836d01160ee40b2845b1ed20f14203849712e1067e0d582b9033e077231fc9850ae601d430d89670c4a26244578f3902e21cfc3a982dc8c7b0054140c58d0b12155a09dc99b0be2195c33582810af60f6c74c80750586022c3f680a5013602844588e5102da043408b80d7132e12c409d461b81de01d4161848502250a06140899f08fa265a140c3db0c4219ac26685f10c9e19242bf86531306267c19681730ae60b744b487570ea61764150877f0ec217ac62285b10c360b94140446386ae0d4c231419f833e02ca313c989116e03944ad4621948617c230fc7fb0ffa146230ec7f30fea146230ac4871e2117c62c485ef802a17b62c6855a812b0a8404a45e9896e125a2cbc0ed0576044a2c9c26319c516164db847b135115ee0c0817f045915862f8863d0bd914ee0649058802b162400a43df87be1382276c3ed08f605c425884ec87bb14ec5ee40e781ce0f722a9c6290cb604f22a6c5bb00bd) (ReplayFast.packedGroup 6 0x73c416872f014e0f441f5883f094227443aa88431d4a0bbc40141cf8a2a0074282801103ca0c54111822d1e1e06740d5824a82370ad40e782b10146253c2508f51105a163c423884f0dda212c32f83e910821604306832f1dbe0fac269835106ae28044248843107e11ec26f811b0ea61e5c3a4881f0f122132158c6ed05610ad61a88355014a131c1e842b1839e3d0430d87e8839f145400e801b0a26073c7bb82b10496145c32082bf13750ac60e7801b0a260ac415a82cf061e26ee0f9863d04610b3e00d81cf1eee005c289850d06860cfc3248fe5046219040f941cf8a1a26ec15982cf0d7626ec32481cf046519061878640851b0acc076828d0521285e1a983570906119250ac35506ae20bc09988569427209c7af88808ccb199444a866b1131199633286671125283e1a883550a95282e3d38f5f0f6927de282850d0ab527c600d85130c9e184c0f9823093bf0d541ab8fec93bb277425a84b310ed27763d984af0f790f6e1ed8842908b03bc23245df8bbe118a40fc35306ae17642eb881f1ebe2112426c84d08ce21124e8c4a109c2273623d8842939719fc79d499f87fe0c1a1edc0d90b760f6a308c35506ae18444cf458f897a04a21f4c58f06a60d541f449c986a20d5c7168def087238e24dfc35708cd26161ab847b08fe11c444a893d88ce2202484c35106ae38b46f7843b19811ce62c383e08c9b1934235449986a20d5420183c8825304a424c4641951a0d0a2a5c3eb079108be4128f5f10dd087e15d8a1681f323bc15388d880a7014c1a988cf043e242411787390c8239342a580f90bb5206617687a28e733d3c4eb421f8abe150c7d589d71e9e20644c2821f0b1e24f428388cf00a60d4c07c45e39932340c13b8dce81f303e42f180711ce61ce40858085137e3c6a2a3cf4f0a8e08ca4e1c3f91601178e038816d019e02144a8454b8a96178c7d549858a96177c7d549098b0e24220c2c985030926fe068801e859b183416646478c7a08ca2c5ccc518f60984645428d8c8e0d1211ec28d047907c60f8858b04611dd67e68e5d0ee9171e6868d29087631ea2e2c5c50b8e14624ddc319067d26e63248230935f11f4237893e8a6714cc634843918e1269e016836283ab07547c7499b94a24172462c1fb005a3e9211bc719203608dc46243fd8b0e0ff4733446781de177c242846692cb03b466640db9862036a0c2c1851a211cb617882431da23dcc3964913820a074c40c8f1d0ab922ee2f08964916f0af419f47c78d3e399482e46e58dca3ce239bc50b0a061572376c0a51e491a062d080c11d99189e293905e853b0bc414e45af916e22ea2acc0c3133506160c289851ae6097c6534533885a111463544479b1e369421d8c92859b0bb431382cc882f1424280855887731bb46e941ff9b6e37041ea8dba834b1434282855881e30a9c17e85b504f5012607880490bc20a420d1c9131aba343c0ff8c60800f069435c80070d8a068a0a3c03720aa051c73c416582ca330c6f8843b1c5d05960b28447086237aa08cc3450d02157a07acbbb082e2dfc07a8b0f0a5a0ee428f85af15a600fc2ca81190e1a1da472a80f5161e07d410d8fcd1671046620b8b7f0a3e14cc07a8b0f0ef604622d7c3b9082e0fac04583d28a6703d458783b907d626ec2998b7e87730ee45d1417982f201e434243b987722eea29ac5fb09110ee61dc841716fe03d4587839d156a00a44df852d0a3e1dec389869d0a6a067401f83d08a6b270c0d980688773105c5bf80f5161e0e7455a8029137e02241dc8b3915a62eec03c851f04061a0a20bc0f50a662c3a08cc39d156903d620b80f502322dfc1de8b97135e136c1e18ba308522e341ea8bbb014e16544d3442989b2136c098441782322dfc07a83c3079f195c325859a82330f3c55a89bf0a4e26bc0e18118879f03d405889bb1746149c01989af079e2e5c0448b3917760d8c38687690b2a3f321e7c9bb1746136c4eb8b8d0a4e00cc4d783d506c60464384871303661a1c36187371fc62c9c028854503822d840828fe513722bc207acad301ea2ad41e78b7f0b5e00ac4d787c70366105c214855b0a522efc7d4827704da401c578442988521f1a20bcad30b222eec7578fcb0e262e5c35380891f4a2ce21e7c417079e1f1c29581b30ab610a62a281b5164d105e569802b135e022459c8bbb00f2148420b85911f4e3f3220bc08916722eec2b3852115a601e407a8ab5005626bc3e383b5174614ac26d89d7171a0d2c0d9817509b2135c2ad85090a1614d42a283b3164e023c00c804f0d3e10a4529868509fa105c5d547c781ea2ad43e38f9116fd1f1e07a8ab515a600ac4d7852703221b0438883670b5f135432a84db0b5e2efc2d58bab085a2ecc4eb85fb08d516be228843915e23fe45d540f595a616bc5df85250f8e2e5c0e1808901ea2ce2341c6830ef51f1e2d78bbf0a4a2b4c0e1807b005626bc7e045af95a600ac4d78175038616bc5c6834b0a5227245cb807b13962dfc04789c30d3e1a143e38f9915e1272e4d789ca9393022459c80f50a422eea2d7c1c3138600ac4d784d909b60e1c59389c9172e02242d78b389397149c4df8118939301ec01589af011e1a9436089171775270e26c84db0096013480149bf89b2136c1c68131171926ee26d8ba307120e5c5c689d7156926e612f8b4c935f))) (q (ReplayFast.packedGroup 6 0x87439f40ad99fe070c60340a3815a04fc28280111caa01f440380b3014619b43d68ec10612217a0c9c173023502b609f8505002239540fa819d036602b403e8355180e36ec014804d00ce1a6435181931fd6316a0c9c5050022029c72a413f8a0a004472a81f5033a06cc0568ed3043201f409f8bc717de30ac0168fa50a3e403a09fc029009a019c34c86a30c3231bc7d28d66815b01f4282801106a60d5460c8df9005202b46db8e551da607d46318e0b01cf01ec28f8682815b0d4c60c802900fa382c28280111caa07d41a983551bf214542b28e3d0c2e188c4b58e0c80fb1454282835106a60d541ab80e700fa0e340148df91c06064c2c8813f015a36dc1068fcb077210ec6558f270aaa173a056c35306a204fc03e838d015a039a0c9c07d071a0d4c1a880e70a0a14342ad81d71b2e066c6db813f015b0d4c0148505002239540fa8ed30432318c4cd8d5e80fb039c056835306a2141400883551832307c03e835d005a2f1c25c81b303ae07346018be707a61b2436a87690356412472a82d51da6064c4bf8251180d06ae1a983510a0a00442c883fb027d066e19a811a80fb0d5460f83571846039c1a983510a0a143403e81b30ab6066c2c881f5027e06ac7e58f271de22f3a03ec3531832039c1ab807d039a18d47af83e909771f641b687d280fb0d5460f83531832039c05683510a0a00445f383d30d921da403e8591027e147c1fdc5650aee07d472a407d86a630645f383d30d921b54365804f02ee0d5460f835718460d4428283470a1a00442ad904903ae300c72a819305aa25fc06182510d1e301c03e821917dd0b5628280111caa07d41aa8c1f0a2a007412682c703c62fbc147c21b0165064e28a801d10021784147824d03ca206a073c0ad06a60d4457f84bb03260fec073838d17ce0f4c36286b91326082409f40e783260fec1a8835315fe149c25d83551bf20b5407381dd1b2e186c3e442d583260d4c6a483551bf20d4457f85270976141428685570b2204fc10485651d1a264a073c35106a62bfc0c98b8b06ae380c1fd84bb0dae145400e85050a1a17f43018e0d0b42039c13082731aea36dc125824d05720b542ad8599131d064e25d835106a62bfc282850d06aa0d5c0c981d112ea156c2fe8591027e08240d5838d1bf20ee47e541ab86aa0d5c6118c1f115e30b20c9c35106a62bfc29384bb015a0d540d5838d038637e46cb81930c3709ac136825304ca32ac7068d751b6e402416982c70c36357a0d5c35106a62bfc29384bb06aa307c60181c1035609ac136825304ca2f3c616897f180e402416982c717de186e0fb8ebb032106ae1a8835315fe070405681938f9206ac40040ad86a60d4400b850d06ae09f40c98aff015a306430d81b103a20fa408d8c0305320a84404805f06da119c406461b86a60d4428a827d003a092c0c98aff015a25fc29384bb0a0a190432f82611faa30b20c9c51504fa007412585050022067431a81d70c8102b61ab8353071a380c28a827d003a092c6ba85a500520d4474b8505038602b432080e704c23f5470640e78a4e0d4c1aa8df906a20d5c30d819320921afc2f285fd0ede19aa056c1c30a4e0d5c1a9838d1c06145413e801d049635d4061817b06aa37e40148017068e14340d881d107d2046c6cb82990542017c404861b0326204c35c84670b0202b4073880c8cd70ee42df8e0c8cbf0d4c60c83fb17ce064c35c86c5012d19061a98641071a35d46cb827f1a9119061a8835312fe300c13f8be68c6b005c2868621839a06c230dc5911c16082436c45879cca078a2a9c31b10a513961a888070a2a0074410824b1ae2098412f82431be632844178515003a141400885d111ba038a25dc02900662f8225cc505002206721fdcbdf036a154a1efc58107b70fa443543d38a7a1e4a1c1c0970d26406a18dc35106ae320c6f98315998a10ec718431190563d7c443430f840638fa186c351098e02941e9430588da23b2167c3f705670d4c1aa8738844703bc50b41a586a60d542c383fb07c1046e08d8223034a200c08d8223034a1eac1ab8355056604cc423811f109e182c16788490cc20c240b883da859f272c500811b0446069419587e906aa1eac427830907d221041a982ce8567046c11181a50f56213c18483e91082006c289835306aa0c941598a010fd207cc2ed82cf909615d46dc8dbd07aa10046e142b38236088c0d2882d109e1eac1f488410036144c1a8835510920e0c1f583f11096176c39781f285171ea43e1829d0f4d069628a801d05160c3412680170a1a3fcc14682b3036239a40d242b38d6e22dc74c8649043a08c2145c28b057e1dcc824428b8c4208c4119828b002e14340d882b3051a0b4c19f428b8036144c19481f313720d0a111c11b0446184476083110036144c18d81f30462195c7a18677068a0074286813502da1adc14542239e66088a158c4b913bd088e42182b10116212408d87ab0962088c1a8835513e20b3c1e4883f02361eac25d8847023e12c43f4817107d221041f689cd07be0c1440142cf811621241a8835306aa0d5c0588403078a212c41f84970cd6273436d88471ed20b9431a8f630ce211aa158c84902361eac25882230fd205c41a88355129e1cfc1e684bb10960fac42384e5023e1d547528803060a3b22111c11b0f5621240b8835106aa) (q (ReplayFast.packedGroup 6 0x78c1a3815f0e3a065435c87351fb610641b98375074e13f20afc351031e37cc1a6824106a6374c03185050a1a0d746c789131a1a3504492815f0351063e1ab83511bce0d341208d0d06aa376c1a98dd303c6018c28283470a1a1494130841519420d746c783e7031e244c49243e786ae0d446f3824100c6141428686b90dbe156413f89131a810d760828062869b0d4468683571bce0d546ed83531ba6078c1a38d7107ce37cc20a834d04da0d721a6c351068e078c1a98dd306aa376c1ab8de71a1a35c41f38df3082a168429281750a2a0074125824d1ebe0b1c4068373069a356c1a885151ae2007412682d31b62066c1ae441b8382063a20ac5a10a4a05d4017875101821ae436187350832106c1b983750ec60e9e1d3868487cf0d4416a83e71942343438e81e30a2a0074282835306aa0d5c125824d1ebe04cc272902d082a09ac15d8d8e882b0d5c1aa813306a2379c6ed83531ba60d1c407880d082a0dcc6f884eb82ea14842b28f6f032913961a88d0d02ea0d5c6f383551bb60d4c6e982d503c60d1c3178db11be209c42908565101e20340ca841506e63dba1f3c515003a1414008859f0ba106a6027853d035209f413f8a951ae10b5616a81e300c60d441a9835506ae0f9c6868d1f1a323bdc1c48d230162310425cc02d00f6023c35387130146417a22dc35506ae21cc4ef8129092e21f432284eb13b90f9e16a81e300c60174282850d06a601d425c845b0ab615747c483e70bbe046c28e84e50866152c3ed87d309760fb40b9866f0e55152e1528fa889cb0d4c1ab84e51c0514761a983e706a2374c272c1c1097512e60f1807786a60d5c03180ff08ca041403a8515003a1414286855b0aba0f9c2fe82bb0636092c405886f00ee218222dc50506a214341aa83571b1e366c72180330ab616447e58daa85ab078c031835106a60d546968def1c12387c2938033071238a40588c6d00f6023c35386a50e261b041b38191121207040828da8858b145428285d1063507fe22d87e283c70b1417281ff0a2a0074282851306a214341aa84b903c6131418b831f00c2131c12687e30c3a1fc408d82d504a6152c62241e38a2a14142e8814b03c620744058811063612bc05689c883c7018c0f181050aa512e628a801d0a0a004407184b90ba2154a25cc011003a038c2a982c500c60d441aa862f07a202c41e441e38a2a00741a8835503c609b41298d7f1c4237cc126901b058e0b4c38485871ad1078e28a801d06a20d541fe8d8f049a406c16382d30e1239940f143fd9ada09846d641e39b36078c6aa42c583fe0d441628db120361c4c38686c30ed20ff41aa8dbb06a236c428a85050ba2185c0638dc887fb372c1a88db11fc6018c136875107f7360c0828c96858b07fc162880704ca09c41ae901b0e1a1da41fb827104e6145400e85050022038c2e88cc487ef007400883550c2e038c65880c719850f7605383d086bb018c1a883239b1e041465042d586aa0d5c6be8d7b091a35e2162c1ff00c60d441aa82d5058a376c80d87130d863f8c13282711b36041465842d580c60d441ab8de720361c4c3618fe304ca09c46d2810519710b160ff82c5100e0994139827100c6145428284c70ba233140828dac858b04a43fa806306a237bc80d87130d863f8c13282711b52041466042b9820a31ea0ffc1ff058a33fc1aa8d1f06a2343428a85051a5e159471e86170c4634c42e585fd05710b1667f83511a1a018c0188c7b020a0ae60cd8cee83ff214c09fc01d06a200441ab8ef70b8e038c0a88d2c815b007400890568147147c697407d86aa0d5c70c843b1961018e03e850506a200446f8806303ea082472a8d0c80c70d441aa807d1bb6018c1a9850d1be2159428285570b2202b40d98c0f06ae379c6e98347014634340e68d4102ee14f409f8df30b421474743413f80fa0d441a980ad181e06cc031850d1be214142ab859106aa376c2b280a31a1a07346a0813f1ba6145400e81ff0c2e15e43b386c507a609f413f824b1ae107fe03185150a0a172a051c027014504fe03180ad03660d4403e8c0f06aa376c282850d1b1e155c0eb85911a1a009c6f885650412028e2908e8d0321018e1a8807d027e343405685550a2a00740318d8f0bfa0ae408d8df309ca092c2928d7104c2204c11c80a280c70d4403e813f1a1a0074008819b1b62018c62f8e93052e04520a1c5211be1018e1a8807d181e009c05681b306a6374c02683551bb6081c03d808f0d421a5c031413f815a0d4403e8c0f06aa376c282801103ae363c0cd8db11caa3b4c0fa821918be37c46ad80230f8e3faa056c35100fa303c2828011015a070c0ce8d0c815b0d441a9807d1ba6141428687d10dae156c2ae83f70bbe12ea051c1b306a60d4403e8c0f1ba601340eb81d115fe3504013853d028501f608d807d014602b40d587ec815b0d4c1aa823910b60ff4201885103fe1bb417f87ac814701f405681b306a604fc051852705aa2f1c1918c628147028c03e835317c2346402686191a5d04fe03e813f142a0b9416280a70fd90b16045823910b602947c487ad058a2162184c35506ae347c2468d2885ab081c3be413f858e04fc0d5c0a7016504fe051807d003a005c00d851300221fac0f983dc815b028c03e835106aa1f4411d823510b61fb42ed88150d7620bc3d682eb015a) (ReplayFast.packedGroup 6 0xa6441042b990ee261442c42af88ea11bc42941a98e8a06a2156c32d023508d644581331071078e2c083e910cd06a6282850d1d32156a0c6c18d110221bc42a847f110a100433d418d90de11ec42a418b8d6a1fda0b2c86f110a11f4261888082bf130c3e0415b88e611e4429414790de261442a414388da02b209fc1c31d21038641a813310fd02b61a98357108901de4008f5f1019001e0058351000e04fc03b80ad19de363c2938033028d02b64058063020a0d441ab815f121210dc2268de680ef02b403b806301c204fc40540e1820a0c6a03bc13f000e002c1a8835719de363c6d28dad0a4e00cc2d284390b7e3a8c3bc871120be01da056c007028603840ad80ad1b05056e0058cef040a000a070c14306ae0d44003844719263694061800b19de363c29383531b2e04fc6a880e1071206cc0518da0828704fc2fe805e827f001c12085150a0a04fc12c825f04c2056c0b2818b015a18bc0a18c928317018c1fe81051989059609f825f000606340c5800702be0d740a3c35106aa0d5c6c78da51b3636a4721814682bf0d441aa8357194232c465c8cc1091a10cc22d415b87f6018a0a3cf01201504fe00382410016018c677813f19fe04146bb413f8016001c6778063027e051c69882630571051e28a85050c5e050e2fe85ca827f002c09f83571a520d5468f835102863432003c00b06a20d541ab800704a209541298cff18f6343468f8d29027e02b40a1cd2d0612402c1d78d2e800f001c0a1800281f7149c0ad400782ca051c1208063000e057c0d4400780160d4c1ab80071a5203ec68c40078a4e00cc003815a8353002c1ab8ccb1a9e149c2ac86c702b5059600180170a1a09f408d823902ca1f740cac1b11cd1059613f800b0006018c0e98ccb0412354a0a3c06306a2051c13e827f1a82074c28b414786a2051c1ab8de706a6374c12080630ab21b8472d83d31a82057e0e987df1dfa1f2a0a3c351001607046864143846a046a07dc5590dc2396c1e9400b8a0a0044005819c80fb0e241ea89a70e463f9a001c0030a0a00440ce800300170764031400383c6000c005807d00ef018c1a980fb00ee365c62883891d0103ee03183531a3231041c480b11a4501f6005800303c6018c282850d01f60e240a18cef1a46076c03e414383c6000c07d83890016018c1aa81431c2a366c0ed80a28287000c293802d00160b54031807b011e1a9c389905f028604145af81468287002c0f1835106ae01dc22340fb800600b41a983551bf201ec047800306a63464293800b1b2e0d5c70180630d4e1c4c7e381051955028e282850d00fb100c2ad400b833601f400580a309ea01f400182d506ae00cc0e081910d821a9438880fb0c2e050c6e4862f1c76168471740fb89ea000c1b3800305aa078c1a9835701f6380c1c48e25078a3fac63440fb8b42057a03ec00305aa0d5468f8dbb0a4e00cc0e081910d821c441b380ad00f9002e0cd8003001603ec0ca816509710656001802d0a4e070472b819081f7000c16a81e3032a149c01980fa832b0d4c68c8c4107120f1469140fb8c2e000c16a81e301f6031c73d814281f70d4c705838901f5050e00180c706ce1db40b286c30382064207dce2b078a31ba005c00b0286066c00182d503c6018c1a38353014605d429380330382064435c86c10e2a13f435287111fd603ec6db8c5b071202c46e040fb8a2a14141a8835306ae0d9c07d83890ba20ee207dc0fb06de14dc1b9853906ae0d9c1d4848b099e06540a983c5099238945cf867b044610e424787651109065628a850506ae174429940fb86a6318c1e28dfe8147000c16a81e306a634641c48d23014605941e280fb1881059609f8cfe81f700b453883668017159469780030336159407d84f3006607040c886c10d7a1c443b4800b04da09ac00182d506ce05940afc5150a0a0b142e880ad1b9503ee1ab8e2e801703ec06180090006070401984f303221afc378800b0d721c542b685650286066c16a84a106aa0d5c7d4840d08220eac269811b02be1754231887f0266184441a82cd110d03ee001803309e607040c886b90e6a0b5435f86f101f6046c00581430336018c0af85d508c6065415785d7101906562ee80750fb1059626383f682bf15a42b585650942018c32187970eee1d6c3158d3f02be1304408415f80ea1f820a1c33b023503ee26884cf0839002e198832d0559000e0a1835706a2379c001840f02ca0b54686815f02ea0d546ed81e300c60d1c1a98df101f60414290856508ca363c0d484fd0d72106a001c16505aa0d44686801d069a0d440f18d0d1be2059416a814302be0d1c1a98dd306aa376c1ab8de70006159400e800b00f60c8a001c5650a4200240018413032a13ac35c836f0e2a0ec21a6c02b0647390462f400b82ea0c8c1b8836d00161a1439d86b906990c8e0ba83b106461ca439383750d861a341a6cfe108390c8e0058729076105960f182d506a20d4c6e983551bb60d5c6f38d0d0286057c38e8165063506a61a883531ba60dbc1b9818f87d2218a0b2c5150a0a0d1c1a883570b9e177c0b2880d06e6102c275415f86a2057c650831b058a09c43178db082bf018c1a880ad020a36c41328d8e82870d446868063069a050c129825f0645050e1a88d0d02860d5c1a88de7069a030c2d28d0d02ea0d546ed83531ba6))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c7af860d02e20bd40b74171822e1224001416f83261e8a0adc11d0016017c1a9835710fa1f0c0ad8f5f110e052c44b879f0b1e22420adc00b023a1f0c0f081a5001620ac08e87c302de017c0ad887d065e133433381fb1122048425181710ea61d243b084930922073c2078569094605c43ab877f0f420d1c1a883530b060f6408d82e90542057c2db84391d0a375a0d2c00b023a1f0c2c781a483f7002c08e858f0f850696005811d0f8606940f0c14b112d069600588911056017c43e84a302e21d7c382811b05421d3a0b8c667022e137c159885e82df0d541ab86090c1e3fa4448411d823a002c02f816f112e05c408b866710fa069427187551d4a0bbc40e416f80be002c08e81e102de19a408d41e186aa0d5c304860f0bd222420b7c00b023a05bc0e7c3e910d905be005811d02de272c44d416f89a6017c197800b023a21f40d2815b0b021e5c37d816f096e22443c481c98446221a0d2c4a1096205bc44b411d826e0474250816f13b9047617b805f0cba18340058117023a02542a6880b0c521e443bf85eb028f0a9c08d411d8a2a141400585c900be0bdc2d98137058e0d441ab811d19360c94199811a823b04dc198400b8c22002a07bc3ff2091025602f835306ae0722005d04900160ffc1a8835509820f22005c05f012a002c44580f70fe20d441aa80a70e7d03de333811706a20d54201873f056a0f2404587b909420474179837e80170254201805f001606a430784cf0ce60b1c197835106aa0f241e684a1098e022c08d8669028e1abc4f787608017002c15a811700be1ecc253811b01ee202a005c2c70a2a141400d851306a20d4c1aa83570946069426383d1015607cc005846b0b9e3bfa005c1170006002c6b28d2d040238da0d2c4a300be1e7c08b835306ae06943da8f5f0f4e1dc408d41a589460484307805f022e0d441aa8171059a1d4c3aa86f30e923a94249849105de1044207811b05d63c647ab8e9d0ed60b4421d807b0542377c0fd81e10dc6091204ac05f022e0d4c1ab8665012a21e4449888d0f3e128c4418f5f1052069426f87570efe046c2ec811705421dac2f582e905d616c43fc86370f7d06961a9835507d60f8c16a885a812b199404a88731116045c0d287b902e212c478287551d4a0bbc40741a5898e046c11c83110fe102563078095099e199402f8877055e16e4408413d8812127204ac66500be045c1f4813d0b0221843cf84a3023602540b2413d8cca017c1a98357027a06940e4c5d70bb208ba0d2c32f022e0b2415a87b2827b199409e83f10c1e133c197805f022e128c26f87530eaa1d8475285d5034a0c340a1817105de01da0d2c11706a60d5c23580630006002c184413d87d2183c267832f00be045c430879f094605942ec876105921d4c3d784df07d60c3202fc05f1132046c11c81a5112a1334187875300be199444c83df055a07243b085d5022e0d4c1ab813c8393046c0e4888f0c1e20ec305889d00be226428a85050a26143411c81cf0c3d0c3e0d2889510f6072444784a300be199444c811709be0fc41ed41c98392163c3e041c990f6069444a8611113a0d5c1aa813310761834197805f11320f7c33284cd022e0d4c0b88f0505ee1d4c0e487610aea175409ec46b0005017e0d2889510f6045c1aa83570b22017c099861110762274330813d097a1f040b88f0505ee04743a981c9083e1bcc18786ce827b069444a805f0c22227443d84af0a2a14142e4835706aa045c1a984970c9a272202fc499111e1454282832d098e173c3e0811f034a22540b8887b09460b3c435811706620c6c02f80d9027a1abc75287490eaa3c14270863b0e961d741ea8322827b19cc1a98357027a0b9432686328663007400880e2865b0694264835106aa029439f41a5a092267c26084b7111e088c0d2888486470d441a98cad087232720d2d0491d7e1f0443d889d096a145428285c907fe0694435835106a60d5c2048eb30e9a1cf4191832d10ba0db470384511ba10cb61a9835506ae32bc65a83d519510c8e82483ff034a21ac33f887b022e0d4c1ab80d708a613bc42e810706da37f41cb8c1686230d441aa83dc861302c472242d587da0fcc43442cd8cce411a0adc35306ae175c0ad42b385660fcc44d42c585fa0a9c3a7407786a60d5c2eb85d900ed0ace1f583ed056621b2157c1a9055a045c0f1876483530d4c1ab85d70bb2284a0c6c4d1099e21fa0b7c401060d05961a9835710463d7c431415f8cce045c1a983570bd6034c0adc5d90621050e1a983570bae1764505411788da02b40ad846d022e057c7bc8877028606320afc15f0319056e157818c828711c442c41178352056c08b81430d660f144b441178286056c3598117035205bc23a885b02360ae411d87d105860f144b082c502c90ae61a9835507d60fc4158c3e310a105be0ad82b882cb0d4c1ab8d9308aa367a0afc15f10ba11cc429415f88f2250a0adc15b059a06a20adc143022e06a404584a102b6057c25b84c1111e046c44e887b023e05bc75983030f29056e0a1815b022d051e3de8f571071045e08d8147101a06a416681a90116128423688850cd20a9c08b84c505621ed43c7887e822f22140d4808b0942221c08b81650f69045e17e85b5054e19a41aa835702de17c436e8117023e182424f887e859b0f1433d42c5900e) (q (ReplayFast.packedGroup 6 0x225c07b805f06ae0d54005883d026622440488077110e1024056808d06a602541b68dfc80ef017c0948223112d017e094809100160d541ab805f095208d402f84a1133e412202fc1470a2a14142e4808d0122017c2d9815302b6088c06c860b00ed0366056800b01b20db450a40d986aa0d5c070407782a6045c28a85050b920234048805f0b66036408e80ad02b60f6432e84d30c521e2c03b876081b32edc5de84e9174901de048808d0a2a14142e4805f022e00741a8801106ae052c03b80e302860c6c71980d909d232da0adc11706a20d4c1ab83b91c2213a470041538122017c2d9865d0252002c08b835506ae20e40d481331116182c31487910efe067c08d82a71021051e0a3812902360bf4408414782360bf4181814b0f4904a60a9811700be02340488147095e04a43ab877f0a9a199c2f3807700bd054e08b805f011a02440a384af02521d7c38282c50235051e2a68091011a002c02f811706aa0d5c41e81331122128c09487570efe057c0a3881c815b024402f80ad0b66073a056c153015a0244046800b00be045c1aa835710da20c44338133095e04a443287570ea61d0c3bf874902b605942eb840908ba058477a415b8cba045c2ec85e6815b02b40a9c2cf209102b607b8091011a145428285c90016017c1aa835710da20c42d981331c4e2194204822310c50256048808d0a2a14142e4800b00be0d5c42f816f0b66389a048c09107d22182048c853011a21f40a980910b0202b2048c2ad06ae0d540058833026621cc30584cf00be197404a81170f2e1d1c3988091044621ba0a9c87d06ae0d540058833026621cc02f808d022e21dc25281290ebe1c1408d82c510150236005805f022e0d441aa835707d60234419887d02661974439815310ee056c3d984c90796022c0538f6906161fba0adc35507d60d4405283cc82a702341f5835306aa054c1f1886082a7214c1f780ad939621e2046c5150a0a1724005815d02a6056c04680ad071205c2056c43b0016045c1a8835306ae0ee46568107044630741cb816e811b02b4046800b06aa0d5c264848b026620e41f4883107da28520adc153015a02340ad83eb0a2a14142e4800b06a60d541ab8e0707aa0634264813307c620c20c6c05f031a19740ae835302a6145428285c906ae381c1c4815b07aa2ebc04683eb00160d541118a1510a21eb442a83e10bae15fc140418d82ba0d4c0a985150a0a17241ab818d1c0d054e0ae85150a0a172402f811706a20d4c1ab85b30872114442f8389072e0ee46548107182d02b61f5815d02b6145428285c9015a0f541c4835306aa0ac2056c35306ae02b422584391c0902b61a983571c0e10cc708408d941e15340ae85150a0a1724056808d01ae0d5c08b8e3107d60d441aa818f184e042c2d783cd06ae054c0cd8dc6831f0d4c1ab8e070712013471a851f0f3902360ae83530a2a14142e48357015a381c1c481171c6204dc0ad8cbf029e31ac03d802d020e309c026808c815b12f4261815d02b6145428285c9087606940c98409031e0b3c1a98863015a21441c48397195a041c60e41a587d60d441a9835507aa32b40a783cc82bb153428a85050b920d440ae8a0f06aa0fac1a98de51bb21434261818f059e21441c8855d00ea30520c7c3e910ce0b54428415d82b60fac28a85050b92017c1a8835306aa05740c781a5039216cc3e1849b095637541ea83e310d907261a883571bea37b424687b9096a126a0d2c5150a0a1724005805f06a220f441b85b3095237d20c7c5150a0a1724005805f06a20d4c1aa835702660f8c41e88310b6637920aec15b0a2a14142e4805f06a20d4c1ab815d1bda37442d983d5039d05761f585150a0a1724005835106a60d541ab815d1bca063c264813307d220c20c7c3510a2a14142e4815d06aa0fac1a98de5096e088c0c7840903270fa4432418f86a20d541f583531bca063a0aec00b00be0d541ab85b3107a04cc44884c9081207220adc5150a0a17241a8835502b615346f0415b8a2a14142e483550a9a05741ab8e1d0866056c21d8cb302a236fc08b8e210212066c6ce415d80be0d4c1aa835702ba16cc21c8df7031b0e2442f415d82ba145428285c900160d4c1aa83571c3a37ec219838902b613240b8c22302df21542048a1482bb145428285c90016017c1a9835506ae122c099883d0b6637ec1c48a1482b70d441aa83571bba386c21c8e228253199c26f411d822e0d5470b8e2309d23882005c00b029604a2005c15b00be04743d985b30a2a141400585c9058e00741a8801106ae038c12687a505e20a2c64d828d064904a60ad811d00be04a43de818d0f6504a60ad81710252057443b888b095205ba0aec1710252056c02f819310e612940ae8825053a202a0c9c05f031a056a0b8c4a100be056c08b84bd02ba064c43b882502e2046a0c9c4a1097a017c0ad816f031b046c3068173103105c617682a10ed505be0ad805f02ba209c14e881082bb017c0ad865d0c1a045c1a983571ebe05bc04a887710e621bc09083e910c2057437c870302360bb43a782ab05a21f540ef881a82bb1d6c3a386fb09c6137c78a815d07aa117a0b7c35306ae3d7c0c6805f02b6197430685150a0a002c2e4832f06aa16cc0b788810352222c46184090df63874703879707b2078c43382cf112505be0ad805f06a6) (ReplayFast.packedGroup 6 0x195406b80d30522402431840d389b226a44ac866f0c1e05cc0fe896d052e1d3c38086fd0efe1bcc74e82bb056e26c40cc847701a609840f24121935a0c7c54340f184420b9409b84a109aa13640b484cb09b6185c252860b135a29bc53b80ab1dc60c640ab8a2b13fa290406b8ff9065e048433182270e5a288c07881a1070e062411481e1050e08d409d881720220984117900c827711541ea845707ae04ec24a4229865e05ac265865516ba0a44810824107ae116437a8e9c831308a426c84db070e06847fc84d513fa08e45c48ff5170e12345c281d1102e02241da893320222ccc5ba8b8f0312401211cc4d909aa29dc26d8a6f06da296211acb4908aa2d0a078c16b09aa195414a82411d3a1bdc37480f111762a120f0c287102e042458681e1045f17f42e6422989b2135453b84db14de05ac32a8293034229641b69020844f13541528e991265088e26a84d909ae26dc4de84091359088625081691f0507fe26a84d909ae2a4c54b8409150d07f62ee829904860a0c19e41fb976209845a441e183c22ee20f2cb0d20262b620f1cae10c0a2bba0f0c2611695073e5a78263178107265d88277161506a60d48af515b2098456f41a98ac62d4412f8b12834b16842d18b7b1efa2d020cfc96311762a520cdc03106c106562fe8f9a832705ac02d41598266043a0a5c9e713d611bc4f2405780ae05b208fc4db09ae135449489391276047c276891e824f049c0a5893a824f065447c8ec312221f5c0938299120222ec77e90091dca000e2a281ef0005049e7d98e4f1272065447c8ec3122216c406b84c702b21c04374812704f6090446e8efd120a064c48041959d8624440b984dd1f66393c49c8f27127e24bc00b88f909460a9c48c876b0ebe0b9417c870511ce05640a7822883271f3476841598e9e049e17282f905ce239c482812702b1063e10380271cae245a0c6c69106f504a62a2817f0a5217e473785a70ade0472051c5450251023604680a282e30a9c3cd87868007000c2e2412d800604b20b7c00312a1059600188aa82c3000c81e415f80061e12039c00300e50576001878c82b7000c81f415380063d92092c0030249051e00188fa8287000c74f413d80063b72099c0031ca103ce00180f2803f000c00f411d8006146208dc68b206501f628f807c822f19bc27340f781d6265201dcf9f0075038604080e0812700b404940ef8a0e143c2ad40d981de11a2056c6490689025604a88890f7612ac43a4095812a1edc25187b0812b129c2588870812318140ee408d8e821e22031c1fd1a05018603f80b6803b15140e98ee6803711842a7401786d240ba005cc830f320c1418a4007895612d42588a968007002c00187e3000e005c11d811a802f000c7b387c88023148c1b240038006002e00382390235000e00581170006005c0088487011a001a008c011002e045c001801d003602440058107021617ec1ce8c8e803b024400583510c0a02b41c68d8a802f018400b80630a2a00741ab83550266093424584a1000e0244005811710aa285425b885905720a143ab86ef0c7e3bf44104063822e000c005848710b2018400881170006001c42a885710a6102415c809100160d5c3028d9e80c326fc0054017860e004608b80030016121c08b8003002221dc0058357127a0244005835106ae005c08581070239005e42c800b00c20b0c00b4061800e16444fb401781221454282835106a60364204888b0c22225c2e885bb0f01004608d83eb0122045c62282e505fa0bec1738011002e1f0c7a8883c802f029c18884c7044e07943d4401183fe1ffc75c87e6800f046c0318011000e005c048800b022e0d541ab881308ce121c1618075112621e406c84ff121a226c09980f700c21ac2031c00b0aaa005a008c017012a002a003c0110a2a0074125800b0bca045c003801701220b0c6b64017802227dc00b850d0329006e08b80630122002c1a883530c0a2fec00d8bfc81c3087416c40ad81220d441a98d89072e364a00dc38917fd00460058091022e006c28982bb1dfa03b40708011000607d42ed81f305b6259a008c00b0bc20aec77e811b06a60d5c7af8091022e145400e84870b12004442c8853049a201c16384ff02de217c5ae8e8e8023002c24382bb1dfa046c008858907d2024428a801d06a20d5c126814713a616bc0a94011803a0044071800b0576041c06c80ad07d2121c77e811b06a60d5c7af80910a2a00742828351002209340ce813d028e1e040a984390285054e048811710ee21843f783791015051e2fd800a828702441a883531b122fec67481c3097504f600e831303ca1264720822081c3038400588bb0a0a1434094c1d30ab504762fd85ae81ef024408b835306aa31141f583e305a903860058efd05760d4c1ab8f5f0a2a00741aa885b01b22434099824c81b302441a8835306ae36546c6838d1801028e2ee813c8123046c00580910a0a14342ad89690146024619d83390122002c08b83571ece119c03a8063090e15542fa857307d202e41f580d904721f9414c87e281b321a408b882911261b9444140ad8aaa002a048c0910016046c05687ed04720252056cf67012102562aa885a81231f4408d82a5100d02361a9835507d60fbc1f983e310cd01de1e98fd101f5002e82484030b122674005405f88062672005c12900be))) (q (ReplayFast.packedGroup 6 0x85c08380e315460084022804d160a08bc03484391ef5085e08f82cf000e03d40f58b1304d22c0c0a8812701920a5c10b41eb823e0b3c09380c9000e03d4129829704da09948068b7302a207ac10bc16b059107ae00380f502a2041c72080e315722f0456b8045042a2e0c1c6877c824f0a3414a8b50823f034c14b816b2046094c14b865502d60954149854505ba14a414885ad023a001c07a85ab0ca213640b4811f161a2c2c56c9011200203248048455160639041708b11157a07ac10b8fb911cd047e26c84db052e19540b5825505260e1c14885ad04ca0b344d0800701ea16ac26c862f055a2dbc5b48b6d08aa049c497811f11490b3614b865502d609547dc829284ab0a5c0b582b90221094e14b800701ea0b3415682cf0c5e0954135825305a22b7a12ac297059a0ab400380f5059e18bc56c825515f60b462d689a0859f0b3c589826f15b10b3e135826d15e90b3614b865502d606841498177000e03d426a84d71ff20ae414684291f3a0b34136826517622d445c88b8316e60d3c06482490a7a149c0a8824b05a613245e0859d1676185c2b382011d090b3615c828d000e03d47fc8b0b16262bec58282690192092421c8b031c820b1c1698abd15f21b4458842c981c600dc08942b9852e001c07a8a952002407457d825116050ade5dc826d16190ad61c08aae8567098c64242b1873a2c420cdc52d039a3ad206ec0dd03350abe157803100522a82157cae5004a2ab2156c2ad055e2b841328ae2855f09ac1388b52855b2bf456c826716050aae5858fbf15b10a9e1ce810c8543136426d8380853b1514310429584da2bea146c25704a62c4a145c73520610a2622a82230e2e1b9a142c0b3014e3ffa11cc23915660e345be4283961a09ac577428181aa2e220ffc1ff16e609645a8427ba09a007a121cab904c22a9a11cc39307162ab2117d01115460e34582422995560e345b4422795662a94558822388aa3a6a110cb7d164a2acc0dc877c83ff09841398b3e837b06f455181b5154906f60de81c315ed07f626b84d9035203540e48aec836316842d1803b80762c2a065c5650ace2c240448af88157136426b8b4501aa2e4a054c4d909ae2d3c06a8bac814708fc79e80fa812b16742d080cb161500ee7be8afa802708245da4007800e034c04a8013007605ac03a8112812b004c01d865703a208ca009c0130342195c11940138366001c294801303fa3c8404a80a3162e070457b409588060f3a009c1b3000e14a40098aa5012a17f405540958366001c2948f0b000e05ac7d14013800e05ac0ff8fa303fe06cc003852909aa135c054809502d6195477c8f2712c60a441108545036200340098f0d02c9088658b81c515ed07fe0d981fd800e17f429480ab8b9e001c2fe8736807700ec05484d509ae02aa0f0c4d509b2005c49a40ab914624cc25389308077001c26a84d9007610dc21580ab0a6a14bc7cc8aee83132d145a383d5168502ae01d843308562df406980068077001c2d5803b16f6113421f8aed01562ea201dc0070b5614bc01d8f9915d900ee00385ab0076110a0b8c04501c5001e00384a10ca2192c31840078152001c0b88570800f135426b80070312128c25488d48313135c26a800711a612bc46841718152135426b8171119623320b8c4d509ae12cc2568a7c82af14b476940a9894205a40548ec68277136426b80bd0182108c5d841218b3a16842d18ef3169102a60548221029a07d44a98121094212fc0448f9907a10486250852b07a2022425f40f195a2081c58640d38bf63c32055cff91e1a17ec7ce8bb108962dea054c13b01a6048425480f10942194432584d502d2055c05480ab138e088c31885ab15da11347a68b7a827703c4069822102d6135432a8ff902760c7c18e822312be26340b88b5d05320a944b988eb0526074c312417189aa13644db8171138a17f43028bb108822ea20b8c473031104ee7fc8221029a034c09084a901e213544e381ff14220c6409d8b5d02e206260848ba882e3136426a8a9308e611040b88a9c8277135452782a51d32252a090c0f101a6088425084d502d2135c4de80ab1dc60c6418f81571412292409082a51d322502090c4d709aa282454b85bb1ff2048409d842b16ba05c62fe8bb0827705ac0b4813b12ce17ec5b2413b89ae13545048a2f057604241248a2704862d2a090c4d509b2135c54585cd16ca04245dc40f181a6088426b84af0946048409d80f102e2270418c8a4a82e30c7c18e898a8277136426b8a8f063e26d2090ca0d063e2572078c0d308de128c11082e501e20c7c26b84db1346048414489988243135c32a8299054a25c42b988e881e3034c23784a3095e088417284d7138202ac0788c45054a3a644a240f187d63b7a069c2210942135426c84d709b6034c53e89ab14da29d47718319063e28a44fd8a3f150205cc7c68a2101e224c4152812114fe22ec15d81a120420db452b412182e611dc2eb817081e319542b940d384420b9425084d502d203c409080d3136602ac771831902ae28b45018a4502760a9474c89368277291426c8a7b140619bc307817303fa28940b586550e9e1bf43798e9d04820a4414a8efd03c211dc54440d3894205a47638221063e0b9418e898709b226a44ac84d501e20484337831712fa183c0b981fd12da1284328816b0c96) (q (ReplayFast.packedGroup 6 0x47c06387090d0e030c57b81d10a8a0a1c77380ae818f000c49681268187003c1398275023e00fc0498b0509b602bc4eb8b070716088a05dc1d117a902be139800f154600fc1398093160a00a413a804303ca24b41cc87090e261a1c34e80af2022013403240af844606f2049c27304ea2b64001800701ea0f1c08281a0807f003c01b8b0b176209cc5b64037880e16ac7fc81fc801f008c01b800f0b5600967be8b50801f00dc0018023001e2d445a48b3f03aa14c45538003102e008c56f802501820d3c0eb8ecf033206745a081f5001a00fc1508ac3168604e41c6804d01262cb40448b4501ce2d3a007c0370006205c3288169018602ec170839d03ae14b47678199033a0abc0fa800d001e00fc15080af17222bd45d88ad716762ae45c1834b009a030409c809382f21a7c04940bb8176077c01b8003102e0e740eb852d1d9e06640ce82af03ea003415080c7206a2b5c55c8b83178206fc07340c7812a000a061c03700062dcc04ac5ad032900de001881709b2135c04a80d5006d02ee00186570436065c0e58232812b008c59f827515bd00de296800303ae067400682a1007e06640fa839d102e3b3c157803704ea2db45558b67158e2da4114834f018210f4291804d06ca1c2438986a702f22cc40448feb16d500de296800303ae067400682a1033207d41ce88171d9e0abc5718aa115ca2b9c576852308720e341b2870d0ed22bcc2918623018e3f6480c40038046010c328816b02d2195459e800316ca00dc5a9827304ea2bf4570839d0a5a3d740cd829304920a3c17040378086000c5b28023167a001c07a809515fa09dc57080c902a200dc0b88b54806f010c5b1864b068a00dc597800701ea000c5b2809515fa09dc570815109ae13640118b3d01aa2d7421c80bb158a089436882c7064102ee021809515fa008c59e800316ca09dc57080c9000e390407a40378086000c5b2809515fa09dc5708023167a0b4c32a816b04920a4c0448b59000e03d40a880c90cae192c1a28321043a2b145b1818f155200dc0288146812b195c04a82190332073411940958cae08c2001c16b0006034c08840038a52010c0118b3d0b5a060c00380f50ca205ac0b4865520022a54804829305c2258c00185d08047010c0b5802304ba096c12c80bb012a2bf41ce81130046096c12c804304ba034c05dc17d15e902562fe8f0d02d6025440b81d5021d02562fe8ad9161a041455184d509b210a44568393160d008e120804302d6008c06b8263012a2d4c7c98b7303aa17fc08740958046097c1318241008605ac0b48655012a0a445b28afd0b5614c45ae80d312ce10c405d8b17039a0a74006819c8177010c1ce8aa90b562d742148b5707260a2204ac02304c6035c1208095073a14b40eb897712f63b4c767819d03ea003415080c301762b5a061c00701ea05ac7ee810e8177035c15781cf16762e0c55c81bf0a3e01e4341409581ae090400380f5035218bc2fe85290b9602ec00380f51fba40aa011c2410086001c07a801700462b8404a896f035102ee0ed8736812b0e7429681ea804705ec0218ff9012a064c5ae8afd069e030c1ce852d12a6066c5548ed304322d8c58b8ac5165e012c0118079017641720c9c043000e03d4800809502fa205c08f8193102e3fe4585842f020a2a8c0d08b05125a1c2439a9031037b10a458341a1800e03d405ac3c10169064e00380f5102e04140c983c71609064e5518ff9161610bc1cc8029125a1c2438987350d3a40c480881a1009606f4034417d96ca205c589409584c2001c07a900102a2010c5b28109177209047fc81fb09aa135c082824302fa2b5c264800701ea400430b8bc1042a148400380f503262e0c1e083bb08522e9c5cd80951721064e21683991d5e2984384828b201905f600380f5200204245dc8bc1000e03d410481c3078e1b4c5c14127820a2a8a08fc04303c9005e0218b5315c6005c0ff88171605005e571804316a604245b788170bfa2c0c0828b711556148410480270386064400b86c103a21a6c58c804b00d20e4c2148b68812b0f5472f401789aa13640f08017135e2522021c043012a0e741424043812a14b41ce811f0342049c0e281e904ae09a40f58297008619540b58293073a05f4328816903262cfa0f4c297012a14b40e28043024e19540b5811f03420a4c1ce817d0ca205a40f58b7304a22d440c9c0c904920b840f4801f0852064a0f5ced30165071614b816b054e02520dfcab917060e345c84127852e05ac04a852d073a3d74086411f812a14b408f81991eba0734595826f15b5047e04a800701ea047c137825704d2049c0cd8b150a762c62093c6571e6a2b8a08fc0950cae2cac0cd8af504ce3cd45b9411d800e03d476585cf0b5a2cfa04ac095023a034c08f8282823b0254294811c823f11b404a829702d614a40888095023b0a5c00380f50ca205ac0b486550572400416e8291052616b48048545023a07bc1704095852e192c1a282cf012a0a5c08f82a50552195432581070c0e0adc26a84d9148e1b345264095859e049c064811f0552001c07a81c516262a8c13481bf1606054400380f509aa135c26480e30c2e0084022822f0129071613681c5157102567fc8b0b16262c1404a84390b79047e00380f504a6047c1678ff9024e03240f58b0b162640441348b0302a2) (ReplayFast.packedGroup 6 0x135c06f90150b81049e0018023000216ac0ea8ba9161a10ec07888bc81b7000c01185270a462c340ea8bb880d3000c2d58f7d177200fc5a540458086008c000800709aa05a402282970216041416081e3174227ac4ea80e70ed62b44172813902aa22fa022c5e50006008c000864b0caa049c303810701b6011403488b8808b000c0008af515d610e402240db8046195432581270c0e041c2f284db09b219d40218003069200040b584d701b63df42118421052202f400c859d0a2200741d9814b15ea078c5738aeb016a2b6c57480e702f609fc0278abb206600b409b414b89b61364011867500060d240008031113e2e445d38b6516a22cac5cd80e702f609fc0278ad7048a04de03d868a81b7000c000800701ea135426b8bb115da148c2e1803108a2185c09b80da824f010c2d5800109b2135c2fd8ba913ce27a420489e4822f0e74586404581ce168455d802d1d45010e001804307160112034c51f0a462f02021c0030046001c07a84db13ae2e1c03480e715960edc5c28b8f00f6010c757406980060d64034842d024d010e001802d0046136c4eb80010e261a9c3618e83160e00e40fa808e8007000c7c88022804f041c01140038002195c32584d509b6000c4f589e3004e2de41f8859b13d9009e011839d00060004073802716ee02240d1822512a9009e0738ac902962e0c011839d160a1494001800109b6278c4678b7509b2279c1bb880509ae27a401381a5074a13f435c8e831701000e011804316fa233c5ba810b00060db45aa839d160a000426d8075038223d2001c0230086233c5ba800309b6136400089f307da008c02e864b07421c843ac8117068a276a0bac50b0a06156a021c14b00d2008c00084d909b6275c5ba804313f2135426d847506da29ba0b8c53d09f9054626c84d709b624ac49384091251052e069815116fa16ac5bd84db0046275c5ba84550002135426c8a0513f211ec0a541519f2a008a09fc0010e3104de09b84c8824f16ac5c4411f8c4e047638986c3040e3f8a073c007078a03d2071c007077e03d2063c70b0e66030e11b83f4817710e42288ba91ff22bba05ac4d909ae2a6a049cb0b1ff22b62034c44900d22e0c57a842d1ff22ec2034c449088a10bc5728ff916f5011600084d509b2052a021c00113c900fe29182b2806f09fc5a54023804602e200bc0011171000e00084d509b2136c4fa836d14090006000839d002e000c00088172051009e1a4834b16e9008e0038fbd01e9000600080178006003e26a84d90c0a1222000c001000e03d40b5803f021e0544013800f0006005c02180230192038c006804500d2024c222803705422c1a049c2a1172101a626c84db07320ad2022c2a116e900de15080bb155e298458e4023804e00fc01b800f00462d4457d8b4904862d04812842f07322982021c001000e03d40a88023008a038c06484291685005e000800701ea05ac01f810f02a2009c01b800f0046136426d836b0086005c1dd80450782038c0648b51169208d40c4842f14d5010e000800701ea054406b8037001e0b94011804309aa136426b8b13161609e421784550dd629d453b818b1191005e11c8017001e008c5a8824316821494026879c802f08e426b84d50002001c07a816b021e05442648617001e000c0648e4101c6003405d801700d2085456b8a9f1ff62afc5308ac880d32adc5c088a914c22ca200bc00f0046005c0548ab71702024c5944017978a08e40348017153e2b3c56480938372031a034cb2b154a2c8c58d804d125a115471e870909ee0df200bc239002e2ab45bd80690e36088a00bd01b002e1c240dc8687044d009e01f80010006008c00380f516962c340138aef02a2032472080e3176a2b440068045042a0a8405d8b8b0472088201fc003012600fc04ac10515dd00fe04a8093001e000c26d80b5035207f457a8ad9069e168421781750a4a275c0578ae715b6013c29e80c315ca00fc01989e11ed9030e26d89d715ce001c07a83c107762bcc5758ae90aca0e3c1ea818c816b04140014095800604140498aef001e136c0fe845513ae2b9a049c037001e136c0e4802713ae024c22a8b9104ee2c1a049c00f006e072421884d914aa00fe26c84d514ee136c535800105ca000c021800707da120419b8a79058228f2013c00f177209dc5864017842a1df2007c001000e03d44b78002800300042948003002e17f4007802312c63e4c0828ade802f00040018023002e025455340178002003c00180230bfa14a400b896315f5005e0e1803f000214a400185fd001e00dc01180270126035c4b1801716922d3c10980c681273e5c01fc0010a52000c2fe8023023a258c1388b4b02122b7a013c0010a52000c2fe8023023a258c1388b411f3e2b7a000c00f0006008c00380f5007e009c5898b5116e609c457a80c901262ee41028e4115ae041455c80b50186038c09b8bc10a420002063c42d07323e2a061c00d008a0a845c181bf085a3e2a05ac027001e070c589409395ea04240014027801e000c0498b0304ee2b8c013810916dd009e049800f160609dc5718003020a009a057c0510175009e049800701ea009c5b383c70169009e0498aab073224b4389869d001e2c0c01384d909b601a458c8387027e2da2034c027009606e40344093801e09cc0498b0504ea2b640118afb0006)))) (q (q (ReplayFast.packedGroup 6 0x3fe426d89d7001e000c0008013072a10b438c81c116b9004e0018033001e2ed40418b8b00260e2471e4011800a000c049842d1619002600480e3002e004400780030046136c4eb802507120e540838b8a804b136c01189d701c6005c0088ff9000600cc01a80010cae3cfc7b687090dbe00945c481b5163a05fc028801d04fa15640188b42804b005c00180331eda1c2436f868700023cfc07180111ff2008c0128b93006e2c7c0db8223008500de7fc80e31726008c01a80010cae05fc028801d04fa15645a28031819209ea012c00f0006005c0198f6d07aa1c2c399800f0006000406140118006149c002800f0046000426d8ae913ae00445734017800a000c00b851f0a462bcc0118b1103b23c9c5e04017801e000c01184db13ae005c1c48030802f136c01189d701c600d4002800f0006000432b8017003a09f40128b0716122b64049835f07aa1c2436f87150ab2235c57d8af9019202040b740258046074c32b8eab0461005e26d802313ae009400b8031808a2c1a012c04515ed005e0718045001e000c584835f1d16405a004c02300d2002456a4011847e0e241ea80c68013000c00783eb06b200047d4820100f62b02002c001000600c400280c1087600dc06e40058022136c01189d7006e000c018800f06b2000400b851f1d7a1c243438715007600142d58b8917260f5480b8565075a2c8c004905300ee11246a840058076000c0188037002e3af4384801117362ec400280248077000c0188037002e3af438986a700220e8c071803b206a231456b403b81c602240018031006e005c75e87130d4e16ac59b88c5159d005e008803b1781001605f800f0022136c01189d717220f5401b80010d0e1b7c38a9017000a2cac00b8244807716ac5d6400589f613e4002401784fa0072008c017002200ec05440118006148c01b803108a20d94384871509b6008c4eb84d909ae013c00b8011007600fc0718ff6807f003c1f584d909ae02ac46b818907aa0a0201dc003006e00fa008c003006e00fc0084005875a00141bd4011802e000c2918037006211441b287130d86000c000801104123f8a008c0110366003c1f5800306b201e404483cd1d5600ea00bc0030a46005a027c0030a4600dc018845106ca1c4c3618bcd009e022c00783eb00060d6403c807b81120f3203cc023073a2be2027c0030a4600dc018845106ca1c4c35380790406023a00bc037002d010e5ca810b16b100460218011006e000c01883610e0e39dc21d8077009e034c5894077977216ac5d44043806e010c02787130d5a0044001803101ae000458985ab161610ec1554043806e008c0218011085201dc00185230e120d2401181b11622032c03d81d315ee05dc0b8407b802206c400185230e1200dc1a484d909b6246c48f87cf06ee13f203bc011006e2c1c027c0230087076400783eb0cae192c26a84db1242246c1f8859b124500de0018031001e008c00084d909ae136c1c483950cea2e2c0698b9108a239dc7e9871316861ab406a8fbf1711004600780030046000426c84db01f61b04388801107120e5433a8b8b01a639dc5c8400f806e008c00781f50072039c0218ad504122af2021c023001e07d401c8207041e2c42007c00f006f000c0218aeb006e008c08580d3174e1144291803116b600040b586551e1a17943408b9d1efa2d1c14881210d56007413f8b208087009c01b400f806e001c07a802701a6003c021804f076e2e62027c037004e034c007804301ce000c027802d1d5e1c4c35380771f4a40d203bc003001e008c0008fa900ee0e7406540778006003c0738037004e008c0698043009e3abc38687690e261a9c0008fa9005a001c07a8e63076e2dac5848fa50072086459a404f800e03d41db8acc8087039c00180230002013c7d4804300d30e7455e404380062f6c021404f81ce000c56a8af31782010c1658e768087000c03d802d011d003e01b80230216009c069800f01ce136c26c86750086000c1ad8f0d009e2e442288ae6809f000c1ac8349004605ac26c865509ae136c0348b651b6a2b5c57a813b1efa3bcc2118b510522144400c817b003a0ecc5958b9b0a7a013c0dd827f00f61a22034c0030692008c000816b09b2195426b84db08a210e40f18abb15da02d47be8ef3084605ec1488511017a006400e83b315b62ba4027827f00f6046a01bc04300062e840738037177201dc05d806880ef008c0fa803901e101a60018023008600047d48116806f136c26c80230cea010c5c5816b02d214a403b8aef012a259c05181d903a62c34592819f006e01a2051c04302d205ac03b8aef012a259c7938b0d0382192c00380f5008601dc5779001001e136c26c80230cea2e2c04a834102d205ac4b38b6f0b562ea40a8836d066a244204ac105004501de021800701ea16ac5d480030a522e840738ad102d605a421d80c1008a2c342938e7116de18bc03b81b3012a259c2fe87370b95025606b816b052e044203bc0030a4e00040514069800600040db8076808b0e74011400f8086011400784d509b212240b4816b12ce008c32a8069161a14b40ec8f0b0abe0a4c7f882a280d30704008c13f0005003e0218023001e2e840738095000600c402180230216036c0938bb908a20044389870f0d5a1dbc06f80691751037e00184510062000400380f509aa) (q (ReplayFast.packedGroup 6 0x4b41d940358096059200fc0350125001e099801f000e0442010c8f312160a6447e401b810a07cc095858902dd0056027818507320272004c00903ea00ec01c84bf0042005400d857b0bde08cc2a2803f1dcd00ee00480b28043006c00a855e8037006c2018968803739a42a285db0012005400d81f5016625944c1807100060084016c08503e5002601d81f5002a006c00480430c7a105c3238231208615f416b8002801300ec00a801b03ea176c2c4802d0102002416b8058808717bc004c23101c2002201dc03b002a022201dc015003607d402180490162017c2a289650226157c2f7803b0461017e2f78232809700f408a4049817200d42af85ef046641340b78545006e3b9a021c5db1cd216242a289650006017c021401583ea005415f863d00d2018c00a801b03ea00f40a682bd0092012a031c0631d3101a605981d30465018e00a8075057a1614029c0a101360582012c0250b95005674c81f5002a07441618646802b15ec03a801b03ea018c01e814d02ae07740d68011000e08c400f86530c92005431e813d064201fc17180530c0d018e2bd8075003607d408a815b01720cac190861300c617ec1e2895a80c7006c0fa83210c7a018c118403b81c208ac01d40678ca61924303400180020e12031c021014201c40594057889a011202ac04508a238ca027c58b00fa164c698404b815a08c2024c6b7004219dc1944047801e3bb2021c2d702920c9a010c57b03da0b5c03140058c5a001200dc01b03ea066403381f50036011c0d9804300aa14b401c81cd1caa013c7a78049001a0084774804b00ae0e3480f80968087019c0fa801b008e083410580690086318419a852d0072073472a8f5d17923d3c19f800d186e3ba41338c65071a2752034c1d70035019e00d81f518b1018e099800280af36e41078c5680ab36cc1078c5480a703f4001404f9816083c5e14049988e083c69c4043808608341058c528087313c1078d8480370124021801b03ea02c40278e690466005431e83c300a6015c1068bd900aa33d202bc053008601240fa804f046600541e1863d1cd202c400d8be31a1e01561cc85ed01220152029c043009207d40278233078619241a1863d0c9e39a4058801b146606cc0ee85fd0c660c045ec8cc900ce33d2027c0490806010c02480b10036013c0298bd9078633d41c6805680a7013c02180490162006c1068be30786343c1c689c31a35013e02180490162006c1e18053146607440278ce717b2340c67a851f00d5013e0278053867e0d0c0e8867d0abd013e021801b041a014c51981ad03a20044678804f066a099c4ea4057938633da024c0570172010c029808103ea39a42128233002a1634024855a80af014c1158043017200d404081f500ae25a42a281d3012601664c181f280af010c05c8053010200d4115816f003a269415d803680ab006c697820d19fd014e00d808f00c5013e00d8c7d041a31ca021d063003707d410281f70412081c62e8d590102006c69c8e6904663d0c0da80150c7a010c2f68049181607743028dc907320e6c03440498c9e15ec01a806f00e6057c16f4043809234e47a7852701522f5c605401b841208140fb8d59040e3174021801b1b660f0c7c88dc318160ef41c883e5160236e200dc527009e302c7b8838d072e0e646dc8dc31b9225e402c801b02c600446e28d851932030421d826b0d51013e05881d31b86014c1c48db88087082410281f71ab2081c62e8043009301046d940438456015c6058f71012a010c6dc804d009e00f400880550091013e2938c99009e3dfc05140438a8a08ac4bc80590022013c02186fe812b02e402bc5270456020401a805102de00440078c991b8a025421d81c100ae3612054c9d7070636e2051c0430a5225d46c2406980d236ca04ac43b1e7e015c1358d84809f013c64c40939dce05bc095807680cf012c01480670d2a1a743628713034e13c43bd408f83f2083466d408b8202000a044cf6b0231020e77588bb0a82157203ec58b04ee097c6bf407b801e007a03cc12f0256007a035c1c700d501de076800280d30f0c6e140579a063c8c12f80af1add013e6e785e308a23cfa024c017028a000a022c045009232fc2258c9e809310cc21a8ca6808b1fec663403f81da0aec77e800302ba00dc01f8125010a04d2000c00100ad010e0008128807f000411e403b800218e201bc001009100c600087fc805b000446340278002196a012c0010b4d008e000898e802f000482a4013800239e2008c0010285003e00080ce801300042fb400780020312002c0010cb1000e0b6800189b6008c001800f001200b44eb8001000a0114583838900fa3af458487090112399482e8af8800b000415880228003136c01180050012275c001800f005a0004293800715ce0e2408e8362800f000c0048001023e001c07a8ff90006149c004802d0002009c00983630e261b0c7f18e83042200448008b6f085a2db2009c4db0046275c007800307120e545c54011804e3fe445480028013001400180230012004455d8ffd020e2b42008c005001e000c011800109b6038c4eb801115d22b9c1c483d50026031c80d401381c60014574800f0006008c56c803903b23aac0fa8af315ba147c2ca87748023008c0838013008a0042009c023020e041400380f509ae13540a784c90c2e) (ReplayFast.packedGroup 5 0x14fc3f9401b80a601c4036800f001215ec01d80270bf600440ba8f910162041c02e8ff3090e12141f5804103ea11b42d48233003614fc28d83d100ca12842d78c81009a012401088a10056064427086b90eae1b1438f8097073d0196499890f114623fc07288f680a706ac004401f80a6007a02cc9cf054a0a6c50d4053943a0a7c51840418c0a009e008800f0abd007e0358a58801f3d9c004400d82ba003a004c00900ea00442af804502fe007401f8032801302cc004800d002e04344a680eb00f1003600680098c0a0194004800d8166161400b8052801302e420080b30022255c7cd894702060104084802703a20af414b848901660fac23680a1078a002402c801f001a01ea02cc059130e22d417d89588053061404e80290281013649d88a71206250448384ab011900a6026802880ab026c0508132805301540148eb080f316a40224051807a011403a8ee700a2000c284802c807b04bc01e4059930e31144d6401b8af60162006c00d003500fe01f88ba80e723044ec82ff00df276462289fc80d7311451840698ba6092c074810e804b02cc04d802480cb00442af40018a86000202ac02900c900d601a824c809322cc458404580aa08ca01ac0cd0069007e00f8045089e0122025c04b0b5d018e4ec88f7047627fa011c023009d017e028822c80670154118402b806600aa017c5090a02156a015c02b005e30d202dca5b123a08ec5184059827a08ca02bcf53028d0146028854880ab0024091404b83763202008c011014e3c92024c43700ae37b201ac0d1000500962bd8034803f38cc02a8de90089006e079846100b500462018f090036002400f8ff111be009402480f901da002400f801b0f8a22ec2ed81af000600fc05980111df5012600d8009003e3fc446f802511b60a6446c402588063c2420180250ce6002400f8ff10036237c02c8f4511c6012c47088ef02e60fb439289890bb23c2c04188da804b006c004804911d6101400d800911e20164477804911d63e2447285b3090619fc00f8e6b130204c46cc812313120092024c00900362384478805911de007c7f888df0092236202cc4030012006c2aa88e10c2a23ac33c801f1cda238c02c83ed01b226046c9405993ae02e200fc4031cd2074473480590a8a16a402180b90576176c2c480b700fe260c00f904280b3014405c404b9e6623aa024c5b509021584162404392ca000a00dc01b048d008e0a0838b0309006e038806d036639a401189830b52176c00d8076804706cc734858900e201b433c85510b5225942ed8003004615bc00d400f801e109a01ec12b02a500ee03c808a802f00f400b4039810e))) (q (ReplayFast.packedGroup 4 0x10a002c00f001601d400a8011000a245200ac00b00ea00442af8009000203dc03880ef000e00640338146801f0e74005400d80ea01c407b857b000e079c02f400b8002002401240058abe05d42f985290bf226842f68004800300047c883c301650006007800900220034000810501fe000c2af821f0af60142000c4010012003c0068011199e00042af859702ea01a44c885fd052e0fac00b8f85002a011c00589f912b227f423a807280030024008800f0abe165c0ba8069001a17f40008e7500f1005e00b80b2800326447c28ed50002011c00589e5132e295400d891d009e06140a0818708aa148c695400d801e0024008801f00da02c408280ff0302000c01e855f199e0e740ba85fd043e003401a800b003a151c02d802300c5007e0078009002202cc04c809f002e03bc0ac401b80522792007c0091d32005c03a810f0af60152004c00f140e0022007c053004e12141fc86750162041c080807100da3fcc24383eb0082003c004846d0022000c00d857b007605740188f91005e17ec300803907a2132400f8037007e015c29f8224803f00440ba85a90466193c29f824f0c660b94025801f00b201bc3c181410476059a00dc0530202000c1fc807100da009c2428041001e00240088175005e011c2bd815d0072006c01b805702a6) (q (ReplayFast.packedGroup 2 0x2c0828005000d002e0008013001215ec00880750abe003c038806d043e00540058006802b004c004801100ea157c10f857b005e003c07f8003007a00b402f4013800202e2007c001140d002e02f80b703e207b4821400580c2004a000c0090022000407b800b00e201d40778007000a01140198545010a) (ReplayFast.packedGroup 1 0x80a51d32000400880ef01660494001807701fe00740228001002203bc092807701160032000c001002601c403680090af6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23372 : (runProg 6 (evenMask 217) (s23372,get4 s23372 0) p23372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h72 h76 h87 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s23372 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4372 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1083,(R (R Z5570 u90 90) u106 106),Z1083,Z1083⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6823,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u116 Z3114 116),Z7781,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z226 65),Z4680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1362,(R Z5846 u106 106),Z1362,Z1362⟩,⟨Z2259,Z7058,Z2259,Z2259⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z600 76),Z5241,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1515,Z6191,Z1515,Z1515⟩,⟨(R u113 Z2526 113),Z7244,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5362,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R Z6564 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2814 63),Z7636,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4432 u100 100),Z35,Z35⟩,⟨(R Z1123 u88 88),(R Z5633 u106 106),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2130 u106 106),Z6864,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3194,Z7811,Z3194,Z3194⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z5062,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1401,Z5960,Z1401,Z1401⟩,⟨Z2348,Z7132,Z2348,Z2348⟩,Z3373⟩,⟨⟨(R u15 Z634 15),(R Z5273 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1547 u90 90),Z6268,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2548 49),Z7271,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3656⟩,⟨⟨Z917,(R Z5381 u100 100),Z917,Z917⟩,⟨(R Z1844 u52 52),Z6636,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u49 Z2920 49),Z7668,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5734 u106 106),Z1235,Z1235⟩,⟨Z2148,Z6912,Z2148,Z2148⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z5108 u90 90) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1439 76),Z6044,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z2388 102),Z7163,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3495⟩,⟨⟨Z696,Z5303,Z696,Z696⟩,⟨(R (R Z1655 u80 80) u95 95),Z6412,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7357,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3718⟩,⟨⟨(R u24 Z981 24),Z5411,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1961 102),(R Z6712 u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2990,Z7713,Z2990,Z2990⟩,Z4184⟩⟩,⟨⟨⟨Z157,(R Z4624 u106 106),Z157,Z157⟩,⟨Z1297,(R Z5776 u100 100),Z1297,Z1297⟩,⟨Z2217,(R Z6999 u118 118),Z2217,Z2217⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z485 u12 12),(R Z5198 u100 100),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1497 u95 95),Z6124,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2476,Z7218,Z2476,Z2476⟩,Z3555⟩,⟨⟨(R u15 Z731 15),(R Z5337 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u38 38),Z6480,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z7459 u118 118),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3765⟩,⟨⟨(R Z1046 u23 23),(R Z5541 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2024,Z6759,Z2024,Z2024⟩,⟨(R u127 Z3051 127),Z7747,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4392 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1089 24),(R Z5577 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2084,Z6835,Z2084,Z2084⟩,⟨Z3124,Z7787,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z239 65),Z4694,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R Z5852 u106 106),Z1370,Z1370⟩,⟨(R (R Z2289 u100 100) u106 106),Z7098,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3319⟩,⟨⟨(R u76 Z607 76),Z5255,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1519,Z6204,Z1519,Z1519⟩,⟨(R u113 Z2530 113),Z7250,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨Z878,Z5367,Z878,Z878⟩,⟨Z1819,Z6580,Z1819,Z1819⟩,⟨(R u127 (R u87 Z2841 87) 127),Z7643,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5688 u106 106),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2135,Z6874,Z2135,Z2135⟩,⟨Z3200,Z7823,Z3200,Z3200⟩⟩,⟨⟨(R u102 Z291 102),Z5070,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1409,Z5984,Z1409,Z1409⟩,⟨Z2354,Z7139,Z2354,Z2354⟩,Z3417⟩,⟨⟨(R u79 Z648 79),Z5286,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1551 u90 90),(R Z6288 u118 118),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7278,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3670⟩,⟨⟨Z941,(R Z5397 u106 106),Z941,Z941⟩,⟨(R Z1892 u38 38),Z6656,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),Z7678,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4144⟩⟩,⟨⟨⟨Z88,Z4540,Z88,Z88⟩,⟨(R Z1282 u90 90),Z5743,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2152,(R Z6930 u118 118),Z2152,Z2152⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z440 65),(R Z5172 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z6064,Z1452,Z1452⟩,⟨(R Z2397 u106 106),Z7177,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3501⟩,⟨⟨Z705,Z5308,Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6428,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z7365,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3733⟩,⟨⟨(R Z994 u52 52),Z5415,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6729 u118 118),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R Z3012 u106 106),(R Z7725 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4640,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1301,(R Z5787 u100 100),Z1301,Z1301⟩,⟨Z2240,Z7022,Z2240,Z2240⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5203,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1502,Z6140,Z1502,Z1502⟩,⟨Z2491,Z7228,Z2491,Z2491⟩,Z3566⟩,⟨⟨(R u79 Z750 79),(R Z5342 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6500,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2712 49),Z7482,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3813⟩,⟨⟨Z1057,(R (R Z5546 u90 90) u100 100),Z1057,Z1057⟩,⟨(R Z2029 u71 71),Z6775,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R Z3093 u52 52),Z7755,(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4408 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z5583 u90 90),Z1093,Z1093⟩,⟨Z2090,Z6844,Z2090,Z2090⟩,⟨(R u127 Z3153 127),Z7793,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4708,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1390 u95 95),Z5857,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2318,Z7112,Z2318,Z2318⟩,Z3327⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5262,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1530,(R Z6228 u118 118),Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z7256,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨Z887,Z5371,Z887,Z887⟩,⟨Z1825,Z6600,Z1825,Z1825⟩,⟨Z2859,Z7651,Z2859,Z2859⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R Z5710 u100 100) u106 106),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨Z2140,Z6880,Z2140,Z2140⟩,⟨(R Z3224 u118 118),Z7836,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u72 Z392 72),(R Z5078 u100 100),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1425,Z6008,Z1425,Z1425⟩,⟨Z2361,Z7147,Z2361,Z2361⟩,Z3452⟩,⟨⟨(R u79 Z659 79),(R Z5293 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6308,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z7286,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3686⟩,⟨⟨Z967,(R Z5401 u106 106),Z967,Z967⟩,⟨Z1897,Z6672,Z1897,Z1897⟩,⟨Z2965,Z7692,Z2965,Z2965⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4560 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1289,Z5751,Z1289,Z1289⟩,⟨Z2156,Z6977,Z2156,Z2156⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z449 65),Z5183,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6084,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7191,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3517⟩,⟨⟨Z716,(R Z5328 u90 90),Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2678 116),Z7387,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3756⟩,⟨⟨(R u116 Z1005 116),(R Z5519 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6747,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7735,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4654 u106 106),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1305,Z5824,Z1305,Z1305⟩,⟨Z2244,Z7030,Z2244,Z2244⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z550 79),Z5207,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,Z6156,Z1507,Z1507⟩,⟨(R u49 Z2509 49),(R Z7236 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3585⟩,⟨⟨(R u15 Z762 15),Z5347,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1772,(R Z6528 u118 118),Z1772,Z1772⟩,⟨(R u113 Z2745 113),Z7592,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3828⟩,⟨⟨(R u87 Z1065 87),(R (R Z5550 u90 90) u100 100),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2038,(R Z6791 u118 118),Z2038,Z2038⟩,⟨(R Z3097 u52 52),(R Z7761 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4415 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z5598 u100 100),Z1107,Z1107⟩,⟨Z2107,Z6851,Z2107,Z2107⟩,⟨Z3182,Z7803,Z3182,Z3182⟩⟩,⟨⟨(R u72 Z276 72),Z4724,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1395,Z5867,Z1395,Z1395⟩,⟨Z2343,(R Z7126 u118 118),Z2343,Z2343⟩,Z3353⟩,⟨⟨(R u15 Z619 15),Z5267,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1540,Z6252,Z1540,Z1540⟩,⟨(R u113 Z2540 113),Z7260,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3649⟩,⟨⟨(R Z912 u90 90),(R Z5377 u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1833,(R Z6624 u118 118),Z1833,Z1833⟩,⟨(R u116 Z2891 116),Z7659,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1197 24),(R Z5725 u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2144,Z6902,Z2144,Z2144⟩,⟨(R Z3229 u118 118),Z7845,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),Z5085,(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88)⟩,⟨Z1429,Z6028,Z1429,Z1429⟩,⟨Z2377,Z7158,Z2377,Z2377⟩,Z3488⟩,⟨⟨Z688,Z5298,Z688,Z688⟩,⟨(R u24 Z1623 24),Z6336,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2608 49),(R Z7351 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3703⟩,⟨⟨Z973,Z5405,Z973,Z973⟩,⟨(R u102 Z1954 102),Z6688,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2981,(R Z7703 u118 118),Z2981,Z2981⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4576 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1293,(R (R Z5770 u100 100) u106 106),Z1293,Z1293⟩,⟨Z2203,Z6985,Z2203,Z2203⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z478,(R Z5194 u90 90),Z478,Z478⟩,⟨Z1482,Z6104,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7197,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3525⟩,⟨⟨(R Z721 u80 80),(R (R Z5333 u90 90) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z6464,Z1712,Z1712⟩,⟨(R u116 Z2695 116),(R Z7442 u118 118),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3761⟩,⟨⟨(R u116 Z1012 116),(R (R Z5535 u90 90) u106 106),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1989,Z6753,Z1989,Z1989⟩,⟨(R u63 Z3025 63),Z7740,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4664 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1309,(R Z5841 u106 106),Z1309,Z1309⟩,⟨Z2250,Z7047,Z2250,Z2250⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z557 79),(R Z5229 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1511,Z6176,Z1511,Z1511⟩,⟨(R u49 Z2515 49),Z7240,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5351,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,Z6544,Z1783,Z1783⟩,⟨(R Z2777 u38 38),Z7607,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3848⟩,⟨⟨(R u24 Z1078 24),(R (R Z5566 u90 90) u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 (R u72 Z2060 72) 102),Z6817,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨(R u116 Z3108 116),Z7771,(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4380 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1086,(R (R Z5571 u90 90) u106 106),Z1086,Z1086⟩,⟨(R u102 (R u72 Z2072 72) 102),Z6824,(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨(R u116 Z3115 116),Z7782,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z227 65),Z4684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,(R Z5847 u106 106),Z1364,Z1364⟩,⟨(R u76 Z2275 76),Z7062,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z601 76),Z5243,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1516,Z6192,Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R Z7246 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5363 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z6568,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2823 63),Z7638,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4440,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5634 u106 106),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2131 u106 106),Z6869,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3195,Z7814,Z3195,Z3195⟩⟩,⟨⟨(R u72 Z287 72),(R Z5066 u106 106),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1403,Z5964,Z1403,Z1403⟩,⟨Z2349,Z7133,Z2349,Z2349⟩,Z3375⟩,⟨⟨(R u79 Z645 79),(R Z5274 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1548 u90 90),Z6272,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2549 49),Z7273,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨(R Z938 u23 23),Z5392,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1871,Z6640,Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z7672,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4528 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1236,(R Z5735 u106 106),Z1236,Z1236⟩,⟨Z2149,(R Z6915 u118 118),Z2149,Z2149⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z426 1),(R Z5113 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1440 76),Z6052,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2389 102),(R Z7165 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3496⟩,⟨⟨Z697,Z5304,Z697,Z697⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z6416,(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7358,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3719⟩,⟨⟨(R u24 Z982 24),Z5412,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1963 102),Z6720,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2991,(R Z7716 u118 118),Z2991,Z2991⟩,Z4188⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4628,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1298,(R Z5777 u100 100),Z1298,Z1298⟩,⟨Z2236,Z7004,Z2236,Z2236⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5200,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1499 u95 95),Z6128,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2477,Z7222,Z2477,Z2477⟩,Z3557⟩,⟨⟨(R u15 Z732 15),(R Z5338 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1735 u38 38),(R Z6488 u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,(R Z7472 u118 118),Z2700,Z2700⟩,Z3773⟩,⟨⟨Z1048,(R (R Z5543 u90 90) u100 100),Z1048,Z1048⟩,⟨(R Z2025 u71 71),(R Z6762 u118 118),(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R u127 Z3063 127),Z7749,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4396 u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1090 24),(R Z5579 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2086,(R Z6837 u118 118),Z2086,Z2086⟩,⟨(R u63 Z3127 63),(R Z7789 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,Z4696,Z247,Z247⟩,⟨Z1375,Z5853,Z1375,Z1375⟩,⟨Z2295,Z7102,Z2295,Z2295⟩,Z3323⟩,⟨⟨(R u76 Z611 76),(R Z5258 u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1520,Z6212,Z1520,Z1520⟩,⟨(R u113 Z2531 113),Z7251,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3633⟩,⟨⟨Z881,Z5368,Z881,Z881⟩,⟨Z1820,Z6584,Z1820,Z1820⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7645,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4468,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1168 87),(R Z5689 u106 106),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2137,(R Z6876 u118 118),Z2137,Z2137⟩,⟨Z3201,(R Z7825 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u102 Z293 102),(R Z5074 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1412,Z5988,Z1412,Z1412⟩,⟨Z2355,Z7140,Z2355,Z2355⟩,Z3418⟩,⟨⟨(R u79 Z656 79),Z5287,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1552 u90 90),Z6292,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7282,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3680⟩,⟨⟨(R u87 Z948 87),(R Z5398 u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1893 u38 38),Z6660,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R Z7680 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4544,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1285 u90 90),Z5746,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,Z6936,Z2153,Z2153⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z441 65),(R Z5173 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1468,Z6068,Z1468,Z1468⟩,⟨Z2401,Z7183,Z2401,Z2401⟩,Z3505⟩,⟨⟨Z706,Z5309,Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7368 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3735⟩,⟨⟨Z998,Z5416,Z998,Z998⟩,⟨(R u102 Z1972 102),Z6731,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z3013 u90 90),Z7726,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4204⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4644,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1302,(R Z5817 u106 106),Z1302,Z1302⟩,⟨Z2241,Z7026,Z2241,Z2241⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5204,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1503,Z6144,Z1503,Z1503⟩,⟨(R Z2503 u80 80),Z7229,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3569⟩,⟨⟨(R u79 Z753 79),Z5344,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z6504,Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R Z7488 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3816⟩,⟨⟨Z1058,(R (R Z5547 u90 90) u100 100),Z1058,Z1058⟩,⟨Z2030,(R Z6777 u118 118),Z2030,Z2030⟩,⟨Z3094,(R Z7757 u118 118),Z3094,Z3094⟩,(R Z4274 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4412 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1094,(R Z5584 u90 90),Z1094,Z1094⟩,⟨Z2093,(R Z6846 u118 118),Z2093,Z2093⟩,⟨(R u127 Z3154 127),(R Z7796 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4712,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1392 u95 95),Z5859,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2319,Z7113,Z2319,Z2319⟩,Z3328⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5263,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1534,Z6232,Z1534,Z1534⟩,⟨(R u113 Z2535 113),Z7257,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3641⟩,⟨⟨Z888,Z5372,Z888,Z888⟩,⟨Z1827,Z6608,Z1827,Z1827⟩,⟨(R u24 Z2874 24),Z7653,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4488 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R Z5714 u100 100),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨Z2141,(R Z6883 u118 118),Z2141,Z2141⟩,⟨(R Z3225 u118 118),Z7839,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88),Z5080,(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88)⟩,⟨(R u76 Z1426 76),Z6012,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2364,Z7151,Z2364,Z2364⟩,Z3454⟩,⟨⟨(R u79 Z660 79),(R Z5294 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z6316,Z1606,Z1606⟩,⟨(R u113 Z2577 113),Z7289,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3690⟩,⟨⟨Z970,(R Z5402 u106 106),Z970,Z970⟩,⟨Z1923,Z6676,Z1923,Z1923⟩,⟨Z2977,(R Z7695 u118 118),Z2977,Z2977⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4564 u100 100) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1290,(R Z5762 u100 100),Z1290,Z1290⟩,⟨Z2158,(R Z6980 u118 118),Z2158,Z2158⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),Z5186,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,Z6088,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7192,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3519⟩,⟨⟨Z717,(R Z5329 u90 90),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6452,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2688 116),(R Z7390 u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3758⟩,⟨⟨(R u116 Z1006 116),(R Z5530 u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6749,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7736,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4224⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4656 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1306,Z5825,Z1306,Z1306⟩,⟨Z2245,Z7042,Z2245,Z2245⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5225 u90 90) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z6164 u118 118),Z1508,Z1508⟩,⟨(R u49 Z2510 49),Z7237,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3589⟩,⟨⟨(R u15 Z768 15),Z5348,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1773,Z6532,Z1773,Z1773⟩,⟨Z2762,Z7596,Z2762,Z2762⟩,Z3829⟩,⟨⟨Z1074,(R Z5560 u90 90),Z1074,Z1074⟩,⟨Z2047,Z6808,Z2047,Z2047⟩,⟨(R u116 Z3099 116),Z7762,(R u116 Z3099 116),(R u116 Z3099 116)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4416 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z5601 u106 106),Z1108,Z1108⟩,⟨Z2108,(R Z6854 u118 118),Z2108,Z2108⟩,⟨Z3184,Z7804,Z3184,Z3184⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4728,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1396,Z5870,Z1396,Z1396⟩,⟨Z2344,Z7127,Z2344,Z2344⟩,Z3357⟩,⟨⟨(R u15 Z620 15),(R Z5269 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1541,Z6256,Z1541,Z1541⟩,⟨Z2541,(R Z7263 u118 118),Z2541,Z2541⟩,Z3651⟩,⟨⟨Z913,(R Z5378 u100 100),Z913,Z913⟩,⟨Z1836,Z6628,Z1836,Z1836⟩,⟨(R (R Z2909 u88 88) u118 118),Z7662,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4508,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1200 24),Z5729,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2145,Z6906,Z2145,Z2145⟩,⟨(R u63 Z3232 63),(R Z7848 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5087,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u76 Z1430 76),Z6032,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2382 102),Z7159,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3489⟩,⟨⟨Z693,Z5299,Z693,Z693⟩,⟨(R u24 Z1624 24),Z6348,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2609 49),Z7353,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3706⟩,⟨⟨(R u24 Z975 24),Z5407,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1955 102),(R Z6696 u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2984,Z7707,Z2984,Z2984⟩,Z4174⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4580 u100 100),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1294,(R (R Z5771 u100 100) u106 106),Z1294,Z1294⟩,⟨Z2211,Z6987,Z2211,Z2211⟩,Z3264⟩,⟨⟨(R Z482 u12 12),Z5195,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1490,Z6108,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7200 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3546⟩,⟨⟨(R u15 Z726 15),(R Z5334 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1727,Z6468,Z1727,Z1727⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7448,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3762⟩,⟨⟨(R u116 Z1016 116),(R Z5536 u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2001,Z6754,Z2001,Z2001⟩,⟨(R u63 Z3031 63),Z7743,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4668 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1311,(R Z5842 u106 106),Z1311,Z1311⟩,⟨Z2253,Z7048,Z2253,Z2253⟩,(R u127 Z3296 127)⟩,⟨⟨(R u76 Z593 76),(R Z5233 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1512,Z6184,Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z7241,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5352,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1788,Z6548,Z1788,Z1788⟩,⟨(R Z2778 u38 38),Z7618,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3854⟩,⟨⟨(R u24 Z1079 24),(R (R Z5567 u90 90) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2064,Z6819,Z2064,Z2064⟩,⟨(R u116 Z3111 116),Z7775,(R u116 Z3111 116),(R u116 Z3111 116)⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4381 u90 90) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1087 24),(R Z5573 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u72 Z2076 72),Z6828,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u116 Z3117 116),Z7783,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R Z5848 u106 106),Z1366,Z1366⟩,⟨(R u76 Z2278 76),Z7067,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3317⟩,⟨⟨(R u76 Z605 76),Z5252,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1517,Z6196,Z1517,Z1517⟩,⟨(R u113 Z2528 113),Z7247,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3619⟩,⟨⟨Z864,Z5365,Z864,Z864⟩,⟨(R Z1815 u100 100),Z6572,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7641 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4444 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5637 u106 106),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2133 u106 106),Z6870,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3196,Z7818,Z3196,Z3196⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z5067,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1405,Z5968,Z1405,Z1405⟩,⟨Z2351,(R Z7135 u118 118),Z2351,Z2351⟩,Z3378⟩,⟨⟨(R u79 Z646 79),(R Z5275 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),Z6276,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2550 49),(R Z7276 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3665⟩,⟨⟨(R Z939 u23 23),Z5393,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1885,Z6649,Z1885,Z1885⟩,⟨(R u49 Z2932 49),Z7673,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4532,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1259,(R Z5737 u106 106),Z1259,Z1259⟩,⟨Z2150,Z6916,Z2150,Z2150⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z434 65),Z5135,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1442 u90 90),Z6056,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2390,Z7166,Z2390,Z2390⟩,Z3498⟩,⟨⟨Z702,Z5306,Z702,Z702⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),Z6420,(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7360 u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3721⟩,⟨⟨Z984,Z5413,Z984,Z984⟩,⟨(R u102 Z1965 102),Z6721,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2992,(R Z7721 u118 118),Z2992,Z2992⟩,Z4190⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4632,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1299,(R Z5784 u100 100),Z1299,Z1299⟩,⟨Z2237,(R Z7007 u118 118),Z2237,Z2237⟩,(R u63 Z3269 63)⟩,⟨⟨Z512,(R Z5201 u106 106),Z512,Z512⟩,⟨Z1500,Z6132,Z1500,Z1500⟩,⟨Z2478,(R Z7225 u118 118),Z2478,Z2478⟩,Z3559⟩,⟨⟨(R u15 Z735 15),(R Z5339 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1736,Z6492,Z1736,Z1736⟩,⟨(R u49 Z2706 49),Z7479,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3774⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z2027 u71 71),Z6763,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z3071,Z7753,Z3071,Z3071⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4400 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1091 24),(R Z5580 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2087,Z6838,Z2087,Z2087⟩,⟨(R u63 Z3128 63),Z7790,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4700,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1381,Z5855,Z1381,Z1381⟩,⟨Z2300,Z7108,Z2300,Z2300⟩,Z3324⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5260,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1528,Z6216,Z1528,Z1528⟩,⟨(R u113 Z2532 113),Z7252,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3635⟩,⟨⟨Z882,Z5369,Z882,Z882⟩,⟨Z1822,Z6588,Z1822,Z1822⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7646,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R Z5692 u106 106),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨Z2138,Z6877,Z2138,Z2138⟩,⟨Z3210,Z7833,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z315 15),Z5075,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1415 u12 12),Z5992,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2358,Z7144,Z2358,Z2358⟩,Z3420⟩,⟨⟨(R u79 Z657 79),Z5289,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6300,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7283,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3683⟩,⟨⟨(R u87 Z949 87),(R Z5399 u106 106),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z1894 u38 38),(R Z6668 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z7681,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4548,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1286 u90 90),Z5748,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,(R Z6944 u118 118),Z2154,Z2154⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z446 65),(R Z5174 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1469,Z6072,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7186 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3506⟩,⟨⟨Z714,Z5311,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7381 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3737⟩,⟨⟨(R u116 Z1000 116),Z5417,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6735,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7728 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4212⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4648,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1303,(R Z5818 u106 106),Z1303,Z1303⟩,⟨Z2242,Z7027,Z2242,Z2242⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5205,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1504,Z6148,Z1504,Z1504⟩,⟨(R Z2504 u80 80),Z7231,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3572⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R Z5345 u106 106),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95)⟩,⟨Z1770,Z6512,Z1770,Z1770⟩,⟨(R u49 Z2719 49),Z7573,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3817⟩,⟨⟨(R u87 Z1063 87),(R (R Z5548 u90 90) u100 100),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2035,Z6778,Z2035,Z2035⟩,⟨(R Z3095 u52 52),Z7758,(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4413 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5585 u90 90),Z1095,Z1095⟩,⟨Z2095,Z6847,Z2095,Z2095⟩,⟨(R u127 Z3166 127),Z7798,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4716,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R Z1393 u95 95),Z5864,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2321,Z7117,Z2321,Z2321⟩,Z3351⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5264,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1535,Z6244,Z1535,Z1535⟩,⟨(R u113 Z2537 113),Z7258,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨Z889,(R Z5374 u100 100),Z889,Z889⟩,⟨Z1829,Z6612,Z1829,Z1829⟩,⟨(R u24 Z2875 24),Z7654,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4492,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1193 24),(R Z5715 u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2142,Z6891,Z2142,Z2142⟩,⟨(R Z3227 u118 118),(R Z7842 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R u72 (R Z401 u71 71) 72) u80 80),(R Z5081 u106 106),(R (R u72 (R Z401 u71 71) 72) u80 80),(R (R u72 (R Z401 u71 71) 72) u80 80)⟩,⟨Z1427,Z6016,Z1427,Z1427⟩,⟨Z2367,Z7152,Z2367,Z2367⟩,Z3456⟩,⟨⟨Z669,(R Z5296 u106 106),Z669,Z669⟩,⟨(R u24 Z1617 24),Z6320,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2594,(R Z7292 u118 118),Z2594,Z2594⟩,Z3697⟩,⟨⟨(R u24 Z971 24),Z5403,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1951 102),(R Z6684 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2978,Z7696,Z2978,Z2978⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4568 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1291,(R (R Z5768 u100 100) u106 106),Z1291,Z1291⟩,⟨Z2191,Z6982,Z2191,Z2191⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z452 65),Z5189,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R Z6096 u118 118),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7193,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3521⟩,⟨⟨(R Z718 u80 80),(R (R Z5330 u90 90) u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6456,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2691 116),Z7429,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3759⟩,⟨⟨Z1010,(R (R Z5532 u90 90) u100 100),Z1010,Z1010⟩,⟨Z1978,Z6751,Z1978,Z1978⟩,⟨Z3018,Z7737,Z3018,Z3018⟩,(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z4658 u106 106),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1307,(R Z5838 u106 106),Z1307,Z1307⟩,⟨Z2247,Z7043,Z2247,Z2247⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z555 79),(R Z5227 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,Z6168,Z1509,Z1509⟩,⟨(R u49 Z2511 49),Z7238,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5349,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1774,Z6536,Z1774,Z1774⟩,⟨Z2768,Z7600,Z2768,Z2768⟩,Z3830⟩,⟨⟨Z1076,(R Z5562 u90 90),Z1076,Z1076⟩,⟨(R (R Z2053 u8 8) u38 38),Z6809,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u116 Z3105 116),Z7765,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4420 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R (R Z5610 u100 100) u106 106),Z1110,Z1110⟩,⟨Z2109,Z6855,Z2109,Z2109⟩,⟨Z3188,Z7807,Z3188,Z3188⟩⟩,⟨⟨(R u72 Z284 72),Z4732,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1398,Z5871,Z1398,Z1398⟩,⟨Z2345,Z7128,Z2345,Z2345⟩,Z3359⟩,⟨⟨(R u15 Z621 15),(R (R Z5270 u100 100) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,Z6260,Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z7264,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3652⟩,⟨⟨(R Z914 u90 90),(R Z5379 u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1842 u52 52),Z6632,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2912,Z7666,Z2912,Z2912⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R (R Z1203 u8 8) u23 23) 24),(R Z5732 u106 106),(R u24 (R (R Z1203 u8 8) u23 23) 24),(R u24 (R (R Z1203 u8 8) u23 23) 24)⟩,⟨Z2146,Z6907,Z2146,Z2146⟩,(R u63 Z3233 63)⟩,⟨⟨Z406,(R Z5104 u90 90),Z406,Z406⟩,⟨(R u76 Z1437 76),Z6036,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u102 Z2383 102),(R Z7161 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3491⟩,⟨⟨Z694,Z5300,Z694,Z694⟩,⟨Z1629,Z6404,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z7354,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3710⟩,⟨⟨(R u24 Z976 24),Z5408,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1957 102),Z6697,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2986,(R Z7710 u118 118),Z2986,Z2986⟩,Z4176⟩⟩,⟨⟨⟨Z141,(R Z4584 u100 100),Z141,Z141⟩,⟨Z1295,(R (R Z5772 u100 100) u106 106),Z1295,Z1295⟩,⟨Z2212,(R Z6990 u118 118),Z2212,Z2212⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z483 u12 12),Z5196,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1495 u95 95),Z6112,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2454,Z7201,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u15 Z727 15),(R Z5335 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1728,Z6472,Z1728,Z1728⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7451 u118 118),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3763⟩,⟨⟨(R Z1017 u88 88),(R Z5539 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2002,Z6755,Z2002,Z2002⟩,⟨(R u63 Z3037 63),Z7744,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4672 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z5843 u106 106),Z1341,Z1341⟩,⟨Z2254,(R Z7051 u118 118),Z2254,Z2254⟩,(R u127 Z3297 127)⟩,⟨⟨(R u76 Z595 76),(R Z5237 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1513,Z6188,Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z7242,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5356 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1789,Z6552,Z1789,Z1789⟩,⟨(R Z2779 u38 38),Z7623,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3858⟩,⟨⟨(R u24 Z1080 24),(R (R Z5568 u90 90) u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u72 Z2066 72),Z6820,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u116 Z3112 116),Z7776,(R u116 Z3112 116),(R u116 Z3112 116)⟩,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4384 u90 90) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1088 24),(R Z5575 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,Z6834,Z2083,Z2083⟩,⟨Z3120,Z7786,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z238 65),Z4692,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R Z5849 u106 106),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z7097,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3318⟩,⟨⟨(R u76 Z606 76),Z5254,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1518,Z6200,Z1518,Z1518⟩,⟨(R u113 Z2529 113),Z7248,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3620⟩,⟨⟨Z875,(R Z5366 u106 106),Z875,Z875⟩,⟨Z1817,Z6576,Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z7642,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5643,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2134 u106 106),Z6873,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3197,Z7822,Z3197,Z3197⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z5069,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1407,Z5980,Z1407,Z1407⟩,⟨Z2352,Z7136,Z2352,Z2352⟩,Z3380⟩,⟨⟨(R u79 Z647 79),(R Z5285 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1550,Z6280,Z1550,Z1550⟩,⟨(R u49 Z2551 49),Z7277,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3666⟩,⟨⟨(R Z940 u23 23),Z5394,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1891,Z6652,Z1891,Z1891⟩,⟨(R u113 Z2940 113),Z7677,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1260,Z5741,Z1260,Z1260⟩,⟨Z2151,Z6921,Z2151,Z2151⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z437 65),Z5147,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z6060,Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z7169,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3500⟩,⟨⟨Z704,Z5307,Z704,Z704⟩,⟨Z1659,Z6424,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z7361,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3722⟩,⟨⟨(R u24 Z987 24),Z5414,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1968 102),Z6726,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3002,Z7722,Z3002,Z3002⟩,Z4191⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4636,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1300,(R Z5786 u100 100),Z1300,Z1300⟩,⟨Z2238,(R Z7020 u118 118),Z2238,Z2238⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z531 15),Z5202,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1501,Z6136,Z1501,Z1501⟩,⟨Z2479,Z7227,Z2479,Z2479⟩,Z3560⟩,⟨⟨(R u79 Z747 79),Z5341,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),Z6496,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z7481 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3810⟩,⟨⟨(R u87 Z1052 87),(R (R Z5545 u90 90) u100 100),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R Z2028 u71 71),Z6774,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z3092 u52 52),Z7754,(R Z3092 u52 52),(R Z3092 u52 52)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4404 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1092 24),(R Z5582 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2089,Z6843,Z2089,Z2089⟩,⟨(R u63 Z3140 63),(R Z7792 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4704,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1389 u95 95),Z5856,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2312,Z7111,Z2312,Z2312⟩,Z3325⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5261 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1529,Z6220,Z1529,Z1529⟩,⟨(R u113 Z2533 113),(R Z7255 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3637⟩,⟨⟨Z886,Z5370,Z886,Z886⟩,⟨Z1823,(R Z6596 u118 118),Z1823,Z1823⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7647,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4476 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5698,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2139,(R Z6879 u118 118),Z2139,Z2139⟩,⟨Z3222,(R Z7835 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z318 15),Z5077,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1418 u12 12),Z5996,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2360,Z7146,Z2360,Z2360⟩,Z3451⟩,⟨⟨(R u79 Z658 79),(R Z5292 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6304,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7285 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3684⟩,⟨⟨(R u87 Z960 87),(R Z5400 u106 106),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1896 u38 38),Z6669,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),Z7690,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4552,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,Z5749,Z1287,Z1287⟩,⟨Z2155,Z6971,Z2155,Z2155⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z447 65),(R Z5177 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z6080,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7187,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3510⟩,⟨⟨Z715,(R Z5327 u90 90),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6444 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z7383,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3739⟩,⟨⟨Z1004,(R (R Z5514 u90 90) u106 106),Z1004,Z1004⟩,⟨(R (R u102 Z1974 102) u118 118),Z6743,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7732 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4213 u100 100)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4652 u106 106),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1304,(R Z5819 u106 106),Z1304,Z1304⟩,⟨Z2243,(R Z7029 u118 118),Z2243,Z2243⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5206,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1506,Z6152,Z1506,Z1506⟩,⟨(R Z2505 u80 80),Z7233,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3575⟩,⟨⟨(R u15 Z761 15),Z5346,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1771,Z6516,Z1771,Z1771⟩,⟨(R u113 Z2744 113),(R Z7586 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823⟩,⟨⟨(R u87 Z1064 87),(R (R Z5549 u90 90) u100 100),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2036,Z6788,Z2036,Z2036⟩,⟨(R Z3096 u52 52),Z7759,(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4414 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R Z5586 u90 90),Z1096,Z1096⟩,⟨Z2099,Z6850,Z2099,Z2099⟩,⟨Z3177,Z7802,Z3177,Z3177⟩⟩,⟨⟨(R u72 Z275 72),Z4720,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1394,Z5865,Z1394,Z1394⟩,⟨Z2342,Z7123,Z2342,Z2342⟩,Z3352⟩,⟨⟨Z618,Z5265,Z618,Z618⟩,⟨Z1536,Z6248,Z1536,Z1536⟩,⟨(R u113 Z2539 113),Z7259,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3647⟩,⟨⟨(R Z911 u90 90),(R (R Z5375 u100 100) u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1831,Z6616,Z1831,Z1831⟩,⟨(R Z2880 u52 52),Z7655,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1195 24),(R Z5716 u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2143,(R Z6899 u118 118),Z2143,Z2143⟩,⟨(R Z3228 u118 118),(R Z7844 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88),Z5082,(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88)⟩,⟨(R u76 Z1428 76),(R Z6024 u118 118),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2376 102),Z7157,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3458⟩,⟨⟨Z671,(R Z5297 u106 106),Z671,Z671⟩,⟨(R u24 Z1620 24),Z6328,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2606 49),Z7346,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3701⟩,⟨⟨Z972,Z5404,Z972,Z972⟩,⟨(R u102 Z1952 102),Z6685,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2979,Z7700,Z2979,Z2979⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4572 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1292,(R (R Z5769 u100 100) u106 106),Z1292,Z1292⟩,⟨Z2197,Z6983,Z2197,Z2197⟩,(R u127 Z3260 127)⟩,⟨⟨Z459,Z5191,Z459,Z459⟩,⟨Z1481,Z6100,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7195,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3524⟩,⟨⟨(R Z719 u80 80),(R Z5332 u90 90),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7432 u118 118),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3760⟩,⟨⟨(R u116 Z1011 116),(R Z5534 u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1983,Z6752,Z1983,Z1983⟩,⟨(R u63 Z3024 63),(R Z7739 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4660 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1308,(R Z5839 u106 106),Z1308,Z1308⟩,⟨Z2248,Z7044,Z2248,Z2248⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5228 u90 90) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z6172,Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z7239,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5350,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,Z6540,Z1782,Z1782⟩,⟨(R Z2776 u38 38),Z7604,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3847⟩,⟨⟨(R u24 Z1077 24),(R Z5564 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z2059 102),Z6813,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z3106 116),Z7770,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z5615 u100 100),Z1119,Z1119⟩,⟨Z2122,Z6858,Z2122,Z2122⟩,⟨Z3192,Z7808,Z3192,Z3192⟩⟩,⟨⟨(R u72 Z285 72),Z5057,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1399,Z5956,Z1399,Z1399⟩,⟨Z2347,Z7131,Z2347,Z2347⟩,Z3372⟩,⟨⟨(R u15 Z622 15),(R Z5271 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1546,Z6264,Z1546,Z1546⟩,⟨(R u49 Z2547 49),Z7267,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3654⟩,⟨⟨(R Z915 u90 90),(R Z5380 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1843 u52 52),Z6633,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2914 49),Z7667,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4516 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R (R Z1205 u8 8) u23 23) 24),(R Z5733 u106 106),(R u24 (R (R Z1205 u8 8) u23 23) 24),(R u24 (R (R Z1205 u8 8) u23 23) 24)⟩,⟨Z2147,Z6908,Z2147,Z2147⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5105 u90 90) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1438,Z6040,Z1438,Z1438⟩,⟨Z2384,Z7162,Z2384,Z2384⟩,Z3493⟩,⟨⟨Z695,Z5301,Z695,Z695⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),Z6408,(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7356,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3716⟩,⟨⟨Z978,Z5409,Z978,Z978⟩,⟨(R u102 Z1959 102),Z6700,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2989,Z7711,Z2989,Z2989⟩,Z4180⟩⟩,⟨⟨⟨Z151,(R Z4588 u100 100),Z151,Z151⟩,⟨Z1296,(R Z5775 u100 100),Z1296,Z1296⟩,⟨Z2214,Z6996,Z2214,Z2214⟩,(R u63 Z3266 63)⟩,⟨⟨Z484,Z5197,Z484,Z484⟩,⟨(R Z1496 u95 95),Z6120,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2475,Z7217,Z2475,Z2475⟩,Z3553⟩,⟨⟨(R u15 Z728 15),(R Z5336 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u38 38),Z6476,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7456,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3764⟩,⟨⟨Z1023,(R Z5540 u90 90),Z1023,Z1023⟩,⟨Z2009,Z6757,Z2009,Z2009⟩,⟨(R u127 Z3050 127),(R Z7746 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,(R Z5845 u106 106),Z1343,Z1343⟩,⟨Z2256,Z7052,Z2256,Z2256⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z599 76),(R Z5240 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1514,Z6189,Z1514,Z1514⟩,⟨(R u113 Z2525 113),Z7243,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5360,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z6556,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,Z7626,Z2806,Z2806⟩,Z3860⟩,⟨⟨Z1082,(R (R Z5569 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u102 Z2070 102),Z6822,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3113,Z7777,Z3113,Z3113⟩,Z4312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23372 ok23372)
