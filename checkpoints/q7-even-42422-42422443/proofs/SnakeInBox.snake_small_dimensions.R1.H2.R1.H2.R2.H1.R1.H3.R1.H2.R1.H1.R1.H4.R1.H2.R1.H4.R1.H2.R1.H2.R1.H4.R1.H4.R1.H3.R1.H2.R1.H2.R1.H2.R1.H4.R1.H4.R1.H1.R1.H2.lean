import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s21154 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927837191689322542) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 1044928579017981960) (lf 135804250415303) (lf 135804250415303)) (lf 115457138689183988937637950)) (node (node (lf 11745222791) (lf 963886879429279828) (lf 11745222791) (lf 11745222791)) (node (lf 12684927125) (lf 8265123242996786741326) (lf 12684927125) (lf 12684927125)) (node (lf 12987084341976450695200) (lf 127550328700940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309861)) (node (node (lf 12550627475) (lf 9150368766067990708240) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021037) (lf 1004418175557320724) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056427) (lf 9003056033251550101540) (lf 2056427) (lf 2056427)) (lf 3178845)) (node (node (lf 352291) (lf 8265105201110486532124) (lf 352291) (lf 352291)) (node (lf 12322848423038629232654) (lf 134148203995204) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130743) (lf 6174621764) (lf 16712130743) (lf 16712130743)) (lf 783715955829489692))) (node (node (node (lf 1597587) (lf 878307492667850806) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 819750797209681966) (lf 3154468903) (lf 3154468903)) (node (lf 8120901717) (lf 891816085010481160) (lf 8120901717) (lf 8120901717)) (lf 8658067577)) (node (node (lf 14161191059) (lf 1135024766928781398) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 9298167937122211463254) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990887) (lf 891794094777892884) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 87971467575444) (lf 7896161305839299887120) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564859) (lf 1098968476817285156) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 8560181056392919564330) (lf 7449731119) (lf 7449731119)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 9150359772062875484200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222074355730) (lf 972892974609006674) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955257345633878072) (lf 8560262136579375169606) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1008913529384468508))) (node (node (node (lf 4765048839) (lf 954865386523361338) (lf 4765048839) (lf 4765048839)) (node (lf 4362461201) (lf 8043735279319965663286) (lf 4362461201) (lf 4362461201)) (node (lf 104576584825608357357961242) (lf 118753161986056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1157563659344150720)) (node (node (lf 1286293) (lf 6420169578360718196752) (lf 1286293) (lf 1286293)) (node (lf 94905178124558541550665770) (lf 12818546696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443580645) (lf 81370035027988) (lf 16443580645) (lf 16443580645)) (lf 3227973)) (node (node (lf 1319055) (lf 6715389547731715719196) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 972875382422962226) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 1098987168514752568) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 2751782921) (lf 9298023796645367906344) (lf 2751782921) (lf 2751782921)) (node (lf 46734814781461) (lf 3758194696) (lf 46734814781461) (lf 46734814781461)) (lf 8389615675) (lf 981891932425502760))) (node (node (node (lf 15944059559947) (lf 1008913531800387648) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357025861650) (lf 8265096213702441074752) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556701) (lf 846766893925957644) (lf 68725718556701) (lf 68725718556701)) (lf 3277077)) (node (node (lf 14429642899) (lf 6420241635954756255760) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 103360468844556) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121032805) (lf 6936741473815424745508) (lf 8121032805) (lf 8121032805)) (lf 3440975)) (node (node (lf 6509830173) (lf 9150422815860589019164) (lf 6509830173) (lf 6509830173)) (node (lf 7047159879) (lf 1098981670956818492) (lf 7047159879) (lf 7047159879)) (node (lf 16980549875) (lf 7969885255928744820796) (lf 16980549875) (lf 16980549875)) (lf 878301992559493136)) (node (node (lf 15570641060) (lf 7822203208151649861676) (lf 15570641060) (lf 15570641060)) (node (lf 134704738771093) (lf 747687700647411720) (lf 134704738771093) (lf 134704738771093)) (lf 14020102025498824769596) (lf 963877534184423468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534318641198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 8265069181109560524844) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061571222) (lf 891810587452260360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105567)) (node (node (lf 1140973581) (lf 116555749425187) (lf 1140973581) (lf 1140973581)) (node (lf 103366039732372) (lf 963886876006727764) (lf 103366039732372) (lf 103366039732372)) (node (lf 1153045214564909216) (lf 127550328897548) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3260711)) (node (node (lf 14698373275) (lf 9150404794865009737744) (lf 14698373275) (lf 14698373275)) (node (lf 16980123837) (lf 1044957719029415956) (lf 16980123837) (lf 16980123837)) (node (lf 2072811) (lf 945847186716393510) (lf 2072811) (lf 2072811)) (lf 3375457)) (node (node (lf 1400995) (lf 1008892085954936860) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 108858027245638) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 1098993765584617540) (lf 16577781943) (lf 16577781943)) (lf 837759151358033948))) (node (node (node (lf 4630585349) (lf 954870335600754742) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 8265006131814288850990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564384981) (lf 1044938474622779400) (lf 14564384981) (lf 14564384981)) (lf 8658034801)) (node (node (lf 14161240211) (lf 119859854573658) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 9298167939321234718810) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925283) (lf 81370034929684) (lf 1925283) (lf 1925283)) (lf 3359035)) (node (node (lf 270363) (lf 963849492611383312) (lf 270363) (lf 270363)) (node (lf 4362575929) (lf 860290894061338662) (lf 4362575929) (lf 4362575929)) (node (lf 16040911023) (lf 972880879511109688) (lf 16040911023) (lf 16040911023)) (lf 3252619)) (node (node (lf 127005338443943) (lf 8264961092519480180776) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953375891) (lf 1099000918718709842) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283625) (lf 9003056051943247773766) (lf 141303956283625) (lf 141303956283625)) (lf 1135014318951071772))) (node (node (node (lf 13355901063) (lf 981891933633462330) (lf 13355901063) (lf 13355901063)) (node (lf 3020234769) (lf 1116992771199991862) (lf 3020234769) (lf 3020234769)) (node (lf 122060489244826) (lf 118753430536200) (lf 122060489244826) (lf 122060489244826)) (lf 3260675)) (node (node (lf 1745045) (lf 6346436645261274316816) (lf 1745045) (lf 1745045)) (node (lf 103916399648939) (lf 127550328922120) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 891794096254402580) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 1269903) (lf 7822194192156302082076) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 6375899192) (lf 1630279) (lf 1630279)) (node (lf 16846315699) (lf 1098993765584617528) (lf 16846315699) (lf 16846315699)) (lf 3359103)) (node (node (lf 7046766629) (lf 963862686750916648) (lf 7046766629) (lf 7046766629)) (node (lf 51133264076821) (lf 118753161478152) (lf 51133264076821) (lf 51133264076821)) (lf 16980599003) (lf 107213658914856))) (node (node (node (lf 9887652990688889487364) (lf 1135012670153392192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 981890279399964736) (lf 12550824083) (lf 12550824083)) (node (lf 794719) (lf 846770192460890124) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 10738647188) (lf 7600833256674315042832) (lf 10738647188) (lf 10738647188)) (node (lf 35738221912093) (lf 108858027065356) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121032745) (lf 90166127951908) (lf 8121032745) (lf 8121032745)) (lf 3227987)) (node (node (lf 1319069) (lf 864776897878818844) (lf 1319069) (lf 1319069)) (node (lf 5973254153) (lf 6375948356) (lf 5973254153) (lf 5973254153)) (node (lf 16712114405) (lf 1044938474622894140) (lf 16712114405) (lf 16712114405)) (lf 927848735286345744)) (node (node (lf 102816082665643) (lf 9150368781461153497132) (lf 102816082665643) (lf 102816082665643)) (node (lf 134154714497172) (lf 891802890870751240) (lf 134154714497172) (lf 134154714497172)) (lf 17249050813) (lf 94568939651116)))) (node (node (node (node (lf 1597573) (lf 95668451278894) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 954857686519414828) (lf 3020201997) (lf 3020201997)) (node (lf 53332287348821) (lf 108856349229064) (lf 53332287348821) (lf 53332287348821)) (lf 2056383)) (node (node (lf 1543675923) (lf 1117009268907638868) (lf 1543675923) (lf 1543675923)) (node (lf 134153036398740) (lf 9298140914424935563348) (lf 134153036398740) (lf 134153036398740)) (node (lf 942187) (lf 747678905762365460) (lf 942187) (lf 942187)) (lf 3326251)) (node (node (lf 51131384569877) (lf 7822284257551779889168) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091053) (lf 846766896274964516) (lf 16980091053) (lf 16980091053)) (node (lf 1876141) (lf 9002812842170206535722) (lf 1876141) (lf 1876141)) (lf 3490145)) (node (node (lf 88255274378863047984037892) (lf 6715389554328785485864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843345) (lf 1098987173548294214) (lf 1843345) (lf 1843345)) (node (lf 66528306077785) (lf 127550328897604) (lf 66528306077785) (lf 66528306077785)) (lf 927848736091652124))) (node (node (node (lf 2483200005) (lf 1008913531129298998) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 954858786031042606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930389) (lf 118753161936904) (lf 136904298930389) (lf 136904298930389)) (lf 8657969217)) (node (node (lf 1243039678521843730) (lf 1117015865977405536) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11511308769138242404392) (lf 81370235961352) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8929278100447367282850) (lf 7305757411287486660628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326269)) (node (node (lf 221207) (lf 1134986279256981520) (lf 221207) (lf 221207)) (node (lf 106115624304800) (lf 1044957720237375526) (lf 106115624304800) (lf 106115624304800)) (node (lf 1657395039200723048) (lf 115454224400440) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 9297996775047603634216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206032956583854226) (lf 127550328922204) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445854497302812360920) (lf 1044950569250947154) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 878297596123529256))) (node (node (node (lf 9740061023700435124228) (lf 1116999922454822970) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583670289) (lf 7896134307331279798330) (lf 7583670289) (lf 7583670289)) (node (lf 68725987057755) (lf 134148203970568) (lf 68725987057755) (lf 68725987057755)) (lf 3178765)) (node (node (lf 3691175955) (lf 7084306408210998558736) (lf 3691175955) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 81370235961356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257863) (lf 9002956945263654748180) (lf 15638257863) (lf 15638257863)) (lf 3457353)) (node (node (lf 1564823) (lf 774704905331245084) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 127558314950712) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727597867109) (lf 127550328897592) (lf 68727597867109) (lf 68727597867109)) (lf 3506559)) (node (node (lf 3825541129) (lf 1008898683024703528) (lf 3825541129) (lf 3825541129)) (node (lf 64327672045637) (lf 81367618715656) (lf 64327672045637) (lf 64327672045637)) (lf 16846250203) (lf 878297596391964716))) (node (node (node (lf 5301739535) (lf 963883580894396494) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 1116998268758130752) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843423) (lf 118753161838604) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 14496825492) (lf 774698308261478416) (lf 14496825492) (lf 14496825492)) (node (lf 11658900736126696652828) (lf 6376095756) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1117020816129425576) (lf 8560136017098110894116) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408215)) (node (node (lf 1319057) (lf 8265069172313467502620) (lf 1319057) (lf 1319057)) (node (lf 12175328519692063694914) (lf 118753631862852) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023543) (lf 9002983988851651575868) (lf 2023543) (lf 2023543)) (lf 1008913528579162128)) (node (node (lf 129205167055019) (lf 7084387488397454164012) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834326425623) (lf 91263223513096) (lf 47834326425623) (lf 47834326425623)) (lf 1056887) (lf 1135001675037114412)))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 1597575) (lf 1597575)) (node (lf 12684992683) (lf 1008900882047959084) (lf 12684992683) (lf 12684992683)) (node (lf 66526963769431) (lf 6174474248) (lf 66526963769431) (lf 66526963769431)) (lf 1958111)) (node (node (lf 5570453523) (lf 1008923977362178134) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1117009263874408532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 6936741465019331723284) (lf 1990885) (lf 1990885)) (lf 3195187)) (node (node (lf 85837127663781805736280076) (lf 864770300809052176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 891817740586237988) (lf 516155) (lf 516155)) (node (lf 7584211023) (lf 7969840210036866383914) (lf 7584211023) (lf 7584211023)) (lf 3285391)) (node (node (lf 11342749829) (lf 7895981175048344272936) (lf 11342749829) (lf 11342749829)) (node (lf 102158438020456222141603906) (lf 6376095818) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943320) (lf 7969939304621831503942) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 963877533110681628))) (node (node (node (lf 11007066245) (lf 1135014320695902262) (lf 11007066245) (lf 11007066245)) (node (lf 7583686701) (lf 1116988373153480750) (lf 7583686701) (lf 7583686701)) (node (lf 1117015867454570708) (lf 972886377069330440) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 17249050817)) (node (node (lf 1220755) (lf 138551552344176) (lf 1220755) (lf 1220755)) (node (lf 33539064487963) (lf 12818350088) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852564549) (lf 8560136008302017871892) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 778255) (lf 8264898035527627112476) (lf 778255) (lf 778255)) (node (lf 1597507) (lf 93464864260138) (lf 1597507) (lf 1597507)) (node (lf 7718199347) (lf 134148203774008) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 8043645199630836695080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 1099005867393450088) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315186392) (lf 1098997064119582808) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 878307491728326696))) (node (node (node (lf 5033517067) (lf 954870336271843392) (lf 5033517067) (lf 5033517067)) (node (lf 7583834129) (lf 9298167921729048674362) (lf 7583834129) (lf 7583834129)) (node (lf 68725718605853) (lf 1044916484389896204) (lf 68725718605853) (lf 68725718605853)) (lf 3293453)) (node (node (lf 1237127) (lf 8264898028930557345808) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 93464864047116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 9003056024455457079316) (lf 16577781959) (lf 16577781959)) (lf 3260747)) (node (node (lf 8191210140627507527822) (lf 783712104586002460) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 103360468959292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936101522781798484) (lf 972880879511175228) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878296495001272336)) (node (node (lf 128104447402149) (lf 6715398563727063498796) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762974726248130400518164) (lf 972858889278226440) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 68727329235005) (lf 878307491996762156))) (node (node (node (lf 11745239183) (lf 1008919579315667022) (lf 11745239183) (lf 11745239183)) (node (lf 16443220147) (lf 954876378217087054) (lf 16443220147) (lf 16443220147)) (node (lf 1843297) (lf 1044938474622779404) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 6107389979) (lf 7084333429808762830864) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 860278798225293332) (lf 12685107373) (lf 12685107373)) (node (lf 136355080077480) (lf 9002902910864219226148) (lf 136355080077480) (lf 136355080077480)) (lf 3539287)) (node (node (lf 15100813457) (lf 954848890426392604) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 127556167467076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 972886377069330500) (lf 7986667575) (lf 7986667575)) (lf 1134996725959720976)) (node (node (lf 8633913991695816810658) (lf 7600923344060025405484) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103367511432038939215151126) (lf 93462246801416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007727) (lf 837765199141748782))))) (node (node (node (node (node (lf 155653) (lf 927848737299611694) (lf 155653) (lf 155653)) (node (lf 3020251173) (lf 864785693971841068) (lf 3020251173) (lf 3020251173)) (node (lf 119311441649815) (lf 97860293378056) (lf 119311441649815) (lf 119311441649815)) (lf 2105595)) (node (node (lf 13892706439) (lf 963886881576763476) (lf 13892706439) (lf 13892706439)) (node (lf 16443220133) (lf 9298167932724164952142) (lf 16443220133) (lf 16443220133)) (node (lf 12987084341976450662432) (lf 1044943972181000204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326245)) (node (node (lf 14698111123) (lf 9297942718657935556624) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 972858889748545556) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925291) (lf 91264028966950) (lf 1925291) (lf 1925291)) (lf 3244381)) (node (node (lf 417827) (lf 8265123215508996046876) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 134155384815684) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 972892974139195460) (lf 16577880279) (lf 16577880279)) (lf 878297595318222876))) (node (node (node (lf 7158066364012550996100) (lf 927841589735833654) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 7084387489496965791790) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967257) (lf 945859281344233480) (lf 8120967257) (lf 8120967257)) (lf 8658067569)) (node (node (lf 12013723795) (lf 1008926174237950042) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 1117010363386036310) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892547) (lf 81368826970132) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 103364831715482) (lf 8265096187314162008080) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564855) (lf 860280998456541222) (lf 1564855) (lf 1564855)) (node (lf 16040943823) (lf 1098971775352143914) (lf 16040943823) (lf 16040943823)) (lf 3506545)) (node (node (lf 88859811120682653817520134) (lf 9297933724652820332584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410953392339) (lf 115455097012306) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554793) (lf 9002983994349209714758) (lf 136905775554793) (lf 136905775554793)) (lf 107212853608476))) (node (node (node (lf 11208351879) (lf 954870335869190202) (lf 11208351879) (lf 11208351879)) (node (lf 7583834159) (lf 954863184077553718) (lf 7583834159) (lf 7583834159)) (node (lf 104576584825608357357895706) (lf 972892974139195400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162371)) (node (node (lf 14295474325) (lf 7084252365015470014480) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 6376095752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241445) (lf 1044916484390289428) (lf 15638241445) (lf 15638241445)) (lf 3260741)) (node (node (lf 1564833) (lf 6862963500321660567580) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 1044957721042681906) (lf 1630403) (lf 1630403)) (node (lf 16577880275) (lf 118753161986104) (lf 16577880275) (lf 16577880275)) (lf 3441021)) (node (node (lf 7046766631) (lf 927833889731887144) (lf 7046766631) (lf 7046766631)) (node (lf 64327135158293) (lf 103358119641096) (lf 64327135158293) (lf 64327135158293)) (lf 8255135803) (lf 1008913530189774888))) (node (node (node (lf 15944059559941) (lf 105564055928896) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550856883) (lf 954868681635692608) (lf 12550856883) (lf 12550856883)) (node (lf 12839492374438441861204) (lf 90164517175308) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3293461)) (node (node (lf 14429905047) (lf 6715389541134645952528) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 12818350092) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121098345) (lf 846766893926121508) (lf 8121098345) (lf 8121098345)) (lf 3457359)) (node (node (lf 4362346513) (lf 7822284264148849655836) (lf 4362346513) (lf 4362346513)) (node (lf 5973270537) (lf 108864469516356) (lf 5973270537) (lf 5973270537)) (node (lf 139104933028069) (lf 891816086486958140) (lf 139104933028069) (lf 139104933028069)) (lf 864780748316999696)) (node (node (lf 1400875) (lf 7895990184446622285868) (lf 1400875) (lf 1400875)) (node (lf 134154915848402) (lf 90163711868936) (lf 134154915848402) (lf 134154915848402)) (lf 16980599029) (lf 981891932693938220)))) (node (node (node (node (lf 1106053) (lf 981880387217866798) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 927836088755142700) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061472918) (lf 972875381952888840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056439)) (node (node (lf 1140957193) (lf 116559172206676) (lf 1140957193) (lf 1140957193)) (node (lf 134153036513444) (lf 8265123246295321624660) (lf 134153036513444) (lf 134153036513444)) (node (lf 876645) (lf 738671706507608084) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 1286173) (lf 7084387473004291375120) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 1098983322371915796) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925293) (lf 7969885243834116915238) (lf 1925293) (lf 1925293)) (lf 3408225)) (node (node (lf 1466531) (lf 9298167905236374257692) (lf 1466531) (lf 1466531)) (node (lf 1843407) (lf 122608834805830) (lf 1843407) (lf 1843407)) (node (lf 16577650871) (lf 118753430536260) (lf 16577650871) (lf 16577650871)) (lf 878304192388087836))) (node (node (node (lf 1409392645) (lf 963877534855512118) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 864786793483468846) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136904298930391) (lf 1098981670956531720) (lf 136904298930391) (lf 136904298930391)) (lf 8658034785)) (node (node (lf 14161436819) (lf 1117012567442522202) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 1135026961187209306) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 1044916484390191124) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 270359) (lf 8265123208911926280208) (lf 270359) (lf 270359)) (node (lf 4362543137) (lf 105014501081126) (lf 4362543137) (lf 4362543137)) (node (lf 16040714415) (lf 1044938474622779448) (lf 16040714415) (lf 16040714415)) (lf 3375481)) (node (node (lf 127005875314855) (lf 819747498674798632) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206034056162730178) (lf 118753631895640) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303956283609) (lf 1099005860212703306) (lf 141303956283609) (lf 141303956283609)) (lf 774711505823563816))) (node (node (node (lf 13356032135) (lf 1008913531397734458) (lf 13356032135) (lf 13356032135)) (node (lf 7583670313) (lf 8265006138411358617658) (lf 7583670313) (lf 7583670313)) (node (lf 1126021967331868826) (lf 1044953867785797640) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3285391)) (node (node (lf 10537312389) (lf 6420223621556246741008) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 127558314950664) (lf 103916399583387) (lf 103916399583387)) (node (lf 6912794663) (lf 9002902902068126203924) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 1564827) (lf 7895981168451274506268) (lf 1564827) (lf 1564827)) (node (lf 5839118407) (lf 6375948344) (lf 5839118407) (lf 5839118407)) (node (lf 16309182643) (lf 118753430536248) (lf 16309182643) (lf 16309182643)) (lf 3383707)) (node (node (lf 31338833158153) (lf 9150548923247225389096) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327403610181) (lf 6174113800) (lf 64327403610181) (lf 64327403610181)) (lf 16980598971) (lf 1116999921246863400))) (node (node (node (lf 9887652997285959254020) (lf 1135014321366990912) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308986035) (lf 1008911877164236864) (lf 16308986035) (lf 16308986035)) (node (lf 778331) (lf 93463052107788) (lf 778331) (lf 778331)) (lf 3440925)) (node (node (lf 118757994446996) (lf 7822194185559232315408) (lf 118757994446996) (lf 118757994446996)) (node (lf 68723839311917) (lf 6375948300) (lf 68723839311917) (lf 68723839311917)) (node (lf 136904835915945) (lf 1044925280483213348) (lf 136904835915945) (lf 136904835915945)) (lf 3277139)) (node (node (lf 10805813393) (lf 9150449837458353291292) (lf 10805813393) (lf 10805813393)) (node (lf 7046995977) (lf 14965882948) (lf 7046995977) (lf 7046995977)) (node (lf 16712114389) (lf 8560235109484052758588) (lf 16712114389) (lf 16712114389)) (lf 954870333050617872)) (node (node (lf 96218878664843) (lf 9297942734051098345516) (lf 96218878664843) (lf 96218878664843)) (node (lf 1761367) (lf 972867685371379720) (lf 1761367) (lf 1761367)) (lf 16980549821) (lf 107213927350316)))) (node (node (node (node (lf 1138823) (lf 107214061568046) (lf 1138823) (lf 1138823)) (node (lf 4094009357) (lf 9150539918246993887276) (lf 4094009357) (lf 4094009357)) (node (lf 5973401685) (lf 4966514696) (lf 5973401685) (lf 5973401685)) (lf 2023663)) (node (node (lf 3422724115) (lf 1135023667417153620) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1008922872280514644) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 747678906567671828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)) (node (node (lf 51131384569869) (lf 7896071233846752313360) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091037) (lf 105014366863396) (lf 16980091037) (lf 16980091037)) (node (lf 2072749) (lf 93463052222506) (lf 2072749) (lf 2072749)) (lf 3514795)) (node (node (lf 10773348921001831055364) (lf 6862963506918730334248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15034073232) (lf 1098987168514957382) (lf 15034073232) (lf 15034073232)) (node (lf 66528306077753) (lf 134148203970628) (lf 66528306077753) (lf 66528306077753)) (lf 954852741669879836))) (node (node (node (lf 4630683653) (lf 100066497790006) (lf 4630683653) (lf 4630683653)) (node (lf 3154485289) (lf 8265123225404600696878) (lf 3154485289) (lf 3154485289)) (node (lf 15101272277) (lf 6174572552) (lf 15101272277) (lf 15101272277)) (lf 8657838145)) (node (node (lf 1243039678052057092) (lf 1135030264486920288) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1405189058262908968) (lf 105014366601224) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7852597349) (lf 846758098772656148) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 221199) (lf 6346436651858344083484) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 1098983323579875366) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990771) (lf 118753161936952) (lf 1990771) (lf 1990771)) (lf 3473785)) (node (node (lf 8486322024707362447522) (lf 7600923341861002149928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1744981) (lf 127558314950748) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284712) (lf 1098993765584699474) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 878301994170105896))) (node (node (node (lf 1138699) (lf 1135009371618508858) (lf 1138699) (lf 1138699)) (node (lf 4362412049) (lf 8265069188806141919290) (lf 4362412049) (lf 4362412049)) (node (lf 53332555816989) (lf 1099005860212703240) (lf 53332555816989) (lf 53332555816989)) (lf 3195149)) (node (node (lf 3691175943) (lf 7822176171160722800656) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029098) (lf 90166329114636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257831) (lf 9002983966861419020308) (lf 15638257831) (lf 15638257831)) (lf 3162443)) (node (node (lf 1826967) (lf 9150359765465805717532) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 105015977476156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727597867093) (lf 134148203970616) (lf 68727597867093) (lf 68727597867093)) (lf 3539327)) (node (node (lf 7046897705) (lf 9150593959243499175976) (lf 7046897705) (lf 7046897705)) (node (lf 51132995510293) (lf 846758097832804360) (lf 51132995510293) (lf 51132995510293)) (lf 16846250171) (lf 878301994438541356))) (node (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 1135012667536048192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 127550328602636) (lf 1827035) (lf 1827035)) (lf 3440927)) (node (node (lf 1269787) (lf 9150359758868735950864) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 127550328922124) (lf 12953559227) (lf 12953559227)) (node (lf 128108541542568) (lf 891802890871013412) (lf 128108541542568) (lf 128108541542568)) (lf 3424599)) (node (node (lf 1581217) (lf 7896161312436369653788) (lf 1581217) (lf 1581217)) (node (lf 12175256455500754599946) (lf 6174572607) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147507) (lf 1044938474623041596) (lf 8121147507) (lf 8121147507)) (lf 89619862257680)) (node (node (lf 129204361715851) (lf 8264979109117012951084) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426781003799) (lf 846767993437601800) (lf 65426781003799) (lf 65426781003799)) (lf 1056879) (lf 1135014320024813612)))) (node (node (node (node (lf 1204363) (lf 1135014320159031342) (lf 1204363) (lf 1204363)) (node (lf 12684992677) (lf 9150593961442522431532) (lf 12684992677) (lf 12684992677)) (node (lf 8120901719) (lf 127550328602632) (lf 8120901719) (lf 8120901719)) (lf 1958079)) (node (node (lf 10134659219) (lf 117658683834454) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1135023662652325972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 9002776801278559600660) (lf 1876163) (lf 1876163)) (lf 3277107)) (node (node (lf 85837127663780156267462668) (lf 9150449830861283524624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 90166329425956) (lf 516151) (lf 516151)) (node (lf 7584210991) (lf 8560136020396645777450) (lf 7584210991) (lf 7584210991)) (lf 3375473)) (node (node (lf 15369314469) (lf 8043555127638289121320) (lf 15369314469) (lf 15369314469)) (node (lf 102157552558725185994768402) (lf 127550328922186) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955258445950812216) (lf 945864779573641286) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 981870486713819164))) (node (node (node (lf 1105927) (lf 878307492936286266) (lf 1105927) (lf 1105927)) (node (lf 4362461225) (lf 1135002771931398190) (lf 4362461225) (lf 4362461225)) (node (lf 1794139) (lf 108857825738760) (lf 1794139) (lf 1794139)) (lf 17249018081)) (node (node (lf 14295408787) (lf 1135043458626453624) (lf 14295408787) (lf 14295408787)) (node (lf 67624059232307) (lf 6375899144) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564517) (lf 9002857866071852417044) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 86441664369572614215221262) (lf 756690506821730332) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 93464864309290) (lf 565315) (lf 565315)) (node (lf 16577896691) (lf 945864778902454328) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 1384489) (lf 8265006128515753967656) (lf 1384489) (lf 1384489)) (node (lf 64327672045651) (lf 81365202731016) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410180968664) (lf 9003056061838852423768) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 927848736896958504))) (node (node (node (lf 11476787339) (lf 963875884313002048) (lf 11476787339) (lf 11476787339)) (node (lf 11215908652483279650832) (lf 927847083871420480) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 68725987057749) (lf 1098959680723648524) (lf 68725987057749) (lf 68725987057749)) (lf 3326221)) (node (node (lf 1499287) (lf 756683909751963664) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 97862910623756) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 747687701855387684) (lf 16577781927) (lf 16577781927)) (lf 3293515)) (node (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 5973270597) (lf 1004418178241675324) (lf 5973270597) (lf 5973270597)) (node (lf 139104933028083) (lf 103360267583548) (lf 139104933028083) (lf 139104933028083)) (lf 783715955024183312)) (node (node (lf 11342758052) (lf 6862972516317008347180) (lf 11342758052) (lf 11342758052)) (node (lf 134704738771155) (lf 81370034634760) (lf 134704738771155) (lf 134704738771155)) (lf 14020102025499227619420) (lf 927848737165393964))) (node (node (node (lf 13892722831) (lf 113262784806990) (lf 13892722831) (lf 13892722831)) (node (lf 12013838485) (lf 8043744299713359953998) (lf 12013838485) (lf 12013838485)) (node (lf 12987084341976450695256) (lf 108856349327372) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3195173)) (node (node (lf 10537361547) (lf 7822203192758487072784) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 81370236354580) (lf 12685107357) (lf 12685107357)) (node (lf 1925227) (lf 8560235096289913225252) (lf 1925227) (lf 1925227)) (lf 3359067)) (node (node (lf 15101075617) (lf 9150539909450900865052) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 127550328922180) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 108857825738820) (lf 16712130803) (lf 16712130803)) (lf 1135014318145765392)) (node (node (lf 8633859947400709554314) (lf 7822284272944942678060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215052822) (lf 846770192460890120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007711) (lf 878304193596047406))))) (node (node (node (node (node (lf 90119) (lf 954858789453594670) (lf 90119) (lf 90119)) (node (lf 4094009387) (lf 9150449846254446313516) (lf 4094009387) (lf 4094009387)) (node (lf 9076798002144061571270) (lf 846774590507466760) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105591)) (node (node (lf 13892968591) (lf 981901280086278228) (lf 13892968591) (lf 13892968591)) (node (lf 16443220117) (lf 8043744303011894837332) (lf 16443220117) (lf 16443220117)) (node (lf 17248821465) (lf 118753430536204) (lf 17248821465) (lf 17248821465)) (lf 3211559)) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 12550627467) (lf 12550627467)) (node (lf 12953559213) (lf 81370236551188) (lf 12953559213) (lf 12953559213)) (node (lf 16040943787) (lf 972868784883171366) (lf 16040943787) (lf 16040943787)) (lf 3277149)) (node (node (lf 1351843) (lf 981870488190664732) (lf 1351843) (lf 1351843)) (node (lf 16040714439) (lf 108858027098182) (lf 16040714439) (lf 16040714439)) (node (lf 16577880247) (lf 115454895603780) (lf 16577880247) (lf 16577880247)) (lf 819744752848519196))) (node (node (node (lf 872488965) (lf 927848737836482614) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 837765195719196718) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709622509781) (lf 972880879511109640) (lf 123709622509781) (lf 123709622509781)) (lf 8658067553)) (node (node (lf 14161207443) (lf 1008926176385433690) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 1008926170815397978) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 945837291111645204) (lf 1990891) (lf 1990891)) (lf 3522871)) (node (node (lf 103364630364308) (lf 954842293356625936) (lf 103364630364308) (lf 103364630364308)) (node (lf 1564847) (lf 860285396503117862) (lf 1564847) (lf 1564847)) (node (lf 16040943791) (lf 7969885250431186681906) (lf 16040943791) (lf 16040943791)) (lf 3277173)) (node (node (lf 100617059377319) (lf 7084333443002902364200) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605092925651) (lf 1044957723190165586) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554777) (lf 1044943972181180486) (lf 136905775554777) (lf 136905775554777)) (lf 1116999920441557020))) (node (node (node (lf 13355835527) (lf 963877535123947578) (lf 13355835527) (lf 13355835527)) (node (lf 7583686673) (lf 963870383332311094) (lf 7583686673) (lf 7583686673)) (node (lf 138003407855771) (lf 115454895603720) (lf 138003407855771) (lf 138003407855771)) (lf 3187075)) (node (node (lf 1220741) (lf 7822122127965194256400) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550600218) (lf 14966030344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2007269) (lf 1098959680724041748) (lf 2007269) (lf 2007269)) (lf 3293509)) (node (node (lf 1826977) (lf 7084324429206577840156) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 103360468844600) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 115454895603768) (lf 16577880243) (lf 16577880243)) (lf 3506557)) (node (node (lf 3825541157) (lf 954855487496159272) (lf 3825541157) (lf 3825541157)) (node (lf 51133264076869) (lf 4563501064) (lf 51133264076869) (lf 51133264076869)) (lf 16980599027) (lf 92369916395560))) (node (node (node (lf 24740957921293) (lf 107215269527616) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 8265105220901695832128) (lf 12282388627) (lf 12282388627)) (node (lf 12839366271999406669852) (lf 1044925280483049484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326229)) (node (node (lf 14563860629) (lf 6862963493724590800912) (lf 14563860629) (lf 14563860629)) (node (lf 68723570860077) (lf 6375899148) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642281) (lf 945846087204667428) (lf 66528037642281) (lf 66528037642281)) (lf 3490127)) (node (node (lf 6509830161) (lf 8043645193033766928412) (lf 6509830161) (lf 6509830161)) (node (lf 7047012361) (lf 108858027065412) (lf 7047012361) (lf 7047012361)) (node (lf 16980582645) (lf 8560181066288524214332) (lf 16980582645) (lf 16980582645)) (lf 878307490117713936)) (node (node (lf 32438747504683) (lf 8264925065921484406828) (lf 32438747504683) (lf 32438747504683)) (node (lf 118761551708308) (lf 846766893925957640) (lf 118761551708308) (lf 118761551708308)) (lf 16980598973) (lf 1008900885470511148)))) (node (node (node (node (lf 1138821) (lf 1008901984982138926) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 8043735273822407524396) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798001593970114710) (lf 103358120001544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056431)) (node (node (lf 10035172900632860393480) (lf 116555749425219) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152365310100) (lf 981901274516242516) (lf 134152365310100) (lf 134152365310100)) (node (lf 942181) (lf 6936714443421567451156) (lf 942181) (lf 942181)) (lf 3162411)) (node (node (lf 33537050976269) (lf 837748703044780048) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 1099000914557960212) (lf 139101174472861) (lf 139101174472861)) (node (lf 2072805) (lf 801734196724121642) (lf 2072805) (lf 2072805)) (lf 3440993)) (node (node (lf 1351717) (lf 1134992876326748188) (lf 1351717) (lf 1351717)) (node (lf 1695889) (lf 1044943978019749958) (lf 1695889) (lf 1695889)) (node (lf 9150697582724241866934) (lf 1044953867785797700) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878307490923020316))) (node (node (node (lf 2483134469) (lf 981884785264377910) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 9150449847353957941294) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272279) (lf 108856349327368) (lf 15101272279) (lf 15101272279)) (lf 8658034753)) (node (node (lf 1220629) (lf 1135026965952036954) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1135030259722092640) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990819) (lf 1098959680723943444) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 270351) (lf 1008885488885170192) (lf 270351) (lf 270351)) (node (lf 8657575993) (lf 945860936248999974) (lf 8657575993) (lf 8657575993)) (node (lf 1076488969238724782) (lf 1098981670956531768) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3408249)) (node (node (lf 100617059360903) (lf 7084387486198430908456) (lf 100617059360903) (lf 100617059360903)) (node (lf 8043744303020015894674) (lf 1044957723592818776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641238745) (lf 8560262143176444936274) (lf 136905641238745) (lf 136905641238745)) (lf 878296496611885096))) (node (node (node (lf 891803995751956615) (lf 102265521045562) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4362444817) (lf 864793390553235514) (lf 4362444817) (lf 4362444817)) (node (lf 137453853434010) (lf 1098997064119549960) (lf 137453853434010) (lf 137453853434010)) (lf 3318163)) (node (node (lf 14295474325) (lf 6715371526736136437776) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 134153237331976) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 7969939277134040809492) (lf 16040927463) (lf 16040927463)) (lf 3293511)) (node (node (lf 1826971) (lf 8043555121041219354652) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 118760074313784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224480056519836713138) (lf 1044953867785797688) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408255)) (node (node (lf 57728185999397) (lf 8265123222106065813544) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933972254741) (lf 127550328242184) (lf 48933972254741) (lf 48933972254741)) (lf 16846315739) (lf 1135014319756378152))) (node (node (node (lf 1171471) (lf 954876381639639118) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 9150593972437638709312) (lf 16308920467) (lf 16308920467)) (node (lf 778327) (lf 1044928579017981964) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 14496743572) (lf 7895981161854204739600) (lf 14496743572) (lf 14496743572)) (node (lf 68723839311901) (lf 115455096930316) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835899561) (lf 1098968476816965668) (lf 136904835899561) (lf 136904835899561)) (lf 3424597)) (node (node (lf 12953329821) (lf 7896134290838605381660) (lf 12953329821) (lf 12953329821)) (node (lf 7047159817) (lf 115455096930372) (lf 7047159817) (lf 7047159817)) (node (lf 16980549845) (lf 9002956967253887303740) (lf 16980549845) (lf 16980549845)) (lf 963859940119330832)) (node (node (lf 129204361732267) (lf 7084369473998944649260) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106587159) (lf 1044925280483049480) (lf 48934106587159) (lf 48934106587159)) (lf 1153060609606975676) (lf 1116987276527599660)))) (node (node (node (node (lf 1204359) (lf 1116988376039227438) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 963864885774172204) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526426882133) (lf 115454224302088) (lf 66526426882133) (lf 66526426882133)) (lf 2023647)) (node (node (lf 5570207763) (lf 981902377450422358) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 9150593983432754987092) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 7748380189865518874644) (lf 1892581) (lf 1892581)) (lf 3244337)) (node (node (lf 85835946946058649289785356) (lf 8043645186436697161744) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9298023808194401632412) (lf 90166329376804) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 138554170441900) (lf 972870983906426922) (lf 138554170441900) (lf 138554170441900)) (lf 3539297)) (node (node (lf 10773348923200854310916) (lf 7084324435803647606824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728595) (lf 115455096930378) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 1099005860212703300) (lf 66528305946681) (lf 66528305946681)) (lf 954870333855924252))) (node (node (node (lf 4630814725) (lf 107214598438966) (lf 4630814725) (lf 4630814725)) (node (lf 4362461229) (lf 1008901981559586862) (lf 4362461229) (lf 4362461229)) (node (lf 16711885013) (lf 127550328700936) (lf 16711885013) (lf 16711885013)) (lf 17249050873)) (node (node (lf 10182981046450943836164) (lf 136352529055856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 105014500835336) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 7969840197942238478356) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 778267) (lf 6862945485923151052828) (lf 778267) (lf 778267)) (node (lf 1153027620231151776) (lf 860290894329774122) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852679251) (lf 6174572600) (lf 7852679251) (lf 7852679251)) (lf 3506553)) (node (node (lf 8486285992611741450374) (lf 7822284270745919422504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327403610195) (lf 134148203995228) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315284696) (lf 9003056058540317540434) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 878304193193394216))) (node (node (node (lf 2885787659) (lf 1135014320964337722) (lf 2885787659) (lf 2885787659)) (node (lf 7583834153) (lf 954865383100809274) (lf 7583834153) (lf 7583834153)) (node (lf 68725718605909) (lf 81367618715660) (lf 68725718605909) (lf 68725718605909)) (lf 3244301)) (node (node (lf 5838921751) (lf 7895963147455695224848) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 105014500835340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 1044916484390486036) (lf 16040911047) (lf 16040911047)) (lf 3195211)) (node (node (lf 1564815) (lf 9297933718055750565916) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 103360468910140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724936103172250681444) (lf 891816085010546748) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878294295977984016)) (node (node (lf 7046766601) (lf 1116985074618597416) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045589) (lf 81368424022024) (lf 64327672045589) (lf 64327672045589)) (lf 16846119099) (lf 878304193461829676))) (node (node (node (lf 9731956875) (lf 981897979403911246) (lf 9731956875) (lf 9731956875)) (node (lf 12685041829) (lf 7896161339924160348238) (lf 12685041829) (lf 12685041829)) (node (lf 1827031) (lf 103358656905228) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 3959660571) (lf 9297933711458680799248) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187757) (lf 127558314950668) (lf 106115557187757) (lf 106115557187757)) (node (lf 1117020816129425576) (lf 972867685371641892) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473751)) (node (node (lf 1843361) (lf 8043735265026314502172) (lf 1843361) (lf 1843361)) (node (lf 12175328513094792527882) (lf 6376095812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 9003056046445689634876) (lf 8121147479) (lf 8121147479)) (lf 107212048302096)) (node (node (lf 129205167022219) (lf 837764096207568940) (lf 129205167022219) (lf 129205167022219)) (node (lf 65426780905495) (lf 972868784883023880) (lf 65426780905495) (lf 65426780905495)) (lf 1056863) (lf 819750800632234030)))) (node (node (node (node (lf 1597579) (lf 837769597188259894) (lf 1597579) (lf 1597579)) (node (lf 103365704237220) (lf 1116987273641852972) (lf 103365704237220) (lf 103365704237220)) (node (lf 6510288981) (lf 134148203675656) (lf 6510288981) (lf 6510288981)) (lf 9445859000902036996286)) (node (node (lf 10403094675) (lf 117660831318102) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 8265123247394833252438) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 846758097833099284) (lf 1876131) (lf 1876131)) (lf 3309875)) (node (node (lf 85837127663781805736230924) (lf 9298023783451228373008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 945846088077295652) (lf 516143) (lf 516143)) (node (lf 7449960527) (lf 891806189405896746) (lf 7449960527) (lf 7449960527)) (lf 3441009)) (node (node (lf 8412490009117514285188) (lf 8264916056523206393896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102158438002440724053245970) (lf 127558314950730) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643491687329514818043960) (lf 8560235114981610897478) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 981874339434151964))) (node (node (node (lf 2617319431) (lf 927843788759089210) (lf 2617319431) (lf 2617319431)) (node (lf 3154452497) (lf 8265006136212335362102) (lf 3154452497) (lf 3154452497)) (node (lf 51133398278219) (lf 1044943972181000200) (lf 51133398278219) (lf 51133398278219)) (lf 17249018049)) (node (node (lf 10537312403) (lf 6198808649475800924176) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232299) (lf 108864469516296) (lf 67624059232299) (lf 67624059232299)) (node (lf 6778560549) (lf 945837291111743508) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1319067) (lf 9297915703657241051164) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 93464864456746) (lf 581699) (lf 581699)) (node (lf 16846332147) (lf 972886377069330488) (lf 16846332147) (lf 16846332147)) (lf 3375485)) (node (node (lf 2751782949) (lf 864783494948585512) (lf 2751782949) (lf 2751782949)) (node (lf 51132995624981) (lf 90162369495048) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 1099005860212703324) (lf 2056315) (lf 2056315)) (lf 954870334661230632))) (node (node (node (lf 11476885643) (lf 963877535526600768) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 7896161332227578953792) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 765702099425329164) (lf 53332555767837) (lf 53332555767837)) (lf 3490065)) (node (node (lf 1761431) (lf 9150341744470226436112) (lf 1761431) (lf 1761431)) (node (lf 35738222026797) (lf 6375800844) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 7969741127546529169444) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 2214830097) (lf 8264979100320919928860) (lf 2214830097) (lf 2214830097)) (node (lf 7047012421) (lf 1004421476776607804) (lf 7047012421) (lf 7047012421)) (node (lf 136905641320661) (lf 1044938474622844988) (lf 136905641320661) (lf 136905641320661)) (lf 878297594512916496)) (node (node (lf 127554691580068) (lf 7084333445201925619756) (lf 127554691580068) (lf 127554691580068)) (node (lf 119311307530389) (lf 1044916484389896200) (lf 119311307530389) (lf 119311307530389)) (lf 114852675792889672658288700) (lf 954870334929666092))) (node (node (node (lf 11745222795) (lf 1117005970372755534) (lf 11745222795) (lf 11745222795)) (node (lf 16443138213) (lf 8265105228598277226574) (lf 16443138213) (lf 16443138213)) (node (lf 12986944728738600517664) (lf 118753161936908) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227941)) (node (node (lf 12550643867) (lf 8264925050528321617936) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 122605479165972) (lf 16980091067) (lf 16980091067)) (node (lf 7181262891) (lf 8560262117887677497380) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 303139) (lf 9298113862040845713436) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 127558314950724) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 1044943972181000260) (lf 16712130791) (lf 16712130791)) (lf 878294296783290396)) (node (node (lf 8633913990596238000266) (lf 7896071249239915102252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748167) (lf 93463052107784) (lf 119311441748167) (lf 119311441748167)) (lf 974959) (lf 864786796906020910))))) (node (node (node (node (node (lf 155659) (lf 954870335063883822) (lf 155659) (lf 155659)) (node (lf 3020251149) (lf 9298023798844391161900) (lf 3020251149) (lf 3020251149)) (node (lf 8191327264458147414166) (lf 97861098684424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105583)) (node (node (lf 1187857) (lf 1008922877850550356) (lf 1187857) (lf 1187857)) (node (lf 16443023509) (lf 8265105231896812109908) (lf 16443023509) (lf 16443023509)) (node (lf 15101272225) (lf 1044953867785797644) (lf 15101272225) (lf 15101272225)) (lf 3227943)) (node (node (lf 14698111115) (lf 819734304535265296) (lf 14698111115) (lf 14698111115)) (node (lf 12953559197) (lf 1044916484390510612) (lf 12953559197) (lf 12953559197)) (node (lf 16846250155) (lf 1044926379994841126) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 1368227) (lf 9298140883638609985564) (lf 1368227) (lf 1368227)) (node (lf 13893165199) (lf 108864469696582) (lf 13893165199) (lf 13893165199)) (node (lf 16577781975) (lf 1044950569250865220) (lf 16577781975) (lf 16577781975)) (lf 878301993364799516))) (node (node (node (lf 2483101701) (lf 954863187500105782) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 7822284274044454305838) (lf 131403384971431) (lf 131403384971431)) (node (lf 136903762043093) (lf 103360267517960) (lf 136903762043093) (lf 136903762043093)) (lf 8658067521)) (node (node (lf 12013756563) (lf 119857707090010) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150593986731289870426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 972858889278521364) (lf 1925315) (lf 1925315)) (lf 3277113)) (node (node (lf 103364831715476) (lf 8265105194513416765456) (lf 103364831715476) (lf 103364831715476)) (node (lf 1581121) (lf 105014500982822) (lf 1581121) (lf 1581121)) (node (lf 16040911055) (lf 1098976173398655026) (lf 16040911055) (lf 16040911055)) (lf 3309941)) (node (node (lf 96218610196615) (lf 783718701655769128) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361377491) (lf 1098993765584724050) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456473) (lf 1098987168514932806) (lf 136905775456473) (lf 136905775456473)) (lf 1134996726765027356))) (node (node (node (lf 11208417415) (lf 981886984287633466) (lf 11208417415) (lf 11208417415)) (node (lf 4362444841) (lf 9150593966940080570422) (lf 4362444841) (lf 4362444841)) (node (lf 137453853434066) (lf 1098993765584617480) (lf 137453853434066) (lf 137453853434066)) (lf 3219847)) (node (node (lf 14295408773) (lf 702640714223419408) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124557991190806554) (lf 127556167467016) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876133) (lf 7969885233938512265236) (lf 1876133) (lf 1876133)) (lf 3342661)) (node (node (lf 1269911) (lf 7600833263271384809500) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 12818350136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846315731) (lf 1044950569250865208) (lf 16846315731) (lf 16846315731)) (lf 3539325)) (node (node (lf 2751766537) (lf 8265105207707556298792) (lf 2751766537) (lf 2751766537)) (node (lf 64327672078421) (lf 108856348868616) (lf 64327672078421) (lf 64327672078421)) (lf 16980599019) (lf 92366493474856))) (node (node (node (lf 80999653353768227677749252) (lf 1116999922857476160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308953267) (lf 963875880890449984) (lf 16308953267) (lf 16308953267)) (node (lf 12839492374438441811996) (lf 1098968476816801804) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375389)) (node (node (lf 14563942549) (lf 7084324422609508073488) (lf 14563942549) (lf 14563942549)) (node (lf 68723570860061) (lf 14965833740) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584161833) (lf 972867685371543588) (lf 7584161833) (lf 7584161833)) (lf 3162451)) (node (node (lf 6510092321) (lf 8265006121918684200988) (lf 6510092321) (lf 6510092321)) (node (lf 7047159877) (lf 12818399300) (lf 7047159877) (lf 7047159877)) (node (lf 136905641205973) (lf 9002902924058358759484) (lf 136905641205973) (lf 136905641205973)) (lf 927831143100301328)) (node (node (lf 90068884478223274941366282) (lf 783720900679024684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109332) (lf 90164517175304) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17249050869) (lf 1008913530458210348)))) (node (node (node (node (lf 1335429) (lf 1008913530592428078) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 8265096202707324796972) (lf 4094009381) (lf 4094009381)) (node (lf 1777753) (lf 4563861512) (lf 1777753) (lf 1777753)) (lf 2056415)) (node (node (lf 10738606222) (lf 116561319690324) (lf 10738606222) (lf 10738606222)) (node (lf 1098981675118133396) (lf 9150566961834990714964) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 876647) (lf 9002749779680795328532) (lf 876647) (lf 876647)) (lf 3309867)) (node (node (lf 51129237020685) (lf 7600923328666862616592) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 860278799299035172) (lf 12684992669) (lf 12684992669)) (node (lf 16980418733) (lf 7748434245155675324458) (lf 16980418733) (lf 16980418733)) (lf 3473761)) (node (node (lf 10773096719422698307588) (lf 6420241649148895789096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15101190289) (lf 1044957722384859206) (lf 15101190289) (lf 15101190289)) (node (lf 2039929) (lf 1098997064119550020) (lf 2039929) (lf 2039929)) (lf 927831143905607708))) (node (node (node (lf 4630618117) (lf 981891933365026870) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 9298023799943902789678) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711885015) (lf 115454224400392) (lf 16711885015) (lf 16711885015)) (lf 8657969249)) (node (node (lf 10182981046450943836164) (lf 123158389456992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023593) (lf 6375440392) (lf 66524816023593) (lf 66524816023593)) (node (lf 1597603) (lf 846758098370002964) (lf 1597603) (lf 1597603)) (lf 3522875)) (node (node (lf 778273) (lf 1116971880479064080) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 105014501277734) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211049) (lf 108856349327416) (lf 7584211049) (lf 7584211049)) (lf 3424633)) (node (node (lf 127005875364007) (lf 837761897184313384) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929188018558074372242) (lf 1098997064119607384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303956185305) (lf 9002984000946279481426) (lf 141303956185305) (lf 141303956185305)) (lf 783718705078321192))) (node (node (node (lf 2751602697) (lf 107214866874426) (lf 2751602697) (lf 2751602697)) (node (lf 7583834157) (lf 9150449853951027707962) (lf 7583834157) (lf 7583834157)) (node (lf 53332555817045) (lf 127550328897544) (lf 53332555817045) (lf 53332555817045)) (lf 3211529)) (node (node (lf 1237015) (lf 6862945479326081286160) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 134148203995144) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577798375) (lf 945837291782946836) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 1237135) (lf 8264916049926136627228) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 122610042732600) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007157) (lf 1098997064119550008) (lf 2007157) (lf 2007157)) (lf 3441023)) (node (node (lf 57727112224777) (lf 981877085260431400) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327403610133) (lf 747678904554258440) (lf 64327403610133) (lf 64327403610133)) (lf 16846315707) (lf 783720904101576748))) (node (node (node (lf 3154255887) (lf 954876383787122766) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 9298167925027583557696) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 103358120001548) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 14496825494) (lf 8264916043329066860560) (lf 14496825494) (lf 14496825494)) (node (lf 68723570745373) (lf 118753631862796) (lf 68723570745373) (lf 68723570745373)) (node (lf 136355080093924) (lf 846766894463025188) (lf 136355080093924) (lf 136355080093924)) (lf 3359063)) (node (node (lf 15100813469) (lf 8043708243428550230044) (lf 15100813469) (lf 15100813469)) (node (lf 1477237858288320580) (lf 122609640030276) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 9298276040563618513108) (lf 8560262131081817030716) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 963877532305375248)) (node (node (lf 102816082649227) (lf 819749697698054188) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426781003847) (lf 1098968476816801800) (lf 65426781003847) (lf 65426781003847)) (lf 1056891) (lf 1116999921515298860)))) (node (node (node (node (lf 1335431) (lf 1116999921649516590) (lf 1335431) (lf 1335431)) (node (lf 11611234469) (lf 981879284283686956) (lf 11611234469) (lf 11611234469)) (node (lf 6510288983) (lf 118753161838600) (lf 6510288983) (lf 6510288983)) (lf 2023615)) (node (node (lf 3422773267) (lf 981902379597906006) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258007) (lf 9298167936022699835476) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 9002758786880050085908) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 8265006115321614434320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 122606552907812) (lf 532543) (lf 532543)) (node (lf 1957999) (lf 846770192997908522) (lf 1957999) (lf 1957999)) (lf 3342691)) (node (node (lf 11611218085) (lf 7600833269868454576168) (lf 11611218085) (lf 11611218085)) (node (lf 50033618231379) (lf 118753631862858) (lf 50033618231379) (lf 50033618231379)) (node (lf 66527500640313) (lf 108857825771590) (lf 66527500640313) (lf 66527500640313)) (lf 963859940924637212))) (node (node (node (lf 11074183301) (lf 1116999922186387510) (lf 11074183301) (lf 11074183301)) (node (lf 3154485265) (lf 9298167915131978907694) (lf 3154485265) (lf 3154485265)) (node (lf 16711950553) (lf 134148203773960) (lf 16711950553) (lf 16711950553)) (lf 17249050849)) (node (node (lf 1243039678521843716) (lf 138549404860528) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 33539064487979) (lf 103360468844552) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 846758099980615700) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 188431) (lf 7084306414808068325404) (lf 188431) (lf 188431)) (node (lf 140750441922720) (lf 105014769516586) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852679219) (lf 127550328700984) (lf 7852679219) (lf 7852679219)) (lf 3539321)) (node (node (lf 8486322021408760414342) (lf 7896071247040891846696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972369429) (lf 1099005860212703327) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121531563521933528) (lf 1044953867785830488) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 864783498371137576))) (node (node (node (lf 5033271307) (lf 927848738507571264) (lf 5033271307) (lf 5033271307)) (node (lf 7583637521) (lf 8265105217603160948794) (lf 7583637521) (lf 7583637521)) (node (lf 51133398294557) (lf 846758097832804364) (lf 51133398294557) (lf 51133398294557)) (lf 3260685)) (node (node (lf 1237139) (lf 8043537100045640073232) (lf 1237139) (lf 1237139)) (node (lf 9224227824150619963546) (lf 91265840758796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911015) (lf 1098959680724238356) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 1826959) (lf 7084333436405832597532) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 122608163520572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13724918087124272316500) (lf 945859281344299068) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 774708755769425936)) (node (node (lf 57728185999369) (lf 1134999473396514856) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 945837291111350280) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 864785697394393132))) (node (node (node (lf 9731956871) (lf 981897981551394894) (lf 9731956871) (lf 9731956871)) (node (lf 12685041813) (lf 8265096221399022469198) (lf 12685041813) (lf 12685041813)) (node (lf 1827023) (lf 972880879511109644) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 6107144219) (lf 6862972500923845558288) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 134148203995148) (lf 139101174472891) (lf 139101174472891)) (node (lf 136355080093864) (lf 7969885242734605287460) (lf 136355080093864) (lf 136355080093864)) (lf 3490135)) (node (node (lf 12953329809) (lf 8265096193911231774748) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 14966030404) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 945864778902454340) (lf 8121147447) (lf 8121147447)) (lf 1116999919636250640)) (node (node (lf 6862972516324592599178) (lf 9150422824656682041388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215151174) (lf 1044926379994693640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007735) (lf 878301994572759086)))) (node (node (node (node (lf 1335443) (lf 878304194132918326) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1135001672419770412) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 103358656905224) (lf 66526963769429) (lf 66526963769429)) (lf 2105473)) (node (node (lf 12013707411) (lf 1117010368419266646) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 1008923971792142422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925351) (lf 81368424316948) (lf 1925351) (lf 1925351)) (lf 3326259)) (node (node (lf 846764701413228692) (lf 927820695592353808) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581247) (lf 90166329573412) (lf 1581247) (lf 1581247)) (node (lf 7449927759) (lf 1044928579018194986) (lf 7449927759) (lf 7449927759)) (lf 3457393)) (node (node (lf 1368103) (lf 774711502401011752) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 134148203995210) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445145505848) (lf 972886377337913414) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981891931620196380))) (node (node (node (lf 4764803079) (lf 927848738104918074) (lf 4764803079) (lf 4764803079)) (node (lf 7583686697) (lf 864791191529979958) (lf 7583686697) (lf 7583686697)) (node (lf 67626072694859) (lf 1098987168514752520) (lf 67626072694859) (lf 67626072694859)) (lf 17248821441)) (node (node (lf 10537312389) (lf 6346382602065745772560) (lf 10537312389) (lf 10537312389)) (node (lf 94902964506261946789871642) (lf 6375948296) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1908965) (lf 972858889278619668) (lf 1908965) (lf 1908965)) (lf 3178821)) (node (node (lf 1319063) (lf 6420241642551826022428) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 105015306387506) (lf 614467) (lf 614467)) (node (lf 16443662547) (lf 1044943972181000248) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 3825541159) (lf 9150449844055423057960) (lf 3825541159) (lf 3825541159)) (node (lf 64327135158341) (lf 93461307031560) (lf 64327135158341) (lf 64327135158341)) (lf 8389615707) (lf 963877533915988008))) (node (node (node (lf 93468824289419) (lf 981891934036115520) (lf 93468824289419) (lf 93468824289419)) (node (lf 11289920813158002606098) (lf 8043735284817523802176) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 90163711868940) (lf 68725987057693) (lf 68725987057693)) (lf 3178773)) (node (node (lf 12282159251) (lf 9297915697060171284496) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 105015977410572) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 4362346525) (lf 837755300114546716) (lf 4362346525) (lf 4362346525)) (node (lf 4765294601) (lf 103360469106748) (lf 4765294601) (lf 4765294601)) (node (lf 16712114419) (lf 1098981670956597308) (lf 16712114419) (lf 16712114419)) (lf 819744752043212816)) (node (node (lf 15570641062) (lf 7600842279266732589100) (lf 15570641062) (lf 15570641062)) (node (lf 134704470319253) (lf 1098959680723648520) (lf 134704470319253) (lf 134704470319253)) (lf 14020102025499227422780) (lf 963864889196724268))) (node (node (node (lf 13892706443) (lf 1135020368882270286) (lf 13892706443) (lf 13892706443)) (node (lf 16443138197) (lf 9298122896727891165262) (lf 16443138197) (lf 16443138197)) (node (lf 106390194929471084095537184) (lf 6174572556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3260709)) (node (node (lf 14698127515) (lf 783705507516235792) (lf 14698127515) (lf 14698127515)) (node (lf 103916399599773) (lf 81370236403732) (lf 103916399599773) (lf 103916399599773)) (node (lf 1958123) (lf 9002983975657512042532) (lf 1958123) (lf 1958123)) (lf 3490139)) (node (node (lf 319523) (lf 8043744272225569259548) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 134153237332036) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 1098987168514752580) (lf 16712130775) (lf 16712130775)) (lf 878296495806578716)) (node (node (lf 8633913991695749628042) (lf 8043645201829859950636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415315) (lf 891806189405683720) (lf 135804250415315) (lf 135804250415315)) (lf 909407) (lf 878307492130979886))))))
set_option maxRecDepth 524288 in
private def p21154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe621d0c34107410e6e1a0839a888711ac22146738d7a19ca35dc6bd0d751abe35e86ae8d4b1af4352413b8e2604ea336c7130cd91b9638986e48d671c4c37f465d8e261972358c6b30d611a0e35986828cb71acc32d469f8d661a7a32cc7070cb11c7e390871e8dc71c8437146d18e421b42376c7310dd91bce39886f28e4b1d0439f46fd8e821bf2355c7410d5519d63a586748c931d2c32446fb8e961bea377c74b0ddd1b7e3a586de8d531d2c35446a18e961a8238cc7190e491c1638c87048d4f1c6435347038e521c0a36bc7290dad1a5639486948cab1ca432a46438e72190a373c7390dcd18063a986008e931d3430047178ea2180233bc74f0c0119d63a4860089271c5c249413b8cea04ea339c677027519c6339813a8c9319c409d40098c920022321c64300110b1e18c82c6857f0c6415f42c386320b0a162c31905891106235844087ef11b41fb43f988da0fe21fdc46d07f50e062378380870711bc1c14373867e0dca1bbc33f06ed0dc619f8370873f0d041cf447f88d211fa23dc46908f511f6234847c992b059c64a4e4b8642393a6eec4731bb90cde0bd83369c3711d470d4e39864238e2722c3451c8938360b28e0c9bd70cec6f5422b864a08aa118c32504610e2623b838883ef06240fb41fb831207ea0fcc18903f1111e239844685430c8c15042a586460a92153c323054d0b6619082d885a70c8416942d186420b420dbc187036d06e60c381b883fb06240fe43ad868a0eb20d8c18703610d5e1a18356881b11d4206440b88ea102a204c47508110a7e191829e85470c8c1514273831609ca0ffc18903fd0d561a1835486a30d0c1a8435386860d4a1d8c3450761101623a8404880f11d42034331863e0cc2244c4710911112e239844a889311cc224444d88e611321acc34306b10eae1a283aa895f12bc7254de988ea37a26f8c3231be1397e02181b48cc71c1c33180b28def1c4c37b46a38e621a8a72ec1730669360e628872686b3012c26e83589a13020403e80228023004424d819c999b128c00c81b4997f0c8c2c080db05453256234863308fd0f3e124824b12310ed664a83b5079e0f2c65e4c95992a0f0c1df8cbe992b33341eb8d82875f0d141d74c93992632541eb8d0899270f0c1df8c929cb7057c16f8e5981ea045a72bc3d70786361a72ac62b08da394c1cb86fb0dfa1d2c3a087090de2395470a466781ea11b472983970df61bf43a587410cce1bc408b8e5582560fe2337c6bd0cdd394e07c85c3072e1102728c17101d1393e2e582d2890711a42414e4d8646036c14f4d6d82c21174234862b1c2a16645edc70d0e5f1cc43974bcb88d2058422e847e9777298c533839714d127de4fb8bcb0222044c5dd4bcb97b604345e549f797a62f0c0878c2692d7335c6c983c11b650ebe2a583ae87cf0d141f3496193ee25ac4b082dd12a5293e65d8d6d0782357a1d7c0ab075d27de5278a0505be27da725c4a3003206da16ac32105a9392609e814701d11a4635986909c8f05140a980e89c8b02841d84e4384e6008c0f7810505ad0eae23984750755390626d84d70c39097e0c1825e9c7f0edc1e08c309c7b05a40744a4f85c60ba45274e3b868a02841d74e398b960b5271bc345075d38d60b880ee9c6713fc2584e3181b60a920d9c18709a606ca199c31f02e60c241994e2f82d60c0c71542d786420b5a716c3210b960b5a715c0fd024508be192822e9c530c7c0b683309c4f08ac712c5290a4a12c2711ce231b1a0d946bc4e2386d60d7c6d043378c7e0cda710c185054606e270fc68d0ca1387630586030b71386e06e84088d8b1c1c3624e19827a051c0774c518e0e198a332c6b30cc931166228c51077e30ca6ecc4dd1bb1385e25f84d31c01385620f847e9c2718fc0bd83349c2318e419a4e0f8c4e0cba706c4690c5e1202705ce010c6a1872704c05903cd1a5e39c869681e308fc12a88f881db03b409f80f085330c6c14c4e0789860672334c7410cd138160b98e0381ba03ba700c5c70b8a12c20cec185033906d60c381b49bb3061c6ec4dff863e18f419b4dfd863e0cda6fdc0f7088537be35c87118e261c4239dc0db02e603ba093c07902ee023a092c125027a049a33dc67b0c9f1cec32745bb9bf637ba2dbc5bb0c0a16da6fdcd3306d6305a6fcc36b1a6537de0e78dcc9beb05cc0754df3844234526f8c58b01c60a8a6f7c4bf1a991b4e36987390d7d37b60458c16832300bc0c0820b097a06426f5c4b900660f5c1a34de98b16038c2044de782c204ec23f86710e961c226f2c67f0cc31c643304de38da61ce43284de18b4616a430e4ddf828204fc1178613054937762e4844a8dd713bc04ec5a70b5e187204dc09d01360562116c32504591b6e23b852b07111b3606d80e88d171a2c38386cc8d931ce436946458c8a1b22346c7390d191b2e06e81588c97192c375469b8c961a6a323c6470d951a6636b87290dd11a16342873b0d311936326868e84530c94114464d8c9a1b6a6edc0d901ae008a19ac31f0669376602581b69baf1aa43a5873c9bab04fc0a381229ba7061c00c84a3037137460a081490245373e1ae836b06ce30e26e6c17d0321372e0c384a104de06e26e4cdc310ca1d946e3c2450ffd370e6e1881304821dd26e2c24304b223da6e1c24304b21d726e0c043008e05626dfc167065d) (ReplayFast.packedGroup 6 0x2af60df8abc96270efc19d4ae382aa3732566c4bf09dd2b1e01e8050957b0884194825a9573050c0cf81da86ef0efc2ab41559bca1a020a8c057087a0dda0a1c14302aa2ad455c815116492ae60a18155156a2af455c4ac1839237320a1c143158e05445bc4ab3838e3732190c08b00d106ce11b824d145505460a18155156a0dac1af8b8c828705440a180e90646055419281b3037607641908acd09762b8c55c8ab303261a04362833b07a22b02571c321159a12ec1918155064a06cc0dd802703262b3401383210976055455a86810d8a2b8c1af833b07a22e1a571c6810cb2009c0aa8b3315c6022c5958068959b055419183250366076455a8b19165e2c4a190cacd02aa0c8c19284d30372004c0d981d906422c4c5a38b7f166609fc59f828516a60ca45948321063e08244f882b7166d2b360aa8ab516ce2d8c5664b6789820554269815102862c9c0774ab3806a00a45594b6386be2e42599c2010406082459b4b2f86be2aca595c05716cd2ca610e850303fd2c9e2d684ee964b2d8c1b28ab8957b0d741b58abc84130c84191832503f208240fb4b23813e09ca513c259048a289a587c53f01420f7c71b4af980aa01a21a6c4fd06992ad619183250d3b137402581b88413127c00981b882ab2cac597869d15f22c8c0aa83d1156905560aa8b0f006a12f434e8af916460cec36386c30d061c640c9819504122ca41428b2716660abc5928556956b2ccc1428ab5164d360e02b8d829dff016427e83769cff015c0354de58d8a0cea6c1c6810cb201aa596c53f0add2c9629b8b2506420c8c299853504e602ac5964b23964e05540ed8de495ab063c32a806884130554587820104122c8a55ac32916511a76056869c82ab0554140869d82a2050c074415596521a7456a8d83164e05540a1831f156a023c194808b11cd360e1068b2396460c841928e7e8d3b065c77f8f0104362ca2331c5370126198c1558d828cc7097c331869c9b0702cc6c185569e032c9c57c8ad50286052c192831f05b60434194811f126e255c11f89689dff0a045948b27032e0ca46f2cad502aa050c18f8ab5011e022c0e888d08cfb015403546558caa19f2018c031016637940c94efd87fa38ea77dc5370aad391629f8e449df303240754ef78632170433a45498312061c11545458a92151277ac5c10bbd3ab60118d091d593bce116822f03da06a42584ef182ea0374244860508151b8e2ba841b0b3117ce03886f50dde1b8c38483830be63b82777c173066139ce0848e729adb18946b64eed8c7616d2775c07500ee008a161c0f50b820b0a774c62508a20a6a773c16f09113b9631d84889dc718cc770c16509053b7e2bc80d503453b760bb8dfe9d070bbc0f28e829db7117c08c4ed99db207540e38cea9db3306c0e48be29daf17e429844f981ea0b9c2e084f89dab127c24a85149da7038c2064ed18b7e3952054c5750b35029605480a502b13b3e0bb8dfc9d9b140c0fe4ecb86123a52714c3071c513b2607e8ec785f6047a762c32101fa0562758c0d51d6138ae28181fa89f31aa416244f782de38aa0d6c4f7092a13e2063c081035a08ba05dc0bb018e008a761c3a308113ace2958eb29d8308a40a782a69d7f16fc2ef4ebd8dc61c3a75dc0dd08153ae612b8251134135b623f8d6d0bb939563128e549d6f34241174eb5868a1122759c085045d3ac62bc8298820f041c2264e3181de03b40638dda8dc338c43704eaf9cc20462756c1eb04593aae18c86a90c920b0c067825d054531460d2822b0452184c0a782a48d1f31443474ea989ba012c1ab4e09810a3822753c65b0d8d3a9626f81de9d4735b423f43ed8d6603dc2df813b07da1102750c0db01d53a7e379870c9d3b1bf43854e9b8cda1ae274cc6ef0e12120a74bc0dd08193a0607a82e71d013a560bb8e109d27160c30e45458a8a1872748c6b90e22120a747c02f00d53a361d1844b0c161022745c1e91cc605247164e6b85ce39aa744c45f0c4a0a6a743c6391cb93a1630682d69d0703d4740c5c1058939fe28181f88d9711d43654e318de60fea706c42d1c0504ce03681331c6136fe3178dbf1c1939f6114822f0a4a07f273dc1711cd239e60a780e89cef05d42444e7580e60e0a739c5d5089539c620b8e6f869639b62bc80d507f539ae2e0845f0c4a36fa734c171011d399e06d82a284e3173c080827105b1399603c8e6383d208b2730c66f0e8d39566df829a9ca703fc22644438b7e110a727c16901860482721c1090baa1132718c2c503c608b2713c0790459385e6f7829a9c2b14641a583829c1f03dc2df839708813826295822c9bf710cc2444de78b7e11026efc14f01dd36fe2ef8d6d8e4a1c2a19bc31f066d1d4e33a870882db05b46fe475182e637f23a7c13b0e2d1d362df839c8e97189422f847e8e83062c721466788ae199a39fc4691bcd1ce62ba8e548e630c8c7184729864a389a390c41f1ad91c4e3158e14879f091c1e7470788d6394a078c25701e11bfe0c38e168d7b0c5c707448189fa38221cec46b1bf50de60a18dde831f05f40c741e78302079a1bac33f06f10a6e234848083470c6c14d417f82fe068a0d0c17f03410d3619f837485830c64160419382fa064a0cac17d032909860c18260868f0c5c6df432f862e0cba19dc33b068d0d061a0839c867b0cf41a643998682)) (q (ReplayFast.packedGroup 6 0x92c5f489bb126e138c7b24f67932a3c7c500894509ce3d962118f6382c23d4a7b0c907049a28fa70bc6331c2e0d1a7afc62f09053d76317847a9eb7138c7aa4f5982d63ca44a882ed0a1a287a711c137070530fe7118c3e9e8706cc78b88f11e073c0c50149dd9e86330c4ee8a030476279a7abc4c7097e07827aac4231ea718bc38784828a5b0e342964f519402090c4f242a581c60a927a7c03503253d364fc825911d13d2e30387508923132c2484f4993da09644714f4782be3d1617686bc9e87330c4ee899e8cab00b457c86551b993d063038ece823b2a444a9411b823604a408e4f1188662a52784cf0904963c42784c8bd04a224ca4c7c233131e267c478823d13cd3ab61e78f09133e3ab44784f3f86aa02041144edb836a012c76d4f3d9532298c1558a429e77093c12889109e73093c128891a9e1f26f415589aa9e0328e411b892e91f3237412889d4836706cc1278251047223e2683c19b03c1070e6838c1b03862fc2683c1d50382341a5f0c1d1037e2f825f4cf01048e092c53842338466094411c824b11950f3e5f483cf049e09444684f0b8c563c52661ccc3049e08e412589a49987330c4de8235134d06d602581b497db2f840e18bec99bb2fac0e08cdc9b9f0cbc34f859e99ef15dc59f4c3f9896373c6184403987e314c1ae8c368467100c46d823311fd100e11b8249134d0126024840306ad33ce5358235146906ce0d98919046a23fa661c247046628aa5f4cf0b079e236a584ccc3161233620b5c16b1e1d263e4c7823f04ae23824c7c8c9048a263a5f3ccf719e62f9c1ad8be899e70d8c1b48cf29d23059c7484f37870a012c1aa4cf98d6e1a8c76f4bef99f22fba67bcbeb19ea0d7c67b49e9940a090c4f44f359e6609544fc834b13f93cce4cb834b13313cc635d832e9e5f27b412a89909e5b059c78a4f2b86960fea75cceb911e527764ee824304aa263a4eec995047e2772794c16708463a42793c8eb04b227ea792c4e9133d3c3e7878f23829e023a6f7cc951bde0d1a748c6331d220d1a790c43107253c7e502825513413c765028f1b84b223ca3a9c5c30ea53c6612289e89e2f3c5c122824311cd3c5e4ee825911c13c56211835986b2120a789c1a50e613c4612b88be9e1f125c24a861b1df2023c03d80790a5933e61af8cf89e1b15dc2cf4b678aee2d9a785c24d049226f2784cf0911ce09544644f0984ae09644ca4f0781fa0b5238ec72f0e393c1603c82288e1f1c3c38f85309e0709044f34f0193aa093c4df4efd927e090c4a24ef9827a05240474ef382d6047a778c5370126098276dc52b16853b661c28b429da7270417789369da305ac0474ead84a6280a753c4311dc93a262a48eac9c9f38947794a8f889e2a3a106c05504192cfe3108b3e9c8b11447684e0f82c23b6a39cc4190e712d462668b50959705845654df7805e0cea6f2c4351df12f6e0b980e89773115c707471388d21c4a3cdc0270f352ece2168ef085870b9c1614bad87ba3bf25d2c1611d1112060ba8e0c8303060424043478c660d1a5cec3df1c890cce31c833297233b640e281d317d92e3e26684cf0c392e360be86430cf2063a59fc41f167d2e1e2bb8298968f07a45a34b7f85363af41c14b7d8946126c2774b79828e04fc0904b5189fe12fc2584b4389aa0d52598c1d11db12c261e883d719a901ee23b807b02b12bd60c3834309ba3802565c45308fd2b0638186e89557148c2584a9780e214641c14a9582f618fc2444a918c7a1d42547c4110e0e3a7423e498d82c2045a1cfc24f04b223ba1a0c6e7068100c604a803082a310f41cf81508e6f0604102873692eb25d44c6420d841a2906089806a92f714d42ab49759556114c5564973805a12dc1088ac092df0cec753806a8f3712dc6fb4671951e2a54229897a8c2b140c28a45598b321cbc33b435997b6167a19fc6f30ce102be29b855880772bd45ce815308ea1854239847715222ecc5be803b07562e9421e897507722c245a88acb06be2e3c1ac8b31054a09fc5208295168500ee5be803b174a0f6c54b403b81922ecc5ce843d029a393c1d98b7d005e015c19f897308ea11cc23b8b09021e02543cd896f015e197c1a5864300762e3a4bac145029a11cc056810f024210f41de8974952f2de45d64a9195222eca32bc06b0cae198405b4a919c8e2a445d280c916c52a460648b9d087a2ee45be83d112e6182423884750c2a11cc5458417175a16cc21c497d88e211cc4be8a9108a62a5a1bec3f107de0dfc1be874e96f30da4565403b80760d4a5b3c72f0b3d2b8e01a8ae2950b0a8c1528267035612c24b9c97314cb0324723497f9bfa29924b9c47108ea11cc4b98bb312fe2a747238b63174a10f45ce497f88ea2ecc227847308ba25fc0a2814d02422d8c5d283b916f925ce2398475150a11c45438145029a2ecc2298973173a10f45d28b630241068611081a096c711d42398b62875714fc1d54b6381420eb25a9c45112e92d1e2ea810905ad2cfe234845b0aa61c4c5ed859a966f0bf471c4491808206821cfc491073d065610a81949667172422344f78b163b4a181c30309ed2cbe01a84bd06752cae316832f0d3e166a335c72f0cd52c9604c8b2482ab12f401a8154964b14e41cf4737844212020aac15503291a7e35d87368927098434f8492963302d433086c30675) (q (ReplayFast.packedGroup 6 0x27e24f6cf4d054527664ec824313d93df627f851493bf090c4ef4f7984c60b527aac18703160a827a6c25d04c60b0c4f84f499dee17041738f358e7a1772799c46d177216fc37e874893fb138c2cf49e393c6090c4fe44f1899a13c2503ca07048627aa4f8c9f10486276a797c4cd09dd17de317855308b617dc59f4e338c0e186c30c860d1c82061c0bd816b1e5e090c3ec8e329e5f181c30d86190c1a39040c387d11c653c9e4f0824313f53c7e0bd86070ea23b4a555c56b0b6923b62938aaa8fcf09144ed45b1848a2392137c1670b6105ee342817b02d61fa43f58e2504de181c30987e70ea23c4c50189ef0b4228544768a1d1e3e2864792c1751bf53c7e47881630b6123b630386130aba10d42da45b18c660aac20c84830b621c322d0c4290b411f9e0bd88f10fce23b43038e769e3b09ac16a4edb92a20bb450f4b3f8c42154c2cd48ed82f609bc207852b141601c428b86131e2610b447647e782f628442958a0b11e201c40b587e90fd6389413786070a2e184c50c87e7167e3c4c4f785b50a7e10743708e1b14292cfe137817b0fce14ac50588f100e2145c309840f1e2610bc476cf8313dd1f9e50c88f11422287420f81650c56120c38a86bb0e1a1cbc30686070c261d447898a0313de0aac1a38577167e166c16d8a1f0a9e17b21cfc405096105ee1cf8391073e23b40bd85250a5205ac30987e7086e37fe2af8eec82f705ec6ff48ed873e0e441cf860711da103c73b48ed873e09bc294852b02d6145c30984ef1db63d3478e84e31e263d2424083511e3e239c47682ab069634fa78fc25900e21b844fe4f1581aa3caa76dc337073d16c63978f7f0a9e02a21cfcf4b0b622804342839e9d73069c0264e7d89c63e324cbc34506861f8427b87d28b6316c4342c0791cd116c67a585250a5205ac30386130fce16c4207841d08463c9c78e855d0b6916c60b585290a4a3d2c3f3852b04de181c309868504b2059c7af870d0de6265c3f785b1085e386c29f85b48fdf06943f749979e961a140b38f5f0e1a1cbc317826f0c263c742718f8d1e263d22342cf4b0a563d34317861311ce3b8438486df152e3de47a588e70a2e05947ad8f1c84c31a1413048e981ba10bc71a47ef84ce0a823f6c6070c263e2a3f3cf7d04b21f5c3ec84b0880b0d141a184048fcb062c1a2854b096116c647488e31ce223b21d2c7ed0fde12c2153c7e50fce12c2137c2a71e963ab40b58a0304de0e4450c426f9f021fac712852b141614a427986070a2e184c319816704de285420b834b09061c3438486f30dbe39c41c189ef026e3cac2ba8edb143909be0b386331f021fac712899f0a5213cc30980dd0b62287479282af1e2a15dc13789ee854f3d2c15383911d590a9e75c816b0a5213cc7a586070c260e9412a82a71f162812153c52b1e960e9412a89f91402139c0b5852909e60a9c1a889fd1e6a265c0e88c3c932f15d4211862f1e2a167c09687350d431b9470a42a79e960e9412a8a01084618bc2738eb91d5a05c403c861b0c32037436582a71e5e0ab42bb8f0d1e2a1cac09581610d4225140d18ec501f6067c73e42a781ba3d2c1538eac84df09bc27b854b1ccd0e967a58eb902d614a4279852b0c0e184c4ca899d132e059c1d285b11332105c7af870d0de639c47978edb997e15042d945b18c0e184c06e842f0b6214fc20443a5933a3d2c4ca81670c6214ac4cb8eb902d614a42798ead1f02145c78f8f2508463d7c38687090de61cbc36f8f8d1e5e036c1378edb074a3ccc7aa89989db714ac76d84391f093e361558f0c9d733d2c7568f810a4a14a40b58eb9096209543ec4f8b8abe16ca76dc0e3054f09bc27b854b1be109be29285290a56184c76d83551e0a0a9c009826f03f93dfe2bc80d50c1a184c37986a31efd3e2606d8e349f0f099c7334f85934226647998f25083636827c1c6e114290e9627b8345074a3892792c4e31e493e060c481871e093dfe1fc8eb1072a09742a645a1874a386a2cec5a10be216727bec7590eae12c275cc7ab0f5a38925c8ceb914392cc65988b909ef7106c3704f7986920d2c4fe80dd085e102a7bbc2ad1e1917de2fb85da9eeb0b842e08f738aa617727b8c05b1cd107ee02d81fa8dc303543704f6f8b7e03dc7b6c5dd1cc3398408b42c18b820b02751cea31de91b861a585790dc1337e0e481bd17ed07560ea81c1038e337a7b5c2631be105ae7a5816a9ed303541fc48f99d72092c47c424993aa09244974f6785e627d238ec5310e3a1682480c23904a224027b2cf6504a209144f24f6591fa08e44774f59827a112a370c6e107053d561c18575026e3caa78bc45f05da37ba769c1b31e2d2fa60d281dc82d73d5c75683911da62fa47ab8ead1eaa091c4e881670c1a05ac49d82e90a1a275c77c844d1c8a273a7aac4bf098a181c30985b317d23d5c4cf8ed31d5a28741578f5914313b4e7ab8ead07222fa47ab8a031d5a29ac306816b12d214340b08ef9089a29cc53482ef1c892fa67ab8ead07222fa41278f5704aa267425f84c50c0e145c3098f550b663c7a5f4cf571d5a0e4425f84c50c0e184c5f485b1081e3b4a081c44d088e040c71b4ed39eae3ab4306851702d63d9412589bb126e058428689c11da63be4722844d13713d964ca8a01128a139c7b14f5589c6059c7aa4be99eae3ab428b816b1ece) (ReplayFast.packedGroup 6 0x106c21189c68a97376c07740ab8a9602aa56ac05504162b52525c4bd0ca9259e4b38a4b05c628024afc1850332008a174c2e912a20b744af452d8d0a14b2641cccf077e3302296c4ff1d0614b24f9c35f190525764f9895d05ba253a78ac6070c263c1e2b285b285d30ba416f89f493e70ba416f89f2950b3d5454246558416195252cca5905c20bb44ae4a5994b20b7c4c54f0383d203f417f82d68b43170407a85a09d4b0c440f4826b1c9539862df80f708b211022d0ce610bbd0e7e2d08429073d017e0a3814f00be376a517cea504b228ba77ec553083e116c6b64ec7881a21720bfc04102fd0336066812491d323a47404ec18ee2203c1208860946310b40754a27944e28c45314ea5945e090451d4a31848228c247dc911124a090c47d4ea382ce120a535ca6b12390d66315857508320d6271ec243118102ae05583b09c4730741af8d389b9f0c1472e4da7818238f26c9c24512ad2b2e1318acb05a928be5398245145d29162bb82ab14892dfe3128b7e9b1705947854cf38c5a3cb23b1c77304861d8a535c903048624c2514ccf314d609645144cf399e624b2535ca6b048228d2514c245145133ce47e8243122d2f2e22f8ea2968718b41974a5b92ce292c1738a6e8e3b138c314871c946f090c51b4a458c5a373a51fc077009928e62ba8577148928b66c58c4906be367a4eec9dd06ce0db460f49dd9aba0da461449d99ade35641b58c24939713541a84907827e3c8a39bc737120e22c239bc4230e6d247e0cb81e0920f105c44f47378836226230dc68d0e6d186630d860d0c32181c4ec47219b2636f41ae8da68deb138c627836f9b4a0d7c6c8412d86de04b406186070ea20f3a022c04506a91b462ba834b1c460fea1b7c17106de01e4047436f825a181c76789dc85f7274c20b89ca84df01740ac412d81860dbc1278721049a24bc30986070ea206cc78989070aee0aac316852b123e28b40b585f704de3894306851705f61204494841b02590dbe39086070ea2030c51c8f390c2606cc7898251120a15dc314852b121e28b4294816b1e5e1204271891306a2106c1a58f151b421bd437784330da21cac79d8da506de0f442cc4a39945a184c06186070ea21c840d98f1314e23d8448c81b30a56296c038851709023dec53342fb85d20b7446382fb121928b630387510e42030c0d9852b072504b63708f15025a3cc437c472187221c824ecce4103711c8634280c30e42093c0b886070ea205ac3098cf316862762510c45d1bdd2766061824f046a28e451082ab13b225641748f288e4328fc30387510e421a145144a079bb6281c0114721947e1a143038751145628b44ec872112ad28fe0b8816b0c2628fc5a1cf2f168528fe06182390c0e1d4451f838d0c0e1d44061823914e2087c679886510c63a94533841917953a960b880dd01d2031405c8eeb1cd12f2e11c86070ea2296c28b8bcb14cd3a0e26684d703bd38ce435885710ba21643c6883b0c42154c23785751e9136e606081249597051c1514a0b86d62f224f3c5931b7123e622f82ef1d0623a66eb8ef48ea711a43a98aca8e7f114c07b873e85f70bec1358f068d7b0aac41a45f78bee1dcc12688628bef093c128876284df09bc432824d0ee909be12782510ec9092e1258865048e1f22125c24b049e1ee2124c189030e062c760417b91f20922061c26f018605ec303861313ce2a444ee8f0311e205c435e8a19086e3e2407780ed0bee16d235ec8e9142a2a44501851702ce105c3198523071a282a293c4d51e6d148e1a58523090509be0618a1d0d7a181c792826e8a473af473a426f9e961af4061817b02d6184c4f38a1913ba280c78188f102e23cbc5a189ef04de28542148aaa84df108c3f587e90a2e2f2c50585270a4609bc2584bcb80e61b825a1c0db1cce03a413d81e09557032407646bd8d7a030c0bd83371e060e444784a07817203a24ffc187030a076a4fcc1c717e91af6061817b0c0e287450c8a110ea2277478188f10d7a25444ecc0c11cf51af60b886070ea2280c20f862b0c262f2c22e870d0e161cbc33486bd13de27647528f8c8d7b036c73380e904c602b472d89f48d3f057c17686bd0d3e2cfa4f8cb43081927b6067840c93d311847b645f78b720a1c06c84cd13bd030e78f83910c0e184c2fb80c3086a2aaa4efc1b903b5030e2fb8f1f13be030c71e814f1da1278e0dc81de93bf27e40bd89e91dfa05ec4fc8f510e43058428b8f5a8bef183430385f70e4215944ef83130bd9277e0bd89f90e42184c30385f71ea23c9c2b285b309be3c7c47489e30826145c7b18efc8e4327e40bd872113ba3c7c0b589d91e5e077a4ecc61b0c1a18643038e410372010c734472193f2184c3988f871c6517de0bd89f91e4e3d4478f8613140e116c2fb88e913c6104c7ae870d0e121bcc35487211dfa27b44ec8e71071a277a390cf5108b6104c7ae87090dbe0e344ef8ed100da38522fbc17b13f23c9c503845b0c5e11a478f81710a2e27a420f85f71dfa03047ae8e3d1c921c2406e8ec713c627c42ba8ef68bef05ec78f89f913ba154c20f845b0c5e11a40b8861b0c1a186430385170c262f2c38687090e161cbc35487250bee27b44ec831b0aee0aac3908f490cea137c4f885bf03be27fc72081b9021237024f6c0db13d937760a38ddc93f33d0478f49df93be)))) (q (q (ReplayFast.packedGroup 6 0x3f7e6dc87949fbb09cc1454fdb8686145c28c838910dd3f6644782510fb93f3e1a1806f00e23f3a7ebcb370b9609fc2f64fd5810a1b6a7e9c2631c0d3f4641484f711053f3e43786db100d3cd62df8bb90c42154c37d8f3499f7074c1948cf099cb3f3c67d81d319c93f3e0e481c51a8d3f361708efc937709644dd4fcb898a3f0a72ac5690b6d1ede22f81611ca91ebe3e287af04861eda494c8d5136e09644944fc989fe140430e4fb99f720cd2494ca671392094c4944b918a22142c258417b82f62e427e3c93104a629ca7e2c25512213f0e71284b10a0608b279cc30f02493c8e301854c9e3713fc2818e2699ff231c12089588ac7184c30385b88ab7156c2b184b099fb050411649d599fa164c67f492f93aa24bc12b8255123524be497825314e128165028f231e723c6a7e0c925138a094c5314fbf84ae09644da4fbd8afe10227ddc22f1f6b05ac7be4faf8a063ed2515c4a51f5d08f6078823d14553ee60a0822e847b08f411d8918945723fc1298a2a9f6f0c147774df39be63412676cceb0b2233b2466c8d1055623327dacecd03f2016c1174fb380f208ba75ec0dd0afe10bc2044e5380e2105c70a8ebd1cad0df618e837d1ca53ec60b986cc9f5f07b43944fad894212642774fab834a08ba4fec575083627f27d4cfa911be09644e04fa984aa095c48e4a4180ae29027d3c3d11bed3a6674c8e709d2711d47494db3874639ca287c50f1b653e9622f8ef585ce3bd20cac4bb03293b161dc8fa2824737546e881691d8a048a5a3c2f9168d3e8e25e8df69f43051c16a4f9f8c7a397278ec5cf1e3909be179833083ef07dc02d826e9f3b15942db4bed8b0216e25ebcbd717d9097e04c825e9f3714643704f9989d613b42584f839f060a2a055c0ab173a0a2a7cacf951af13e5e24f849709dd08c60c482309c0f1604151426584ca0a7a5c5c4d11d2d2dde2b28f7e958b00dc7034477842e067201dcb77158a11d423b836b06be00ec7c88b8a9f2b368c1df8d988dfb123c34681e68de305d407545f188aa1c1a2f7c5f10bde0e5c1fc84410acf1bf4378455d8ace15742584f93850a03aa7c8c4d106a13e3e2e8844c9d5f3abc2ee4f8d82ee0cc27c5c21b16293e26155869e9f0f04242ea82d49f0b13142b74f83893a12b42b74f7f8c6a16d274dce9b065d17462e685d10961160e267858309613dee4b98b149edb0f445d54f639ec213f608786d906eb1c14232405988de11ac02c84fd06e93d86237846b1ec114d6235846d0a6a0e627b0c05706e52b06087839b15821192711c10f08c90e6e235846d012a0e6a380c6c90e01097e29c825e9c2f085c7154dc1885e388a68fc1671c2d30260258c089a3b15fc2d94c0b9b8206e25fecd1d1a3e0d945fe4c0989ba0d52205c5870815301e6058c0906b6301a7aac22b045a02040db45478a8e150c30e4dd79bae0b127a8c6210b823a046eb85dc9e9b14f429d861c969f16fc22a85da819702f40658d08969b2d3c5a681588c7f15f42bd84b082f305e431f8dfc9e9716047894e578c5e3b82711c57f0815269e46589a711b609044de48fb944e23ea5bcc0c116f2369a26cc4d90c3936d65c784ee9b533cb40d64d4189a6076a4d2ce231a81232e4d282590486232a4d2c9a5048a23424e5cea9045e14ac4e5416f8c7610dc244412187720f446da40fb818205bc0908f4b091210dc7a080fa961336a472b8b0893ab26fc46e825913a903ee07d80fd02923b34096822c9e9705bc090814901f603f40928607045a08647664231830e08c27a0c30f1b7136ae6d58dbd087a36d279dc3970696366a6abcd571ad60dac6114313862636e279bc6f70dca1b42798c4a709361452796c1db1e57134c27749fb894213ba475c8eb13f609641268a1091d723ac4884f278c6218b4791c92f049a2872475c925049e23aa4fdc9fb1e76298a6d4cda91b2928165028f3914e13c7e06080ec9e2b104c448430b8aea106c795418f89420112091c12303f902de280851481630c2c7434031897a0f040184051811608440c78050800702dc00180b0824701740914ea589a213ca741c4cd164d24d617089349ceb0c147094a5b926e270417389ac94b3296452d496588ba113c4b24989954a2ab422c89888e73113c39c47ef8b0a1fba729c5211ce929b62c28f868927172472942a58b160a920dac4dd03690df6237837c87db11ac1f641838306124a296c5130a5a3c3c5364e11913a22a41cb888e9b673a947124a5f94c2258c2298a5e8e07051c22546c188c61c0c3604da99b6a0f0466c419d898e0672536cf150259291e210841b1511274e4e982a9055e291a51ec84f05be1e8a4eece83137913c626184f092cf241c71a495d92ba259a4ecc9dd13b1274e53682ad147926a64dd89a90556274a6a4c1671a9124e64dd815f127135260b08936978f2f1c1ae8bcc87930dac1af8da8869b01641a643b7876e0f246d94cdf85d2280a623c3d10772311a33dc3091c21063e33d818e994b08fc12a87fc97db327c65683bf194907560ea8cdf17d92f5e5eb83d7078235225ebcd39078634c25eacf1f17aa2f5c1df8bde9e3f3c7c1eb83c1188d3c7e61b83c3185d3c3e2668e97897e13ca741c9af05be24ea667cccf1d06219411f87fe9d07095411d8812999f1f243d882430f71330674b8438938f3c3c4ea42fb85f6) (ReplayFast.packedGroup 6 0x10433c864300ae2f2214ac3e705260d0c61f8407068611041af8d251a7a0a5468544418686301c60b829517e9101e00c84a303b206da1f3c293095600841a1834504e639cc203835f188631042208be704fa09ec1f38bd5110a10f45164441806a12f41a2840706be310c60b81c503261a04362844104fe2c4c6264441806a12f4203835f182e07140c986810d8a0d146218bd91c7e0cea203c293068600642518345187236642038be7038e10140dc8d3d01f60ca46b0803104ee331a203c27b01d910161a18c3f0936128c0c681db09e50a8613182a1053e182c7d043f38c7639da014c029006a2faa1f8ccdd037a27e21f6c4bd1b990f0628d851910fa3f9c40b43b58c16180c2da417f899605fa1bfc345076a363c66983c11b5d0de60cb81da8257036c0d28e4d06f203a413d81da824f20e427b88a080e703ec3ff807310d6219428982390fb101ce2eb80730f1a126c2538f410a2901ce202886100e605741bf40738256049c43386210e7e0fcc07d87ff063a3fac2028861080e1d2435582c304ba180407a8073068a19cc42b885d01aa20841f6885f088e182c73343ed81f61ffc18e812710ce3fac310873f07e6101443084070c0204ac07a80730ce6110c42b885d0e2e1acc15a810b0bae0d0c22c844107da38cc1f884331b3d110e202838b10c1101e237876482571014430812b10ba0df606e840682570df409587b7024e219c31083f301f61ffc18e873f1fd60d1441d8e7310be11ac33b86f306150df63db873f068a20ec739885f08b203dc09388670c423fac07d87ff063a0fcc23587170d66110422186e50c02101443080730ce6215c1be885c90af033c20347b7880a21843b2c38b10ad1cfe1a285c11fd910161f9812710ce18847f580fb0ffe0c741a2846902c2117c75f847f0e121c4438b8ef71fd90fce07d87650ffd049e039812710c2189422f87b710b2217c2df8ebf01ee101442e816108d203ec3ff831d08fe1cfc38486fb08820fcc33a87658a362192039c0fb0ffe01bc0398765071a215a42cc7b71d6a04f40a38de48f6f049c430845f02c2189407d801909460d1442c87b71ce620ec07a82e70b823f9442e841108fe35b4384870b0d5219a4161898d04ba02b41e183d7197e34c40dc8821052a324a3dbc859024e21841a2885f1d4e10fe22f81610c4a10445dc8e9d08fd049e432812706ff0e443b241279b8e03ee1bf80fb1e62049c43589ed107617043c6843f07221edc43049ed81f63cc41bf8127087e21ac3c683451ce6217c1c8886102c2391221fc0fb1e620dfc093886b0f1a01e416d82e705de20ec3ec8e6503d208a430682d304c612bc1cec19704390dfe07d8ecb1fe23cc43c68ffd10c23f9c42b80f708a605842378343068a3afc23e87090e2a0e7443285190c5e3d4c6c08d8516e635ec21f837f069619d4339885d0ae227b26c0c45306860dac1ae8c3a873b114c0b08ebf08fa1c2437d83431b02365c1ce835d0bf23d4c4324ffd872203ea7fdc52d1cc93cc607d80791da13ba67db877e81f703ec7748fb71e613fe61a1834508d211b4237887910e610b47fb440786860d1421684069fe70d0c1a288a10ea218142064f038f6a39cc3e04ee9866603ea773c83109ee2262763c76109ee1dba6eac13d0669373e315842308f536361a28db71b5a0ee46c64da586860d146d28d7d077236726dfcdbf116218bc45a4dbf8c5218ac4574405884e10125d9c30706610f8e1a2856b07c52dfe30184468f7318f46e743ef9cd62e9214dc29b08b2117c452429b8f4211443cf4297852e118422f8886852f1e5422d87a081f73f9c1a2876510ae0a5c30688651fe61ee412887d9088e217c07d878d07de2184289886b0c4616fc22c829b1766177a1f7cdbf0f7103ee1a282970c1a111c42f88650eca09443ec8fe710ae145c30980711e06144c41d886b0632170c07c862301f621840b283ee81f70a5c432876504a21f64289886b0c0e3b9c07d843310b10fbe2378343068a3ba42288b7f1c8a1c2416d86fb0cea375422083ef1d8d3fde06e8406880b15fc2024feb86860d142bb8575104213dc42e4ebf868a108c20b88671d4f3af442e42978eca0d1443282510fb20a5c289886b01f63faa163c1751d4d03ee07d88650c463fcc3dc8fe710ae1d941a2829b08c22ecc2ef8ebf058d2ece3b2807106861d143728e15176621727f5c8590866374606483e4852f21943b28ff30f7221840b2862f052e1e347f5886b174a1c2c392829b1ba2391442f4feb90ca094428987d89ba30d147398fa5107536fe0b2886504a21f641a2851310d6117c14d8dbf1c8a0b1e2de8fea8537219412887d905b60b9c41d819703d2087214bc16510ca09443ec87b91fce215c03882971fc6217c289845110d50a5e3178fe710ae146414d87090d523f9c42b846f0a2621ac7f1885f0b7e391416d8dd11cc608bc116883b034a078c18c80f91dee0b1c41082970c913fd60ba816e9fe7219412b87649fe33fbc42f40fb81f61e327f7c34516653f9e2958fe69fdb20ec2df8e7310bd3fae223885e9fd30d2c73884170be53f9e1a1808507111ec63d8825304761d723d8c75504821ec2664c343068a3f9c1ae8d9b078233227f3cdb1078233527f2c3451d793f8e07f8eb49fc30d0c6c88c331ac70d946bd4d5b8686356c6b1835f184d)) (q (ReplayFast.packedGroup 6 0x324100819702560b0417682e105360144018429b868a0f8c1db829a80630d1469a8d45195200c4674412b9fce05bc44f887d09061c343798e71025620da160c16702de0b041558e908583065c100862502de177c23f87090e1a1aa42b9882b0882069462882c11089177e1a2845f07c60a6c3c384470c163c4a2b9c6f31fce18940b7847f0e121c2c36f87250256209436885f90bbd0b0672681e304ba0b02291c41706b113d600c84a302e21b344ef444185f2098c144441796fa247a1acc341046a093c40943418fd6090c3e842958006056c039817306620a5403980fb060e0bcc182862506821e8c409884f11f21faa1a0c62508d205bc255849b094e128c7af870b0e221c941a083a50faa170420b43418c4a08e43c18fa50ff50a5603980fb02c23bbc7db83070efe1e0c123c2390f45000e14a87a902d2000c5d9807280070a540b683f1114222ec0ad80c9076622e45be84e30006091c3bd82451ca621fc7f3881a852b0fc445088bb02b60a541a084e311710a560b680c9048e1dec14a80fb10360c2e12288b8848f22ec00c84a302e21b3441c82ab01f606e45be81de82db05b445d83f1114215d40ad862b0f9a03240b784e9048e1ea40b08341055e03ec039881b02e60c2c1c6887f0a42148a1a0c16106b1091e3e683411c52091a1a0c0c91e721fca185c7cd09d21dec6c586cd055a20e20b6c15b07e20324312830b02d23f8c0b687bf0f961f042ba85bf08a211043aa83410d9a1eb43d98fe90f76198c7f387b0888305bc220870908f511063df816f0dbe1bbc1c687bb0da214643e443418c4a11a40b783430eaa1b3477087b30e120c6c7f486750f76145c126838900e6053c5ed416d82da0d04039825511690d061938307088105b624d84a309d213d41a082af055a03ec0398ccd02da18143988835047e1fda1a0c10b01920ecc71480730007059c1a28d47195602540018cf306b2197c2b9834086170c2c3be873f04aa1e8a39fc77d01f61e0c11f87a28617056c31283f102de058422f847f0e1a1cbc18582db05de0bb407d8073199a05cc19a86050e621cfc33187ac8e7f03ec220873f1012204c3fb82ad13f91cfe0b784e9047e3ddc41a4441888208fc45a46779fce333a185c0c907e2056c185834507d10c2e0b7845f0c4a058423f870d0e5e0d142a78d6d0b7a16fc223889711561f0427486e282b71cfc3d083f1113222cc06484ab0936129c251830b0cee056a185c8b10f8622bc12b877102e21884366883101aa0ab44fe87350dee0c2c1c6887882b722c40ad88b10e7e1f643d080c90032128c5be87ff01f601cc7d889e28fff05bc0af8a450d9a20c20adc7d902de056c0b8817300e62914418812b1d811f6627188ae87e310a41f8473f916622c431080c9068a3f8c452846b0b7e0fa42a788af0ab31edc39f816f0d56138c2ac47b786860d142ba85771dcd1e361738e588ecb0d0c1a2882509ee21ca39bc343068a3b1a20bc7d1063a146c38b85750aee265a093c577024d0fce271883487cf0d0c1a287f709ee20221f1cfe308a23ce43f143b79ce61e2a0b7c417081e0edc1f183e7081e0edc1f98887082605ba1dbc3b70eca05ba1f3c47907ce1cda30fc45302c218947b743e782de104423c840f07c60f9a0b7c40f068a05bc6e88882876f0d142078dd082df2de43cc840f0956126c1a283b3083a226454a8175091201cc0b7861f0c0618dc0af889f088e22842b7889705da11842a983b71edd1d9620d8f148887110c40740b1816201ca123c24700e51cfe18b831d01f6203a355c5190a3621e47f3880e8d4f096412280fb00e62a4440b469b8ede190e12c82450c851a2606482888cef0bbc17682a70cc73edc039464381f620222abcfe7100d110e12188ae888303ec0398f9f102d105e20783f0880f21147398896880b16fc31385dc87e30d0c1a28ff687cf105c44343a1829a18721bbc4bd1e9d0ce607d880685a300ac33140fd81fa0b42159c49b094613ca158c343068a3e541ae8dad077e36ea14ac25911710a4e236846b0741014616d805084bf12f4571417d952201ca028c3291dde01ca014c259048a03ec3e84027804e128c5668343187d009e014825f19ea05f40dd80291862009c1a18d79007e014463e425f805234cc0c98d59050203b20bec3430936128c2798c3e805303b40be835f068630fc5be80291a7a064c1408d6083270b6c1948f9f00e505f61a18c3f0936128c0be81bb09e505f61a18c39005230fc1a2817d03b2101c66684f71fce05fe3df834b0f7505f6014817d068630e45fa817f0d120d0c61f8c1716fa163c353869b068a310c12f82b1180e0ca413a8c2480530d0c5f384bd005205f461f84a3068a0a4c6218c17038a064c33c867f0d2e1c64353825f180e0a542c78acc852b0d1462182b10652309413b827906fe25ec626429386862f9c25e802902fa30fc1af81c71a7a064c5be867f0b1e1a9c159417d85260d0c61f801909460d141f3829517ce00a425e817d06be071c6cc8d25080a064c29c81b916fa19fc07d858f0e3234f41948d610062331c1428f950aae368a0bec343052a2f9c25e802907ce0a4c00c84a3068a310c603853902fa06dc0dc81bb01f6064c60b8329055619fc61280310e322f641428377189905f61a28c43013231041a18c3902fa0ce41f88bf50326) (q (ReplayFast.packedGroup 6 0xc0b782b71fbe22142288133105207541838072856f05b404886210b8212ac24d8003019e15bc15a816f00420074253855308b60aec09980fb04e607fc6938d23056e17743a2871108f50aee2e081671f99075617082ab1bdd05e6048816d0b82229423588af0aa618842ac40f981f2159c2f8413386860d1427b800302de046621c80268123033c0188b790f5100c6255849b0006033c2b782b5063205b40b78021003a129c1a280f50122224c08c8133116618ac0b0847f0e121c2c38a86690d7600c42de85c3115a112c0a3817901f601cc0ff81d504e60aec08b80ad06fe3fcc1f5843885770d1415e82bb1a1a34441df8d0e83ab0244067817900e605b409988b302c205bc31583190006224c08c847f0e121c5435d80310b7a0d142e188ad089604f40ea82db0661075604880cf02da0c640018893023204cc459816102de18ac23f870b0cd20d0c1a284f701ea12ac24d856f022e02b421c837e82f305b40678091026622cc0b0816f0c560c640018893023211fc38487150d7600c42de83450b8622b42258147027a1c2c334834305be0d1c72d82ab015a20e407584f7087100c6354862b08d200c407a83190cea05e440d80fb05be0d1c15582c5055e20e40f18c510f9905e628d88b8826705b4067809102f204cc31488b882f30d142de85c3088e22b2099c0cf012204cc1c5887e8267033c04888b9019e024409983910ef504ce237816d019e024401883190a321c5c372807106fa38544504119806205bc1a1834508ae117445688b31d6a111c1c581470c1616f443f88b9081a11bc28c862911423cdc38b409182160c640b6800306860d142e0862101220a5c22c846107222214186876b111e3ad4223838b028e0524305886f1f9e3f6c206846f0e2e1a84441409183aa000c048816102be0574443807302f21daa048c2eb1ff20754001886f061a0b9c0b686210b8203d418c83b7100e03ec16185170a3a04643578091026619ca08cc16d0c421d1c77a409185ce03d433786af02321e3474080550056024410381e70d1e02ca161c2e70c42170407a83190c023d2433786bb0d5e154408c878d1e8e0b4416143b78b820c6429087490e4a3bd2175c1d500060b067f3838d100e1dac122888e83ab000c255849b019e15bc0b681d505ce154c1a28a4f0c4217042ee873d0d520b0c12e810b056a0a34160832704360c52160c49b094e01cc182851483ab000c255849b019e15bc07a85c102da188417385531ea217743a2866d0e861bb40b780ad13d20f6408d8e5b02ba03ec03981d505023bba0eac02f0686075456a8bee83ab06ec6668b7d03a9033e7f78003019e0e4416080b18ed6223c7ec825901610b0606782eb076e0df422b8b7d05820ccc03982df07c633241428d5a87c705b400183451b0a36442718e10876f0edc0b6800316fa0f8c5bc87950f461e64271834b1b490f8e1be80ce876f033c1db838b07832de43c843b785d605b40018343076e21bc22b887b16fa1bd21dbc38b019d0e961cb8872861b05b40018343068a0c3217bc3c3149d0bae0b688a900062214067838b16fa21dc2718da506960df444b40cf82da000c1a18345019e223c45788a90e72113c44e84f7106a01440b782ab1bde0b7428987ea819f033c028824f0a261f8a067c3190b86033c6df816d08d61aac3db86750e361aac271853081f30e5c7b440cf9b7e05b4001816f019e03e41c682eb0a32146c43788030e72113c07d876505563254386852f16cd0bae6df816d00060d0c1a282eb05ee0c362ba85771fa10bde2e1846b063205bc33a87530e121e547518db9061a01ca175cdbf0b8611ac18c816f089e11ec38486750ae20a6e0b6800302de0d0c1a28b7d1982138c6c640f98b8611ac18c816d00061dac39c844f0e6e15dc07c86750e12373a07cc5190a361da47f3875c819f03e42e1846b063205b4001816f02ca395c38480cf0aea2a3c14d40cf819e05b214dc6750a32146c2ab886e819f11ac321816f1cae1c54384816506860d1414d82f70cea15c420680cf0ce601bc03882ea85ef146428d82eb8eca3f9c1f3429b82de395c386872f1cfa01420b6c16d116211a41f187091b7e22d41e083e5053619d42b8800302de0d0c1a283b6853722d417b80fb05360bdc07d82eb1156170c42885bf117622d4255849b094e128c1278ffb07490bde45a881705ee090c03942f7902e0bac45585c310a216fc45d88b505ee091474a877687cb0c5c18e80fb102d0f8e0b688b10006224417588ab089e36fc0b7847a85d70bac7f187a485d705b44588fef11760d1473988511b7e05bc17543b79982009a175c16105ce2f2a14dc2590eed05b600188910956126c5be829b0ade22ec0b688ab1fc61e9423082c1868a31147f0836b06be369214dcfef115605b61c5816d10f90a566198c3b06ba313a0b6c00311220d0c1a2837d113e0d2c1cb8d9b08ae2de43d2415b89d20ab46c5412b82de166c2ce857707e5049e31b8f248007000c1a2856d01920fa2028c33300e500c61a183450aea049a001c3450192000c21983e48007056c0b68003052a148c018805102560144064824d049e1dd445a81711e521b3435e412b8956126c00e84a709460e9479482ab0fa60694726826303fa3142028c0c905da0bac170877f0faa05a476440318a46059c31281bb07e2) (ReplayFast.packedGroup 6 0x1f347fd87b4804305bc0138003095600840cb891f06f204642d681a51fb904a600c8243064e1a140b780270022000c1a18345199e247c75e84350b5a2024403816d069634ba00ec0190006093c03280190472094412780fb0eb9006600e8019025200440bf8c1a825304a41ae801c8253007400c8011068634fc1b58c10803b00441a18d2f003234dc1b28c0e8033000c125800300220d1413c8d31068634bc09485ad1a722d240998835063605bc00c801d094e128c1d98bd707763af421b80c1113a384445787a301aa0d2c739816110f6213c23e8fe701ea1c2440981b903fe192468182231a2509e600181290b5a09e40b6c011068626941df816c84f3000c125c129086a223a0c9cedd000505fe008834306be0dac69f4133826602c20bec0db1b4d04ce06d8003002205bc0138437086a22bc4478da7026628843d1416d80220d0c1a28d3b1a620d7c60a413381b6000c7e98da7147904ae1c483928023000c0be8011026604ac3aa82550ee904ae0b78133004e04ac7f38ff9065a0cac0018193068a094c3dd8ebd086e10d4038817f0f7e1f0c3de85f31fd2120c3d987090b021b7c1c185fd0bf20fec1fb8131072e3aac78141338266092c001413382563f9c008832d0656000c2c7834502661a9c43d8ebd1e9605b2099cfe7000605bc1a287690ee21dd475e8f4b1ebe1dbc09987608257370c008c3270256333c0018011049710dc0944011864e04ac14b8003049600447138f050c26181c06184af0b6632fc13e827904390046193812b052e19dc00183451d7a05c4094824b086a01e4192832d0656064c0b781e300220a9c3df87bb0f861ef43da8483151e1c3438487c10de61aa42398e710f6632fc06d825d02b203cc15f42a7803a129c0fe8217038a007425381fd043233ea008c3451ce607a43f180110f5a1f743f0839719c90a5e159812b82561a141ac416d82de20d44578e99113904ce74f8e70825705bc0138003003a1a140cb84f503b603946e98e071fa609dc594411983d20be410e40b182fa000a032cedd00e5014631a8f0680630dac6904003816204cc03281190956126c25384a30006144c15388af0232093c028400382de009c032800306860d14660811900620ccc1a183450006019421c84f70c0a15c408c816d0c56172c0b780731d461c34397812b0a9e05e617e85ec825705bc095859905560fca018c38d00ca00c4425878b107e05840188065109605b442785191eb504ce0588065023200c40b6800302de124c1c68e2f1086212c424884f107e36fc2278f5d09c61464387412982de009a058c06502320e4c7f383331b9101961be8065016204647f7816d00060d141c5886f078221dc43d8b7d08ae138c6d840b180ca04647f78003071621bc1d2887680cb04647f7800300ca0e447088b7d016205b42718da506961a6a032c119006205b400181290696220c14b88450a260e443f0876f06062df444e879909c6115c0328c8882530d141a18d9b02323fbc0b6800316f22df46ce84e3111e22a422b87a2823300c40b68343068a04cc0bc812910aa39cc456811911420e5c45c8b7d09c60d2c6ce4119825204641be88b2825304cc018812908c20ac415b8129026611845bc879e856f04cc22a812885630d147398fe30f150a5e1a28406825304cc0b685530956126c001856f06862df4390411986860d1409484f702de11e40018118848f098c733412982de05b4099824708b604a4386872f00620a5c40f8577167e0aac07d80730ff6213c11c8fb70fa90a5e0b7816d0266091c22d81290e1a1cbc14b857705622cfa14bc3451ce605bc0b68133048e116c094870b0e4a0a5c3158b4f105d0ac6155807305370bcc777429782da04cc2a9824782de05b409983450062215473988ad089e04a438486df0e1a1cbc379862b08f205e41bd834311720e4c28c86d111420a6c27b86051d9e20e473e807282f304cc0b681790aa60adc43f417982f2091c7f38297101e0e343b88245115d0a5e1238179026612ac24d80030ade05b40b7862b056e116c094870d0e161cbc39285e105b60a5c5be82b11b1d0ade7f3881b071a0c2c3bd429782da000c0b78343068a330421c85710c0a184c27b8599167e0e241f982ab02820cd4039424782f204cc018816d02de0d1443f883f10f21884739845b025221dc3858725169d07961cb81d587f204c46f34179826612ac24d80030ade00c40b68345071621ec5be887f107e138c2a98e731b5621da099c00302660b0443741338006224c0ea8179000604cc1a28031108639cc44285bf08d605b4310830d02de1c5c37b86e50da20df444141d58006221c0b7816d11260d1401888431ce62214228812908d6188438485bf061a04cc33a81798a32223a099c317063a0ce2094c62b08f5033e2bb82ab0b35024630585ec80632de40948091026601cc170816d000600c43ca85530956126c067856f02f20d0c6b38d5f06be30aa0bcc003026601cc048816d00621e542a984ab0936033c2b782b506860c544d282af082e1df2099c031064e03ec3c18e13060a091c3bf4129826600c40b680910f42000c3ca82bb00e6154c14b86210b8205e47db877f05ca3bf42ee81291bad05e6018816d01221e840018795057603ec3c1807303ca3ba2099c0031fc604cc0bc888682673f8c048803102da))))) (q (q (q (ReplayFast.packedGroup 6 0xeac20b8b5b0a2610343048145029a0f4c58083351fae11c4239895d089e11744b2894d05ba256a20bc3bd0772009c28984070bd610342398b5716d62bf421e8287162e2b9c10a81131299009e2068027082e25f2013c47108e6009c220844f08aa262a220c47308e2009c4c3845b1305101e220844b08862d8c23d83d5080d11ee58683d31705112e1dd83b91705110e5d483d116dd1106206860f0c1211c4239841712fa17b4289844112f22524127830914bd1106304840d082e25f4289847108e611042298a0d151a093c3a88a5e8883103420b897d0c1e18242f684711526144c50784710612093c5304417881a11c4239841716a625da20bc47108e6117c22c8a8a881b03047234407961a0f4457e43fb88e211d4211841b150d09862bc8eb102de0fec29c82610921037e5f481a50fde06640cd80df080b0c041c1416f8af23da207dc0fb15960a8c301816e87ef14242868340856f15a42af82be8447008411182b70ef20c2418883f6856f088c00b823704820adc0108305062221a215bc021056e1f5a111c5d7093a12a428a8021060a088a1fbc5f70ead0fd625f851487e704242ea82f91ef10fc6041802287db0b640ac82251cbd0f9e1d18ddd1d850f962148e0287c7184c30385b2827f1094244813f1d850f661b58c7e8783134c0c384c10b5237847a68507057d0ede26a84d88763132c0208221067a1a2c248400380063f0a1d2c0031f950e86001855a872f000c5c8438380063ada1bfc00314550df60018f9886b3000c2ae434780063e3a1a2c0030ba10d0e00185828683000c31f40cb8006032a19cc0030a95017e001805e865b000c542432b8006257a18ec003140d0c6600188ec862b000c5a8430d80063a22185c0031dd50c0e0018e4e8177000c05d43018006389217fc0031c610bae001874085cb000c39442d180061bfa162c0031c150b0e0018e008583000c6ed40238006008a15fc00309610af627186e28577240478042b786121fc2159c14b074109260b0824882b715dc0ad42b186023a2a153c0811d710a5e2608e8281e303c44654035806a0fb2147c5c908990656016819484cb12e47d340df81be099213cc003043e005c684424b85ce1682124c6251795090e3168e7c847b189447c423b8c4e3dd211ac205157908c62bd8dfe8447005c1118241048a218a111c763002d080e00b82350472218a010c9ff0042064e101819310c6005c10f8ca48407005c10f87ae832708ec00b417f805e19f20b7c13f066900867cf816e802f00840c381891e0a005a0b7c18b030a0ccc3448f8281f303746e0401f828237f200bc021003e005c1c9406d88ae1c1a00fc0850a5608c200bcb7900423e042a481871d660624114806d0282184c124816f029e05243068607095a007c00b8489089a103c1d8817f01f21d9c3b9875f1f361db207cc0210a92181c0c481870452050400b8eb30c1a052476c8489081e11340368613049205bc0c582d90a2e03e4236819302ba080c411886d107a21d418d857901aa03d422b85c30bde1d3a101c4ad003e0ec4370882d104e115c79d41938f1e1b843c240f9804215240c38eb3031208a403681410c2609240b786070c1a052400b814f091212b400f844d076205fc207818b05b2145c43888810f2e226c44a845701f2144c12887de81f3064c10187850f121e743c980f90f4d080e1018847103a21044268853063615e43118f32840712742548515040620cc45388b701f2222a101c259040639d4434420381ea0c640ae846f0b82188c77a87450e7a1b9409d867507ea2a5a07cc57901f1064e44d849d0952145412c8e7510b505fe30989f082df181c6fd413398c2081c670412984060844634402180421f3c09487fd049e2042010c513004103f62e485ec804303f43c08819004204a43fe88110c62062c0c2828b051a0be43fc80ad02521ff4176815f0192201423085a081fb00840c58185061e0304147402182521ff4289881900420bb4170878101fa1fe2010c0210f020c3c0c5818501820a22010c8110a2620642a781290ffa18c4100818b030a057c010880b01ee11642df81331ede3abc3a280ad00561acc3a6805704b20a2417c87f911d201a470f8180804304a43fe815f1022144c40c854f0c6200843fc80f50b8205bc2ee87450cda045c05682591cf61d6a0b7c0210ff2170409487fd02be18c418b845f08c22034402838b0ad6200440a846f0a3205b43fa8577055619d435a8f4482db062c0c38e4c8267116420240fd8316062417f80fc82533edc199849d09521452010c109004104660c5818905fa392a07dc60b0c0a0bcc6ea82d48163000c28740738c563c32032c3fd1d5100a62d285ab0c39009e22b846108ba2aa2010c18b0312175416c401d847a269a00ccfc11f7e3f1446940118022307c1b28d5c80230d7c1ae8c28800705bc0018027086e004405880190d0a110a00cc0b1002205bc01380190006096421b87708023000c0108065003a00441a08021003a004400c862f000605bc1a28fe701f61f6c751825501861c343d68fb30de606943e98e711d7a1f82010c01d0022006401487588023000c00887b900e5004600884791b863f9c1c940118032004412a819300e5004600180650252004400c8243071a200a008c079002205bc74882db1da200843be8f1705be) (ReplayFast.packedGroup 6 0x66c01081330c26181c0968f7d052e2dda05ec0b7019607640cc8021120e047c05e80cb016e08040ec819b05c63ecc77c8021159a13d4091851905aa0da4297824f0a02105a05ec0cb016e07644838199004202f408fc4d1147e05c47348075063902f605b80cb03b208040cd82e31f66066405e8f8d1df213d408f42e38a5a3df216acadf040e2cd2109c96905c629320fac2d503ea35d42ca8d6e83eb164c2cb8d708197032c05b82130886385c02e8213019602dc1008e170a0607e40fa83e90021084e1778ef9019602dc100821300221474221c12308860dac28c451d9c2e140c0fc83e903e9084e10282130a3a2efc635836b18d9147606580b71c2e01d4734451998ea081c68b444398f2081c68d40bd9df2008476880bd1de50fa626e81de85df032c0d98e2906660bba018cbfd07d200c45ff43e986ba0d7c60043d9868216ca17bc0e501ce0562065c201004202dc0cd83c1033204cc05b8021040205ac065828f86660cc429b8cfc8197080401080b702d6069c0cc80cb045a050403e831c8023004428c8d548197080405b81a70352066c11285030a6e110c291805d1cd2032c100828f00420b0c192816b0a5e147400180b70bda181431b83930db60f644ec80650a9a355c13d83e911d60bdc23f43d99d520804502802104262574211839f0d9623ac185806501ce2f5c5ea8b09065225941ec430b990e282c63e40bd817a0c2a27ace1703ea3eba16acd2d1a56164469441f583ea0b5211ec8c7121a24b4498823d11fd0bbe28f84f5046e28ec177895889eb231c17789308997066418e411f823e0b5e16b85d305a9047e100811e849f13d468c4133845e0e0c0a4822b0a6e3ebc1348b3682472fec1038bc2823f132c12782e88197008410080cb026608b42818122819700840a481410196047a29bc4c70c29110e08284430655148e291832a8a5f0b1428a45239d9a110e08082dc853b067c0a18443053a148623d82be8a3f094411c88c105de240a27ac20718ed132e265823909e9132e265896889eb288c171895682d705ac1e044cb85de0b8c5398e2d14990f0609687ed06010b760f882d58042066c16e42bb8c16180c2d941338c26181c0b5812d09fe3df41d085b2816f0aec1e08079016e04cc28180210402138409482d50996080405b81330a06008415d83c100f21384094821309e913860108fbb045e181c306812d0a520e842f642978c1a0a5c2f643c1816e0aec27084bf0266140c010820102520f02270c4e1042602dc2658c648a3b0c9426283a509b21452270c0b70266140c15d82010a3e138428e451f816e04cc15d802104021474094c4bf0a0604a228ec0b709eb13d467745199aca0dac610420f82d21b2a094c50f0a2902de15d80b700f204a428180210402083c25f85150a1e14b4117450f864a089c26984f789de0b161a082c4816f04a428182bb040202dc10784e1897e0f0628a81db04233c3c1e786391f71083e108820f18ea083c10884e118f102de09485030422083c15d83250042080411384f718f212fc05b84d30a2a13bc04e834107823dfa27bc211041e31d4270c211041e0dac5e1426b84d60a2a26cc5e708e104a61078128826704cc102821318b9132e5de836b18c50b56678821318c90aee27084cb1f1a136415d820119de0b5427082bb09eb2f941b58cf089c3132c7c684d90402138416ac2d503b6330a270c2bb042231d45e1836b18f10b5626980211c56140c25f801300ba07e415f8dcb0b9e0b5226cc2bb02660aec09444d58c7a2b32265ceef036512be25782328577083c102821305763172257cf8d19850aee15d82011ee238aa15dc5030426083c257820103663974743863d0a2a0aec25f84c518ca164c63344af895e083c1098c5e8963027c01144af99c6084463744ab868a111a222c3051f190c8610c82908637184422642b3888a0aca15cc057021e00ac32b4299804a0c820c1cc2506be358204bc5750c5a1b8418d8e6f0556035428f851d0df21bbc35286bb0e560a645a180a90b3e14dc04b82b909c2060a254c1411cf1129e19180db02b1128e05c80c504f1127621a8aaa81f7098c17980fa820b07bc0828e8504590cfe31b8488863711bc18d841b01aa0cfc737449b88c2101a249c17501ba28c2023c04700860562248c57f085e16d223fc47f092233441e88cbc89230ee41dd8cc488ff320c66b447d9be21a72168c05d02b102de25f82d1016d0fb64fd856e804f009c1f643c1804e0f021dbc027076d00a6013802888f7009c7e4409d804e02720fbc02703ed048e013812288eb009c6da4473804e151a238c0271e99113e0138c0a8897009c5c74443804e1512052c027014911060138e40858b009c162443d804e378220bc0270dd5026e013809a881b009c30e4159804e0562203c6211ee50fee07a85c11d5d0eae0af82df1d36396a1bbc2ed1a3d00ee250849909e5009e013803a85bb3c7415f4153898a054a0a8c6c90dce0542013ca65004d055e26984f282a7140c2f582190a2902be25d80ae829b1a0c1bb4145896a00cc19d4027880e0514013847108ea159421c414588e611c416e840d0c1205146fe8a5f02ae054c0a683ab082e10f41fd8b4d06522d7221ec40702a605147c9441785ba103423884730ce10eae2038565004d0b7620383ab082e2dbc01384070bd6)) (q (ReplayFast.packedGroup 6 0x1814048454d947229242bc8aa28a970b0c2f6454992f2258c12c88c48a8f043464441218242361c1dd8d948a8b36f46c883bf1b6114de6238c2f077630da282c0dd08121814282450781fe1122282c60b0c260c6a20cc60b0c26185c18d4403876e0afa169c263048e182c16943c985e63e7a1b6c403079235fc1b28d94809b0b04026430b83a206fc5f942e385961cc2168c05b05a10b6618582d9179a0d9c5e242d986d20db4640424b9bda31c20b5c8d1117a0bb446f413382d6327c0998cac837b0a2c59182908307060c6ac40d981b20cdc28340d981da02b40de850501b20b8c2db854f05b200c44ce89950c66059c7ce89a3018224cc176845f0c3e092c4cd827f1f0e264a171c0d90a0a06f4018899d132a26841718e35133e036c06e899113320aac20c84e31a990b8e06c8eac85b30a142db40d9952205cc33d817301de03647028505037a0b6476a82e28a330db4616450784e639a4756450592ce06b45488eac860f062428242738282377a0e7c8cd11b906f607681cf04e603b456281bd09a63a5a0e7c0ed039e2cc40cec0370339073e0768ac503ae00c406481ce83af075c28c81d103ad06f618381bd17c1141615b85050a0e10f2139c5370b6d028e05182728a6f0a1c5984519838a2faa11fc4a50a31029e01880170f5608fc3f440a38146029a109c2e90426337a296c63b17d9096e34a825a89ab135429643a987523ef226ac4e909aa29c2296c4d51379148e31a83d8892f127c24b84f28a3f0adc0fd451d84ae095448b45198932145227ac933133a268c124899289c30c0411740c7818e0c3226ac4e709c626fa1d2c461049508960c0864d1dfd081e23c8206800712ac001411989560e9205ec2250179033e31680ce8163046405842bd8c520af21c1c54907050dfe24b837e860712ac18142e589560b9212dc03104b5132e0b0874a895f085c29b410580fa0412153c0d9054d12ae7c082228287067c0a1447f88ae3cd2220c2e71ea1030e01880c2881737c40d787e4879f26dc1a589b285470a8c0c3829e814f029c0ac43c1817203aa1dec3bd14b60bb416f89b0877b24f449a8936863b11cc255431b877a1032124c2e704910c1e0de8be30382336a0dec1bd038e07145f841d7982e071c67341cf860e10742108a1a839b073c0e68cf1039630a20e6c1cd03ae2f920e7cd2b19c6073c6064309818a02e4011414382861102183ca130846283a0a5c14b06350bee6a4893885b3103c70182fa842311c42b7409b8582008c04d80ea841305c41198e5084070614265403185b2080c01882091fea084203cc0cb045900c616c8325006212fc1018079040218542f485e5089608247fa819b1d660e4a104c03100f2080416c832504110b66018820300f208047a1831f15220822151c2cb054509461658e66846f08dc0ed423d897e02da101c2031dba0c7c018807904020822101ce6900ea080c03b82399cf605c4119423789a6113a119c0c50639082625f8acd1daa17a42f28474840f25d422f8451130907ee30986070b6906ce268840a82ef173c16c40b788f61452018c1b300f20c1c0d98079061202dc0188233036601e41798337078205dc20780ec82ef01e416d8177047a08dc51a8a3b12b20924512417780f20b6c12882391182240c47b824911f900c61c681b302ee023c48380b7040206cc18f807906120bcc0fb80311daa0112023c047036106ce05b81b3120e330c03c83c11ca104b62bb8f88817b08240a081fb093e113a05bc47f00f20c2423f80bd016e0804756812d1c4d00c60188207079d11fe05b80bd040211fc7da822d043f050425186cc804f098c0134043864a08ac1168043043d11fe76a8fb51ea90f3e2578bc706d627ca171c357187d04b6294812c843f11040db40bd80f2087c184820105e63b3403e8fbb002602f405b8ed5036e05cc253421f8a0602dc10f8017064a01e410083cf05fa17a42f2850d1d9a3ab417180131f5e103422082cb036d0f3e100847f016e089473483ce895f31ec6408365178911fe0658fba88870f4c23f43e988fe0f5c4b543c1850207821dece930b0e0afa177c36b06ca35dc6bf83bb1af504b610f8017025a149416ac3a107c5029623980a51c6d05ae0b583d307aa34e20b5cd3507ae354a099c3d1195102de0f0821f002e01e41008281016e0b540b5813285ab0ccc29b40b78402078403c8281098e087c00b83c1016e04ce254822c816f080410f801703c2066426383c1026606a403c828305020c942818537044a066c15f85e50bd202dc7498ea90db60bbc50280ed05aa10cc1c942d591d62f5c584847f17aa0b542c9836b077a3622177c1e100f20a0473d42d597ae2c242c9896a859716242c282be852f0adc146428f9f5e08aa127c503057d084670483928337087c00b83250a06089c29740bd8596017476640b7843e005c19285e90a12143423982be80f717942f4840c80f301e405e84ae80f301ec05e8201016e131c27984d31daa01e4108407b840202dc05e819d001a066c70b898f1986241c77c81771d2a0c7c047807b1daa0114102c011040a00c20cdc0b7040202f40ce8037004205ac1478e7b1d59048e56684170a0214ba03cc0791e36138208fc22f019705040a784a301d102f605e80cb0402047c7a183331cba3b5426a411f816e032c0ec82010332) (q (ReplayFast.packedGroup 6 0xda4610420780760dfc00e418187a200f2034c069195e0e2c2a28bd280d301d465b80310726315c0928cb306f6015c034811d03020dcc22988ef01162f4a0c0ccb300ae00c436e865b05322f4a034ccb300ae32bc017837b196e00c42898c9d05d632342578c990a8e0d3472e83310dba180c09e86910cb611340c08069048a081a175c057006212f40e282eb006a097c33c84570659151e02b837b00623264704834d1452159c36e845f0cb63a3a2a2c36b06be0da465c8cb1196a13447c8842b1599048e18f8122841308244ea8ce6863f0c7c2a244cf8a7e2eb223ec44b0b71079e27d81e6882f105c088810f18f1105e2a38d7286af316466a80310ab60472165c3a9045d06de00c8573061905b60b682ca820f144c083413f884a04fa0d8c1b70942061c24a8581036109861308ede825306240944301923e3cac1bc42ff88660bfa115cf2d03c1007e31c801e8293130c180403d998a155c5ef822b007a323c0188cc506ae334c1af8ccb1716076c032814904bd0b0e1618416845700f464781c717bd01ee03a8f42807b2f7c2638031195a161c62d808b00f611f410b821b193632ec02a803d0ac101ee5ef8c5b011632b40e8803100f601d4464407b8186316c2c3818500622c2c0ec822b1936140c2578445099e01ec65d812519ae044c08e422b992e030c5ef8c5b011600c40f18221045601d44704587998a155e2ab8bde8ac3055c64b455786d6336229ec32911cd11f6100821703b2086c62d8c9b192e32ec045805500790d5e1b48cc4853b37c414e82a486ab131402584dd06ae10041aa8ab5030e16ac23d82bf0a7a1504749852b08f9081e1038988864b25a42b688c2863f0c9418f8075003a065c7a14545864a0c7c55c853780ea0072297c1ab05c513de017896e88eb00cc58c4349898a11d211ec4bf1daa08f4277433980ea088c19c416982d20304764423d8b5e169c11e402d805a082c57c40eb8282053c075430183b2055a071c0e30ad108d62608b26834313440508bad07fa0eb424c85cd1f220e1420b403d8652074401e82350442068437e869280ef0c6c03b42fd8c723ab2175c02d1b060eda167c4bf098e05e2147c1bd051609a416782ea84eb01d419b8eac84e301d4756420999da165c2ca8d0082f3078406c417782ee030c1474177898e05e413a82fd095e05da0bcc179006e131c2548e491e3a0dfa0bcc4c709560824303860d06023df42b081788413131c13883830202082459b84ae823b04744a841d58e6a1bdc35981d4823b04744a48349129e13dc19b89448487067c759411d80ea22fc08e894504b2254208ec11d04863c444a742438846090a27bc0750b0d0d2620e824392a201d445f824304b20ccc4a242438486250403a88bf09ee252c2c583491e26164227bc243128201d445f82451ca624fc4a385a1069301d4784424380ea22fc0b28f5f0e1a1bcc121894b1cda0d2403a88bf048a394c49f8fd5128d090e06e89550a5e254c03a88bf02ca3d7c386872f048614dc4a48429019237d427b453785b601d445f81650aa63bf406785c1128a0bcc4a1424381ba2554386872f0a6e252421480c9048637d44a245378aa6033c77789448a5f2a4427bc075117e09644a24489818614ba222c4bf09ed0f061dc8b2e827f0e8c09f84890c163d621dbc02d1b990e462d683ec85df0da41ad8c3c84b718dc286854a824314dc17781208473181479141a18342088412d8686846f17a42f285448413006c1348ecc82e33b6c50140d78aae29ba053c0d70781023e1a08eec80eb01d44b34077876e0d5a03ac0751522170c0c98171047101d62e180a70b7e0e4421c80dd088a05c4047807700ea064c1044233846e0782053c5c3120e05c4047807700ea03a405382328473023c03b80750471170e0b8808f00ee01d448380e913fe08ca081c5c9020516fe0648e7a8b7b165c4f345b3821e119a2d2c0c31f563d0a2d0c1a51d65138627088f28a8b142418d450f81863d0c192840c89c300c478c8a1c880711ec20144b193d624fc4ed824913c908462628210888711a4236846f14f90fa6624808b190904860908544875305040a784a301d50e7e20c839e86ff12ac270414988860fa206fc4ab01bd038607083a8817b052405e432389560dfa0c5c18b0961093e0c4824e84c3035413040978836025a013c323004d0f660c3850e85bb18f41ec42d785ba0b5a14ec18b05390fb626083ec868f13141a3440b88160a922cec9d31351041e72185c9020e3b322cdc03113d623d41228a1e8b333b5411f80028b2300c449f824512a1161e12c88be8b0b23bc50c8259140103f631b80fc8b0706941524581860208b22bcc2451215106630284188ae7154c49745378a6e3112196c6c906e50b2e06d82cb065915c66a98d4b0b22354218ec2af055a24120a5c4a102960c722b6c2591b250c367d48fc713ad089e0d3822685cb069c186417785ca08a40a481768ad71214320448383d6120a2b4c18f0d39159e5178a6a831f38240c7435393960204042835284e30b941388482831f063c60484951e7d0d0e1a18eba8abb0b7c52a44758bc6179c23a404d809a008a2adc10f022632e2241c2790451089e113830c8563058424140b181620ac22acc0830371155e51b8aac831f382460482e5031e08a22a8c27904590fc603f83f08123) (ReplayFast.packedGroup 6 0xb400b8ad100022c3c1fe8ae906be2aba016c001002e2b442358aed005a1afc3738b2504fe2b6a016c001002e2b44597828715a5005e000846f08d600b41d98ae500662bac00b8aef07b62bb41cd86e90c961b5c361837109160cea016c001005a00f4579803f872216b41a4403d955e0dac572402d95de005e01a8ae4800b14041f64001800200f400b808f00822b940298afb16ea3d8436e86d90daa196c341864b0c8e00b40028b6d077614d2002c0d7000900b60c4818504462ce458a8087005900160028b6500a200fc03540d7897e131c7bd8b7a80d700145b282bf09fe048c5bd8365157500fe237846d09920cf401f8aba80a32aec24c84a509420d945bd84831f59001605083dd175a0ff406b84a1094a12642568351075a0e140a582c5090a10e2000c041011e005c01e84b9000201541d983bf07a201ac5d1800517122eb41fe80d70942150c1a8838b0342014421c400586be2b0a000c041011e014c00b803d15a200041e88af080032bc4237846b08da11a400086bf0d86191436486e70e0a0dcc1b8853508c600142478aed0bae0cf406b8ae8800312e4237846b165e0cec569800105020dcc57086d90bb21c140c04041811e014c00b803d022212e409c8055008104e61e58f6c82230b3c235846915ca2bec5b88b75078e3d8436e86d90d061c1423284630226175c5aa8281162a12ec088897316f5044630a85151672125c10581bb076d023e0298017007a2bac5b48aff1732023c5c2835f157d023e04785d916b20a0458d83d104ca1afc3738535172a1b1c34185d701ae0b3c5cb83671736134427986150376064459d40d7847e2eb2029c017007a11ac234805301ae2da41eb813881af00f400b8053032a12cc06b81d3032a12cc02980d7030d016623584691c45014e237846b08d22b9457583d71bd62bc435f86c30d2e1b24382805906e60dc42328ad900a613ec08881fd15c20ad41648ef115b50656110819515ca2bac57984bf1bd62bc435f86c30d921c1402c818115b2175c30a4195844211ac234819516d204e66f58b9902721b0a110c3d703a70f545ba4195830e12e402a418788d611a47b084fd16e904e6087837481af0f5c02a409d88d611a455f8f631585023e235846904ca0f44360408d80ae3d846f1829880ab3d843698df6802f005c01e8055169208045ba8b691ec21b74341808f069a3e2c5aa4055802e0154100803d08d611a4046408f8bb2044c178408d897200bc19d86bf0d861b243828f6116962e6404684650436044c5ac408d805e12e419d86bf0d8e1b243418f61069a2c6a00bcae5030e005c27f85011f2e0274020caef006b0da4557401780aa061c25f801715ca080401e8469006a2e2c26881bb057e2b342bd8041011a07ec2da84450c7a2bc412f8ad3042e086c0c78ae10bb2035a046c4d1159a11ac2368469011e109c54e808d0885023e237846b08d22a2c53b808d870a0d12020c33700823bb201ac055030e12fc00b8ae515d2023419b8035011e0106237846d086210ac52e8a8914ea09641c78920806b12fc100846f08da06b427781bb0992134c56b804107620cf456c86cf042e1a0c01a8ad2811b2ba426f85ff025e04e42fa846d08d206540e98429153e14c41af87230cba01d4046892683a7137c2ff812f027217d42348a9306be14c439180750cba0234491419595d20d6c5774187807a080402a8ae515ba2bcc0e9825f15a6085c10d8ad915c22bc457585d900b21c040c040178312061c00b8ad904422b5a02ac03d00aa065457242f184021a0c358834d162a086c5aa832905e10d3625d82ef838a0eda0cac20116d2015c7b086dd0cb60a6455d405584020f445788b9900aa3d8459e86dd042e08643418b1f032a2d7a02ac46f00aa0d3436e865b05322b0a0c0c46b08d2118a035c3d107ae2c1201ecb81007a2b3c5c08b9f15ee3d8436486bf06d62edc1af8b93176a3e8c1e08369076606045d381a1175d00f65908031176a2bdc5cf8057005e3d8436e865b00d629040878b61050200f20f5c031156502462b2809100a1056603a822304f207ac0ac42c185de30fa0acc2c102b10bbe1b0836705dd0d8628c836306c230d228cc5191af9006603a80188a0b13647778031060a278226cc07511f50b5616a82c488fb030c1168f42863f0c7c23e4489863e1482051c31f014508f618f823c85870c7c1614349863e0d220d0c31f03410b4618f82d080ef0c7c03b4237863e08da241c31f0911111618f844484670c7c1194403863e100a108c31f042111ee18f8504860f0c7c18340b7863e02da18dc31f0635026e18f809a85ef0c7c17b4047863e011a239c31f09b1083e18f820e858b0c7c1624029863e00a2238c31f08f5027618f809c83ef0c7c0fb4457863e11ca227c31f08e1112e18f844e887b0c7c225440d863e38821f6c31f08790e8e18f840c82b30c7c0ac40a5863e02921a2c4bf09a20c7c277834501390e862d683db07d90dfe76183a30e0506061e9818083ff0c7c16881fe83a3149428f41bf83a206fc5e7437b801a006c1724379801a006c24142ff82ea0bfa172c2e507050dde0d283788663117c1bb432d863e112c0a181de83870cb41988bf7037e070a198c1d303850cb60e881c285d70c7c25f85a90b4613ac23d83a1016d060e0c182eb06c60d6c60f42eb9aaa)))) (q (q (ReplayFast.packedGroup 6 0x11e02381c281ff03fc09e419584f200720c8ce190895008e01181a70705054603a8150811f10a404741898afa0c7a083c1bb020d00f6212803c830f01d411141858a1a08da0c0c4ab080905ee131829e82ef3edc039415b8a2601ca09cc0731f6e046603a892e819b0c3c066405d8afe0f9a001cf4300ba08fc76a8119098e032c001411980ba3b5411f8f430272128c08c413980ba08fc7a180730186003c145809f0aa209e41c185a5034e0a3a02ec0310626047402e8f4300e6030c00780b90aa20e0c28181e11eae0f6202ecf4300e6030c007803100420a1c263817703b206a40d380b90192128c184855111d601740cd82f704b6281409c841f03ea11741f4853d0049055646789ad04b226ba007c00f001a002c1844151806213820a6c63507ee0e8a0a5c075140904e6018858480cf07842d684c11b51009660b806719ce31c412581d7004a34545258d32804b37e46a68067004a00fe09c8acc804b37e46a6802509d60532012c5030312019c673802509760adc6a7402580ce37e46a6803f0432339c638802503d619fc38c85bb049e14cc2c78d29060e353c2aa85d91a9500fe6fc8d4d01b2030c4ff824b0376019c6738c710b7634cc25e835f0caa34f401f86151a29019e0188df91a9a31c401280670436085c1258d291a2a05246828af90ca2186c6a140679bf2353463880250496052c2dd8d4b1a86054402b811d00ce0c4c328861507ea1a3468a8df303cd05460878113017e0a04694414d982e34cc2dd835f06d634f47528d4c8297076406c40e381c63aa20a3cfd50725051679e8a6315320abc4e2813f06ee23aa09fca27124904f606e84291d1904ee1a58380827335040d64111839e0c7408841359d52076a088c8dd12360aa4484405980ea231a015c02b021e016205fc111193e2f441b58cab029231540188bd1193e328c02b82990ca6193c045802f017d04460888cab193e0dac5e8411182222f4205fcc91017e2b1a088c111191504ce03a8223092a127c297412f8fca0a8a088c031193e071c1b4825f194e0d7c65084d1046a04ca039c271152200c40398275022209c41998eef1c520bcc27a411184ea00c4039899d00ea108c0bd4073822201d40bd827504e200c412b88ef0846139412b8031025e238c156807306661cd471488f50e22132c08e412f80620ccc07d8e2911ea2394124811c822300c44cf810784e2041c17982710062384c50c8a91143a04444f7815b024701d4478411184e203ec083c031020e04747148270820f01d41388a91006205ec4fa82751432108c1388173006228646fe82fd0492287a06bc4330de102fe0df8bd103823242050c2a503560a7204ec30f0739023e03a8223073e13441a1408d8a1a142416a406b8c6e39da02cc1510ca239fa02ac175094d01462b68e3c8003000409d4041898e000a01fc50909a2111201ac031053100b60188154802f38642264005862a13045668005057d000601680350002005c1e683c51609005e00b8001005a00d41b4809d156100060168017006a00042358469007e2e6457f8b97021e0f4c02084650e0a1b0c0a28b9b0b5a0d241d0403f802e00d4000846b08da3d8436c86c90c961c1435f8051007e0154597848d073201642d68349035a08f41d081971639016601a801700aa12d40168bb100b22c1a01fc02d006a0ecc035803f160e0dac558403f807e0002035c3b3006a00041e9806b007e2ec2035c03506d62b0a028c02d006a005c5d58b0307a60162016c00100d600b4028853f011e38ec083838d0446028406b828708d213141428f850632390c2bf80bf056618f404640bf8002014406b802d1c86041c1c682230a7e131418c828500d6023c71d80a1050e11a41a3844d069e180c1c48141066a0232050c0a101fe02fa083c0d7011e00b403580ad08de11a453b8a831c86294c08380c112e1041e09785f50749035e00080510a7e023c71d802d00d611bc23485c9098a0a142f385130a12041c0108419057e0c6c201843d0632081450440bf841e02fc1f84051815a01ac016808f00a2000459984470c06183475e8210811b2964046405188da11a45438e7308d211b452b80010a9e17ec09a812f0bea2ccc2838aa100a22602047c02d00d60004236846907be0f8422384490c16180c09e81471d86110c1c68927153e09644bf402d819201ac2358469151611bc540846d153a00045ce88a3002e01d475e892b154e00b4552825709c62734122808b14662b242958eb3035213041618390805b01ac234846b08da2a740008b9d1d7a2a9c00b827f08422e5c5d08b411ec21a64016406b88de11ac2368175071601ac7068a7a80d70004047817500d614fc7068e3a80d70004047838b015a39cc5bc8b33088e01ac305842d1c35023e1ef8b7f1e49023601a801716b22d145888ab71ec2072c0a686dc80d700042a785fb08de04d409785f508da29d44b68a7f00a22942029c075072500f609f86050079014617389e8808311ac2348b9915fe2b045ca403d8c060dfa01ac01715762da4018808c806700c4177401795ca00d400b402d8a720264149401795de005c5688001098a00b401e85e30bd6179c578802107722bb4587853f175a0ffc5748489087a00ca01ec02d0002005c56883e107222bcc57883b915da14fc5d6835d15d100ce1ae8af2805b) (q (ReplayFast.packedGroup 6 0x67a386b70d4603f4000813101ea03dc5c38a55151a097417c8f86800303f47a386b90cda0bb44928163062e065c0dd82010002034c06880d51512002408a8e0f015a124c549400991122234031806100122e343308ce3016602fc08b828508be08242168a9281a7034c07ec0fd14850246188809081ff0c9c0a240fd81be0c9c47d40cd80ea04fa05dc5c70b8a0df415d409784ba0a2a02dc05b0711022603680730326142c28883410112014c1c6801d1faa0204759408980ea18ec77285b90282055c1034081836a3764754840b1bd101f618c812a80db05dc7ab8a9106021d4431c8f5701da3bbc0b982731c321cec1408599046500160368187000a3b540cb84c109d636a2002cacd0abe0012036c3490a2617ac01082ea804f009c5bc893a804f01f44e280811392041c09c8415004e26bc03689d104920332036c027135e02044e48107027215d403e89c5082a042c0ba833713ba01b44e38089139e199c05686cc8113025c0838337027226f4316810b004e27744d78081139201d446d815d00fa271421d80bb13ae118411d83fb049a11043a286e504820e2c04482250276270a05dc337020e01b44e38a6d010201f40814097820e04e403e89c50aa6275c19b89bd00ea236c12680ba80db041c09c8337137a18b4085802713ba26bc04089c90aea01f44e2841500ea236c0ae832f0d3e2cac35c89d70a9e1acc04b806d139d025e07e831100e5009e04089c900fa271407f89d7004e274421f8096804f03fc4eb80811392041c09c857500fa271420a8175066e26f434f82ed138e11fc06d824702f6273c30584db0212009a07fc073066601d407f410780fa271404089c91fea2744208810707920ccc4d7824913ad041e03a80811fea041400e408189020204066c0cd13ad03fe058801c819b00c405dc513133d02064e8807511b602040ae8249135e01f44e28f6b135602ec1ca8ebd027233dc14d89c68177132c38486fb1cc2025e4e7829b00ea00c407f899e8103274403e841d138901f604b89d100fa04e421180bb02e6025c4e8815b13ae0204124826f135d02ee04b89d100fa04e4211808102b6275c4de809713a201f403a84cb1e2e271c039801d1cd626bc17c81e905a5020603a88db0102003405d824d137902ee714893a80fb01f44de87b900e501f6039807d0103033449d407d864e056c4eb809713a201d400e807d07de26ba03ec0730f8a10d40838e63010203ac03e80ba820f14940fd852906b103fe5a3801c812f049c04b8f111379025e03a88db01fe0e2c4e1807113ae1f1c193816316f224ec22c813d02ea3fd42198139012e032475089aa81ff03fc03a8337003903fe1c589c301fe2724080c42502ea380a07fc3eb06a60d2c7fa84330272106c6cf40e180ea23aa067c2f904d501460288324813300c40068f43066638a417983370b3604742588f6507de16c2028c05119fd022e6e28a2504822432043c63d1a3901ae018800c80bb16dc09c401b89a22b32006c05d1432003419b807300ea169410f8f42801b27bc02e8a19066e280c00682ab1fea2872006c05d14322de419b807511e23d0c08e800d1422006c045806b081e021a045c0ad023a017450c83371406287c0b884611e8e1ae4336811b0116306200dcb79023a017450c833700ea3d0c0068a11092628542098086801b017450c83371406030c3f482ff024e003400d8a1f0aa23d1c0f181ef0d6a13e44fa408780ba286419b8a0300ea23c41208b79023a27bc0838025086610b421b8a11142a28742a68f27025a287c31b808700e60b6c10985cb0a1e17b429d832d0b19021e06a815f065e2cac35b86f30d460fe404c83bb07860eaa02ec0cf0202021c08e8e2914060174155817d13dd021e09180cf010e038407f8101893a287207fcf4314060174039858f055627bc0998acd01bd03860708eef0ea218e450f82491ecd03862078aab019f033c54880731422033c06187e9140601d44788f43083a3b8c38486fb01fe037407c842f0afe3af40c782cb16ee0e540d38a1f1b4e04747358e6113ea285c0f781f101c20e9c195837d03c103fe23c8104819f284450e80cf02ce280c03a8eef0ea223c416d863902ca287c07f8efc819f284450e810100ea23c40b287130e161c940678a031dde1d4416d8639143e101c07fc5c11ecd033e03a8a1d08f201cc193805d055627bc2d2858308720ea202ec479064e033c0808a1101fe0474229845f142e287c0b38075020a36cc02e82131e5228720b3c32700f503fe0808a110626287c2288a1700f611e403a80ff020b0d4c0a3410188ba116c082811c819f033c080842314390406067849d083a2842067c3271bde01cc16d8199019e27bc15081a500f5033e6f78c950e1a1cbc0128199056a1a8c37982db020e059c193807511e209040b48a1d019e153c04c8a15020210a45088cf7143e172c2f640999d6205bc04c826082d30b6c0b481710b9606820ccc327042627d418982e1143d04161898a1e820311e41938641143a181c0b38479064e01d479480731e860b6c189858305d227bc2bb81991c72040408241998aee09a4082ca1900ea1fa478580731e86137c0828023033207820d0c6350aca17b20cdc6350aca124205bc4c7016d0176213805c827b04f44dc89cf04b2235a09ec03d1251015670c827300a9) (ReplayFast.packedGroup 6 0x3f40938197019e0134124809d00a101960cb8015085e04d200bc50b03be005c1f184d7020d005e288850b002a005c7cf810b0436019a00bc017086a005200bc513002e01940a080fd024e116c069406583be00540328ea909ba012c1aa8d1d020a08e405981df00960dec0c78095042e0c8200bc4d90282063c10b81e0802b00540148197002a005c0f08028802f0054288850b01fe00a400281fb076a03b4139801703b604ac066813504323af404780aa802b020400a807d01ee3acc029407d9bb2050407b40158a220054029807d1e5e247a03ec51300da1904040807d0256020c03f407d8a163024754804b09ba04940918457020900560ef8fad00360054029807d00ff03ac03f8132824714ac30c408182ca1444029850b024602047ea80f682cb1444285816c8143077c0508ea8829b14a40a640a9817202a20b1c06701d9057604b801c82b70874039415781ee05567048052823f00a40d640f780e63edc29b402980e600a43dc8536808703dc0134029823e010c759838b005238742178ea9028100a603980431c123acc0ab802903da06bc0834029823e055c0218eb30a5600a46ec82c08087055c08f807302aa158c70e80530c7614b40c4804303da041a0abc11f0b6e10bc1a98fd502ab10dc0294037937600da08fc4bf1e1e055c08f40f781ee096449b414d830e0742054c187015101d60c3825080d701d4035404d80ea0132095c075025501f603a818700f902ee0c380ba829301d40ca4023830e008a04cc0750131000e03a8002828f01d47b24145830e05320a1c07502a9050603a8146811b061c046413f80ea11f209ec18705d504ee03a81b680a301d4028413780ea0c32099c187061101de0c380768263061c291412f830e0612096c0750b35049e03a8566824b061c23d411180ea0442091c18705c5046e03a816a822b01d428e409b830e026a085c18705b9041e0c382b6820b061c1cb4103830e0df207fc1870681017e0c3805e81fb01d451440f980ea235207bc075117903d603a88e681e301d447240e380ea242a05ac187057d024e03a890e811701d4488406980ea246201bc07511b100d603a88c2806701d4489402b80ea246a010c0751239004603a8914800f307c018801117ca008400e84b5178600ac13d827d00d230ac1eb89f708ea001c27b402b80222f94602802b00660a1c07a8c2a806701a41e98c26805700445f28c0d178600bc0158c2b050e01a404980330d8e19944fb80b48067008400e84b51bee2f0a015cbc30042007425a85931df61c9c3628df6802300c40c68021006e008400e80350d021b1412f801113b2309c5e182651d8a0f4c6158069099e308a010cc1f00422f9425e8bc3181a00cc34086c5005601846158265184d008604580f701b2038c26180751f6e03c40ab80d900420c8c07c82cb099a147a07cc4f1059503de07181d9032e3bbc0618075023e3b4a045c0e300ea052407b8eef01163b4a07bc0e3029201846158075032e06b47cf80f701f23c8475980f081f3065c00c40f7983e03d61e88c2681c73034018800d032e009c0a4830a806f00740e48be4806b12dc3cd83b7178500ae6128bc3183e060c4ec84d11d2e001461583cb1f4500766ae801d00d200ac6b783cd1ae635a463c8031057100ae00e80691aba01d46b98c79082e04941e9803507263bbc6b48075006201440158eb31faa01946b5403580ea00740348417024a35746b983d31c2610cc2a4401d803a30a46b98c791aba35a402b80350cb61b1c13280e2803b078403a80f5006e067423b8011031e3edc00e40f5839a33c46ae84bd185231e401883b70d0219646b480570069038e1438d7480bb07d402e40d78b82126a06ac0c901ad034e14a836f06d6358a068c5e30285033675484dd01c615a409784088167099c0dc40a989d60df41368296812f138c09c4095818a062a048c1e100e5022e061811e809b022c51185790116293200ac0750446002c009801504e60132044cb0f075e0a2a038cf9703f101be1ef8b2c80d729b4088406380c2001404481ac80c316b400281ac805702540154009981a043c14080be800300040188fb71421000600c806b0002298c0048333153500260008a6300c625e419b8eef15260bd41f78a548003018c4bc8075124a00040308009151203e40cd8a9b00de1ab41208505031e078c0f48e8114a901be0cd8a9b0e223fd40318979174a2a4a004c32700ea2494513800907d601d408240098002018421b8009016613b472a4009864e0332000c071153201bc5238071153218b400486b70e5e01bc54480a90a9e15d42cf84df0d46018c4bc8075032e000407e8a9b1d620c4404b4071864e01d44928a271116024427684eb01662a4c0388635062215942a540b3886e08c41d4830281230ddc521819700de2a2403189790122077454d819f19f23d1a037c06f033601c47fa8a9280e32a6c031833112f101be0318979153218b400486b90e2201bc0ba8071152501be54c80090d7201bc54c862d0e222a4c031897900e3108c158406f885a01bc19f8a9a80df10b454c80dd00c625e403a800103662b32004c62d064e01d4492806312f205747a3832f11f6002454d4063818200c479c8a1080c301d407f400981621572000c9251e8e1adc35180fd000215dc09b806f00e2068c282824314f1))) (q (ReplayFast.packedGroup 6 0x4e0588142802300347db80130022078400f803e8027000c07b811f009204dc00080090046004405680c10192032c240802d1662006400a82f702be0bb401380f908c203cc08b866b057900461438281001a0324777819701ee000c0248481002a047c1a9836c8013094c12c80268003000c0268031009200040128b7902ea00240278021011600d407a84611fea06b40158553090200cc15e87350e5a1bdc35987250096010400880e302122d1c1f980468013004c7fa84d5035a10cc5bc8025009201340278057005600f4019804508360d2c0044013858e0094026804f00560004273843302ea004c20d83e5006500960148025035a2cc4026402589aa06b4028828718a600940248433002900960d6804d05820e2c012405189aa06b45ee80ed00a210cc00c83d3189d015e010801108b200d2028c04d00023fd40d684e718690006034804d009e01245398b791fea25a40d684d500a210cc0008461189d01460288a691fea13540d68a7116f225a4034804d009e01245398057000200f4533841b1895015e23084210025014602b84d514e201245398b7912d211640288001086605d4009841b1c06299a02bc051058e0002028c029009229cc22a83b3087601a4026804f14e213543108553084201445338bbb0dc615d40ea4051835a10b4625404d809a01244e0404d804e008c2c784d50006014402989b716f224dc02b89b50866013202bc6290aa61184371872d0e661c9438f8ed70bb5014e240800280a3008c210841b136a04044db404d8046163c26a81ad07160f3c004c0091b41003e2c7800e809715d420a81e48093144c006400f89d2003a022ca950716024a021c0f707520034053809b02b206c41bc402f80120b02016c043005a25a41298058805b095c12a8034804b30240e1400986a603da003cc0f005a30640128c1d000e2f0413286c70cb6304c02b802f07a212e42578bf90062083400484f6800f009460e8c1907a2000c23c85d71782099436187190e0a119c2d98113017e001c1408be3015e09dc601402d97c6009460e8c1907a200b2012c04b1832012402283b3098a000c1e983c5077202fc0128c15050a0224215806e80972f040248be316f217ac60c800702260854289811c8093011414380bf07a63062022cc1900c6306c25a8bc11bee1b1c341804512e62f8a022c063183612d45e08df70d861c14363865b000611e414380bf0b66043c2eb84af17f200c40bf40139fea06b46db400b8016004c0ba8338806f045401b404185ce035a011c02902310056014813a801f025c013400d80e6003c0618023059606a400f800d006207840768e1901820a1c140811d1dde0b5c16c89d9022600544b04023801e030c03c800f00e6003406f800303be02f40d4842d06a60a9c219833701c205d406181e11a0e080c0f980b5090a08fc23980a50241007e7fa8002802f05d4001400f802e01ea006c031001a007c19b8eef1522003c0a8814708460262007c023003e05cc077801f00460cdc0b980c3029e037411680ed001e0ce41a9805b00a5008e061802300f2103c00f833302e60cdc018800d028e04b4714826f023a092401887e701e1008e00f817304de007c0b980c300e6010400780e505a207dc05c8022808301cc00f8a91018601040ec84a9045e01c2020c01f1f620184146801f152205cc2548fad0145007e00f80cb00f5007e09f807b018604a4117401b80be03a200bc337000500562b885bd1b7a16546db40038006005400b83f50a0608f4036815500f5005e00a8003047e3b5400d801700e6077c6048ea9003e021c03d80850082078200fcc09098a0d5430a806d1c1201ea00bc01b002a000c76a8017070e011200bc01b002a000c00b801f00da19040ef8527059e1664026401f8036005c0ef8ea9080200540018ed50092012c11f81e1095e010420680b704f615a47d8856a80372de4018801b0282005403d8f9f00da103c04c401b802a003408e8003003601cc0ef81a502a204b40a3807b09c60fbc21181611ea603ec28d89da803700540018ed500e6030c0ef80531faa156409540038006014400d801f00a5000e284850d00a2005c189801503be00c4061800d023a014c00f8ea900962bd403b812f0c72000c0a584e3082e0d5a00fc01501863f54095801f00f5014600b863500a2077c2868509011a03440984051802e005409e80bb0186051200bc073002b144c7db805100ea01f40ed8017035a070c0138097003a0054028807500fa076c03f80650516027c0628149002e06b40e180c105ee0ef4166815a80cb01fc00a805100ea076c00b81ad038604e40138065081e153c26283e10ade03047db82fb0c82025c22785171ea6167438e407f8a263edc028807d05220a242a084c500ea076c03f82690072060407b407f80fa014400b807503b606b40e180271e720ef40ae407d80ea01440ed8305043201d429b80cb045101d6032807d00a2005c033c5110455019603280670356142c288810504ce01d2033c0650a16144403a8267020a06bc07b40658e6229b42c4810480a3065c10b8156809b077c050869c802f00a43dc819700ca005c00a85a70b5e11c40818513000a014414882190099014600a80170b4e16bc23881970152001408180cf00ca144c06280e701ca076c026822703fd013600a840f0282) (q (ReplayFast.packedGroup 4 0x2c7db800e8007000c005801f035a0044029802e8007000c002cfb7003e002c0d68001001e007419480bf18e604347a0802c8007086c00f800b035a0014008800302710016005801f035a3edc002800300450016148800b003e06b418783111f6e0be40008023001e00140038015055e10cc00c400b832e007c033400380060822003c00319d500166808003800606340ba8007000a0044144828d01d2054c01c805e800b000c002817501da386402a800b018a010a002c005004e063401080030462076c2698105001900160c68007004e0014008828c800f001c0148013002e006c0c680250196036407680c5013e09fc0d6803b03f6031c73181bc8053004c00d818d004a00a413f80ec80530634009801b0522003404f818d0036009400b80c505ca05340104025802201841484013804a009c00b801b031a05e40768eef1e3e09fc000805d005a002416f801302350096008801b031a0a442a08003086e0092013c18d03c1005e00b80f6804b000c02484331f09005e0c6801704fe058a00bc01b031a0a4400881e103b6134c0128017032100960c68291002201540014021831a00fa00dc2770035003e0078022800f071c0e28006803703b4001818d0072121c00d8437007d006e0c680910432006a00cc027006e00b40a183ef026d) (ReplayFast.packedGroup 1 0xd0006000414382830009000600f800b035a003c00180071f6e2de4000802306520024157801d022201ac18882f901b6006406a8f84801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21154 : (runProg 6 (evenMask 217) (s21154,get4 s21154 0) p21154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h76 h88 h90 h92 h100 h102 h104 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21154 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4338,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5369,Z1076,Z1076⟩,⟨Z2223,(R Z6790 u68 68),Z2223,Z2223⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z343 79),Z4650,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1331 90),Z5828,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2478 u40 40),(R (R Z6998 u70 70) u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3495⟩,⟨⟨(R u79 Z656 79),Z4811,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1535,Z6148,Z1535,Z1535⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7291,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3742⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5179,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1999 u40 40),(R Z6567 u98 98),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3051 127),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1130 24),(R Z5440 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u36 Z2256 36),(R Z6830 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z441 65),Z4692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1389 u92 92),Z5859,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2531 113),(R Z7109 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4883,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6231,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),Z7458,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩,⟨⟨Z940,Z5206,Z940,Z940⟩,⟨Z2109,Z6655,Z2109,Z2109⟩,⟨Z3097,Z7788,Z3097,Z3097⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4486,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1190 24),Z5633,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2318,(R (R Z6858 u68 68) u101 101),Z2318,Z2318⟩,(R Z3316 u120 120)⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4753,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1469,(R (R Z6014 u68 68) u110 110),Z1469,Z1469⟩,⟨(R u113 Z2569 113),(R (R Z7133 u98 98) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3635⟩,⟨⟨(R u79 Z744 79),Z5075,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2947 113),(R Z7659 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨(R u24 Z976 24),Z5267,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2145,(R (R (R Z6719 u68 68) u70 70) u92 92),Z2145,Z2145⟩,(R u63 Z3128 63),Z4236⟩⟩,⟨⟨⟨Z249,Z4540,Z249,Z249⟩,⟨(R Z1260 u26 26),Z5734,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2367,(R Z6906 u70 70),Z2367,Z2367⟩,Z3417⟩,⟨⟨(R u79 Z551 79),Z4784,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R Z6059 u70 70),Z1504,Z1504⟩,⟨(R u36 Z2661 36),Z7191,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3683⟩,⟨⟨(R u15 Z762 15),Z5136,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1826 36),Z6531,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u90 Z2998 90),Z7700,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4000⟩,⟨⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z5320,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2178,(R Z6748 u68 68),Z2178,Z2178⟩,(R Z3203 u54 54),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1081,Z5393,Z1081,Z1081⟩,⟨Z2238,(R Z6809 u68 68),Z2238,Z2238⟩,(R u127 Z3251 127)⟩,⟨⟨(R u24 Z356 24),(R Z4661 u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5840 u120 120),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R Z2503 u110 110),(R (R Z7031 u70 70) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3503⟩,⟨⟨(R u79 Z660 79),Z4836,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1539 90),Z6160,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z7356 u98 98),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5187 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2029 u101 101),(R Z6587 u110 110),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u127 Z3062 127),(R Z7758 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1176 u88 88),Z5460,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u76 Z2272 76),(R Z6836 u68 68),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z450 65),(R Z4700 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,Z5865,Z1399,Z1399⟩,⟨(R u113 Z2536 113),(R (R Z7114 u92 92) u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3589⟩,⟨⟨(R u15 Z726 15),(R Z4891 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u24 Z1617 24),Z6250,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 Z2850 127),(R Z7638 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3854⟩,⟨⟨Z950,Z5243,Z950,Z950⟩,⟨Z2122,Z6672,Z2122,Z2122⟩,⟨Z3108,Z7795,Z3108,Z3108⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4496,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1194 24),(R Z5650 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R Z6874 u68 68) u110 110),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3323⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4768,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1478,(R Z6019 u68 68),Z1478,Z1478⟩,⟨Z2594,(R Z7141 u110 110),Z2594,Z2594⟩,Z3642⟩,⟨⟨(R u79 Z748 79),Z5081,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z6455 u92 92) u98 98),Z1765,Z1765⟩,⟨(R u113 Z2956 113),(R Z7677 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩,⟨⟨(R u24 Z983 24),(R Z5300 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2149,(R (R Z6726 u68 68) u70 70),Z2149,Z2149⟩,(R u127 Z3153 127),(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4550,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1267 90),(R Z5744 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6935 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3452⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4791,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1514,(R Z6067 u70 70),Z1514,Z1514⟩,⟨(R u36 Z2667 36),(R (R Z7234 u92 92) u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3701⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5145 u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1833 36),(R (R Z6539 u98 98) u101 101),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u90 Z3006 90),(R Z7709 u101 101),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4020⟩,⟨⟨Z1051,Z5325,Z1051,Z1051⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6755 u68 68),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R u118 Z3218 118),(R Z4302 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4358 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1088 24),(R Z5400 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2243,(R (R Z6820 u68 68) u92 92),Z2243,Z2243⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z408 1),Z4668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5846,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u49 Z2518 49),(R Z7056 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3525⟩,⟨⟨Z690,Z4852,Z690,Z690⟩,⟨(R u90 Z1544 90),Z6191,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z7422,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3762⟩,⟨⟨Z887,Z5195,Z887,Z887⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6598,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3085,(R (R Z7763 u98 98) u110 110),Z3085,Z3085⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,(R Z5491 u120 120),Z1181,Z1181⟩,⟨Z2280,(R (R Z6843 u68 68) u98 98),Z2280,Z2280⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4716,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1416 u26 26),(R Z5959 u68 68),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2540 113),Z7119,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3604⟩,⟨⟨(R u15 Z731 15),(R Z4902 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6284,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7646 u92 92) u98 98),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3861⟩,⟨⟨Z964,Z5257,Z964,Z964⟩,⟨Z2134,(R Z6691 u110 110),Z2134,Z2134⟩,⟨Z3118,(R Z7837 u110 110),Z3118,Z3118⟩,Z4196⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4508,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1198 24),Z5681,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2351,(R (R Z6880 u68 68) u110 110),Z2351,Z2351⟩,Z3372⟩,⟨⟨(R u15 Z524 15),Z4773,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1494,(R Z6031 u70 70),Z1494,Z1494⟩,⟨(R u113 Z2623 113),Z7162,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3656⟩,⟨⟨(R u79 Z752 79),(R Z5085 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R Z6484 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2976,(R (R Z7682 u92 92) u110 110),Z2976,Z2976⟩,Z3885⟩,⟨⟨(R u24 Z987 24),(R Z5307 u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2153,(R (R Z6736 u68 68) u92 92),Z2153,Z2153⟩,(R u127 Z3164 127),Z4256⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4626,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R Z5750 u120 120),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6977 u70 70) u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3460⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4796 u120 120),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R Z1526 u26 26),(R (R Z6087 u70 70) u110 110),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2695 u120 120),Z7245,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3718⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5168,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1892 u38 38),(R Z6551 u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3018,Z7726,Z3018,Z3018⟩,Z4036⟩,⟨⟨Z1064,Z5352,Z1064,Z1064⟩,⟨Z2204,(R (R Z6767 u68 68) u92 92),Z2204,Z2204⟩,(R u63 Z3233 63),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 Z1111 118),(R Z5412 u120 120),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2248,(R (R (R Z6825 u68 68) u92 92) u110 110),Z2248,Z2248⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),Z4680,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z5850 u120 120),Z1364,Z1364⟩,⟨(R u113 Z2527 113),Z7071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3555⟩,⟨⟨Z695,(R Z4856 u120 120),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6198,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2814 63),Z7439,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩,⟨⟨(R u90 Z904 90),Z5202,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2104,(R (R Z6615 u101 101) u110 110),Z2104,Z2104⟩,⟨Z3092,Z7782,Z3092,Z3092⟩,Z4168⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z4468,(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨(R u24 Z1186 24),(R Z5506 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2289 u100 100),(R Z6851 u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4728 u120 120),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1453,(R (R Z5990 u68 68) u98 98),Z1453,Z1453⟩,⟨(R u49 Z2549 49),Z7125,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3618⟩,⟨⟨(R u15 Z739 15),Z5069,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1659,(R Z6311 u98 98),Z1659,Z1659⟩,⟨(R u49 Z2932 49),(R (R Z7651 u92 92) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨Z969,Z5263,Z969,Z969⟩,⟨Z2141,Z6708,Z2141,Z2141⟩,⟨(R Z3122 u92 92),(R Z7845 u110 110),(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4528,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1202 24),Z5704,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2358,(R Z6898 u70 70),Z2358,Z2358⟩,Z3378⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4780,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,(R Z6043 u70 70),Z1499,Z1499⟩,⟨(R u113 Z2634 113),Z7171,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3666⟩,⟨⟨(R u79 Z757 79),(R Z5099 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z6503 u101 101),Z1817,Z1817⟩,⟨(R Z2990 u26 26),(R Z7692 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3988⟩,⟨⟨Z1000,Z5314,Z1000,Z1000⟩,⟨Z2162,(R Z6743 u68 68),Z2162,Z2162⟩,Z3196,Z4272⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4636,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1321 90),(R Z5820 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2454,(R Z6989 u70 70),Z2454,Z2454⟩,Z3488⟩,⟨⟨(R u15 Z634 15),Z4802,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1531 90),Z6106,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7264,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3724⟩,⟨⟨(R u79 Z793 79),(R Z5175 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R Z6558 u98 98),Z1897,Z1897⟩,⟨(R u63 Z3037 63),(R Z7736 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4046⟩,⟨⟨Z1071,Z5365,Z1071,Z1071⟩,⟨Z2212,(R (R Z6781 u68 68) u92 92),Z2212,Z2212⟩,(R u63 Z3238 63),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4340,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1077 24),(R Z5370 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2224,(R (R Z6806 u68 68) u92 92),Z2224,Z2224⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z344 79),Z4652,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1332 90),Z5834,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2479 u40 40),(R Z7006 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3496⟩,⟨⟨(R u79 Z657 79),Z4812,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,Z6151,Z1536,Z1536⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7333 u92 92) u98 98),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3745⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5183,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z6568 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),(R Z7754 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4438,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,Z5443,Z1141,Z1141⟩,⟨(R u36 Z2259 36),(R Z6833 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z446 65),Z4694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u92 92),(R Z5860 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2532 113),(R (R Z7110 u92 92) u101 101),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4885,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6234,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7485 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩,⟨⟨Z941,Z5207,Z941,Z941⟩,⟨Z2110,(R Z6659 u110 110),Z2110,Z2110⟩,⟨Z3099,Z7790,Z3099,Z3099⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1191 24),(R Z5635 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2319,(R Z6869 u68 68),Z2319,Z2319⟩,Z3317⟩,⟨⟨(R u76 Z498 76),Z4757,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1470,(R (R Z6015 u68 68) u110 110),Z1470,Z1470⟩,⟨(R u113 Z2571 113),(R Z7134 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3637⟩,⟨⟨(R u79 Z745 79),Z5076,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2952 113),(R (R Z7662 u92 92) u101 101),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3876⟩,⟨⟨(R u24 Z977 24),(R Z5289 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2146,(R (R Z6720 u68 68) u70 70),Z2146,Z2146⟩,(R u63 Z3140 63),Z4240⟩⟩,⟨⟨⟨Z258,(R Z4542 u120 120),Z258,Z258⟩,⟨(R u90 Z1262 90),(R Z5735 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2369 u38 38),(R (R Z6907 u70 70) u98 98),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3418⟩,⟨⟨(R u79 Z557 79),Z4786,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,(R (R Z6062 u70 70) u98 98),Z1508,Z1508⟩,⟨(R u36 Z2664 36),(R Z7227 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3684⟩,⟨⟨(R u15 Z766 15),Z5141,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1827 36),(R Z6534 u98 98),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z3002,(R Z7701 u110 110),Z3002,Z3002⟩,Z4006⟩,⟨⟨Z1023,Z5321,Z1023,Z1023⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z6752 u68 68) u92 92),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,(R u118 Z3208 118),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4350,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z5394 u120 120),Z1082,Z1082⟩,⟨Z2240,(R Z6813 u68 68),Z2240,Z2240⟩,(R u127 Z3253 127)⟩,⟨⟨(R u24 Z365 24),(R Z4662 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5843,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u49 Z2510 49),(R Z7041 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3505⟩,⟨⟨Z671,Z4838,Z671,Z671⟩,⟨Z1541,Z6166,Z1541,Z1541⟩,⟨(R u118 (R u102 Z2789 102) 118),Z7365,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5189,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6588 u110 110),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3063 127),(R (R Z7759 u98 98) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4448,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1177 u88 88),(R Z5461 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2274,(R Z6838 u68 68),Z2274,Z2274⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z452 65),Z4704,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R Z5867 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2537 113),(R Z7115 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3591⟩,⟨⟨(R u15 Z727 15),Z4894,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u24 Z1623 24),(R Z6254 u98 98),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u127 Z2852 127),(R Z7640 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3858⟩,⟨⟨Z952,(R Z5244 u120 120),Z952,Z952⟩,⟨Z2130,(R Z6675 u110 110),Z2130,Z2130⟩,⟨Z3109,(R Z7816 u101 101),Z3109,Z3109⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4500,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1195 24),Z5659,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2344 u110 110),(R Z6875 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3324⟩,⟨⟨(R u90 Z502 90),Z4769,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1481,(R Z6020 u68 68),Z1481,Z1481⟩,⟨(R u49 Z2610 49),Z7144,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩,⟨⟨(R u79 Z749 79),Z5082,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1770 36),(R (R Z6463 u92 92) u101 101),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2958 113),(R (R Z7678 u92 92) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩,⟨⟨Z984,Z5301,Z984,Z984⟩,⟨Z2150,(R (R (R Z6727 u68 68) u70 70) u110 110),Z2150,Z2150⟩,(R u127 Z3154 127),Z4248⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4552,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1268 90),(R Z5747 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6936 u70 70) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3454⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4792,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1515,(R (R Z6071 u70 70) u101 101),Z1515,Z1515⟩,⟨Z2682,(R Z7235 u92 92),Z2682,Z2682⟩,Z3703⟩,⟨⟨(R u79 Z786 79),Z5146,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1834 36),(R (R Z6540 u98 98) u101 101),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u90 Z3007 90),Z7720,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4024⟩,⟨⟨Z1052,Z5326,Z1052,Z1052⟩,⟨Z2189,(R Z6759 u68 68),Z2189,Z2189⟩,(R u118 Z3221 118),(R Z4304 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4360 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1090 24),Z5401,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u36 Z2244 36),(R (R (R Z6821 u68 68) u92 92) u101 101),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z414 1),Z4672,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5847 u120 120),Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z7058 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩,⟨⟨Z691,Z4853,Z691,Z691⟩,⟨(R u90 Z1545 90),(R Z6194 u98 98),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z7424 u92 92) u98 98),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3763⟩,⟨⟨(R Z888 u26 26),Z5196,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6599,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z3086,(R (R Z7765 u98 98) u110 110),Z3086,Z3086⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4458 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1183 24),Z5499,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u76 Z2281 76),(R (R (R Z6844 u68 68) u98 98) u110 110),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4720,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5962 u68 68),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2543 49),(R Z7120 u101 101),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613⟩,⟨⟨(R u15 Z732 15),Z5057,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1655 u92 92),Z6290,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2912,(R (R Z7647 u92 92) u98 98),Z2912,Z2912⟩,Z3862⟩,⟨⟨Z965,Z5260,Z965,Z965⟩,⟨Z2136,(R Z6692 u110 110),Z2136,Z2136⟩,⟨(R Z3119 u92 92),(R Z7839 u110 110),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4204⟩⟩,⟨⟨⟨Z194,Z4510,Z194,Z194⟩,⟨(R u24 Z1199 24),Z5683,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2352,(R Z6882 u68 68),Z2352,Z2352⟩,Z3373⟩,⟨⟨(R u15 Z529 15),Z4777,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1495,(R Z6035 u70 70),Z1495,Z1495⟩,⟨(R u113 Z2624 113),Z7166,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3661⟩,⟨⟨(R u79 Z753 79),Z5086,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R Z6494 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2977,(R (R Z7684 u92 92) u110 110),Z2977,Z2977⟩,Z3886⟩,⟨⟨(R u24 Z988 24),Z5308,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2154,(R Z6737 u68 68),Z2154,Z2154⟩,(R u127 Z3165 127),Z4264⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R Z5751 u120 120),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6979 u70 70) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3463⟩,⟨⟨Z618,Z4797,Z618,Z618⟩,⟨(R u90 Z1527 90),(R Z6091 u70 70),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z7248 u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3719⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5172,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1893 u38 38),(R (R Z6553 u98 98) u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3019 63),(R Z7727 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4038 u120 120)⟩,⟨⟨Z1065,Z5359,Z1065,Z1065⟩,⟨Z2205,(R Z6768 u68 68),Z2205,Z2205⟩,(R u63 Z3234 63),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1120 118),Z5413,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u36 Z2250 36),(R (R Z6826 u68 68) u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z434 65),(R Z4682 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5851 u120 120),Z1366,Z1366⟩,⟨(R u113 Z2528 113),Z7081,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3559⟩,⟨⟨Z696,Z4857,Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6203 u101 101),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2815 63),Z7441,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3826⟩,⟨⟨(R u90 Z905 90),Z5203,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2105,(R Z6619 u101 101),Z2105,Z2105⟩,⟨Z3094,(R Z7783 u110 110),Z3094,Z3094⟩,Z4169⟩⟩,⟨⟨⟨Z88,Z4472,Z88,Z88⟩,⟨(R u24 Z1187 24),(R Z5507 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2295,(R (R Z6852 u68 68) u110 110),Z2295,Z2295⟩,(R u127 Z3296 127)⟩,⟨⟨(R u76 Z489 76),Z4732,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1454,(R (R Z5991 u68 68) u98 98),Z1454,Z1454⟩,⟨(R u49 Z2550 49),Z7127,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3619⟩,⟨⟨(R u15 Z741 15),(R Z5070 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6319 u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2940 113),(R Z7654 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩,⟨⟨Z970,Z5264,Z970,Z970⟩,⟨Z2142,(R (R Z6713 u68 68) u70 70),Z2142,Z2142⟩,⟨(R Z3123 u92 92),Z7847,(R Z3123 u92 92),(R Z3123 u92 92)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4530,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),(R Z5729 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2360,(R Z6900 u70 70),Z2360,Z2360⟩,Z3380⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4781 u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,(R Z6051 u70 70),Z1500,Z1500⟩,⟨(R u113 Z2635 113),(R Z7176 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3668⟩,⟨⟨Z758,Z5133,Z758,Z758⟩,⟨(R u36 Z1820 36),Z6512,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2992,(R (R Z7693 u98 98) u110 110),Z2992,Z2992⟩,Z3990⟩,⟨⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z5315,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2165,(R (R Z6744 u68 68) u110 110),Z2165,Z2165⟩,(R Z3198 u54 54),Z4284⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4640 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1322 90),Z5823,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2475 u40 40),(R (R Z6992 u70 70) u98 98),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),Z4806,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),(R Z6131 u98 98),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2700,Z7280,Z2700,Z2700⟩,Z3733⟩,⟨⟨(R u79 Z794 79),Z5176,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R Z6559 u98 98),Z1977,Z1977⟩,⟨(R u127 Z3045 127),(R (R Z7737 u98 98) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4048⟩,⟨⟨Z1072,Z5366,Z1072,Z1072⟩,⟨Z2214,(R Z6782 u68 68),Z2214,Z2214⟩,(R u63 Z3239 63),Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4342,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1078 24),Z5371,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2236,(R Z6807 u68 68),Z2236,Z2236⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z346 79),Z4656,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1333 90),Z5838,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u104 Z2497 104),(R (R Z7027 u70 70) u110 110),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3500⟩,⟨⟨(R u79 Z658 79),Z4827,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1537 90),(R Z6155 u110 110),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2739 113),(R Z7338 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5184 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2009 104),(R Z6571 u101 101),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3057 127),(R (R Z7755 u98 98) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4440,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z5451 u120 120),Z1167,Z1167⟩,⟨Z2269,(R Z6834 u68 68),Z2269,Z2269⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z447 65),Z4696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u92 92),(R Z5863 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2534 113),(R Z7112 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3579⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4886 u120 120),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6242,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2847 127),Z7600,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩,⟨⟨Z948,Z5211,Z948,Z948⟩,⟨Z2112,Z6664,Z2112,Z2112⟩,⟨Z3100,(R Z7791 u110 110),Z3100,Z3100⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4492,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1192 24),(R Z5640 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2340,(R (R Z6870 u68 68) u110 110),Z2340,Z2340⟩,Z3318⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4761,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1471,(R (R Z6016 u68 68) u110 110),Z1471,Z1471⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7136 u98 98),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3639⟩,⟨⟨(R u79 Z746 79),Z5077,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6451 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2953 113),(R (R Z7674 u92 92) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3878⟩,⟨⟨(R u24 Z981 24),(R Z5295 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2147,(R (R (R Z6721 u68 68) u70 70) u98 98),Z2147,Z2147⟩,(R u127 Z3151 127),(R Z4242 u120 120)⟩⟩,⟨⟨⟨Z261,(R Z4544 u120 120),Z261,Z261⟩,⟨(R u90 Z1264 90),Z5739,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2370 u38 38),(R Z6914 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3420⟩,⟨⟨(R u76 Z595 76),Z4787,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1509,(R (R Z6063 u70 70) u98 98),Z1509,Z1509⟩,⟨Z2665,(R Z7232 u92 92),Z2665,Z2665⟩,Z3686⟩,⟨⟨(R u15 Z767 15),Z5143,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1828 36),(R Z6535 u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u90 Z3004 90),Z7702,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4008⟩,⟨⟨Z1025,Z5323,Z1025,Z1025⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z6753 u68 68),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,(R u118 Z3212 118),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4354,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1084,Z5398,Z1084,Z1084⟩,⟨Z2241,(R (R Z6818 u68 68) u92 92),Z2241,Z2241⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z375 u40 40),(R Z4663 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5844 u120 120),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u49 Z2511 49),Z7042,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3517⟩,⟨⟨Z688,(R Z4846 u120 120),Z688,Z688⟩,⟨Z1542,Z6168,Z1542,Z1542⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7413 u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3760⟩,⟨⟨Z864,(R Z5191 u120 120),Z864,Z864⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6590,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3068,(R Z7760 u98 98),Z3068,Z3068⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1179 u88 88),Z5462,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u76 Z2275 76),(R (R Z6839 u68 68) u98 98),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u63 Z3271 63)⟩,⟨⟨Z459,Z4708,Z459,Z459⟩,⟨Z1403,(R Z5870 u120 120),Z1403,Z1403⟩,⟨(R u113 Z2538 113),(R Z7117 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3595⟩,⟨⟨(R u15 Z728 15),(R Z4898 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u24 Z1624 24),Z6270,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2855 u120 120),(R Z7642 u92 92),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3859⟩,⟨⟨Z960,Z5247,Z960,Z960⟩,⟨Z2131,Z6680,Z2131,Z2131⟩,⟨Z3111,Z7834,Z3111,Z3111⟩,Z4192⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4502 u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1196 24),(R Z5660 u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6877 u68 68),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3326⟩,⟨⟨(R u90 Z504 90),Z4771,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1490,(R Z6026 u68 68),Z1490,Z1490⟩,⟨(R u113 Z2621 113),Z7158,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3649⟩,⟨⟨(R u79 Z750 79),Z5083,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z6474 u92 92),Z1791,Z1791⟩,⟨Z2961,(R Z7679 u92 92),Z2961,Z2961⟩,Z3882⟩,⟨⟨Z985,Z5303,Z985,Z985⟩,⟨Z2151,(R (R Z6728 u68 68) u70 70),Z2151,Z2151⟩,(R u127 Z3162 127),Z4252⟩⟩,⟨⟨⟨Z300,Z4622,Z300,Z300⟩,⟨(R u90 Z1271 90),Z5748,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6943 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4793,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1516,(R Z6079 u70 70),Z1516,Z1516⟩,⟨Z2688,(R Z7237 u92 92),Z2688,Z2688⟩,Z3710⟩,⟨⟨(R u79 Z787 79),Z5166,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1838 36),(R Z6547 u98 98),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u90 Z3010 90),Z7722,(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4026⟩,⟨⟨Z1053,Z5341,Z1053,Z1053⟩,⟨Z2193,(R Z6761 u68 68),Z2193,Z2193⟩,(R Z3226 u110 110),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,(R Z5405 u120 120),Z1093,Z1093⟩,⟨Z2245,(R (R Z6823 u68 68) u92 92),Z2245,Z2245⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z415 1),Z4674,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,Z5848,Z1343,Z1343⟩,⟨(R u113 Z2525 113),Z7062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3547⟩,⟨⟨Z692,Z4854,Z692,Z692⟩,⟨Z1550,(R Z6195 u98 98),Z1550,Z1550⟩,⟨(R (R u118 Z2801 118) u120 120),(R Z7429 u92 92),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,Z3764⟩,⟨⟨(R Z889 u26 26),Z5197,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2083,(R Z6607 u101 101),Z2083,Z2083⟩,⟨Z3087,(R Z7767 u98 98),Z3087,Z3087⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4460 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1184 24),(R Z5503 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u76 Z2284 76),(R (R Z6845 u68 68) u98 98),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z484 u26 26),(R Z4724 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,(R Z5966 u68 68),Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z7123,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3614⟩,⟨⟨(R u15 Z734 15),Z5061,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),Z6306,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2920 49),(R (R (R Z7648 u92 92) u98 98) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩,⟨⟨Z966,Z5261,Z966,Z966⟩,⟨Z2139,(R Z6699 u110 110),Z2139,Z2139⟩,⟨(R Z3120 u92 92),Z7841,(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4512,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1200 24),(R Z5690 u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2354,(R (R Z6889 u70 70) u92 92),Z2354,Z2354⟩,Z3375⟩,⟨⟨(R u15 Z531 15),Z4778,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R Z6038 u70 70),Z1496,Z1496⟩,⟨(R u113 Z2632 113),(R Z7167 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3663⟩,⟨⟨(R u79 Z754 79),Z5087,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R Z6495 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2987 u26 26),(R Z7688 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3984⟩,⟨⟨(R u24 Z989 24),(R Z5310 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2155,(R (R Z6738 u68 68) u98 98),Z2155,Z2155⟩,(R u127 Z3166 127),Z4268⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4630,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1319 90),Z5817,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6982 u70 70) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨(R u15 Z621 15),Z4798,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1528,(R Z6092 u70 70),Z1528,Z1528⟩,⟨(R Z2697 u100 100),(R Z7252 u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3721⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5173,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1894 u38 38),(R (R Z6555 u98 98) u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),Z7731,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4040 u120 120)⟩,⟨⟨Z1069,(R Z5360 u120 120),Z1069,Z1069⟩,⟨Z2209,(R Z6774 u68 68),Z2209,Z2209⟩,(R u63 Z3235 63),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z5415 u120 120),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u36 Z2253 36),(R (R Z6828 u68 68) u92 92),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z437 65),(R Z4684 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z5853,Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R Z7107 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3560⟩,⟨⟨Z697,Z4858,Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6211,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2820 63),(R Z7444 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3828⟩,⟨⟨Z913,Z5204,Z913,Z913⟩,⟨Z2107,(R Z6620 u101 101),Z2107,Z2107⟩,⟨Z3095,Z7784,Z3095,Z3095⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4482,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1188 24),Z5604,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2300,(R Z6853 u68 68),Z2300,Z2300⟩,(R u127 Z3297 127)⟩,⟨⟨(R u90 Z491 90),Z4751,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1456,(R Z5994 u68 68),Z1456,Z1456⟩,⟨(R u49 Z2551 49),(R Z7131 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩,⟨⟨(R u79 Z742 79),Z5072,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6335 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2943 113),(R Z7655 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩,⟨⟨(R u24 Z971 24),(R Z5265 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2143,(R (R Z6714 u68 68) u70 70),Z2143,Z2143⟩,⟨Z3124,(R Z7850 u110 110),Z3124,Z3124⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4532,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z5732,Z1235,Z1235⟩,⟨Z2361,(R Z6902 u70 70),Z2361,Z2361⟩,Z3397⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4782,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1502,(R (R Z6055 u70 70) u92 92),Z1502,Z1502⟩,⟨(R u113 Z2636 113),Z7183,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3670⟩,⟨⟨(R u15 Z760 15),Z5134,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1821 36),Z6516,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2994,(R Z7694 u98 98),Z2994,Z2994⟩,Z3992⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z5316,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2166,(R Z6745 u68 68),Z2166,Z2166⟩,Z3200,Z4288⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4644,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1323 90),Z5824,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2476 u40 40),(R (R Z6996 u70 70) u98 98),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3491⟩,⟨⟨(R u79 Z647 79),Z4809,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),(R Z6132 u98 98),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2719 49),Z7284,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5177,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R Z6560 u98 98),Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R Z7738 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4124⟩,⟨⟨Z1074,Z5367,Z1074,Z1074⟩,⟨Z2217,(R (R Z6783 u68 68) u98 98),Z2217,Z2217⟩,(R u63 Z3241 63),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4344,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1079 24),Z5372,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2237,(R (R Z6808 u68 68) u98 98),Z2237,Z2237⟩,(R u127 Z3250 127)⟩,⟨⟨Z353,Z4660,Z353,Z353⟩,⟨(R u90 Z1334 90),Z5839,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u104 Z2498 104),(R Z7028 u70 70),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3501⟩,⟨⟨(R u79 Z659 79),(R Z4835 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1538 90),Z6159,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2744 113),(R Z7340 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5186,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2010 104),(R Z6586 u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3061 127),(R Z7756 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4442,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,Z5457,Z1168,Z1168⟩,⟨Z2271,(R (R Z6835 u68 68) u110 110),Z2271,Z2271⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z449 65),(R Z4698 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5864,Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z7113 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3585⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4890,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1606,(R Z6246 u92 92),Z1606,Z1606⟩,⟨(R u127 Z2849 127),(R Z7629 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩,⟨⟨Z949,(R Z5219 u120 120),Z949,Z949⟩,⟨Z2121,Z6671,Z2121,Z2121⟩,⟨Z3105,(R Z7793 u110 110),Z3105,Z3105⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4494,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1193 24),Z5648,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6873 u68 68),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3320⟩,⟨⟨(R u76 Z500 76),(R Z4765 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1473,(R Z6018 u68 68),Z1473,Z1473⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7140,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3641⟩,⟨⟨(R u79 Z747 79),Z5080,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),(R (R Z6454 u92 92) u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7675 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩,⟨⟨(R u24 Z982 24),Z5299,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2148,(R (R Z6722 u68 68) u70 70),Z2148,Z2148⟩,(R u127 Z3152 127),(R Z4243 u120 120)⟩⟩,⟨⟨⟨Z268,Z4548,Z268,Z268⟩,⟨(R u90 Z1265 90),(R Z5740 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2374 u38 38),(R Z6916 u70 70),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3451⟩,⟨⟨(R u76 Z604 76),Z4788,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1510,(R (R Z6064 u70 70) u98 98),Z1510,Z1510⟩,⟨(R u36 Z2666 36),(R Z7233 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3697⟩,⟨⟨(R u15 Z768 15),Z5144,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1832 36),(R (R Z6538 u98 98) u101 101),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z3005,Z7704,Z3005,Z3005⟩,Z4018⟩,⟨⟨Z1046,(R Z5324 u120 120),Z1046,Z1046⟩,⟨(R Z2186 u98 98),(R (R Z6754 u68 68) u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u118 Z3214 118),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4356,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1087 24),Z5399,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2242,(R (R (R Z6819 u68 68) u92 92) u98 98),Z2242,Z2242⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R Z4664 u120 120),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R u90 Z1339 90),Z5845,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2514 49),Z7052,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3524⟩,⟨⟨Z689,Z4851,Z689,Z689⟩,⟨(R u90 Z1543 90),Z6170,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u118 Z2797 118),Z7417,(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3761⟩,⟨⟨(R Z885 u26 26),Z5193,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z2065 104),Z6592,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3071,(R Z7762 u98 98),Z3071,Z3071⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1180 u88 88),Z5463,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u76 Z2278 76),(R (R Z6842 u68 68) u98 98),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z481 u12 12),(R Z4712 u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1412,(R (R Z5955 u68 68) u70 70),Z1412,Z1412⟩,⟨(R u113 Z2539 113),(R Z7118 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3596⟩,⟨⟨(R u15 Z730 15),(R Z4901 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,(R Z6278 u110 110),Z1629,Z1629⟩,⟨(R u24 Z2866 24),(R (R Z7643 u92 92) u98 98),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3860⟩,⟨⟨Z961,(R Z5255 u120 120),Z961,Z961⟩,⟨Z2133,Z6687,Z2133,Z2133⟩,⟨Z3114,Z7836,Z3114,Z3114⟩,Z4194⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4504 u120 120),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u24 Z1197 24),Z5661,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2349,(R (R Z6878 u68 68) u110 110),Z2349,Z2349⟩,Z3352⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨Z1491,(R Z6027 u68 68),Z1491,Z1491⟩,⟨(R u113 Z2622 113),(R Z7159 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3651⟩,⟨⟨(R u79 Z751 79),Z5084,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z6476 u92 92),Z1808,Z1808⟩,⟨Z2965,(R Z7681 u92 92),Z2965,Z2965⟩,Z3883⟩,⟨⟨Z986,(R Z5304 u120 120),Z986,Z986⟩,⟨Z2152,(R Z6732 u68 68),Z2152,Z2152⟩,(R u127 Z3163 127),Z4254⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4624,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,Z5749,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6971 u70 70) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4795,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1520,(R Z6083 u70 70),Z1520,Z1520⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7238 u98 98),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3716⟩,⟨⟨(R u79 Z788 79),Z5167,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z6548 u98 98),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z3012,Z7724,Z3012,Z3012⟩,Z4028⟩,⟨⟨Z1063,(R Z5349 u120 120),Z1063,Z1063⟩,⟨Z2203,(R Z6763 u68 68),Z2203,Z2203⟩,(R u63 Z3232 63),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u118 Z1109 118),(R Z5409 u120 120),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u36 Z2247 36),(R (R Z6824 u68 68) u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z423 1),Z4676,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1357,Z5849,Z1357,Z1357⟩,⟨(R u113 Z2526 113),Z7067,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3553⟩,⟨⟨Z694,Z4855,Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6196 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2806,(R Z7434 u98 98),Z2806,Z2806⟩,Z3774⟩,⟨⟨(R u90 Z901 90),Z5200,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2084,(R Z6611 u101 101),Z2084,Z2084⟩,⟨Z3091,(R (R Z7772 u101 101) u110 110),Z3091,Z3091⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1185 24),Z5505,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u76 Z2287 76),(R (R Z6847 u68 68) u98 98),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4726 u120 120),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1452,(R Z5987 u68 68),Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R Z7124 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3616⟩,⟨⟨(R u15 Z735 15),Z5062,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6310 u98 98),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2921 49),(R (R Z7649 u92 92) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩,⟨⟨Z967,Z5262,Z967,Z967⟩,⟨Z2140,Z6707,Z2140,Z2140⟩,⟨(R Z3121 u92 92),(R Z7843 u110 110),(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4524,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1201 24),Z5694,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2355,(R Z6890 u70 70),Z2355,Z2355⟩,Z3376⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4779,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1497,(R Z6039 u70 70),Z1497,Z1497⟩,⟨(R u113 Z2633 113),(R Z7169 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3665⟩,⟨⟨(R u79 Z755 79),Z5091,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R Z6496 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2989 u26 26),(R Z7691 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3986⟩,⟨⟨Z990,(R Z5311 u120 120),Z990,Z990⟩,⟨Z2156,(R Z6742 u68 68),Z2156,Z2156⟩,Z3177,Z4270⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4632,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1320 90),Z5819,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6987 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3467⟩,⟨⟨(R u15 Z622 15),Z4801,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R Z6099 u70 70),Z1530,Z1530⟩,⟨(R (R Z2698 u100 100) u120 120),Z7260,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3722⟩,⟨⟨(R u79 Z792 79),Z5174,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R (R Z6556 u98 98) u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),(R Z7735 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4044⟩,⟨⟨Z1070,Z5361,Z1070,Z1070⟩,⟨Z2210,(R Z6776 u68 68),Z2210,Z2210⟩,(R u63 Z3237 63),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5416 u120 120),Z1129,Z1129⟩,⟨Z2254,(R (R Z6829 u68 68) u98 98),Z2254,Z2254⟩,Z3264⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1388 u92 92),(R Z5857 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2530 113),(R (R Z7108 u92 92) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3561⟩,⟨⟨(R Z718 u70 70),(R Z4880 u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6219 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2823 63),(R Z7450 u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3829⟩,⟨⟨Z917,(R Z5205 u120 120),Z917,Z917⟩,⟨Z2108,(R Z6627 u101 101),Z2108,Z2108⟩,⟨Z3096,(R Z7787 u110 110),Z3096,Z3096⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4484,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1189 24),(R Z5605 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2312,(R Z6855 u68 68),Z2312,Z2312⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z496 76),Z4752,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1468,(R (R Z5999 u68 68) u101 101),Z1468,Z1468⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7132 u98 98),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3632⟩,⟨⟨(R u79 Z743 79),Z5073,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6410 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7657 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨(R u24 Z975 24),Z5266,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2144,(R (R Z6716 u68 68) u70 70),Z2144,Z2144⟩,(R u63 Z3127 63),Z4232⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z4536,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨(R Z1259 u26 26),Z5733,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,(R (R Z6905 u70 70) u92 92),Z2364,Z2364⟩,Z3412⟩,⟨⟨(R u79 Z550 79),Z4783,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z6058 u70 70),Z1503,Z1503⟩,⟨Z2647,Z7185,Z2647,Z2647⟩,Z3680⟩,⟨⟨(R u15 Z761 15),(R Z5135 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1822 36),(R Z6519 u110 110),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u90 Z2995 90),(R Z7696 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3998⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z5319,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2172,(R Z6747 u68 68),Z2172,Z2172⟩,(R Z3201 u54 54),Z4290⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4648,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1324 90),Z5827,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2477,(R (R (R Z6997 u70 70) u98 98) u110 110),Z2477,Z2477⟩,Z3493⟩,⟨⟨(R u79 Z648 79),(R Z4810 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1534,(R Z6139 u101 101),Z1534,Z1534⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7286,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5178,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R Z6566 u98 98),Z1990,Z1990⟩,⟨(R u127 Z3050 127),(R Z7740 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4128⟩,⟨⟨Z1075,Z5368,Z1075,Z1075⟩,⟨Z2218,(R Z6784 u68 68),Z2218,Z2218⟩,(R u63 Z3244 63),Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21154 ok21154)
