import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056891) (lf 57349) (lf 57349)) (node (lf 88521223348365) (lf 927853684363739212) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094074909) (lf 1062954524816015372) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 7305739392490930634764) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3522841) (lf 110511187370119) (lf 110511187370119)) (node (lf 10847144912192639614982) (lf 8855355973274968883224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 909832140035276850) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 9002857866071852417044) (lf 15638241481) (lf 15638241481))) (node (node (lf 1224988445433233416) (lf 3539273) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1974417) (lf 9298239976024551850036) (lf 1974417) (lf 1974417)) (node (lf 12322848423038629232654) (lf 15571083368) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723048) (lf 16375513124) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5838921751) (lf 3449251) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 8043708269816829296716) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 8560136001704948105224) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 134152364916786) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 2056383) (lf 1597579) (lf 1597579)) (node (lf 221199) (lf 8264952072126085890064) (lf 221199) (lf 221199)) (node (lf 516143) (lf 1044916484390510612) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3162407) (lf 11476770955) (lf 11476770955)) (node (lf 1908921) (lf 123155772080156) (lf 1908921) (lf 1908921)) (node (lf 58829979623499) (lf 1062954527768805432) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250187) (lf 1062940778772611108) (lf 16846250187) (lf 16846250187))) (node (node (lf 1319057) (lf 3539279) (lf 1319057) (lf 1319057)) (node (lf 133603213615283) (lf 112162668904506) (lf 133603213615283) (lf 133603213615283)) (node (lf 16175079631) (lf 6936606350433440595976) (lf 16175079631) (lf 16175079631)) (node (lf 8255332403) (lf 108862791794726) (lf 8255332403) (lf 8255332403))) (node (node (lf 31338296188937) (lf 3473791) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361651826838) (lf 8265123242996786741326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569883) (lf 666609713080860684) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 111063023042616) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10000343173) (lf 17249018097) (lf 10000343173) (lf 10000343173)) (node (lf 1564815) (lf 8043699229632225706000) (lf 1564815) (lf 1564815)) (node (lf 11953940559313576148996) (lf 115461539381284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 801722100888141844) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 3522863) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 9297969756748374245422) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 945863686705791044) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 11945787428) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069697294480) (lf 765686706262540296) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936101522781798452) (lf 7231970447087142141994) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 828750302635278472) (lf 1008895937198424092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 909832137216704520) (lf 12416622745) (lf 12416622745)) (node (lf 1843357) (lf 891789696731217932) (lf 1843357) (lf 1843357)) (node (lf 16980598971) (lf 8560181066288524214332) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208417415) (lf 3293449) (lf 11208417415) (lf 11208417415)) (node (lf 1335331) (lf 100065759117336) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 860290894329774122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 8707628896098669903892) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3154239495) (lf 3506491) (lf 3154239495) (lf 3154239495)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1062958376529264710) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 891820483057057828) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537345173) (lf 3285391) (lf 10537345173) (lf 10537345173)) (node (lf 103915996995733) (lf 138552827412566) (lf 103915996995733) (lf 103915996995733)) (node (lf 2007251) (lf 8707628889501600137224) (lf 2007251) (lf 2007251)) (node (lf 16980549813) (lf 9002839868166017318962) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698373275) (lf 13690830915) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393243) (lf 860280996711710732) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827023) (lf 6936741460621285212172) (lf 1827023) (lf 1827023)) (node (lf 16980599029) (lf 8707908145663846449220) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007735) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813389) (lf 1008926174237950042) (lf 10805813389) (lf 10805813389)) (node (lf 103916399665309) (lf 105013292859412) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876131) (lf 8707691942095406694412) (lf 1876131) (lf 1876131))) (node (node (lf 13490004101) (lf 3490077) (lf 13490004101) (lf 13490004101)) (node (lf 12282290311) (lf 9150666008041444212760) (lf 12282290311) (lf 12282290311)) (node (lf 13490512069) (lf 1044940128856637490) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 9002893894868871446548) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956877) (lf 3260747) (lf 9731956877) (lf 9731956877)) (node (lf 30240126951443) (lf 113261912113206) (lf 30240126951443) (lf 30240126951443)) (node (lf 16040714443) (lf 16376127604) (lf 16040714443) (lf 16040714443)) (node (lf 1974511) (lf 6936741474914936373286) (lf 1974511) (lf 1974511))) (node (node (lf 14429659287) (lf 3219847) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730988573316399126) (lf 9298086866831360507980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951430) (lf 8707745983091911983112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621122665) (lf 103366441533496) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1089541) (lf 1958079) (lf 1089541) (lf 1089541)) (node (lf 1319067) (lf 109960827043856) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 105014769303588) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8707754992490189996044) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3309863) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 882808887433527356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 846770192460890148) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 3277139) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 136351925076026) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16174915785) (lf 76974940848136) (lf 16174915785) (lf 16174915785)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428900450345598984) (lf 10939924496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279136309) (lf 105012756471820) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 6789068428839538032652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 127555697705016) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 13221666949) (lf 3162371) (lf 13221666949) (lf 13221666949)) (node (lf 2214830097) (lf 9298077826646756917264) (lf 2214830097) (lf 2214830097)) (node (lf 15369576645) (lf 127556167467044) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 891794094777729044) (lf 16040927463) (lf 16040927463))) (node (node (lf 702640716170477700) (lf 3309875) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315218469) (lf 112161863598126) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 14966882372) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 846777889042399268) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10182836931263069331474) (lf 3473761) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 33538930286613) (lf 123158993305676) (lf 33538930286613) (lf 33538930286613)) (node (lf 63228026183699) (lf 882780298319003656) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641320629) (lf 107763548586026) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3959660571) (lf 12080930868) (lf 3959660571) (lf 3959660571)) (node (lf 1116994424628740248) (lf 9127583752) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 2072781) (lf 1044912086343516172) (lf 2072781) (lf 2072781)) (node (lf 16846250171) (lf 9002920938456868274236) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122313) (lf 3408145) (lf 1122313) (lf 1122313)) (node (lf 417827) (lf 112160387203096) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 945860936517435434) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 7231925398996240449556) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956871) (lf 3195205) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852366) (lf 123157382692916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679557) (lf 1044946177043005514) (lf 1679557) (lf 1679557)) (node (lf 16040943823) (lf 1062957271447273508) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339626117) (lf 3457393) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859493557) (lf 138553095848026) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443400341) (lf 8707664918298619166728) (lf 16443400341) (lf 16443400341)) (node (lf 8121147479) (lf 8560136024794692288562) (lf 8121147479) (lf 8121147479))) (node (node (lf 85835946946058649289785356) (lf 14362632278) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7010609527555859234970) (lf 860290892316508172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585337444088922144) (lf 8560054939110678544396) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980598973) (lf 129755660517446) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 1335429) (lf 909407) (lf 1335429) (lf 1335429)) (node (lf 12684861589) (lf 6641530507245635469328) (lf 12684861589) (lf 12684861589)) (node (lf 103916332548252) (lf 860285395295158292) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990891) (lf 103363488743436) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3473695) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 8264952078723155656732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 882810542673657912) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 129752305074196) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187983) (lf 3391821) (lf 1187983) (lf 1187983)) (node (lf 92484965266054652776169490) (lf 131953610063926) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 1099005860212703327) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 8707691956389057855526) (lf 1974509) (lf 1974509))) (node (node (lf 14429642887) (lf 3441021) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669463) (lf 9298140910026889052236) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 8560199052099731406856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 7453367412465659838520) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630585349) (lf 8658067569) (lf 4630585349) (lf 4630585349)) (node (lf 1826977) (lf 119856431841296) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 101161445556260) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 127552744914956) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 8265069172313467502620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 12617244732) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 11408850980) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 16174915729) (lf 666607514057605128) (lf 16174915729) (lf 16174915729)) (node (lf 16846315699) (lf 6789203553321033809962) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462601) (lf 981874338628845584) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405189058262908980) (lf 860264503768612872) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1794253) (lf 8559955859918876213260) (lf 1794253) (lf 1794253)) (node (lf 2056315) (lf 9003074058645175894072) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 6509830161) (lf 9298275985030361579536) (lf 6509830161) (lf 6509830161)) (node (lf 8412634141899923931268) (lf 134148203995172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1062930883167944724) (lf 16040911047) (lf 16040911047))) (node (node (lf 918820095354028164) (lf 3506487) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4093943821) (lf 123156980039726) (lf 4093943821) (lf 4093943821)) (node (lf 1495254455082893324) (lf 1098986074036666436) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1957999) (lf 1062950674377408548) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 3162467) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 119860592590926) (lf 64325255864341) (lf 64325255864341)) (node (lf 12470512453668770955282) (lf 1062924286098178056) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028069) (lf 8707755008982864412714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537361555) (lf 12483584058) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 1062954524547579912) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266031079580) (lf 6567788564747913576460) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 68727329366077) (lf 8707908141265799938108) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40133852274697) (lf 3522833) (lf 40133852274697) (lf 40133852274697)) (node (lf 6778429477) (lf 123155503644696) (lf 6778429477) (lf 6778429477)) (node (lf 8486466157489772093634) (lf 1044940128319766570) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 8707664924895688933396) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11745222791) (lf 3162439) (lf 11745222791) (lf 11745222791)) (node (lf 16040452267) (lf 8855337974269622157364) (lf 16040452267) (lf 16040452267)) (node (lf 1679501) (lf 1098989367538212938) (lf 1679501) (lf 1679501)) (node (lf 16040714415) (lf 1062958370958917668) (lf 16040714415) (lf 16040714415))) (node (node (lf 6641530511650192507012) (lf 3178869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675520925874) (lf 136355548954736) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443285653) (lf 7305739390291907379208) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 107764085456946) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020865789331144716) (lf 15033720928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227823600260169882) (lf 909832137485139980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843361) (lf 6936777489418304241676) (lf 1843361) (lf 1843361)) (node (lf 17249050861) (lf 129755928952906) (lf 17249050861) (lf 17249050861))))) (node (node (node (node (lf 1335431) (lf 2105583) (lf 1335431) (lf 1335431)) (node (lf 270359) (lf 9150287701274697891856) (lf 270359) (lf 270359)) (node (lf 138551150149788) (lf 891817739512496148) (lf 138551150149788) (lf 138551150149788)) (node (lf 8929278100447367282850) (lf 7305793435686459179020) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033287691) (lf 3195173) (lf 5033287691) (lf 5033287691)) (node (lf 12416508041) (lf 109961632350236) (lf 12416508041) (lf 12416508041)) (node (lf 1044945627757707400) (lf 12819300408) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 765703198936973348) (lf 15906726091) (lf 15906726091))) (node (node (lf 10805715085) (lf 3408207) (lf 10805715085) (lf 10805715085)) (node (lf 102816619602099) (lf 7896125297933001785398) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893214353) (lf 630578717038575624) (lf 13893214353) (lf 13893214353)) (node (lf 8255348851) (lf 8707709970787567370278) (lf 8255348851) (lf 8255348851))) (node (node (lf 31337759301641) (lf 3359103) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 9150666036628746534988) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002650) (lf 129751499767816) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905775554745) (lf 9002893914660080746552) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483200005) (lf 8657969249) (lf 2483200005) (lf 2483200005)) (node (lf 1826971) (lf 138548129792016) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 107758515421220) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9003056020057410568204) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946296333) (lf 3359023) (lf 1946296333) (lf 1946296333)) (node (lf 129205167022219) (lf 9150593952646429409308) (lf 129205167022219) (lf 129205167022219)) (node (lf 8043708269824413548682) (lf 1098983325056270396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501029) (lf 828760191729549348) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 3391835) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 119860189937736) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069697327304) (lf 7231790284410349322248) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 68727597867061) (lf 6936804527508742930474) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6789122479188201341064) (lf 13087473688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297269) (lf 860285394489851912) (lf 136901614297269) (lf 136901614297269)) (node (lf 14698520733) (lf 801717702841630732) (lf 14698520733) (lf 14698520733)) (node (lf 8255135803) (lf 8560172059089269456956) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 10805780625) (lf 8264843990133075312664) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768226848834) (lf 14966636582) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 8707610881700160389140) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973575) (lf 3359035) (lf 1140973575) (lf 1140973575)) (node (lf 1351112876378849292) (lf 100067638165556) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 15906480331) (lf 13289119814) (lf 15906480331) (lf 15906480331)) (node (lf 7584210991) (lf 12616957988) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537312403) (lf 3178857) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 138552290541646) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309248211) (lf 7231889363602151653384) (lf 16309248211) (lf 16309248211)) (node (lf 136905641205941) (lf 6936804531906789441586) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12550627475) (lf 13422362691) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 666609717040283660) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 8707610877302113878028) (lf 778319) (lf 778319)) (node (lf 14020102025499227553852) (lf 111063828348996) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 9740205143287027277830) (lf 3293461) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 7527172385566955733016) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 860288695843356722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 8707691946493453205524) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3293511) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 8855355988668131672116) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480269) (lf 1062964968028889170) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186217) (lf 14093533220) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3691175955) (lf 3252619) (lf 3691175955) (lf 3691175955)) (node (lf 1098981675520925844) (lf 8855355999663247949896) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 47834326425623) (lf 9002839845076273135624) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 9002902918560800620594) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361557) (lf 16644333688) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860085) (lf 12818939916) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 8707664920497642422284) (lf 942183) (lf 942183)) (node (lf 139104664527037) (lf 134155988795496) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 155653) (lf 1056887) (lf 155653) (lf 155653)) (node (lf 103914654638229) (lf 1080976071694614604) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107765) (lf 1062926485121916940) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 7453313345080875483148) (lf 1925349) (lf 1925349))) (node (node (lf 13490004103) (lf 3375389) (lf 13490004103) (lf 13490004103)) (node (lf 12282355879) (lf 9298077831044803428376) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 12819251250) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 7453367392674450538516) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1224996691971784716) (lf 3162443) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16107552912) (lf 102266795671606) (lf 16107552912) (lf 16107552912)) (node (lf 12322920488879339945998) (lf 15839256684) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 1062977062656868388) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10268893331) (lf 3506553) (lf 10268893331) (lf 10268893331)) (node (lf 65424633258023) (lf 8265069198701746569292) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 8707709954294892953608) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8707908135768241799218) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 2023663) (lf 1335443) (lf 1335443)) (node (lf 188431) (lf 100065222246416) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 1062954525352886292) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 9002893890470824935436) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3211559) (lf 13624254603) (lf 13624254603)) (node (lf 1908873) (lf 131951865233436) (lf 1908873) (lf 1908873)) (node (lf 50032947060747) (lf 1098983324787834936) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846250155) (lf 1098969576328445988) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3162451) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 113262180548666) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101190289) (lf 7231754255613330292744) (lf 15101190289) (lf 15101190289)) (node (lf 7718199347) (lf 8707755006783841157158) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330320810210796666888) (lf 3506559) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076653868811560468630) (lf 8855446081551400173658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16846119115) (lf 6124985642184786214924) (lf 16846119115) (lf 16846119115)) (node (lf 141303956185273) (lf 8707773031077955321912) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13221568645) (lf 17249018081) (lf 13221568645) (lf 13221568645)) (node (lf 1826959) (lf 8265060158517142978576) (lf 1826959) (lf 1826959)) (node (lf 11953940561512599404548) (lf 1564708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 828743699055018004) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3162419) (lf 112710479093899) (lf 112710479093899)) (node (lf 8633913991695749628042) (lf 100067235512366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710789) (lf 945863680263340100) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 1044932977064558628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 113263388508236) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069563076752) (lf 801715503818375176) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 13724936103172250566708) (lf 103365502009386) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 828750302635262088) (lf 11678277678) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 945860934235734024) (lf 16711622837) (lf 16711622837)) (node (lf 16980385997) (lf 909804095509135372) (lf 16980385997) (lf 16980385997)) (node (lf 16846315739) (lf 8707755018878469062716) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13355901063) (lf 3326217) (lf 13355901063) (lf 13355901063)) (node (lf 303139) (lf 7379517368183718068248) (lf 303139) (lf 303139)) (node (lf 118211393167559) (lf 882810541734133802) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 9002776801278559600660) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301723143) (lf 3350935) (lf 5301723143) (lf 5301723143)) (node (lf 61026049810471) (lf 113261777895476) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906480331) (lf 1098987173548294214) (lf 15906480331) (lf 15906480331)) (node (lf 16175194343) (lf 909834881834975268) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190661) (lf 3375473) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460787) (lf 123159932829786) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728661) (lf 6789203534629336137736) (lf 1728661) (lf 1728661)) (node (lf 16443547829) (lf 7231970451485188653106) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618171440365453450) (lf 13691805772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 765688908842614796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 7231889365801174908940) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 9003056050843736145988) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1106053) (lf 1007727) (lf 1106053) (lf 1106053)) (node (lf 12684894365) (lf 5756068777307456864272) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021045) (lf 81370236092436) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 9002839847275296391180) (lf 1925351) (lf 1925351))) (node (node (lf 10268844169) (lf 3522845) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 9298239960631389061144) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 1062954527366152242) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 108861583835156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956877) (lf 3293515) (lf 9731956877) (lf 9731956877)) (node (lf 63225610018867) (lf 117659958689846) (lf 63225610018867) (lf 63225610018867)) (node (lf 13893197967) (lf 16376389748) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 8707628905994274553894) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282159251) (lf 3375485) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 8265105227498765598796) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 108860778528776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 8707709980683172020280) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 872488965) (lf 9445859000902036996286) (lf 872488965) (lf 872488965)) (node (lf 1319063) (lf 112159850332176) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 93464864047140) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 111060070252556) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624369291) (lf 3326247) (lf 13624369291) (lf 13624369291)) (node (lf 3959808043) (lf 8265042150715703230492) (lf 3959808043) (lf 3959808043)) (node (lf 99740291179273090748661770) (lf 891817742196850748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722712141) (lf 882798990016725028) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5570256915) (lf 3293523) (lf 5570256915) (lf 5570256915)) (node (lf 8929043885775664726162) (lf 138550948364346) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13758963857) (lf 8559919828922833928200) (lf 13758963857) (lf 13758963857)) (node (lf 16577880275) (lf 129753513033766) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345582600) (lf 13087408144) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 12818571300) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843419) (lf 7231790286609372577804) (lf 1843419) (lf 1843419)) (node (lf 1121531563521933496) (lf 129754720993336) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 882786900221427845) (lf 3187075) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 6509830173) (lf 8265069165716397735952) (lf 6509830173) (lf 6509830173)) (node (lf 13490495621) (lf 127550328922148) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 945837291111481364) (lf 16577798375) (lf 16577798375))) (node (node (lf 7526974222789667537028) (lf 3326259) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4093992973) (lf 113261375242286) (lf 4093992973) (lf 4093992973)) (node (lf 1495254455082893380) (lf 1044942878508122180) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1135039063399416012) (lf 882806686598234148) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10182836929063844724740) (lf 3490145) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524332597) (lf 131955086458956) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512453668972421186) (lf 891787497707962376) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 8560172049193664806954) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107144219) (lf 13087703092) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 14966390792) (lf 1531963) (lf 1531963)) (node (lf 1679517) (lf 1062926485121433612) (lf 1679517) (lf 1679517)) (node (lf 16846119099) (lf 127555966140476) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13745036271623) (lf 3440913) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368227) (lf 113259898847256) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 12819185706) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 7305712375291212873748) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892722831) (lf 3260741) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 131953475846196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906480325) (lf 1044946171204460618) (lf 15906480325) (lf 15906480325)) (node (lf 16040943791) (lf 1098986069003108388) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 3482023) (lf 10537312389) (lf 10537312389)) (node (lf 134702591025301) (lf 131956428636256) (lf 134702591025301) (lf 134702591025301)) (node (lf 2007237) (lf 9002812823478508863496) (lf 2007237) (lf 2007237)) (node (lf 8121147447) (lf 8707709977384637136946) (lf 8121147447) (lf 8121147447))) (node (node (lf 10477894764999764770828) (lf 14362894422) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227824150620029098) (lf 882810539720867852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585337444088922144) (lf 8707628891700623392780) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719085) (lf 134153707094086) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 115457138689183988937637950) (lf 1597573) (lf 1597573)) (node (lf 12684861581) (lf 85771570872336) (lf 12684861581) (lf 12684861581)) (node (lf 138551150198964) (lf 860290892853379092) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925315) (lf 8560136003903971360780) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3490079) (lf 1138699) (lf 1138699)) (node (lf 1515687) (lf 100066027552796) (lf 1515687) (lf 1515687)) (node (lf 15638012101) (lf 882806688410271800) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 134150351650836) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417976457) (lf 3457357) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319406406334308386) (lf 136351656640566) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893214409) (lf 1099008064269221996) (lf 13893214409) (lf 13893214409)) (node (lf 1974505) (lf 7231970444888118886438) (lf 1974505) (lf 1974505))) (node (node (lf 14429905047) (lf 3473789) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 8855446073854818779212) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 8707773004689676255240) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 107764488110136) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1409392645) (lf 8658067553) (lf 1409392645) (lf 1409392645)) (node (lf 1269911) (lf 123154966773776) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 105015977410596) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 129751768203276) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3391789) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816082649227) (lf 8265105201110486532124) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416439435) (lf 14966816828) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 1044928579017981988) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 112163608428616) (lf 33538930286643) (lf 33538930286643)) (node (lf 16175079625) (lf 6272559592575707807752) (lf 16175079625) (lf 16175079625)) (node (lf 16309182643) (lf 6936777505910978658346) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520954912905) (lf 1008895936393117712) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405189058262892568) (lf 666607518017028104) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 2072795) (lf 8707529812508821061644) (lf 2072795) (lf 2072795)) (node (lf 8389615723) (lf 7305793462074738245692) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4765048839) (lf 3293443) (lf 4765048839) (lf 4765048839)) (node (lf 10805813401) (lf 85772107743256) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 860280998456541222) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1098959680723779604) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095555379332) (lf 3522871) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7315365925) (lf 131953073193006) (lf 7315365925) (lf 7315365925)) (node (lf 1495254455082844172) (lf 1098986069003329604) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7584211051) (lf 1098979471933243428) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516071190675) (lf 3195235) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 123159127523406) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1098953083654012936) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 129753781469226) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361547) (lf 13087752250) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 1098983321566609416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 6936723446222775697420) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 9003074060844199149628) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 9739988966106397196292) (lf 3178773) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348927598900822020) (lf 131951596797976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7896134315035445444742) (lf 1044928579018416170) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 9002812830075578630164) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3211591) (lf 13892706439) (lf 13892706439)) (node (lf 11745419407) (lf 9298059832039456702516) (lf 11745419407) (lf 11745419407)) (node (lf 15906480269) (lf 14094426194) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 1098987168514752548) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154513055892) (lf 101164197019656) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130803) (lf 8707746006181656166450) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478020867438799912972) (lf 15033983072) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1548349) (lf 909804096918732812) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 7231925394598193938444) (lf 843877) (lf 843877)) (node (lf 141304224653501) (lf 134153975529546) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1597575) (lf 2105535) (lf 1597575) (lf 1597575)) (node (lf 270351) (lf 95667175669776) (lf 270351) (lf 270351)) (node (lf 1564735) (lf 12819005460) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7748515293456293724172) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3260709) (lf 5033517067) (lf 5033517067)) (node (lf 15637880999) (lf 112160655638556) (lf 15637880999) (lf 15637880999)) (node (lf 1663051) (lf 12348809272) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 801731996492808228) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805715085) (lf 3440975) (lf 10805715085) (lf 10805715085)) (node (lf 100617462112403) (lf 8265060179407863906358) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101190345) (lf 6272523563778688778248) (lf 15101190345) (lf 15101190345)) (node (lf 7852679251) (lf 7453367402570055188518) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143619751945) (lf 3383707) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 9298239989218691383372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844702937114) (lf 134149546344456) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 136905775456441) (lf 108863999754296) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630683653) (lf 17249050873) (lf 4630683653) (lf 4630683653)) (node (lf 1237135) (lf 7527172381168909221904) (lf 1237135) (lf 1237135)) (node (lf 11953940561512800755778) (lf 108864469516324) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3408175) (lf 42333143965709) (lf 42333143965709)) (node (lf 837765199679471754) (lf 9298275991627431346204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634004080183119200394) (lf 1098981670956818492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389501005) (lf 846774590507466788) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013756563) (lf 3473755) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 123158724870216) (lf 33538661834789) (lf 33538661834789)) (node (lf 1008919579920498832) (lf 81372987424776) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 13724936103172250681444) (lf 101166478721066) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720660063086346376) (lf 10940022812) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639129) (lf 860290892048072712) (lf 12416639129) (lf 12416639129)) (node (lf 16980336797) (lf 828739301008506892) (lf 16980336797) (lf 16980336797)) (node (lf 16980599027) (lf 8707746011679214305340) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 15100813465) (lf 95667712540696) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 1062954526560845862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 6567806583544469602324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3391803) (lf 3154255887) (lf 3154255887)) (node (lf 1351139264657915916) (lf 102266661453876) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 13758980237) (lf 13288333382) (lf 13758980237) (lf 13758980237)) (node (lf 7449960527) (lf 1044938474622779428) (lf 7449960527) (lf 7449960527))) (node (node (lf 12147925139) (lf 3211625) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447603) (lf 123159664394326) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 7231952437086679138354) (lf 16712114357) (lf 16712114357))) (node (node (lf 14698111123) (lf 13423370312) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 105012755988492) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 9002758782482003574796) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 127556503011396) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9740205143287027277828) (lf 3326229) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10846928735012479320070) (lf 7896107267041817853976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 860290894866645042) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 9002839851673342902292) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9346855575561) (lf 3342663) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 9298077846437966217268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1098993770618060882) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 1062964968028782628) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838659603) (lf 3375481) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 9298077857433082495048) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 7231970428395444469768) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 115460666966066) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186381) (lf 16644595832) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124061) (lf 9396019212) (lf 4094124061) (lf 4094124061)) (node (lf 876579) (lf 9002812825677532119052) (lf 876579) (lf 876579)) (node (lf 16980549821) (lf 134156257230956) (lf 16980549821) (lf 16980549821)))))) (node (node (node (node (node (lf 286725) (lf 1056879) (lf 286725) (lf 286725)) (node (lf 10805813397) (lf 1135019267223158860) (lf 10805813397) (lf 10805813397)) (node (lf 68723570810909) (lf 1098983321835044876) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885))) (node (node (lf 10268778629) (lf 3391773) (lf 10268778629) (lf 10268778629)) (node (lf 11745419399) (lf 8855401009271242670104) (lf 11745419399) (lf 11745419399)) (node (lf 1477237857281687560) (lf 11946156082) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16712081641) (lf 107762072190996) (lf 16712081641) (lf 16712081641))) (node (node (lf 1224996691971784712) (lf 3195211) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339913230) (lf 15838576735) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192107241) (lf 1099005860212703268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893319) (lf 3539321) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 8855365009061525962828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 7453367386077380771848) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 9003056040948131495986) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597587) (lf 2023615) (lf 1597587) (lf 1597587)) (node (lf 778255) (lf 7527091316375616405520) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 1098983322371915796) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 108861046964236) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3227943) (lf 11476787339) (lf 11476787339)) (node (lf 15637880969) (lf 136349911810076) (lf 15637880969) (lf 15637880969)) (node (lf 58829979639883) (lf 1098979471933562936) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 801734195516096548) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3195219) (lf 1812111379) (lf 1812111379)) (node (lf 133603213631667) (lf 123157785346106) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174932113) (lf 7305541231908302716936) (lf 16174932113) (lf 16174932113)) (node (lf 16577896691) (lf 8707773021182350671910) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428900450345598996) (lf 3539327) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 9298240000213807661152) (lf 1515577) (lf 1515577)) (node (lf 14698504347) (lf 6272559594774731063308) (lf 14698504347) (lf 14698504347)) (node (lf 1153058410315284712) (lf 115461069619256) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000375941) (lf 17248952545) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 8855355968876922372112) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758963909) (lf 778276) (lf 13758963909) (lf 13758963909)) (node (lf 7449927719) (lf 846758097832935444) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479126669) (lf 3195187) (lf 112710479126669) (lf 112710479126669)) (node (lf 4093992997) (lf 102266258800686) (lf 4093992997) (lf 4093992997)) (node (lf 42336231399437) (lf 13154902084) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 1062947375842476068) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412501) (lf 117661435084876) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 828737101985251336) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 8707709972986590625834) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 945830694914506760) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101173917) (lf 945832893064970252) (lf 15101173917) (lf 15101173917)) (node (lf 16846315707) (lf 111063291478076) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 13356032135) (lf 13356032135)) (node (lf 319523) (lf 102264782405656) (lf 319523) (lf 319523)) (node (lf 127007486189767) (lf 882798991828877354) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 6789203541226405904404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301985295) (lf 3547567) (lf 5301985295) (lf 5301985295)) (node (lf 11142112669538808283150) (lf 117659824472116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980237) (lf 1098987168514957382) (lf 13758980237) (lf 13758980237)) (node (lf 16175194319) (lf 13153894436) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876933) (lf 3408241) (lf 10268876933) (lf 10268876933)) (node (lf 134702322573461) (lf 131956025983066) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443400389) (lf 7748434226463977652232) (lf 16443400389) (lf 16443400389)) (node (lf 9298276040563618513076) (lf 7453331380370105925682) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286173) (lf 13825761358) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 860285394758287372) (lf 138001260109995) (lf 138001260109995)) (node (lf 193522637217886) (lf 7305676342096147333132) (lf 193522637217886) (lf 193522637217886)) (node (lf 16980599021) (lf 9003074065242245660740) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1138821) (lf 1007711) (lf 1138821) (lf 1138821)) (node (lf 103914386137229) (lf 83572547584016) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 860280997248581652) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 7231970430594467725324) (lf 1990887) (lf 1990887))) (node (node (lf 13490069641) (lf 3359007) (lf 13490069641) (lf 13490069641)) (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 1098983324385181746) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 9002902902068126203924) (lf 1925227) (lf 1925227))) (node (node (lf 9731956873) (lf 3342667) (lf 9731956873) (lf 9731956873)) (node (lf 63225475784723) (lf 119858981978166) (lf 63225475784723) (lf 63225475784723)) (node (lf 16040714439) (lf 1062977068226936936) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 8707664934791293583398) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429642899) (lf 3391869) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 8265123241897275113548) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 8707754990291166740488) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515496) (lf 9002857885863061717048) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1409359877) (lf 2105473) (lf 1409359877) (lf 1409359877)) (node (lf 1319055) (lf 113259361976336) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 105015306240036) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8707773006888699510796) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3162411) (lf 13624500363) (lf 13624500363)) (node (lf 3154468875) (lf 8265060165114212745244) (lf 3154468875) (lf 3154468875)) (node (lf 99740291233317385788735498) (lf 12616982588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194667) (lf 891806189405683748) (lf 7584194667) (lf 7584194667))) (node (node (lf 5570453523) (lf 3342675) (lf 5570453523) (lf 5570453523)) (node (lf 8929061900174174208146) (lf 8265060181606887161914) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16175079629) (lf 8707493781512778776584) (lf 16175079629) (lf 16175079629)) (node (lf 16577880243) (lf 134151559610406) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 918823943845543952) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279119897) (lf 107764958093380) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980386011) (lf 7453151215494289850380) (lf 16980386011) (lf 16980386011)) (node (lf 1153058410315186360) (lf 134152767569976) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 2214797329) (lf 8265123208911926280208) (lf 2214797329) (lf 2214797329)) (node (lf 13758931077) (lf 129755190755364) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 9932406804) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 3359031) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7315365931) (lf 117659421818926) (lf 7315365931) (lf 7315365931)) (node (lf 1495237412451287052) (lf 1044942872669577284) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1135037413930598604) (lf 891813885987192868) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182836931262867980292) (lf 3514795) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 136353133035596) (lf 31339638464533) (lf 31339638464533)) (node (lf 12470404365078690807826) (lf 9127100424) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664576181) (lf 8707746001783609655338) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959644179) (lf 12215148598) (lf 3959644179) (lf 3959644179)) (node (lf 33539064487979) (lf 1044940126038065160) (lf 33539064487979) (lf 33539064487979)) (node (lf 2072733) (lf 1098955282677268492) (lf 2072733) (lf 2072733)) (node (lf 9298289549712696230074) (lf 129754989428796) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13745036271621) (lf 3457297) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400995) (lf 117657945423896) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 11409285162) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757368004680) (lf 97866467393556) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11745222795) (lf 3293509) (lf 11745222795) (lf 11745222795)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (node (lf 13758931085) (lf 1062960575552520266) (lf 13758931085) (lf 13758931085)) (node (lf 16040911055) (lf 13288128548) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147990677) (lf 3506545) (lf 12147990677) (lf 12147990677)) (node (lf 134702859460757) (lf 136354475212896) (lf 134702859460757) (lf 134702859460757)) (node (lf 1613973) (lf 6936804508817045258248) (lf 1613973) (lf 1613973)) (node (lf 7986896983) (lf 9002857882564526833714) (lf 7986896983) (lf 7986896983))) (node (node (lf 10478020867438799962132) (lf 14631067738) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227824150620029082) (lf 882782499154460684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337444088922144) (lf 9002776796880513089548) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050869) (lf 8707908146763358076998) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 1138823) (lf 2105595) (lf 1138823) (lf 1138823)) (node (lf 6936696433977169445004) (lf 7379400270195359711248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429913244) (lf 882810540257738772) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925283) (lf 8707709956493916209164) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3522847) (lf 2885787659) (lf 2885787659)) (node (lf 1368201) (lf 8264961085922410414108) (lf 1368201) (lf 1368201)) (node (lf 13490495625) (lf 891817741928415288) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 8707908119275567382548) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940489) (lf 3490125) (lf 9731940489) (lf 9731940489)) (node (lf 92487031301390908245950482) (lf 138550679928886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101190349) (lf 1099008059235991647) (lf 15101190349) (lf 15101190349)) (node (lf 2105585) (lf 7305757421183091310630) (lf 2105585) (lf 2105585))) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 9150593979034708475980) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 9002956938666584981512) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710125199416) (lf 8560172056890246201400) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 2483134469) (lf 8658034801) (lf 2483134469) (lf 2483134469)) (node (lf 1269903) (lf 131951059927056) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 103360468844580) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 134149814779916) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140957195) (lf 3457325) (lf 1140957195) (lf 1140957195)) (node (lf 129205167055019) (lf 8265123215508996046876) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509461643) (lf 1044940129527726140) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389533805) (lf 1062942977795899428) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 3490135) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 113263120072776) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101141137) (lf 6567707497755597504520) (lf 15101141137) (lf 15101141137)) (node (lf 9224480056519836713138) (lf 97867943788586) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715631349909) (lf 1134996725959720976) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 105012487553032) (lf 12416639157) (lf 12416639157)) (node (lf 1794205) (lf 747674506507878412) (lf 1794205) (lf 1794205)) (node (lf 8389615707) (lf 7453367414664683094076) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 10805813393) (lf 7379400274593406222360) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 860290894061338662) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 6567788569145960087572) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3211577) (lf 1171471) (lf 1171471)) (node (lf 7315169293) (lf 136351119769646) (lf 7315169293) (lf 7315169293)) (node (lf 13758980293) (lf 909835989198389318) (lf 13758980293) (lf 13758980293)) (node (lf 7584211047) (lf 882808885621522468) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876947) (lf 3309923) (lf 10268876947) (lf 10268876947)) (node (lf 64325524299813) (lf 131955220676686) (lf 64325524299813) (lf 64325524299813)) (node (lf 16309215443) (lf 8707610875103090622472) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 8707908131370195288106) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 1098953083654496264) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 7231871351402665394188) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419772) (lf 108864805060676) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9740205138888510980100) (lf 3195157) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1098983323848310826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 6936804515414115024916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892968591) (lf 3227975) (lf 13892968591) (lf 13892968591)) (node (lf 16040452239) (lf 8043699249423435006004) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 14093639762) (lf 13758931085) (lf 13758931085)) (node (lf 1974385) (lf 13556596772) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 3309941) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 138555109113976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761367) (lf 8560117987306438590472) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 9002893911361545863218) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 16107462768) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 945860934504169484) (lf 4094124085) (lf 4094124085)) (node (lf 876645) (lf 97865930522636) (lf 876645) (lf 876645)) (node (lf 17249050813) (lf 8707908148962381332554) (lf 17249050813) (lf 17249050813))))) (node (node (node (node (lf 1204363) (lf 2056439) (lf 1204363) (lf 1204363)) (node (lf 778273) (lf 98965710602256) (lf 778273) (lf 778273)) (node (lf 516155) (lf 9932890132) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 107761535320076) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3309861) (lf 9597722763) (lf 9597722763)) (node (lf 15637733513) (lf 113260167282716) (lf 15637733513) (lf 15637733513)) (node (lf 50033081294923) (lf 14966784056) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 846767993437601828) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187981) (lf 3457359) (lf 1187981) (lf 1187981)) (node (lf 133602945179827) (lf 9150503894947532996662) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174932169) (lf 6567671468958578475016) (lf 16174932169) (lf 16174932169)) (node (lf 7852679219) (lf 107763280150566) (lf 7852679219) (lf 7852679219))) (node (node (lf 31338296188949) (lf 3408255) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925158) (lf 9298276018015710412876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569931) (lf 8707908112678497615880) (lf 14698569931) (lf 14698569931)) (node (lf 141303956283625) (lf 8560181064089500958776) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630814725) (lf 17249050865) (lf 4630814725) (lf 4630814725)) (node (lf 1564823) (lf 7600959357463881646096) (lf 1564823) (lf 1564823)) (node (lf 11953832472922519257092) (lf 111063492804644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1099008067021611204) (lf 747678904554389524) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 5167521805) (lf 3457327) (lf 5167521805) (lf 5167521805)) (node (lf 1053944579064422562) (lf 98967723868206) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058123378647646346) (lf 891820491177246788) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091627) (lf 882803388063301668) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 131954818023496) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080977173958426768) (lf 8707529810309797806088) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 13724936103172250681396) (lf 8707691958588081111082) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 828750302635278484) (lf 13087506460) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622839) (lf 882810539452432392) (lf 16711622839) (lf 16711622839)) (node (lf 1843405) (lf 846753699786424332) (lf 1843405) (lf 1843405)) (node (lf 16980599019) (lf 9002893916859104002108) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 11208351879) (lf 11208351879)) (node (lf 15100813457) (lf 98966247473176) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 860285396771553322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 6789167512429386874900) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3440955) (lf 5301739535) (lf 5301739535)) (node (lf 1351139265865924620) (lf 7379535397975390371892) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 13758980293) (lf 14966898758) (lf 13758980293) (lf 13758980293)) (node (lf 7449927727) (lf 1062952873400696868) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321931657349) (lf 3309929) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929206034056095482002) (lf 93467615510536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 101167015591986) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 13690830883) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 76972189581324) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 6567806579146423091212) (lf 1827035) (lf 1827035)) (node (lf 14020102025498824900668) (lf 129755526299716) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 84122371432583) (lf 3424537) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144912193109418018) (lf 8043699234030272217112) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 882810542271004722) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 103364025614356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035172900632860393480) (lf 3375433) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1433745) (lf 8855446060660679245876) (lf 1433745) (lf 1433745)) (node (lf 61028197556295) (lf 15570821224) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662171752) (lf 15570108452) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3691175943) (lf 3408249) (lf 3691175943) (lf 3691175943)) (node (lf 31339772796967) (lf 9298239987019668127816) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 7305757404690416893960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 127555295051826) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361549) (lf 16912769148) (lf 10537361549) (lf 10537361549)) (node (lf 8389107771) (lf 14966423564) (lf 8389107771) (lf 8389107771)) (node (lf 942147) (lf 6936804511016068513804) (lf 942147) (lf 942147)) (node (lf 16980484285) (lf 9003074085033454960744) (lf 16980484285) (lf 16980484285)))))) (node (node (node (node (node (lf 155655) (lf 1056863) (lf 155655) (lf 155655)) (node (lf 103914654638221) (lf 1008919577168183374) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107741) (lf 1098955282677751820) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 8560117989505461846028) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 3473693) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503581351) (lf 8855446045267516456984) (lf 15503581351) (lf 15503581351)) (node (lf 1477237857281671176) (lf 14966734898) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175145161) (lf 8707745989688981749780) (lf 16175145161) (lf 16175145161))) (node (node (lf 1224996691971768328) (lf 3244363) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 32439284441139) (lf 112162400469046) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893198023) (lf 15839518828) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 1099008059235991588) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282175639) (lf 3187075) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 9150512914241415659596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 107761266884616) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 9003074055346641010738) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 1958111) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 105014500835364) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8560181039900245147660) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3260711) (lf 13624270987) (lf 13624270987)) (node (lf 127555698213000) (lf 138548935098396) (lf 127555698213000) (lf 127555698213000)) (node (lf 99740291233317385855918146) (lf 882810542942093372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 828755793682972708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3227987) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 131953878499386) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101173961) (lf 7453115184498247565320) (lf 15101173961) (lf 15101173961)) (node (lf 16846332147) (lf 8707809049979369701414) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428896601853558792) (lf 734172510832263184) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 9298276037806919712880) (lf 31339772813337) (lf 31339772813337)) (node (lf 16846119067) (lf 6567707499954620760076) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 8707809059874974351416) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13221601413) (lf 1157563659344281824) (lf 13221601413) (lf 13221601413)) (node (lf 2214830105) (lf 9150503874056812068880) (lf 2214830105) (lf 2214830105)) (node (lf 125907840344261) (lf 1826852) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 882786895388770324) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 3277107) (lf 112710479093893) (lf 112710479093893)) (node (lf 2885984269) (lf 109962840309806) (lf 2885984269) (lf 2885984269)) (node (lf 59928551710733) (lf 13154115652) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 1098976173398310948) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83417800140907063963435012) (lf 3440993) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 119860458373196) (lf 33538930286629) (lf 33538930286629)) (node (lf 63227757748243) (lf 846751500763168776) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114419) (lf 7305793452179133595690) (lf 16712114419) (lf 16712114419))) (node (node (lf 1946378251) (lf 12080021539) (lf 1946378251) (lf 1946378251)) (node (lf 16711622809) (lf 12818907144) (lf 16711622809) (lf 16711622809)) (node (lf 16980385949) (lf 9395535884) (lf 16980385949) (lf 16980385949)) (node (lf 16846250203) (lf 8707773033276978577468) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 7305658333200028598407) (lf 3375377) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 352291) (lf 109961363914776) (lf 352291) (lf 352291)) (node (lf 113812943986823) (lf 891817740988891178) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487820872) (lf 6936777493816350752788) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731956875) (lf 3178821) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 119858847760436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 13556768842) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194287) (lf 1044942872669356068) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147957909) (lf 3441009) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 136354072559706) (lf 103916265447573) (lf 103916265447573)) (node (lf 14161584277) (lf 97865662087176) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 103366038880306) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 860288693293219852) (lf 138001260109979) (lf 138001260109979)) (node (lf 193520556818464) (lf 93467883945996) (lf 193520556818464) (lf 193520556818464)) (node (lf 139105067180221) (lf 127556637229126) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204357) (lf 974959) (lf 1204357) (lf 1204357)) (node (lf 10537312397) (lf 7526956208386795044880) (lf 10537312397) (lf 10537312397)) (node (lf 139100905971869) (lf 765693306889125908) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892515) (lf 7453331359479384997900) (lf 1892515) (lf 1892515))) (node (node (lf 13490135177) (lf 3408159) (lf 13490135177) (lf 13490135177)) (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 860290895269298232) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 8707773011286746021908) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956873) (lf 3375437) (lf 9731956873) (lf 9731956873)) (node (lf 63225878470707) (lf 123157516910646) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893165199) (lf 1099005865245966440) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 101166210285606) (lf 17248952557) (lf 17248952557))) (node (node (lf 12282159239) (lf 3416479) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669491) (lf 8855419052257054507084) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 111059801817096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 7305793459875714990136) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 2483101701) (lf 8658067577) (lf 2483101701) (lf 2483101701)) (node (lf 1564833) (lf 117657408552976) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 105015708942372) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 115458116829196) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3244331) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181033515) (lf 9150503880653881835548) (lf 7181033515) (lf 7181033515)) (node (lf 113813212455051) (lf 12819333180) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792478797) (lf 945849385739436068) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9150503897146556252218) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101173905) (lf 9002641686692668473352) (lf 15101173905) (lf 15101173905)) (node (lf 16846315731) (lf 9003074048749571244070) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715094462613) (lf 927831143100301328) (lf 101715094462613) (lf 101715094462613)) (node (lf 1405154423445291032) (lf 127556167467103) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101288605) (lf 81373255860236) (lf 15101288605) (lf 15101288605)) (node (lf 1153058410180968632) (lf 8707908139066776682552) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 6509830169) (lf 9150593946049359642640) (lf 6509830169) (lf 6509830169)) (node (lf 15369543813) (lf 134153237332004) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 1044916484390027284) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095555379338) (lf 3424567) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7315218445) (lf 119858445107246) (lf 7315218445) (lf 7315218445)) (node (lf 12249124496039062568972) (lf 1062957277017636932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135039063399366860) (lf 12348489764) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10182836931263069331460) (lf 3539297) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325255864357) (lf 138552156323916) (lf 64325255864357) (lf 64325255864357)) (node (lf 12470512451469747699730) (lf 1044909887320260616) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662517) (lf 8560181056392919564330) (lf 16443662517) (lf 16443662517))) (node (node (lf 6107389979) (lf 13087719478) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 1044909887320743944) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980222109) (lf 6272640659568023879692) (lf 16980222109) (lf 16980222109)) (node (lf 2072701) (lf 134153036005436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852209157) (lf 3490065) (lf 40133852209157) (lf 40133852209157)) (node (lf 1466531) (lf 119856968712216) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 14966669354) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 8560090972305744085012) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13892706443) (lf 3342661) (lf 13892706443) (lf 13892706443)) (node (lf 11745452175) (lf 138550545711156) (lf 11745452175) (lf 11745452175)) (node (lf 1941709) (lf 1098989372571549770) (lf 1941709) (lf 1941709)) (node (lf 16040911023) (lf 1044943972181000228) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925125) (lf 3539313) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163571348) (lf 138553498501216) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2007189) (lf 7231952413996934955016) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 7748515314347014651954) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020867438799962124) (lf 14631329882) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9224227824150619963546) (lf 891817738975625228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105569) (lf 6789203536828359393292) (lf 2105569) (lf 2105569)) (node (lf 141304224719037) (lf 127556905664586) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204359) (lf 2105591) (lf 1204359) (lf 1204359)) (node (lf 270363) (lf 8264843985735028801552) (lf 270363) (lf 270363)) (node (lf 138551150198940) (lf 882786897200971796) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 9002857861673805905932) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3178789) (lf 5033271307) (lf 5033271307)) (node (lf 1908903) (lf 102265050841116) (lf 1908903) (lf 1908903)) (node (lf 15638012041) (lf 945860937456959544) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 9003056024455457079316) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940489) (lf 3359055) (lf 9731940489) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 7896107283534492270646) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16174932173) (lf 5460866824533992112136) (lf 16174932173) (lf 16174932173)) (node (lf 1990771) (lf 103365233573926) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 9298167931624653324364) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765570287405265141786) (lf 127552476479496) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905775554793) (lf 8707746009480191049784) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 8658034785) (lf 4630618117) (lf 4630618117)) (node (lf 1564827) (lf 136349106503696) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 107764957872164) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 8707908114877520871436) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3506477) (lf 42333143932939) (lf 42333143932939)) (node (lf 129204361715851) (lf 8855446047466539712540) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478226456770) (lf 1062954528037240892) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584194637) (lf 1098971775351734308) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 3359067) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 117661166649416) (lf 31339638579221) (lf 31339638579221)) (node (lf 16175079569) (lf 6789068426640514777096) (lf 16175079569) (lf 16175079569)) (node (lf 2007157) (lf 9002812842170206535722) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 10939990040) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 860280996443275272) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980336845) (lf 765688905285795852) (lf 16980336845) (lf 16980336845)) (node (lf 8389615675) (lf 107764756545596) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 10134560903) (lf 10134560903)) (node (lf 15100813469) (lf 7526974227183351070744) (lf 15100813469) (lf 15100813469)) (node (lf 56630687883271) (lf 11140849702) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 7231871355800711905300) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973579) (lf 3277113) (lf 1140973579) (lf 1140973579)) (node (lf 7315365901) (lf 138550143057966) (lf 7315365901) (lf 7315365901)) (node (lf 1679563) (lf 945864786217418822) (lf 1679563) (lf 1679563)) (node (lf 7584211023) (lf 909830483788398628) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516339626131) (lf 3342691) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325524299797) (lf 136353267253326) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 6936741458422261956616) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 9003074050948594499626) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698127515) (lf 13422362659) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 860268902083624972) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 91268860657676) (lf 778327) (lf 778327)) (node (lf 14020102025499227619388) (lf 8707755023276515573828) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9740205143286557491204) (lf 3277077) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239724199943) (lf 138548666662936) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 1098971775352168490) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 101165002326036) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842263877932630150) (lf 3260743) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 8265060178308352278580) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1044950575089516626) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 1062960569982205988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838675991) (lf 3342709) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675319574676) (lf 8265060189303468556360) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426781003847) (lf 8707691939896383438856) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 108863597101106) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186389) (lf 16107724912) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 945832893937762316) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 8560090967907697573900) (lf 942181) (lf 942181)) (node (lf 16980549869) (lf 129757942218856) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1335435) (lf 2056431) (lf 1335435) (lf 1335435)) (node (lf 221207) (lf 7527082309176361648144) (lf 221207) (lf 221207)) (node (lf 516151) (lf 14966489108) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 8560172032700990390284) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3326245) (lf 10403029131) (lf 10403029131)) (node (lf 1515657) (lf 117658213859356) (lf 1515657) (lf 1515657)) (node (lf 58829174317131) (lf 1044940129259290680) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943787) (lf 11140382756) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187977) (lf 3490127) (lf 1187977) (lf 1187977)) (node (lf 102816485367955) (lf 109963645616186) (lf 102816485367955) (lf 102816485367955)) (node (lf 13893181585) (lf 6789032397843495747592) (lf 13893181585) (lf 13893181585)) (node (lf 7986896947) (lf 8707745999584586399782) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 3441023) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 8265105228598277226574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119123) (lf 9003074032256896827400) (lf 16846119123) (lf 16846119123)) (node (lf 141303956283577) (lf 8707755016679445807160) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 9463472261) (lf 17249050849) (lf 9463472261) (lf 9463472261)) (node (lf 1826967) (lf 7600977371862391160848) (lf 1826967) (lf 1826967)) (node (lf 97926681079912863791333380) (lf 111057050353700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 765693303332306964) (lf 1892455) (lf 1892455))) (node (node (lf 5167620109) (lf 3506479) (lf 5167620109) (lf 5167620109)) (node (lf 1053937981793255562) (lf 8264952088618760306734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478159274122) (lf 909834889686761540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639757) (lf 891810587452260388) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 3539291) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299827) (lf 136352864600136) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080987069697327248) (lf 9002677715489687502856) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 13724918087124272316468) (lf 9002839863767970807850) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 828746454143238280) (lf 918823944650850332) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297241) (lf 891817738707189768) (lf 136901614297241) (lf 136901614297241)) (node (lf 2072801) (lf 882782497342259212) (lf 2072801) (lf 2072801)) (node (lf 16980599003) (lf 108864268189756) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 13355835527) (lf 13355835527)) (node (lf 1008894837687255184) (lf 7896017195049270280216) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217821732469624815622) (lf 860288695306485802) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 6936741465019331723284) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301723147) (lf 3473723) (lf 5301723147) (lf 5301723147)) (node (lf 1351139265865875468) (lf 109963242962996) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 130305886871749) (lf 1044943978019749958) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 1098981670956531748) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516339658901) (lf 3342697) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025331) (lf 136353804124246) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728709) (lf 8560054936911655288840) (lf 1728709) (lf 1728709)) (node (lf 139104664461493) (lf 8707691962986127622194) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14698111115) (lf 13691543628) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 860278797688422412) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 6789167508031340363788) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 134153572876356) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10268778631) (lf 3490073) (lf 10268778631) (lf 10268778631)) (node (lf 10847144907794593103878) (lf 8265060162915189489688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 891817741525762098) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 8560136008302017871892) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035172900632860393480) (lf 3424585) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1974447) (lf 9298167918430513791028) (lf 1974447) (lf 1974447)) (node (lf 43435743043599) (lf 15570108511) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723052) (lf 15838576676) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5838659591) (lf 3424633) (lf 5838659591) (lf 5838659591)) (node (lf 31339772698647) (lf 9298276015816687157320) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248573974) (lf 103363220307976) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 129754318340146) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684861595) (lf 16913031292) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 1044940126306500620) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 7231952416195958210572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513900345131196))))))
set_option maxRecDepth 524288 in
private def p36258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215444e8ecf04c6426400e86090c0a41e479d827305a20cc41a18f8920fa3d7243bc8771d9d10ee214843a91430a547874877a0e204d64818fad0c361824303860311423b3c1318877026a3e4c31c80431f56009c82d8e770072427c14a8f0f0c86423c44b889b109621444a88929085a1a3c2ff49299f421374494509f8e361c747d2813f1eb924a649484bca0b7240c7d688a11d9e21dc09a856d1f2521de304860706b20d0c73b8f5d008204cc0134135a13e13044818fad0c0e180c85088971096248c09a803f0082381473b84c51f42416c25e4135a142227442a88ed1136214443b909f1d9e00f421488a10c3618243038601004e048c09a8e770882052c23d847d032e3e6c0488475022e141c84dce05098a3e8209ac123113a215447688971096248c21489031f5a186c09981351eba3e9438e854f088215d484d50a19d9e00f4131861b04e5424601f9090a13f3b3c01e842904c6240c7d6861b213e010473b835920ca23b442a889d04e5427e767803d04c622844818fad0c3618243038027213a23b442a889d04e60d641a18e7702663d7284ec4290885426e303860108f611f423b8f9aa12f065c0a5509384a606f2450c8a11d9e00d4702909721263e2284cc6391d9e00f47c9509791423b3c01e8f930c720b4c7d55091822e0332450c8a121223b3a849c05700aa002c64c8c9d2125425610381130191424e08a80c9040e07ec122509180b23c3c132805700aa005c00589031f5a186c304860519323274139833106b20d541a18e771f123d7419683d707b23cec12282c70366080c0988e04a11f09944818fad0c36182430186391d9e3eac13982c921170b4c1a1908b1e752286767805b1f36423c7c986391f562284837508f913a2154476842b0c3611f422048a18c06182402d8f9b0c820164787889710962284026826504fe0b8415f508586aa1f443a049038c6e3eac8428902a11b094c208490392063b3c31d8f93007a098c31b8fab0c36182430386031932327416a82c905a6381479d8f89057e0b0417783d71eba09cc19883411cee011410681310192404412c81150381422e1608f8907ae3d722fdc47b0bf5240e76786371205422626184c91f42028c702508789f6141c7cd864100a21172842c89d10aa23b4767863b1f2600f4214861b210a3e842618442a10b3b3c31d8f93007a10a43198fa90c36181c300844108f611f42418f9b1ae6141c02d8474925324a482d508390a225cc3a0508185aa3b3a83fc78303260e7a83ec3d7065917ee2fd8fa120f702b40518f3b1c0a41e61638ece8bf717ec7d486311d9e240e8388faa8bf741ec83c88ed10aa2274473884b120610a430d86010126008400a800d1932327423e84831f3635cc23a847709f603bc25585fb0d261a3c79d8fab015218dc7678fad023e02440c48273048a0d640d98e76a0f7326464e8037007600c47028e771ae641a604f9068a0f310a483bc61b088541d6481898711cd41ce29e85bd0a8141c616482d51e760284702506d9d9e18e47d5906d1c0a0284837c2c91e7541b631c82d51f5541ae4818987112d41a600a800d013a045c0489067836606b412250658c5600ec22150638e621f2c19650618252053282fc7830326163282ec24b0bd3089c2f4888d1336250a82dc5930b3a3e9482cc42f0e3604a42a85057931a263c4345055829a414e44d905192c221da827c7970f3a20aa826c04708a1412e0bb876903521e4c43fc87f129a260a824c0a10191410e21a9042a08f41140da8170a08b04bc12281af02e1410e35280ad097541063e483eaa07f028481ac2ed057d04c60b8801d025e0464064412f826204bc12248ab81f222ac8119035005e13b4016802901a640f41078e50a06b408c018802f005a00a47238ee909e640d281ec711206f1734367502b9186261c4b840058c8600143369029a0562282455c0f9204622ac81b902909da00bc0168029019a028471f8213059a391281dc5e10de2144281bc8ab005213b481a48ab89e222aa804c26f06ca4022455c031005e00b481b8e4690b321644555039915223e64a088f8a06f00a481ac20f01a540ce4098701133240c64cd8962a05f261c481502d909623c2002c0050002190c13f502b930e2562489c96b122522b64c388ac920b23144825029805213b4069502783120912812c8511251407e320845c92b7213c4ad48f38c6a407a463c851118d231642788f29147228c4c488c4a04700bc0158dc6a0432624451501f8862124c276845090b7216c44281ea92172154485501d930e2282457c979115d406e321866ca033041c80bc94910db25ac4365015831a064401346cf8d9e180c3655013831e062c0135011830a060c013500f81b60412806c6bb017a1342805c8d91336262a589c35d02660caa530cb13075a0ea45304b1396260e9c53a500982661ca41954fa383a6075c25e4f91a0123e8c2648f90a013131c2628f969f6b13247da500588fa120c6c5500387160f227b0cf61200a400a803cdf11b7a0d0c70b5005a00a3b7c19a8f6c9ec33d841a58333068e3b1a802c339069e3aea801d0031ec33d8419f83551d713d86769833b1ec1400e7648f5906863e32800c05d00c209127ffc3bb030e06fa21ec4290879345e7ff8d17005600bc6d04d179ffe34c401a8d169fff00b401980391a31) (ReplayFast.packedGroup 6 0x12ee21a84ba897b10d425e45898bbe16222c5c5df0b1516a62ee85a89f4710d47d151078866441a880c3bf2201436e13690daa0bf177c82f487784de21da83fc42520fd23ce02388f2a23b18cc3b250b1824e0c54858814ca237069488cc94710fb260443e511782c206ea447c88f044d445601d8440a22704a487851118c1a1d9249ac94d1269233e4c088cea21f11044bac8ed12e9443617780a5057d442e43c89748d83096c0e046bd8d7a1b0430c510980b2019424c510780ca196423c510584de1f043dd832ea20703c40768026888310a42205101884a1de40c3839ea1ff092c4a781ed1117239444550fd84b206e287dc7c107d543e605c908703d543de15a83ea8bdb174c2f646e18dc61b8430c50f5884a061c1cd50f3928e25fe4c0897ea1e310a401d814b217e1102873d0e7154943be21a86a50c3143b6022904887db108c1f650eb845208cc0dc48b191c622c232bc32f004e0acc0ee83ee8ca7195c329882a862b09a418a50e984a606e2873c3fb165143963e083ec9f4b20f47d250e380ee43864ae886192822182818c259038122e681888b8a1bf036c17543ef88460fba86ec4230f820fba86dc6a5015a0b0286cc5c70b9e150a86bc82f0e721f5a86ac6210cd9434e37786eb0c312aa624c850d08f128ee51d80b9155143468688fdb09023f52868c48308fe3f9a527ca4f01722ae2867ce05033e36ba866c4830c421102865ca6121962b641d58aeca197298452e50c9903a20543d650c783121632862c0370885430e11482330375110e313844291db250447650c1845208cc0e04879928221e285fc8ef10f7238c43d50bd8c1618343e650bb8bae245c48e899b12d6219c4998103043215fa85cc6d90842036c17450b790621ed435987d90dfe42d64c6898f12c942ce36c86b50dfd17ae2e988390bd522b64568896a163230c43950af81a620ec41550ad8f361e8c415502b8e3a049c3a0902b062d230e4c388c29fcb1ad435b8b968387070c31686291fc9070e77486251dd506fe0df822b038542ae09f855c870b107c1c250a98bf623a2853c031087d4296219805f01ea11e2851c0a3097142860eb81d30971427e4cd88b8a137174c2f581eb21332514442c98f1109423e0c481c0a11740c448b40d38f7a1eec30c40cf819e00340695089814612ea843c221020541f60e5859aa0f7028c25e50798c6241de34c86c8929725344a55071808a04bc013505b8f72073c1e9503588461f247d2c6e1105524a62ee84230f9620aa481c04908a123c633a87a490ef1ccc09f832a90bf0d14093814c90ab188c13948518c8e014c22f46cb80ea17f644c85fb9312217a09ac5fd026a3ea431a8f930c623eac8408e05113a215447688511f1217ec09a8fa9113a215447686ca90a3227442a88ed113621444b981351f5218d47c984291d9e00f430d8443026a3ea43198fad0c6a3e4c3188fab1d9e186c30386030982130c8448fa1097a42142ce871b1f4917ee26084c31f42084c84481351f5218c47d590811c0a17ec6b9803f109f045c06546cb8c6a3e4c2148ecf007a41da2fdc1351f5218d47c984291d9e00f430d86070c0617ec221847f098221dc7cd45fd826a3ea431a8f931d9e00f413186331f5a18c47d5861b0c12180c13982c920e2422a09ac65d026a0a9c76785fd0c721b2c7d5484b823a0332365c6090c060b2483890351e7517f609a8d731d9e098c49489031f5a197430d86090c0a18f436585fd04e60cc41ac8355068639dc7c48f5d02660cb419583d703263cec1638e05008a08340b881c104b2106436180d28bfb04d46b98f93090624a42fe8fa1085a186c42746cb826a35cc7c984830cba240c31e89290bfa3e84216861b0c0e180482d884b00ca11dc23c850d0a3a1b2c427c89d10aa23b422046cb826a35cc76782631252240c7d6861b0c1218143018c99193a09cc198835906aa0d0c3658e771f123d743f387f302660cac1ca882a909704d46b98f93090624a42fe8fa1085a186c7cd805120da212c47880f900ea217c42788e9088141b6473844091e304d46b98f9b00a2197424c8f930906240c31e89290bfa3e8421688f1203e13ec388853ca0b7197448184ef0c791ebe3e0882a8f571ebc40b87aa925300bc76745fda0f6181c30185fd085210ac7c98f9b09aa21de28384ba8bfb41ec09a8d7312063eb430d86070c0617f47c986391d9e3eac26a84bb05aa3814023887704c609cc169835901a23e241068e7690ef225c42588f1210e141c2408f9a8bfb41ec09a8d73090617ec473884b11e2181c30185fd0b62421c25d45fda0f6181c30184d7097917ee30d8440826b04d42fd906d1f2517ee4818fad0bf61c6c7d28135003a181c30288771f42028c2ce8e050aba00dc2ba89031f5a1c6c7d2859d0bfa17e430d86070c06135c25b84fb0a0e3e6c23e844108b2228681688e690ef04d443b8e0501423cec21c800d125213e476782c511423e22494c9030cba18f243bc4391206197426289290c7917ee09a88771f5618e47c985fb20b63cec05080ad2135416e2fd88771f563b3c82d82c51f11416e26087110ffa1b3a450c1150426034a2fdc8771f5618e47c984291d9e098c09a861b0bf610ec473884b12a224a470280a301423e8479d86930bfe190c45049298c36240c7d681350c723e4c2fd843b11da)) (q (ReplayFast.packedGroup 6 0x108c8da51eb8082433401351e9a24a17b28f3c65508ed47962a28572a3c722140f751e1830e06f28efc931128d47768d28502a3b7405c8d151d9927225128ebc0dd020547568c58440a3a71b5c06e9094a3a31acc8d351cf925e250c2f6519f8392467a8e6c8b90dfd472e0e881d3004d467e1ff919ea39305d40d4490190e22402448c86d1121471e49c8918a38b258c37f518da31a04128e1c1d521b9470612885eca37f094c0b090c3042946be83a8440a17320e412890ab0db2036c4a18949213e21b44b490b9235e040a8dec8670dae127448b8502a3771dec41551b9893a46de36f8502a36b1f141f691b38e5a20aa8d8c6df05d146be16786fea35b19b48d5c95b11313e8e7d18510a3531f241f751a781b61b6484a51a5a272040a47fc94711fe12128d1c0db020546860e4919f8f6e0f528cec69b0579409e2ef9026a33705740a88026a3330aac1ea5197926215fa8cac0710209464e0b081bea27f44fc37f519184a201c48c7c5ed223206a28c6c87d10d5462e44f88eea03301c480c5189a02e17b28c3d09f10cd461611d81b8a3071ee48c0c49d0b3545fe80983a0a2fb0394282517b8d6a42528bcc7cb0b5145de12580b9215645444a4822110da040a8bac45522e71dc40c0857ea2e3061c1cf514d8dae45328aac6b31062072c3da849d0fb245542cd488f910a223a4cbc88b132d45be0e7916d8f720f528b5cde705aa3d4a8b4c1ef2266040a8b3c1cf0b354596116823b0375458e0c383a0a2c320cc35d912881fb44cc07e515f8dae140a8aec65908ed456e3da859aa2ab238c4ca5151849645428a0c83122aa42aa4cdc7b713361b641558963213e23648a082e8a2b3427c1744703910224fa37ec703100a1bf28abc24b0bd945564a2894912e625a48a9c7d910161bfa8a8d0ab213207ba8a7c94b117d453606e8502a29721b40825149a27e1c028a3c1c903dd45160f790990bd9450e35b86fea28308841ea513f8bda44f64a5896ca27742140825139922e219a89bc6df05d544d6083913390da221a898d02511d544be3da8598a16b42d43ec512d89e2033a895c23b038144a62f691278fb244964b98944a24742ac890d0170209447e4a585eca22f23b444950f9804e05540de50f792a6250a86fc251017a406680c85eca19b015402b8244a18b214c44950b3916a0b7a843d08703dd429e80c90aaa137089c4ab509582061bfc842c87112dd41f61299116a0db118c2c7505d8f6a253281fc0dd020940ae41985eca03f04fc399832c8caf09bc32b4fa58c5641b2098c0450261269612490f89347174c82e49a184d240aa4cfc24b2135266e41890b2931f18b4842498d884e43da4c4c4c92189261e01890cc93031ef47d249798842437a221c429088525ae21490a6929b175483e49418856407a42ac26310a924f601f909490bf00ec42f48f18eea23c2472c26d207d0c46134831085d3108417442b184ce0ac2256c42d09591166215845888bf10ac22f4387883e0e1a140c265050109f6132827c84ff099413f427b84ca09ea175c42105d50b9621082e4895710b42554389883e0e22173c42105cd09ce1318272862f09a418b431384d20c4a21fc429087d153e217854e88b710ac22d445d88561172230c42b08c1152e217854a8a9b10bc2a645978baa165a2cdc5d50b35140e2ec8502911b239444648d391ca234a460c8e511812206472888090e323944384227929a089a444c94d111124564a68914923f253448f48e3929a24f2437c94d10dd00264718008913f238c44f486591c62192431c8e310c5232e47188ca90a72504429492b928224aa4b4c96b12d124764b5891c917b25ac45e48b592d622d2498c981126123fe4c088fe92e7263c4c64939931e24e2488c98f1221236e4c788da9167263c45949539336254a42bc99b10ad24de4cd8936925f266c49749179336245a46cc99b11b123364cd88cc92c325844b948d792c2235a483c979120d23564c488d492a3261c4a84849930e2122491c9871245204e4d08812933b26944094999933a204a4abc9a3102525564cf881292a7266440945ff92a617fa4a8c9510bfd22564ab85fe912725542ff42279126089a448c891044d223644a822690af2234113400990ae0022429c8530011213642680089093212400443d3883a0f4a1eac41d07a916662ea85988afb175c2be45818bae16022bfc5d70afd14062ec85008a0b176428244a9885a12a2253c42d094d154621785508bcb174c2f245e78ba6179a886c26d221943ee21190faa18f177c86350ef84da43ba872c42321c942ae12885eaa14310d485050a3886a428a844c733215541ee21a907aa0cb10a4832506384de418a82dc41d20b5413621a908890a310ac42849038862240a820c43120992c4e211904085f7109c17d45118bc2144215dc26d05750afe13682be857b09b415e44518862114225fc435097d12e621a84b8896f10d425b45dd84de2c4a1cec42507390e8621283a0874710941d143f188460fc21f5c42307d50fa621183e8852309ac14842c184da0b02193c26f064d0cae137832a8abb10dc2ae4477886611da2c8c5df0b21163e2ef858e8b1b177c2c6439b884a0e6a1cfc425073d0cbe137832e865309bc194432d84de0cb2161c26d058511e6219847888eb10cc23a4471886611c2239c43308e5) (q (ReplayFast.packedGroup 6 0x227c4ad807710aa19b40cb8331075a1e1c1e48ca28e3f256c4a0845f0e461c8438f80770cd619b436b9265106a24d44ab4ced805e0d0c42a4cd98c8210ac67640b797be4b8c05b861b0c6a18ec31c8427084a180414880590846180c00a82c30c0a005c19792f5009a4bf497b8cd8a5fb312468692fb859231c297bc423084e0b0c6358c43090200bc97b92f98592344a97bc2670c8210ac97b8c830686215444b8ceda05a25444a086930d2213ec25d8ceca5ef1c7464152f597a22ed4979c2c9176d47ce8f9866ca5e346ac33552e9852e2f7a684c00b08a102de05b8bdb97be0a545e340b7816e2f7c0348bdb092634242b68c1b052632640cf8a68963b4ba458e4bdb80d24b8c2118425084e240c82084510016003400780290522182c306864f05860cbc5ed8cfd19b2310c60d8c6b190610ac02882630c4602541a081271092225c139511f8c1612ea468d11f11a14ba61d58b4c9a1308f411781bb25d2240a05bcbdf052a4bc45e380b708a20a54249856d25d24bcc2b58c1b00a211ec67e8d090c824bd430f895f0cda0a4c96f52f5805a1094431889f00ee067c64c83c90662215462152f38846206c21288250f0e1e943ad87470652306c23d802d19fa320c6218641068246b631191ad10a94bc65ef92efa5c63362976c02f10a94ba6971823d084608bc2128197037615c40b3920519b22f1c23d805119fa34246418c43068600bc97452eb868609ca974c85525cf17f403b52e585763172829c2bd18b92fc6093834120a502de9718423084a109c005800d001e00a40248043008e0a44305860d0c9e0cbc5ed8cd90846109c16180b718120b1c60640b7978e10ac2118425065e01442b58c831886098c1a08127016e2154139862d1a1d02de44b889d109221e405b814c97b7108c21382c317fe2f5c5f78be517622f6c5f884810682014425d885509f6225c816894097e32ffc5eb8bef17ca2fc45d88bdb17c210ac1348341024e014404d885510a62272971c425084e4b8632c806505214b7e64c8d090f1633f296ec039069a067c82952db8d061e9296cc60b002a0a4283dc69920f54b5e04892d5802a032a95bc4270e2204741815295913e09ca62dc7130a713156283904288b3190422c4c538b3a41ea613c05b08ed2f7e6138423256e4a5462a8c5305920b1c62d8bdf25a71ff41098416a5a31c3436752cf8426108c3fd8416a583079496052cd95860eac52d52cb823e024294acc2725724ad494a52c988461094963c13f0e660cba962c6990d894b0e0218450a5831f3c20b44f789ee114295bcc2705a60b1495b52bf96e20eac58852bd884e4aee3898302a573108c21392a8a56f316c62992b58846109c8ce52b3841a1042958c42304261042957c72906514ab635282c2a557108c20952a981420aea829c14b20a62152953c78707914a96240864100a2117a951c03902964a868298272a53f11f432090d4a53b00f492f529b8c9a11da94cc723025a153a94bc73f12c2226a94acc5b05aa2f7a949c71d0e7d4a463fc8412a51f10743db8952a51b094451651b38e6246ca945c7b70fb14a2605d824903dd4a1e31d9040a3fb19748fe8498a36f03948db5285831206ea941c94b0bc94a068f487d2a417094406e920b0bd924ce06e8933125e24744a18505100a470293fc02f0c5a0d3c93ec0770bfa09ca93dc04f006201dc854843ca4f3093c93bc1a510fa251c2f6527590761d4c3d4512590664492939c8430f5149c607380e9004d071e05b81c703dd49be0e487b707a549b63c083a2a4d716f429e526984a2475a933c77103020e1a8d0c40705564682932c1770ed215f2931c4f30d9d4986182873706ed497e3178440a4bb404c013831b073d496e36b86fea0e302841369070a4b3092c0e59144a4af0eac0ba876b070d3f969138538974b3f945d286bb172549560c98590a4a71ed48945251849e06a2927c7690f1d04f60e88214827304f409c82449fe33fc471984c51fb945b60e5916c95171adc545524d8aa61622925c16d04292c660ba81771631492641b918f849e463a923c1d508120852922c42303aa0912921c1d507dd472603891c892eb0a0c17d473b92ea1cea901c18124054906155916ea47f1a2c153523d840604ba91dc331240a3d8291cc0a1246d47be8f7843ea46f1a6c15f51c3881a470a91ac1d521c948ce11a910d07dd47e61ea91f903dd48c61248831017647428e2c9532389421e124886f1112421a916c0bb245948be06e922d849248ae8159229a02e040a913c4770a21474e41c825123a548960aa8165004d22464488102a44709448c48104a44300fc064518d84920514038918d0355487e2a9858ca26b44d40f445e98ba605dc2f4521d8c6e1d9290dc04f0501486603881a8a42f1a8c1605215828a091c0f65213849640aa908c7b50fb1483e0208090a41b062c1cd520b8a06482648e8948a40f25b437f520582660c9a2c7c1930b1d44962f691250fad44a64199128a4071dc41c250f9a1f207040df8165202143e603f8085202243e2900c01702e1465e41882490d6a02e484a491ba32e246a8ffc88d124147f6034810496631edc3da8b30a3f7265c0f751f9911223828a0c6b5228147de02280c8a3eb062483651f392b617fa8f8c55320bd219643288eea3230e9c8c851ef8cda47b64ad88e8a36b) (ReplayFast.packedGroup 6 0x1d25dfc70b0d15224e47c88929757239c22046afa10623da14cc167037109a62118425084e02de15e92d90575016605b805904d2188c3108c3684d3332c3178c4880b302dc5ef82690e42310c02c8ccb007a4b8c66f8273113a23b414a8bcd08fe110202ccbdf016e310c13487210d5e2eac214803d04e62274476898704d21c84621803d04e622644ad92e3084a109c9858bbf00b20a6414886010c1630ec37a86c8987719a4335878b08fa32525dfc03d04e6227447692e3177e11f42204bab97be02dc5d58c3b04e52eae5ef92e3016e32f4320889912b62eac334866b0f161204648829917792eae44c895b17be4b8c05b8cbd0c82109421386f5175619b42408bbd00b20a44620c6010c161b225d5cbab17bd1abe5ef80b725c64c3c5ef80b718861abc134872117de02dc66886370ec22f7c97180b7197a1904620889912b619ac37a86ce988310942138273005e2ef43668059260930f663182c5194d30ee01792fe985f108c2128c2982660cba60cc6f50cd52f0634c904c8d5f310c13487210d5e4bbc5e08c2f19f92f4602880769783206c4128ccb19a22f045de829919221e9c56ec78b15d924d601c819f24f91abe134872117a2306435792f719f91abe03487370d5e1c849718cdf09064ad463392e315ba24d46554add88460f3424c8adc98334b8c6148c19261130a614a8bcc983330bc5e8d2e3197a332c97f8bc18c821094017848100a209cc44e889910c2256c03b866d032e1e1c86583c919212ed630887648e43108c19893150e4230dc63e8bb5067633449488ca69777065c95347218e42310a49ac7f925551c861988bc10d5e0cec19a872117764aac01e92e312692eee01e92e30ff224d665a8cab191e11f422092fd05322eea390c03d25c6338c6878ca30c8211f414c8bd300a21c8422046afa62a323421192b518ba0b149488c7a84d324d43578331262a2ed41348c4906863222134c331262a4b8c5e08c3b189a30b438e826897830cc498a8343069e0a4c63c4bb5986e0d0c63e46af926a4b8c3578cbd199630dc3208295177a120401782731132256c3368bab8f160a4c648471fa35619a2357c93525c61abc38e8c190e3e30ec6708bab09064c1c6768cd5113a130c476896a97574b8c670930d18be2f0434892f518cd1c7e60c871f189a00f497b8bd105323284139878b1132256c94f471f98321c746178269852a2ed45d5864104d210a420d871f187a4bd461486912606224a357c429126a4b8c3578cdf18923434644803d259233dc38d8273113a226c47689610882110c4c4898f08fe130c5ff8cb5179a33a401f81170146084c06546af88524b8c6208c3b18fe3384131803d2592335c38d8273112e227444d88ed12c2261c221874126161abc4a84c4188fa2ee46208c4d17df00f45f74c41a59211f43208429084610942138c2f18821c6c66c82910c161834197801d02660b0c6048c290076099c34891170881336623e842908461094213804d002a005c02c832f176a18444c382c311ce30a41338cd8985f00f423e8befa3aa09ca49ad2e30846109449a92fb2622414c1988bb917de005c02c832f0e5233446718bd3189e344c01891dd04e52fbe829833117724c4c2118425084e0a44306832f0266048c19892e5189e30241af90f1185e067c5f752e5807a475442a4bb9a5c631f463f8c2d191600f45dc8854a0a7108c2139315185a322c972860b0592414a5dcd1dd052a2ee2972c423084a109c148801505924b9298ac423084a109c19483270c1a005c14852af8846109466892af18f94c4e211842519a230dc6678c7d05a61ca41948363194d4c46971930fa61e32f424092fea61f4b8c23e848326114bee21184251892343c6868c890e520ca41b182d3196924d649a8ccb183331246868295179a4b8c66f847f007a306467484c312d623bc44f829304e60cd464f52f381420b0a60cd2f525f524d649a92f318314bfe14a8bbca5e74bcc14a8bd0a5e74c349798bc1852a2f02979d2f5052a4bca62fc03d08524c2c1348423112a227c42a833505924bfc86d8c5f05322eda986c49b25fd4c2e9718425084e18fc320829100b22efa97fc821084620a4212842725fe182c3538291002a0aea984c295177d4bfe211842705920af4959c295176d306649a8bef852a2ed249ad2e3084624d497f8cbd1876338401e8483260e3354261843f11de227c42a833106820cec16a8c1919564acc5f75307a5c64bd41648c66a5ff106c97f8c371756313438f930718791c7e018864109020144215826909861a3c21f88e711de23a4816895110c61c7a983c641085609a497a8c290d224c0c44987230ac23102982c60b05214c0e0188481260323b422051dd8062120444e88ed12d6132426191dca5ff331497bd2fd09024bdc4b552fd805e19042408051084e23bc474886312b601d433580f90dea0c0a97bc02f0c821204028842b130e239c47788e9205a218c4ad894100ee01d4335866d049a037405e88350d6e1b5c84a51dd8c8212040288897113a2264816886112b6250403b80750cd6093406e86f723b932de2118855058e0cc41a0833b1802308c9598cb6a5eb108c21392ad8d4a02b416149358846109c6688ce3189e344c01e848300a219041648c750e4225ac26484c3180a33bc05192ac8e43109447788e910c6)))) (q (q (ReplayFast.packedGroup 6 0xf496482a102460d64139889d10f223b48328441098211ec5df81e520c2053c64b8197033e2f0c5edc03f01222f4e00a80cc824700f40918bb704e6227443c88ed029a42740f28bbf8982033a5dec03f25ad2ee6007801d01952ede211842506620d34194872919452eb610980ce80e719a4039811d17ad01ce02c8bad01f2106c01e812b069a09cc44e889b10f221844b08073176e2ee402c803d01f20d34139889d10c201cc4768879177a4272091c12318fd2ef6260834d007a04549648423084a2f0c5e981290e52053419781e50b252ee69648423084a04545e181290e3641840a5873f0e82067438cc3ab0e320ffc5814719860a108c21283ab160607240f7888311b20f4c93787190e812ede02c803d01f20d34139889d10c201cc5ff82a317612eb620d803d0cd204ac964811d17522fd45eb8be701321c0c602498f8bae153a4c1c64d0a8d02661ac8098909f18c45df470388461094394835f0651106e334812b25920c146658bad17d6330460a80390e064af44c7884f013309cc38d8129085e0164132841b112e227444d892310f225842a7855120c2052c39f87410ed205dc3da81cb048e20bc3c9904b1306013c4718227109202642cd484f81f200e45f5884f00b1263e07c83050e0600e402c92af19a20d7c648884f84e622744308073022a2ef2039c04f033e01ca381c33106b24aba334c12b0846109461792050c220d843348beb194e1c0c1628c628e434a544bb466997f21094211920506c230bc30886690e0631ac16282a319691c5e30286110d991c0e211842725e519a62128423240a0d741988c2f0c0a183480486688d5713c42a14669807a09cc44e88ed1036209422087a908f6016413a82a70a8f1c4c3454269809e01da095c05904ca108c2128643025610a401e8269201230bc902871706620d7442a8897113a226c44c895111da25844ad8547180a12845f345478cba4adc96f80590c8619a484e873f0d56344a250c78b0e7d09a660d812b007a10a402c8643259209942a38855112e227444d887911da25841349065130e33cc49181290e3641840a589510a9e154439f8741048e05dc25087b5129a1e2c38181a884d300f442a889d11da21e421492c9084610941348bf5180a04a439489870882052c1978bb108f6065c348c00f002e4b2a134c03d10aa2274476887904d24ae421492c9084610946348c7502521ca40a6909d130e0cbc0f284c1176e003c00e884e84d300f442a889d11da21e41348c790246053484e81e50982164a134c89d11da21e402c864308461094094814d213a07942608269065e164e007801d023a032a134c7170e5209a22a3c423084a109c198835906a60c9c194801d0c221ca41618c7519720b2420987fd1a2509a6214805904ca225c44e892312a223b42a886910d2642742c98d1319de130483d412b860a108c212812b066248149578359182904ae9648cc1085e2fac02c864304ca108c212842702560c9c90283290246007460a87170c2200e4161885518c6225c49189510aa21a443498593199e32fc273907a82572fac09588550072305495c8361187904ae5f58427113a226c44c887912c2256c1348bbd256e04ac37a85468257333c9648cc100b2190c21184250cd619a423d812b19a20d943948c15065e00e400b8129007e045484b80908a8f0454181426997d609a422fd2b7199d09a602c864300d222644ad889b12c22fac13486690dea047463342698cba016413a812b19a20d7c153412ba59233043c5871b19220d6c4c78ca680b32f7c6218c710c462f6c0178ce10256016498a833110aa22744768cab196e2faa02cc12b19c209a46218c710c4601645ef8be509e62ee41989052825709a4621812b0e424bd422f82c718b9117e02c812b0e42136497a8ce118862f6c017806918e2188c1318bdf25c64b2498a833110aa225c44e902d11da32ac65e8cd719aa317c6678cc118c610ac320845f10a61a442a3472199c2310c5ed802f04d231c4311805909822f7c65f8c81090625ac98a88ef0662227c42a412b988609a404b812b0e420b546454721885a33846218bdb005e01a4638862304c62f7c97192c9262a0cc442a8897113a40b44768cab197a335c66a8ccf1982190422f88490d1e151e2a389508257025c2168ce118862f6c017806904d231c4311826325d22f7c971841b0d521c8442a8897113a2264816886111da256c6558c7d197a2eb466b8cd52592190422f845d17a2212403a866b0cda33040bd86d709fe09340958835044e481a134c26919c313a402c4c67884e0c0a134cbdf196e319c6708bdf04d2310c16392b298cf310c65b8bdf04d2337c638862318ce32aa66fcbeb058e318a65bc4f100b1319e477889f17be09a466f8c4318e2188c97492e325fa21546338721059232da670c2951761337e5ef8295188600bc01a803d00b22ef42768bb098e34ba402c8cdf18e213cc6864c7198864ba45ef82c918e1337e9748bff18864ba45ef82c718e309a46384cab988600bc02c84c1195610fa66cc6410cd5335e5de8051197933565de8481197932ae9748bdf25c6120c23f8cde994309cc8c5843e80b32f7c14b8058992b2c141d58b3e991318441614c7f825231e6211842525920cbc3948cfa98bf025404b8c6325ea32fa624c34f04e530ee01884412152) (q (ReplayFast.packedGroup 6 0x486e3ad87aaa40f1b5c63451ff878a06f28eec1cb23b947b612581eca3bb092c0f751d5906e493a8e7c71d062946c641b824f239e49928d5c47d222945761af832aa22f04a495147658e521d9282ac03920aa09ca876c20d21d9442e1eb82baa1e30d3413950d58aca1e92853c5cb0a71425e00e800f0191422608e90eca107188c1a692dd000e24d283dc4890a8141869788272a0a71fe4363504d841a47da62ec03918b9412e2ae85729b231d4c20c48758bf621d26c5d01d10b93576027866d205209fa69ac0a1057d34ce43188fa9a27013c93e44f78c72011c27b4d0f8142212a686c47d1991342612890a699fb0cac1f84cfb823a412267bc3010d9d33ce3218641197133be8f690d499db00740b84ce986060a4c17d4ce3826605c2333c66711d13386241896a99af17e439f4cd58ffa33461b3841899971a6c1604cc5823e14ea424c5df0bc234242394549909215244a84cc184a244a265fd1ff0a0532f606e92229973177c2f08c59220e337265bc133065932d634d86c6995744f437f4ca785da0a42333c95b0ccd328e394813306ca0cb264fc7f70ba1325e029864708b9324641b8c8f8bda43cc3c94c8d82ee093c41992769917131484e4c8386621062640c495258515e62b787fe8aef02b435284be89ff1ca419644fd8af215dc27f84fd213531fe00a80c881c720142f640df81be038c4244c7d87ae104a0a3d2a1028d31ee1eb841098f3052c885874098eb03948d84c71841e033a634c8392156319e89e870098bf10dc8444c5d86b209ca629c05b08e530f641987dc984b1f2c0f083ee983743cc2f64c1380ca45724b8c40b21c9225642087ac8f5f20f43d7444d87760e82014cc1b058e11341688029008600346ae82c107ae35fa226c895182618b4612835900521c6c226844f0086003416a82c71ace357416083cb062e230c4b887410f9e1b346cc4c2f80a609fa612c043009234ea44ac04900862252014c043009200a444ac1291a7500a60218049005234c416a8d3d058e1a6c69940298052304a22bc7110d9d00a66298c1b0c5a0d640218c2f187a3094346871b089600a4217892d12ee22542a7873f0f0e3174320845704e6182c44b8849012e364c4278d9098bb112c005860b0aea11dc0218d8a98a700a460d862d06b24a5261ec26304ce354434d8d40985f010c16a8d4c984b306c02186990d4a0b54611c2c71ac1306e0218d4c982b30541a183451a61305669a83591a85304e0218d9a9823193423a4c0d8c220b02495c3d721b5232649588c8980b0f5c1604c018ffa30020f3c35703ce4182600c69b0d992ffe34d86c897eb1c443644be78d4a12f2451c8a3062d2f96321804f04fd2f861eb832c97bf10341964ba9812e1a3c5d44bd78c821204028845c978f12047f44bb18c86486a5d7d02110992ea626384aa8e070e2c19543cd899210fa187c78324a90b0e30186010a0e11d413cc015097509de01a802f1a4504ae810889880e7310c0398cc5058609e45d78c8302560cec1a08c12825732bc641862f007a10a402c842504e6227443c88ed213a1104260847b04ee1c0c1be8c1b024e05340a581e5032e32641e487a119fa261c0958bc684ef00f43178273113a21e444b889f1906306c2148127029a1d8446184270ac233cc3918317062a0f341ff8c6b04ee2b5a13cc377061e2ebc13c8ba918f50a960dd82a5037909e6317803d0852108c5d88c251972049c1398897113e2b6c38183cd04f231d25d8cc1b0e3a18bc01e8059084a049c5d88273112e227444d88c310f2258418a814b0e7e0df40cb87870792323a5d8c1270e3a18bc01e8bb104e52ebe5d78be89763225c44e889b118621e44b0831710be0ffc3a042c3988601cc1618bdf17c22f945eb8bb118092f865ef837525612f7e9678bf8979b18bc01e82728587310c662862f007a01cc1618be517ae049c1a08bb1180a4a845e64bb18e3a0d040938bb08587310c03992b705852f0e21192d285874ae41618c0d0592308a161c2c3061e4ae45ef8bc325f231d25e1c12717852f7e62e82c919150c3e1878c1106b23232161c36905852f361b48423084a05340a581e5032e10543a983c897871c745d848a39186225a20dc41b112e09cc2fb85f3062a228c13e441ba03a230c20d4bb1807218b45d88272976f04740674bb18846227444d887912c205349608740861f0d0c1a08c248587108c10987fb082909de02c82650846109c13b427980b209942118427061e2af413bc27904ee2254424868d01260b0a5d7c2c505a62f8495a8c0097530b1495c8c5c8e3313946294703884a2b62334c85911dd106e13e85f9062904ae08b8bbc824721244394099891e1a2a039cc4300e618bc6624073a592108c212812b0cd2106c01e807302462fd45eb8129013230143948703065e2f9c5db800f002e09cc44e887911da052c2208197033e11ec0488bb08133106c334812b00e6048c5eb92c917ea04a45d4803d084610941ac871b04e6026444e889b10f225840a5814d0e7e1d04123871882474b2460d812319ee2f0c1ac8129175e00f41398099113a21e4476814b029a41942208197033e0794260847b177a2f325e1d2c919ee04a401e8423084a343c3948703065e327c5db800f002e09cc44e887911da052c2208197033e11ec0488bcc977f003c00e80cc8247) (ReplayFast.packedGroup 6 0x4f6620b836ea7af1a7c15f53d5815209129e3c6b7278d4f4e329829092e3023c9df439f863225c4119839ea28f4df48a353d180160054068539da73a15ca9e7c4831a514f36136826f13da4ccc4e85387802a11d2404c739106e20224d1c1cb13454bce9c385ec8f234bcc3c849778d3e0af242dc945043e216a42cc85912ed4f2e02b8194a7931ad435b8afaa78f02fc71953c588120c8497b53c38ec21ffa9e0c26f0745482622a85ed241245f29dfc167277b0f040df53bb8116061c1dd9030a773183430886f2a5b30fac96c83eca76f077415f53b590664d0e0a29342a75f4ebc1d153b38aaa16329d8c3c30eb649ca9d7c23307e14eb62318588a75701140b853a984d609bc1ce5343848e17b44a3894510fa22149a181a4901320242f653a793161f5a977c6490d154a5634a86c88ddb1bb494a511986420fb27e3d11903453a2e7e392ef1f7534ee7428e8b08fe34ea9d1c3b527450a161428066a7470a0c9d153a585060ef49a453a3863a0e729d0c58d0b12064423a539f886e10cc2c4539d84de10dc3998618a7371a243d6539983fa0342777c3571e01200e1a28ec08f2b3bbc23f8ee68f231e544018790a72f15542c453958aaa417a9c9c8330bc94e4607b8244a71f092c5095363817e4d8a404c947128a25fc4b9878f1012435a9c6c24b0bce251405f888523b94e2e2a285a8a713029415f5183a306471e8e391b8a70f25144cbc0bf110a451a48dc0e50302246a0f6c7b503961f5c4cb81ec923711543b8891aa6bf02fc200935ea62b0f0c98a5379876a4de29c2c3d705794e0e41b84030d761ce43ee5381906e17b29bfc01d002e03da9bed0990bcd446e88d85e6a6f30c6483f51e983260e8a61ed1e918794cb67468e49090207ca2bec1810af943fe29386ce9d2f43fc2f64e8d9d2e3a349bc8f04a54b01449528d339a6601d20f9c1f326594bd633292f4a6f705140d25379868a0d647615377a63a30ba48dc91b0a0946060e59180a6eb0ed41bc537382ea463a9b8c0bf228d4dbe11983a2a6db05d41c2484d8bf621328a3c24b07f6451a9b3c83726cd4dae22a93698ed215fa9b3c24f11a14d9641c85e49d1b3a5c7274e499d1a39229b1c24b0802451292bc66525e14346111850491a3234492b5005a1a240129b0c40115453b8624184811dc14d7e0a281aaa6bb19048d6535b807a42729acc375063e105a9abc12f03294d565b692f5161d4d4e414882710460e8c1f18244a6a31dac1d58792a5e320e497885eca69f11249a6c7630c794d2e23186f29f2304ec1224e039f2238246ff84c31c05118632384608887130c221487f835221fc3c7412b825609ca9a4c19307414d1e00b8090a68b3f7423e8fe8a65700bc01a8d2c9fdb36747f0847f1fd903fe2f6901701fd30be3238c2e9feb3fd471b84c51fc147ee09d932a982b072c8fd9210914736647ee847f1fd1085e38e88a283e7305469f83411ad507c61eb8374835707c410b81f2834f06ac10c81a6a687087c0f65341868637e299fc3d7082d4cf651183a914394cee1098418a67329cc1d68b7097c30d8c5f04ef39e0635442418ee89d7f0d1471f4e499de639241a28ebea63f027c98f53378086024277bcee91b96131477b53358d6a2d3a5bdc6b50d6e2dea999c1e107e14cc602792faa65f40a4335532d982a354a802cd97200a361a995c3d9065946460ba9190a653217403a5327905e1ce43c753258ed605d484d5323906e4c8612785ec98ff002c63f4ecd9d963b346a2531f83f603224b5c4c312d54c160229304a63b22a447c8850a637027c0fd80d0a5d3003497453199a9a3b9423f8eeca62f014461d48fd925e23f2766c47f1d994c5640c88230eb219fc3d352f5906a4bd2989c02d1a9138e622a857e9b6338e46d883451bed4c460d2821f03d14c3e099832aa61b04bc0b8530b8902120c7eb53098f163fea983c5c10b9614fa982c20d02e2007406453038272157297fc28307411136141844ca5fb1dac3c952fb806201d497cd0a912d54bde0ea83eca5eb1dac37d879325e725fc4b352f1929225a437d4ee391da3382707ce0f098638326e1cdc31dc6131c6df4dc38992130c6e152ef898a38520a6c0a10199048e091814ca5d3005404852e5826e0caa971c0310906013c5f28d8b00e94b7e02d8474a5bb1c740938316a5b302a415f41d183a205027d2c4291f4917a612785e8a033093480c44a18c3e12825f8c03917e124d61a68934a39309348e4499b87fa266a4d0c34513414ac632492b0822b045491050f1807243c2829c63720a5322e01b8c8aa35718848d547af88461eba0f3c03303cd46e607291b8a307073c8c152d7880e45da969c62f25a54a9e0c792a6889b061c2264277807a09da4c6c7c9131926262148988930f10a44c352d3807a10fa967c413083207541f84ce18c4233822c7c7830b1d4b06324864b10550e163b58384a57b17b49048504a56f0d341a88d52a567018c23952b18d2a18c430c52af8ca211d2955c05f04894a9e14483a0a5434a84736833b1c994a861a9833d1d813e1612a80e904893de6321827e9d1b3de41a183411d193de673583591ef13a5e74b8f8506b239ba74bc34306823a5a94fd1b306594a563748618a5231ad441886fea4fb037436b8504a4ef1bd42a0526f8156169425e526581420b0292ac83b0f49))) (q (ReplayFast.packedGroup 6 0x524663a91b7222f247c45f414f8c5e445a0a4c14f00060522a39c49d0dae20c435987b50df625b4471891f0b3608842814ff99ff212047f54f6f8252049c7b7546b907220cc5b9542b8e0e51caa03c62f28d54f1e35493c69f2320dc7c84b678f822d9a9d9c24d28551dee3bd93b2a7cb20d4a0347058e0a4f929d1c77d27454e963bc93a4a6db0eac9b653978ef64e5a8bec6df22f94f163e293c4a6931e0c9a45235881a48d22a4c42f0a9113f62ec84fc997f176465f4aa9a88a2aa2957c50d255d523e16a8ea69f8f093c7e3548d896e02ba9fbcdbd27ed51ee2d081e29bc7378c16a82cf1d55378e6f182c91b7d36f6a3d8dbca9171a7425b4f559e063d5471b547b85ae0b341698db69b7b51ec6de82c91bc151ee16a947aa91302a41f1813b03c5521632486f2a8fb118c2c74ca18c5e00f46504ed79dae36f2887c62b0076443c3a15479a8fa51e29b2d48528fd32ae41c8cab26c9521e18c90faa90b3a9c1678dbaa907188c24080510d9552060b381bea8ff3b4470482c71e7951ee16782d71d51346ea3d8d1aa8fb45ac75882cf1b8d51ee16782d51a8151e67a98e33058e3bfaa3bc6510a1a1bca88dc24f223534ae27786c89a4b349423e8d2aa8e713aca3954759c223b641638f429daf3b542628ed6a8e718e494a547180a64312a37c62b1e0951b63118ffca8d7189c3108f02a8d3188c314862f1fc1359638d871d1ac9519e38e8740a8cb2584a31c71b0e81346e68d82c91a313d561638f54984734b46118d50a8c3013c365516b859245aaa2fc6290c3a3bf2a2ece4d033e3b3a365c02f0d9609caa2dce85033e3e4aa2ccee91e9a0b147dd5457a0220702a29c2c51f994ffe028804f1e450a662e482989a7300e469c53f38c5209ca9e3c62703854e366c18fd11dba3eec0188ce1231621528a3d14715414bce54c83fb163d0a6640c882305320f0ca245149907245228fcd09f18e9451e1fd8b2485330a6404593be96130eac5844b6788160fba14cd14705320c0417e86d10b662d9a8b6c839278d2d9e1f9840b081e4f9c8fc8b6725e620d42f6894311b24f1c5648a9b16422d1c155916ca3f32d8c5928aa116922b440e587b9017e0aac8fc429985324e329f3d3ff27cd4bce5b593f3280e4bca709ce1305aa3b6a9fbce151e8a0b1c76e51478a6a451a92bc3fb16410346008801f01a1451e2df8301228e1b4492b8b3b1666299c59e8837049e4f1e35b913ea7870aac63a5147823a16fc18082990da2173492b93c327ee102c8a38aa116924f1c5b553c38da2495c2e6938d0816451c5508b4916d602fc35b86651c6d4e3640f88192785451e9ff8837228e319e2f5866518cd4d563328700a62b208c32893a127dd495ea2991ed969a1adc5b84b67969a2db45b3938d154944f60e591ec80df01bc0d448d1a6ca216e89e86fc853313bc08f812106020bf434a86c90c62216c1e08299054d216e17e83010d2a1b249f0850d0a3e148c31886390ebe4c5408e811f0d52173436894531046216c153827526aa4ffc41b913f24ae23448a3839f16214d565b58b4915422cec05f86651a56387c713c47f1c4d216ea2983a5076a4d549ff8837227e2d2c5519147017e102c42d545584d60a9aa29ca7516e22db4a28c24f27a5513e0b68378a5e72d2c55192f3164d451e5a58aa3164e02fc8a353d3907244fa42dd35527fe179c41b894924ae25a49e986ff060a2a8c1bb814310b5495e539925714cd4f4e9aa824f0bce20dc4a38949119e25a49b686ff16210a669e98298a89b1d543d3544b8c8646b2a24c7550f514ede87d93b721c9511e1da839ea88b10cc2188498a88704fc2b954418f6a072c2cc4827903e076441383f0a87f24444a253f7903e20649f293f70ffd487e90f85d08ab7076c2ad534b8ca24d2aa1ec5a9167150ee2e48b48a71707149c551d5906e306c8ea543988fe3872a1bc233047602bc80854358d3a142425b5433870a087c1e9543184a250c27f9ce35098e3fcaa18c0bb228950be0298280a85b1acc94543f787ee0fe4553495f90f6257aa15c247142550a634a86c49eb339d47ac83411d91216e12785e710b6446a647c8370ed2323aa0fd41f14cd509e50e8a37075a283299ed33d146d4f4e0c393d282bf057c874446180a61182a12c03f0121508e51b8a0d0756288a988c247028a4c42825c5b1209550862338066a5ab002c96a541f875a2b7aa0ece25090238c2a0dc47d19b1506672680351b5d3e464178b6e904f20a441381371f21505e01e80391d09505630786150de53f167088fc5098a3edaa09c65108f150462628e868ab7156c2d4540f8d6644a2a06ce51068a3b12a05c729065550265758b2707ee2a8aa03c83716d550161a18e70a80703a40335401802e11e29e9c06127a53c86028804f1e414ffe125824f14a54ff6953925ca7f73f7c1a18f70a7f33f2c7db84831afd4fde31992eea7eb18d49775339a6722baa9f9cb6b27e3093c53953ef8ca211c29f0c60127c14fb652e8a53080a29da58bc17702ea2c5a9f5c9cb13f61ce44ff53e98c863c829f3ca71048e2a829cec72927392aa6554865109314f9631892eea6ab2dac59d866526a94f8e414881f104e206496092ef27c3180c37953d39052207c413881927a54f7e04f809d04894f7602380c8a7b7002c00680f6a1a31da422a90d10afd) (q (ReplayFast.packedGroup 6 0x3422ab3c6f12acd45d64e987b522f227ba891c251224524ce22a893322e9559e219843501ea1442ab2d269230e31d281dc0f52075558e17f82beaac30d5476046838d0653b28f0c3bf23c1557e35993d2aabb07c41bc4ef784a649126e1cdc31ded47fe0c491fe9d133bac7cc834d1d11556eaad83551ce5556eaad8e53067e3902aadc33d06ae3b1aaacc7f10fca20aaaabc7590f55555632a8783184d45160e483fb017e451274bc24b1d2d554e1259128a8df19543bb8c26858713541614ee19dc251ba95ec24f2579554634a86971055553e0ba83ab24a14af607286df25794e469ef9390aa9b24c49b4554b9d2639341a18e6caa930d3c1a38fceaa8f1de493a4bb58c062ed2aa2cb1114e60e9c5755543869a2fbaaa0c18d2a6151a641188190f59501ea3494071dd2187477347518e8a1d4430c553f9dfa1e2c7805309a6123fdaa9ec5570ae554ee0c6858caa730afc15d86a307d954de32a877708f1156e2ad85d09783139c5e055359c9e0cf47615395886611a49ca8618a58b00ec21f44e389c64b125f7c62f17dd54ce0c495318eee163227ec42109fa45f2a97c5c9083123fe47f85eaa70309449c055058e3a0ce4a8251e98f0647a2677c48319de3382a37d46f1dd554b63e483f0aa571964149907f052154a600a800d25954386870866c8a7714ec1808538aa4f02b435282bea973029c28584b8a5eb1834302868a8b47168ca4a42c38586141c228800b001a447c23a52b98a0e11d291cc2d51d81469e8168bd69ccf0d0c1aa83591ccd39ce739834106a63db2739ce81067639ca681c779297132be05c810298d7092405d91a698870eac97a4bf983920ffc0f743f7951e0fdc54b4bc398862f0c95c8d03256a0b1c6354bc398864ae46818bf924722f0c6575239a572340c2139239058a31aa95cd52718d64ae45fc82d51885549e1648c42a377177c8dd5525a3660cbaa91c6050d8954860c9878305060e8a10dc58708f1041e1ec832e8203040410d8106aa3f107c0ba888caa3b08bc11e81baaa3708cc1f651d98bda47642cd54978d6a525a88cc7c5223150b6418942caa3302fc35d82de987718842418c3aa74f216c85543f987f24e9a8acc21b22b2258a9eac2bb014a4f52a8bc7550f5554563bc87acaa27278c4ef8026a99b04b4a66551194d22c1c1d38ae0aa1f19dc33f8618a6af4d5c1224deb8c2a182436648659b960b146f540c190ca0302a86c60f0c121a2aa52c2d71b7551be7708f7506823a227a6c62128dd2e9e35b86bb174d181e30986070d89378e300847699bf182c301868a999f09b4a524c638d0a21041de87ac86370c6c1cd4c37811e06fa5f5cde31e9a3ba41638e20975f2ebc13f445f986e333c5f592b918c60b2422f4ccf986e02c416a8cdf256a333aa85c6430cd5542680e827aaa0f108c212835d064d246e36f891aaa0b190c1be866d12b240744618281000e0c52a38c26528e1540e3898540a8c70a8c680528789da4a1a390c62d0e42518aa80c0a129ff083408e91f6a86718c438686c6987b20cc61e53a78e721edc417830707524e9c46688d9286544961259124a9fb1ddc2c44d2f8eae1d1c30c4c5589b2315268ecd1d1a5e0d0c68c514584964512a7dc64d08e1076e0ef81daa9b700fca6d54f9814e12eaa7bc18904a606eaa7ac1e10f960fb2836c77720d9076e0ed8026a9e70f140df54f1846a16a28bcc1e122f11f0e3e187c70c3144c63159130a9df227ca724693806e12a483a843e813717642ea809b0d2612b2a76c841296d53ae42194b6a0d741ac25654e98146011406654e781460332a72c35925d912a62ec85d50951538e2b18bf6a9c3083c8fb54df8ac633d2898c4412262537638d85d50bae152aa6dc0a3004d044e04f93df20ce044ca1254d9a04a534a253c5d90baa1a3c25344598bb2175c22c44a9812e12a2a6bc03b087a535689894d38baa175c094854ca9a3014422d54cf8c7213ac22854cd8e460c5203ec07d2061477e2f591df0afd4006212877910552f9e0568be69a9f01946a746738cf619cc30c4f4b8022007c0664f47a0020a42770d4cd06b20d0c7344d599e8e3d2c2408d589a973874712847d1c611e566a58ee10f29353e32c84749a97353c6a4847d1a95485e1ef9216a99b391c1a28ebca99746cc19454c98e5e1cac415519f848e0924507500b905e1edc8cf900b0fad1c9639387251055531e1248407017207baa62c7c107e144de0ab81692205327607291369933327464c8244a987203c3c954c18c621a2aa5fc7750ee61862a5ec6d912f152ee34d9264a9730efc8b154b78eee1e929b4c17726d1486612692188cfb19d433e54b58966144233ec67d01a552ce41a91c1128e25244bf89690f1a203c3804ebf9b420d146dc4ea59d7e3a92a58c74524a952be7ae8fad06863b3a03dc58500c611da03cc07b000201e2a56c409248552ae23893ef2953195441554a7a5821a2a0aec15d02a2109c881824503a6466aa52c26b05f5528e86d82fa8f2319943c89354850b01fc14254a180be11caa4fc6d926a922e636c82eb11724d5641a9354a1a31b5c41a86650e02259c4b6893121a152760c381b8828f00e40a3523f84d6183c304923ea1a3247c868549b95be100c5a054998c02182c36354978492101c05c8c14a92b1a8425b4c67906a319aa49c75324a9) (ReplayFast.packedGroup 6 0x51163158440a0df3b3c8378faaa5b7092c2f54f8f89023e3a6bac84125b535c66b8847d1ae93e7623f84831f3950be15f9478a85b210434287a6a7d70a8c90d4d1b90765132611cd1b1845235646a88989e9f120c7a7539f90820c0a9cdc68924354dae4a491c0a5f3210c9cd52f18ef20e82447c0db111e531a21ac0310869179641b85e4a45302f4934484d909a01da8edc251270202f48ed513da452179a731c145227925062e485388d5f187c35789409cb738fc72d83431cc5322e6459474a4630a441535209910a531a8e3c6df2411460e5f78fdca2eb0bf415f515b84a608548a1c233037942662b787aaa0bb14e42a18ff181d614427e4c6890f5539ce1e38c369c571b5c9784de7898a3f224e9c8e713a532ae24e905c991b1de43d44c8b99160b441628de69917371c1658eb098c708e441549ff9c223f344fdc2d51db127de16a8e0493e715bc73e49ef8ef20e724f5d01d0049279e81788e71915278e0ea83e893b73efc23e8fca93a718bc64540fd8356092407e49cf86aa0d4c74949ab9fe226ac7ec84c71c39272e89e909922ad27167ae83431f5926ae26189aa937b131471849b9833e3a124d5c4c91c55268e18c839d07362074a8d49998ff615ca4b5c56f1d0924e62df89198b821062309c2110b7e10622c8c20d019114de3bc8c628a63189c4b544379b0e363c2618d98886b4be403b4433903a20543d4421990765122012c647285d00863d3801b903a1ffa009c21913fe24e48a189c51332279c07286df086a27cc30989bd049624642e985370842009400d8021002610cc21b81cb0bce250c48b917d2372215c22a951302e627ac298859113ee1ddcab74999886a27cc30989bd049614dc8a189c50a4a14644fb89e312af1b648b64613886a27cc29b9143138a184c4f385250a3227dc4f186d90d6e32aa309c21913fe450c4ab861313a5255e8a189c5043227fc2dd89ef004a006c01080132306173ca8946138042184c15f91c2923314dc012801b0042004c4ed851f1ce608644ff8919127316cc4f74919886a279c4f9821913fe450c4e2849d2372460c48c891713a624e44a18957137a470c154949092af253440091568a6f08644ff801b0026009401085370b92544a29bc21913fe450c4e289ab01b610d44f982510bce252443685cd137a02ec0814435843216fc4ff443184a2040a10cc431043226f42e586bb13c510c63e7843513e620cc10c89bd139e255c4a2843112e6050c0b0816d0fb21f4c4dc89cb27d60d2c29b4957886a4e4c4f94431886a27cc41989cf086210dc4a289730fa61cdc2b9460781b615ee12892290bd914de646939f13d513f636c93d2886b08642e089bc8433273c8a189c5084214dc2bd89fb288a20bc30389a313e6086421a899911b6468221ac5d922e9086627e8247137208644f581892aed086627e8219238e15ec4fd882f0a6e181c8a189c50842273ca228437086a274c8bc89ef0baa255449889a313e64dacab644fda38e273c21b843513a645e44f781cb0af627ec41794452286271421085370c0e17544ab88e30b32456c48f899d24622234a1684fd13d550b60b99576a38f14dc4d189f322eb14544f349cf886a10dc3db9174934714dc303857b13f620bca229143138a108421a84370ba6092c2f689431296255c94791748c0f450c4e286d90dbe27dc28b89e68af714dc918860713e620cc8e389ef0f6a072c9cf89eb0496174c8a189c5084217b44d18943030224dc4e785990ef215ec4a98c630db227da918d143138a036c07289ab0a32279a8e3c5b10a6d181e2de85378f9e14dc38886068a6f14dc918942d238e14944fb542d93e6092c41989e32286271421a843713ce17b44a18945122e22144b991b9236e27bc8bc89d317f2131cab552318a6e27cc125883313c607943e78435086e26ac2f685d1128a45e4442947313a5471e29b89f3049620cc4f181e50f9e10d421b86b30bd625144b9956b13a645568bc85d08a6f278c8a189c5086a10dc29b83ff13a645e48aa89e70a4227dc9188523135545564f789e32286271437dc49d238e417229bc9e30df627dc29089e713c6079401080130a6e26ac06580bb2ace12742d589ee8df7450c4e2923113561bec29189e68df7450c4e2923113561acc36c8831086210d421b915513de45e44e9942d132a264c48f896922fa1bec29a89db08fa3f728a1c2fd228539ce29595129ccf399c739557984a24f4a90ac175083e223c90a5577886610dc2c554979062525aabad13323b93a5e41c81cb028a3a5aab9c6b5251555a636b93d2aacf10d4715547381762fe2a22c433086e1dac3b489cf061e27aa8fec90f1226245c4a480e30a0546f64369268a2bf0c641b8514385fe559c8fe853d2ae647f44f1956713ce27dc36b89ab237a51cc8af896d2285457e06e886f123e040c8af80bb093a51144de5473886210cc124824d137a26e404784990b8e19744ff9473288b16bc4f751bd81ba20d441889fb13fe1a242e39445137a01a41249569020a46f44f75573a3fa559c29f556f98ce27ea8fec9f72ace279c4d5956f0a8227cc41c82510dae037421884330bda2524436896923fa1c02ab8c1890b1555beab389e713ee1b5c06e85c5137a170c8cb89fea73f1ddc9cf556d8a4e276aab5c3ff251555a62dd89bd0b6e16b44f189f30176))))) (q (q (q (ReplayFast.packedGroup 6 0x7241558c75117e22ec4a588db233220042f649b5935a1bec4df89b5140e27041558249017231d48c391a2936b26b44f289bf0556559405c89ba935b1bec4d489ad01a20fcc4df89e513fa10344e882ab18ea22ec2dd88db248227b24d6c9bf136a27c42e9883313ca4db44e686df135926d64f8825101a20fcc4df89e5136a274428289ed2056494c4a18949213e21b463a82cf24d126d64f489b513f127a64df86df26da20cc2e984210ed6267446093c2936b0f2c3e780d104de104c0b689b1878647424d6c9bf084209bc13591e924c227a44fc876921ee4e0237dc6b90b7e17044d680d1082e141429686fa935b170406884170a0a26fc06d89bb13fa27b412480b90396040c89994c68df726fc4d689a7135e26d437d89b0a97f40440dd54a98c621b1a955c0632555421e05d90869ed7094c87582149e673ccc75d82c91ed54b9e76f83451d752eae2a48baaa3b303cc01345258396092c8ec44e18146011c27080cd0c721a6429286c880030004003814a912700f49738bcc88bb224c22e45518252154298ec8310d66484289dc24b22d919c6126807122764d52337d31d004917ce33885f30cdd194632894a8a96340e46174751852e0bea009c0130ea1521e009950e9a5f004c69754578026536a3e1c0130f85076e00981daa397004c8e55449802652fa89bc013226d0576009815ca2ff004c8bf54378026515aa10c013286d4ff600993fc8ddb004c37652b180264ac2938c01324e14976009925ca337004c8cd522580264892838c01320e1434e00990d2a3d7004c8f550f9802643e235ec0130d791b8600986e08caf004c32b50af802642ba069c01301a5404e0099012a023004c808501580264052013c013004d186600986189d7f3afc6e6472f8e5e167c2ae53b58026413c3518d2e9e37131c2648f1a940309bc1358a01139947fe3bb91ff06da1ea29cec2cf1d414dbe16482d51b9d4d966da82cf1d314c9678582c71bb14a961369364a47300dc21e51d18eb60dd2631c23718c53aa63028ea8a39b20c48e847db87fa1f6a8e4c3f32ab50196032952a8d27131434942858c463122078c0f10509086e32a821a820f04ec0834f4d8c5e3d328d0c62321e101f60c2807c8637062c18d516b89f22eb2881c773296141562059486858712241614fb98266541a7d2c01305c226fc8814f45883e4c92754c60d2739397e01e8fa49c5b1aa48b54df1880a4ed26f5c481254937861d591c8997f03cca104bf59ee648e46f943838c1218545fa40d18706173406841a5a6460eac0d2894687070e0c2df80d0940727e493089cc940343d44db49f593a207244dd48df928642aa1c1c38304de09b406890fb137e22f615589d08d7326fc1708302870709bc13680d121f627444dd838313e2047413683fb060226fc30486151b7a4fdc36489f50db220e428c89e5239a31d21c1c01f002203244dd826d07f6378405c89a881a303444e88383140226fc13682ab0d723d142778dea8d7309b450089bf05563aa41378f3303ca27f46de86b9041e397c093834120a9223e1808a02870726ec0688a0113fa26fc4e882ab0392468447088df11b2222445e898b298e1f6c4d489f50a4a31d44f240d184de09b41f481c503aa38b42828a0113fa26fc210801f04d600444f689cd1376175406889a901923ee405c888f1ba60e046f840d184de09b428289ed0baa38b44e683eb0f622804135936f01a232fc50089fd04da0e0c7a286b5060227d21c1c9bf140227f4210826f05c60c044fa88310d6a1f647b5838313150346137826d07d2075427980d0a6df2804304861504da4fdc18086c6940327f4137826d080e28044f189baa6db1ec43da87b727990e0e1c18952a4c309bc13583bd13dd38b6137826b04da0fac1f4881d26dd32fe7848e9d05923c624e1cf4b1bd638b24dfc9bf13e2270c17e8cbe93bf02f44ef51cf8ea61eaa762ce51066e3b1289fc445093132fe8e789c3197e26a44f286d704a220e413685eb227e2524354886d28f202c493451cf93860bfc4fa5167876a0e6a1e8c3d107020e0c84d4e39a98a1042716c26d184526fe2de89be940327f41fe89d0937f270c4df82ff1401333e11d82fa940b1edc24e916694030bf430a8cbf003e12ec3048f4b0d9216fc4fa86b7135202f471689fd197e279436b80dd1402465c4dd4a01893a16bc4f649bf93860bf44e189bf05fe32fc29e49bf935a170466789bf140216fc5024a01938632fc50086d701ba465a667c533140532fe07a86f1199d23e641886b50fa91f761378e650686390a3edc8312ae51b6e0b383748a0b0784a24449f84de09b420590fa86271bac17d41cf8fba20043ed41cd88aa245c4978505101e38e20d2c76b02ea21f4467897f034a4db43c7814324c106860e787b907aa0b7445a88de83331c7423f86470c5600c4214804f04ca0ce41be80251152229c81088f910c223b446385ff192e2f4403a843f239e0c4c36d849f01ba06840cc81cd197d19f60098753103a19f492a4d3587da0fa43518d34aa37304ca48d55522c551d632186230cd951ce41188190f4936563ba865a8ce7004c3e287c90ce535966b28d6b0e463652a38c64728e15136125824914655126137826d0f960fc27dcc249135103fe12580bb01fd1b1631886c49b0336046bd84811f71360623f847d1b01) (ReplayFast.packedGroup 6 0x3d2e118930c9e8f08c49c84f3f8462554277bc2311ded3cc611895589ccb08c49ab4def84624f526eec2312a49044e11881129b9f08c494f4db78462529a0aec23102b9344e11893de9a1b08c4a64472584621c92685c2312955341e1188f469a0308c48004cf38462419a66ec2311f09335611892c08f5f08c43d74cc9846246ca662c231247933061189244997308c48384139846204e2659c23123d5326611891b4990f08c4866498184622602329c2310ca531be11890ac98b708c48574c598462413a623c2312069307e1189068983308c48234be184624112097c231025d04c61188130905708c44154245846209125e5c23129924c0a500c7fd053527a6a2487a893a33b041be8e9e8bc308c40fa930c8bbf08c4955847484871a9405684d5097508e6118869f276908c611c847b048610e42f085df0462314c66e8d0d28c522f63948be09177045c63845db8872479211cc24304722fbc623429b89de1b3a121ccc90462176c2f084e9092a3312118cbcb053608c4623802f074a08e468582430c5a2fbc1398cc9113a15b443c89d1183e000493f4849800e051a14dc2430ad6311c11c8bef199108c6118884904862f2c62385db0bc20a6c45d88bd1a021c4c29f84f109de31ba45ec62f0472176c2f08cf325da328444c84c112b6306429f48bb8472176c2f08cc91176124c2748d010a7e4bb431186f51132256c66c429b90922f2c623823901f20a6c66488bb0926520c680429b909203e41218bcb188e08e42ef85e1087218bca308c59220e0a6c24c484984862f2c6238239109234044f48cdd00a22804664862f117a03e436548bd909234042ed85e12a05212611c85db0bc233cc45e92ed0c461b2c44c80f912b649dc33542439796177c2f0847b04863404240848319ba332427484710c022122121c47b1402090a5fec02f23592f4e27a90409403176c2f084e918b527c60178d12848711ec4f489f119b908e66598c4717a6307c11c8197179615b46648243197233744d7847b090627a468049af805e326492f42438ada33245e5802f13e2280492f4239935e321c5e98c1f0266090c1088c4704720cc49d58bfd05aa33546834cb3853e08e25e9cbd31a160d646234bd397a6311a637cc6f17f93266854826898df0b546834bd397a6090c3fd89af0662321c5fe82c718fa31ba5e9c243042628263fd8c828487090c2b78cb3188e0d4c60f42439a16090c6594269805e09a2121c355188d08fe00e82c084732824118c243047e08c411c8c98935f26bc60f8bd3188d2f8e005920097a715bc1a18d0a97a317246684bbb8082023c6714a099412311c1a68c1e941315bc685834f188d281e2418bee940704a41ac92a2940342a45e849eb93d6225a4fec75b0f5127d61d38b0e93ab18bc19a89d493a3090c11f8231047227424f8cbcb08fe33224f6c04102e127a62ef85e129f5279633c861893bf13044e449d5a6b6462c5e649d199322f2c0cf8c1e93932f34317918b26b5270e06e86d722f526ee01c91ac936b2d3453483ad15c126ce0bb9278935f0d0462349a9823a2efa487c6110c0a1b2245ec04f00a232e245dccdd09123322429c00b17a51d660e5849d099a243c48b89370a06202c2cd47499062101c35a87d88afb1dc42be46cda81a0d64a0246b99c760b1c7ab45918d7e1b0ca24450582ce53ca24fc7590e921862214c207209103ce07780f324491036197832b06b630921c0c4e5175909860f087cb184a0fb4a93887722f1006600c89a88047145c181401984c22724068801f0022006424f840f019210344df80db084209bc135826d13ea26ec4e880b90556008c5f18ddd1b9e089c1c0817322ce2732206c2491375006600c89fc804726fc15580d107e622fc47082e91016466200cc5050046006400f8011136a26a435c85212a2603441f989f126da0c2635d8cc0855b02e491542618d7226bc13083a5055a0c2450083a913f10c261d282af8d0a1eaa156c3ad074e280a130c6b91176214c28289af01a2182430a826d002222f420689b51e961b342c8829f0542270c28e8451280e2fac2148031136626fc13782ad055e275413082c926810986137826104d636d46dc8dc9009e190c18449d59b9a0b2471d4591935e164470549b58d72145c28248bd937e22f435c88bb0a0a26bc4d985171e9526ce137826d1bba37b41a18db6917726a435c85050a2e277a429c9a9137602e412489bf01b60cc40688419082209b413794c5038a22ea3eecdbb1c160d0c6f745918b224a922ffc3591cc90c363bb87a886170b3c7834309861a2ec4184830b21890c36454902110a60c342ff46fb92b62ec41bd86fa8b2326bc4d980d104de007c00882c706860d646f785910fb926ce137826d1e623a9c1a18f3e935f26a428286b9135e26cc28289bf0046006400f801113f2145c8ed9512936714844f849af8d7214142908517135227c400889bf0046006400f82512a2602f48d1886d0ea6252481589fc935b092405c9168934f154c2c548db8d6a4f4a45dc3f322d11bee3368bbb00ed14164d488bb135a1bec28289bb04a226fc46d80b9234621b44a4921313fa27443e093cc8a0b26fc06883f313aa270405c85050492468c50488690396478a46dc25101a20fcc4df80b92aea468a45dc9b5135a1bec06883f3137e269c4d789b30496)) (q (ReplayFast.packedGroup 6 0x37bc351959aabc73534a47c2d51a5151fe6cc8ff71dfe520c7f44ddfa8fe377c167948e9bbf36ec1648dde93ef3eac4fb8eceabc30af415d86032b614e1eacb9387084619449c383dd0bbd577e3ca8d5b05aa34921fbd5db07ed1cbe3978572abbb192c3c255db880e0fec5955387857a0aec3059386abb32d041fe8b1eabaf20f43ff55d5a052009264acc9514cd574e2008403154d57463bb8194ab9f0c8c20955cd94e22db49b48b5aaadf29a458ed56f1639572e1e08374ab930f5c194861124c9571e00e82baab8b160c41555c38d4e1862ae0c0a9058156fe2ab858aab7b15642e855bb8c621b22adcd1fb04891e4e41a8792a78f18ac31793c71e0d56de31987e31b6d56d61f887c52ae952660518510a62f392477081f3262e3924770847f03e550e65528a8f07522a4a712c7251a1a15ca3f9cd29287238923f3c631298252643f987e71b6d56ce15a8416829f067c0a755b1801a1142ad7c319082d56b63bb8218ab57028c35355a9904620643d455878f8a1f24a4347bf8f7e105a623c4231056311cac355a782b6009a464c8c925313e7e2c587849f2f3e5c6bb847f1f3d529ea538deeab4b51243d255a38d3250829a2d3451fed568679f86c6ab2f1a8cacb559f826e3792999c7cb26652b3636186bf2acd24ce5618933159953c600a94f0ab3b0914acdc391105556661188478ab2f0f7c15e559595d21ce45b6480995c229a45a6824f10114af656b8a77257a2d62ac9c5b309795646718878b1c69563e1188476ab1b194c68354118fd25042713d567105538667698eb9068a390a692ce191a4a120c713552b9da254ac73c4d1b9b323f742418ff687731de41dc8d1aab1720ec68045938b264eaa8b8c973039d0ede1db91709c33386470f84811a4527d657489f514e156261e08152ab0f1f1430c51bba3761dfc30c52a5a54a2db2aa5ca391462494c51951e59fbe3e4c7b88fdb28ba3c72401d54b23ca200c78053dfa7be2dd2ac2c4690cb5362e6c58076a83b5074694558389023892985cb0f26162db2ac0c51d220d55fe59d807114e155f65198a23146e4d9c506557b849e2832abbc2b3004d55d63e48618aae7109c32890a4aa4b0b043059524a79b4f346cc50cfa19e34a2a08c7f510553a3ea088e8e9b5b36ac6d984c31b5955be1d58b0695171aec545556d8ca211d2ab5c41108321fcc6f294c4aacf1e043be8618aacb0b844df842705660f748088244aab70b04aacc611065d555617089bf0dde1bac69794728d431a8441555518ad61eaa7e3cfc7264112864b084a0aa570d047af41f18d4a436c24f81f0aa4b18443c255138f321e7c415550f9dfa3b9423e8eecaa0f353477e84831dc9541677081f309063a32a81c69b0c3153c600e8194a9b72fbc70e54cb8ffa1062a64ccc90bb952ae1ee8410a94f0f7412254638fce1fcc4155399960a0ea459f5277a4ee0912985c3ab14e1054e116823b02a606e28d9d3991afd380668f8dff08fe38027f6c06323653ece05280f69e9f2a8c1fd8b269b1b3e247e5878b1f9d357e12982149ab73fb49858d8908fa36326accd591abe3d3c6ad4d5f88fa11fc6af4a15817e02f450a4d8181722a626becd811afa3eca9e7ce31279e3872a2ec78b0c3e5412a06c21b093150163c28f308eab1f043aa53fda08626aa9efcb15075629da9eac0b915354f360cf8e90a733067c73e4bc184ea016466483951e7e186204fc09f273113862708bc08eab1d549dac83b0ffd4e8627890908f4f207440a87a6a61b4c3454c5391841207f41224fc1808e13b40a64d7d9f82120c6be4f8d9f1a0d6473a536d8c7213ac961535ba892316a9abd0111ded4d06288853ea67f18e427586c8a61b101c5a0530386a23b7a342c6851082432429b865305214b9e8e58244a58304cc01352bf8232042412252aba556372c30e8dc8a557188c3148e3689ff13fc194818b24bd36463ad8d90847308e46975093a022424a952c3a9161d4a7e20c933f06e927e600b855c939b27e44db83ab13994a5e1a683511e0149fe093841b86fa106a93bc137032949b695f8a72a4bf4bc41d0864b0d1531763168c5ca48b1c6c94b5241904a206c3d4523d8eee4e827a8cd2f13d138a61ac8fce9bcb33241954dc19b82379471482c71ea1379616482d51bc9480635084be8ce7108c339882aa3d70b4c8f3c2d11c654796aa591d186b23d761a08f809d5b0d041a68f5c9b83370477882cf1d5946d60ee81d9004d46ce2c391e6a33735fc23f8fbea22b01140d681b31a26445406581f5190d466605584bc99bb33749e85185845a4612831c425030e09120efc01d03be418c2d4518b877e551a8c3c0ef01ce15020b1c25519810576213818904a6057481381b9010a472a0a9c15302c63e928bdce6725ce39123e3c1670eb60de2258c4b10f8e53c42885167876e057a899c3d7203d445600c8d13008a466c06550f784b643360c481bca18b434c85fcfa505f542be17695268e67018402e82448e0704fc3998702a037187c80d50ada4da062c2ae50a98c56445242fc85f217e5112838c1f5048941a60208f4aa0cf02a4122504f8eb62df63428b7b87861eaa5bccb7b16f21aec5be5047878e06fa822c3b527f932e608d8cb8a06b1ddc3d6502183ba0912800d45d1a9908c611892aa8ca308c43284f8584624ed27abc2312995) (q (ReplayFast.packedGroup 6 0x332b2ec2b52cb959ee41586510f0951ee00a801728f608c2b38d67109313adeab3839c861737341858eb69d4f0b341698ea69f8304747e0567995021ad45415677842659d62788bb6abdb1a7c3518c589e7b13cc5db4dfd9e7a3b423a1c7431bfa57b476854a5841a2eda99ad3351695046627980ce8213042408c812e9f6b04745d647439bfa3ed4a52473d8e8617dc39e487590ea0522845d25b211649f2ad3c16f2b4d407e623901eace740ac8918943044224dc8974131821204c2b38c51f08f1469606e91a4acdf114c8ef4e779d5a39dab36c0a12cd70bc49eb56699d620b3476c485b8d6e216c2f556678a26033ab32c77711295526aa49290acc71ad437e5549901623e209dc13b07dd3e36aa48ed906963c02764cf8d1d9159867678f8906aa3eb2b1ac137065937f66fe8ec905aa3e2aaf5c59d0ae53dee09381291ef53a0e002944a9cb7396c741834106b23cda8e4c79f0e4a47228f5c2d11c6d3f4671895eb1fed384e7098fd0a3cf1844b1a49fba3ce27ec8f5565f807e0a5485f50618c46190c830565d9f4a0c4a9fdd3fb1dc927ee16b89faacb73be43918ec09b7b18b47fe42cb9b7a0b2ab2cc3df0825595eb2b8ae0a3931f34a894f75a3920d5419d8f74a3933bac19f8ebca2f747248bd5657969e101454d56559cfe3b6aa09c6f12825594e3b18618aca302fc16e5645905e30522cbc1cb0b2d5466119951883ff082c0ff82448b4316842b9481b904a206c3d241fb840e07ec12251118c024442b0ec32d2772373a09bc1372c39590618096410d9d5456ac280d29d4b210ca8a4e8f8ef21e92741cea51d6d36b6b228d2e8fbf36b474784c709923a0a363c6371e7e1f7c363564f8d3a12dab26d40b0e5257de09d81372bee0ca22d0c5a10ab9421681f908524b51a869dc87248d3b1a7435041a7828a069ab25c7e12c75592662d946301a1591eae9840715dd510e0999442ab7b56f42b956458d461a7ca8947eb8d9e20ec3f587a4ac87157c2c5563d807a58f288fc507223e4b7a713c4251c4d50a614c9428ac830a647984c6b906a31aa644c3e319120cbab1fd1ad1fb5127e24f95a8ab5f0de4ad78374ab7f00dcadf563d806a00e46d5563b903a20543d256398812097ab1bc5390a222f9ca7a92aca8a31b64a2856358c0a1b1a3f5c6370fd6583e79f86c8aa471844a914f698ae616ac2ae4acd959a0a64a314e7f9cfe0d4c19d8e6e9cff3da41a08e7e937b3fbc4de8fdaab3f50640198dc68ccf18843338440aa3308ac10a52eb805e4baa65cc10b197147fe1e291fe8227027408954e9847a567a42fc03b10bd1d4637887509d53101ca8c47c58c223aa21f5c7c507d54db6398960e89631ba4258515d8e5245728b3c18722cd139627294e881e306140785215892a4db210dc063043502360448083011a0064013465384ea194a5d7c247242909961328bae82270054089500b87fe402a92ed3a924b958ce1a18f2c9377190c4dd4e7b86a60d5473d55c386020064ae15631814a02a4679562f8ae616d42ae562d86ea041c1bc543f9f2220cc5ba44cb899650fc2f6562b94ce051454c5629906e2dd27f9cff31ff5589eaca8b6eac4b0e6c1d0826f2acd45fe9d4917eac47157c2d4562195c22d341d48b06a4834d6c0099240ac3f004c3d441db83b60912b0ec13b04890fae19083ea99fb00740ee8cfca5434a8473e8ed906823d9ab0dcfcb1db235fca418fbeac33371c2638ef499572b845778cab15cd585e80a858cab871b84ae14d93849e29a2693cd931a4e130c6964d93899213146c9561590c201e2893c833224e4e4a940c8332501584e240917ca37746ec415560b88161f04b05561186ea102c197560f87b60ca2b06c0ab0971058e20c81630825582e3b095d6ac130aa48fc46bda2061d4ca49881d0eea1af4aeb47c7878a1f1ab03c7c12bad58160ab8169004d38e671c8418abf70d841cd51cba39657ea329c0590ca5580e328958ea4733e2476782d11c09030601b80c124715806ae98a8e97d34ad45f4519987f62a3a630c3ef03b237941f54c33884a404c013824502760e8a5f4cc3317d20b1c63041db83b64662affc71f10a949de0839276abfb15cc0ff85a10ba10ede20c841706320edaadfc03b1b4106360c695beabf31864ac2c77f2b0920264048b4e8ce7512433955f7884609126b0cd611aa14fde031818908f14cbeafb8ea09e13190c9978bb09d333a6416482d31e113586afc8d609e733ce476482c91f154c969928ea0827304bc09c85729bd3105c20c831907e1355eaf58e309a830b2416a8de890cb21946a082cd1a8d219616482d31aad1d961b1876485974fdc43282cb05a23ad28f5cdc723d63842afdd1b5082d57e61628d82a8a7160c62353318c5e4cc27a9d4531ea53a6674c82cd1d393cf679e82c51f1557de78582c51e3157d6af793f6abe74044013812f037957c635182bcabdf576c54b83fd154d3c56028804f1e2951c62159470a3cf3f348f38efe9a3f347c6a282d51aed57b61688e089f6b0b4c16a8dfc9c1f3ed4707559d90821e94412959cabd70b5477e4eb39b920b3c75955e9857653c46f7559d90821e94a76959cabcf53c415f860308a2002c00781949f6b131c7da55e59f76360c2418fd09a4b34946ac82cf1ab5567640e8d0aab37566c212959707ba5672acdc425057a) (ReplayFast.packedGroup 6 0x40dc067847b05f2432c1e48ae1144202fc508c0bd142128866ff8bef1b750be62128323206e097c36785b30fe20be418195210a7e1bc407a8bcb0ae50be6212825f121e1b3c510900317fe1a6c31890c5071a0e3c17c50c580320a9c04180890606443409b95772c69400e8628302944310949f386a9072a0a0c79886d114410c8e81b917b1c8a400c19183c8a467109491943238d9e16fc722917b071e0e34212890f0d9e097c191869b05f30be479852338f820f8c919824485f3109417c93532c690be617c9388864739148bd838f084a033c48786cf1e620c8cb1a82f506050c8e722917b071a006486e832303ba02340258027197e14fa8d3c3bb2939406e14193489d934b8c1814e818f16406a73dd1a711cd394e55e96ef15d1391673d834b9d020d2c9818e4486970d2c1a48e529cf73b2473d8ed306ae390a043c0870102009a412c81710495c2e0479192ae13094450e57078a7e5c162478510ae07020c144818f197d4e3e128938e9d030d341a3834f1d015c0614b910905215bfe41190bead570a5c9a45699ad320702777c4952d5538a609b8326939f38a44e78eef1c994d2e9a58588adfb429488382fa8e431c8471756fb89d614fab72c29f2a393e7e0e980ae84831a5c2449341046a08ec12083ef1e7e4b1c7cf4e299cfa38a476c5155a2aa10529a0d3410a85288651093d315d54d1e00c84892dca14fa7fccff91b354d06244934093b7276c7db4fe3840607dc6434f4d801e4d1a773cfe31e9a3bac30f8ee6adf3025c13256f79faa30bc78e56f5871e0f6c415487f8ed605d443f545788460c9a725ce412532392a5dcc0191772515ab79cd671ee211fc7bb56d1814a017c07b487590ea01da76dc2332da131ae40593d2834b093c0d24afd9d863b6c19f8f04957f54548dd4a91906a1bfa510caed157e2a4457e8af718d62882856c60d18be42b2b78c031007634c2b77c4fd15d504269d581092d615bb6609905f25c15bae52e89b315c919a63348bb0add308d41168214adcf143c24c4f65a8ee1262631c38d071e0f9c63182449daf2d0458f83ff15312cbe76b90071ec6131459783431ec95b968ec85109b1f120c6c751d981de4762a3bcf3f28ee20aab71c6ed0a795b8609b8ddcad8350840dd5445a4de5b026f3c8250b192cbe6f38e168e775114315873a955f2cbc55783ff17395b7e05790149ec73b547b183431f795b76398924287cf09141f396348747404c1d14fe39e9a18b43118fe2aa2b207ca8a56db902e5b6a862d6870a7d0c7e18f90c4adb7207441191baadb3177419581830375354e6a9833f1a855b5e2778542a07340e401255618ae621dc8bd4f81adae3e0419f95609f033e0419d8f00adaf3f3c7b383431db1209640e8823104a46eaafbd5f706555b566e38ee5098a3bd20edc6990a16076a874c16121d15b4e55e8ad5075a296a7a3c20903fa3d1a11fc6a307ca08fc6ee56d18f8616a27b5c1611ed5591e81d85b317cd495e92b8a9a8cd7013c321866aac03591cb004a43948602e455656cf96de101c55042ad84a20ab2b66c30122595b2e9528ae8983720dc60d88370f193f0e6c1847f1f855b2606987fead8f08c412280a5004d5a0620b836126654e669cc8adea0cf0294833415382a60bea64ccc992d015b1606380c3202147de68991f69f3b04cc6e74a3ba666549c8bc4a15942a28ea581c3ab160535c623b958f002a078a13cc47108e6182c13c4d6f9ade3e746b84f9b86025aa26adcd731f363e4a6accd5b1ab20b243ca56c395be299c1d38b04ad83142c12256bf89e20852890d3d5145536066c08a289ac301c41289121264121964328d60a9330274a4c56bd90664f7a7cdc47f1f3552c6a588c96a83f02e47caca9314a60eac5524f8fa83e2cfa6b7cf951f1e35bab5dc5b517cd5ae638982a6ad6f2ba453883ad16d95ad605e80bf14252c8656482ab164147e65a48d9323f1453e63a914f264547e62f38943168647e4564512794ee0eb45ba4a0b84a2092c5054f398d761edc8934ea7806200f46a24dfd9bfa3a9c79c56b3841e5ac2b08c403169d438eb0883788cd7438c33556b197724eaaa9dc74b0eba186290fc5730b0a487a7ccc32f258e54ea69bcd7906b234da7adcf5b069e0ce46a14f5b9ad60cd46a94ecb9eb63b2c1a18f9898530dc46148378a337466c7db56afa6661742b56c7f705355aae2b681bead53170406756a7a972583425c80151cc95a968778c9921b55a8e3fb86ce91ab0474107912c87670ecc46a8272ad431c44500568f9a9e5a3ab4fc5bf0d9d5a7609b832aad3713cc0a64aa995525a6ab30c6f10a7d3e367c69660ad3759ec24c5667823a599ab4cd3f709315a5e7f685109f0b1934288423d84da3e12117c22f047a0702895c22d22555a56326958e9df735641648d5a9d5f0d8463d4dc59d5e37141678efa856f0adc17d54a38de240ec07a94a2ad27036c890569199aa1862b47d34908e24acc32a83a0ad1b48dc64552e397fe4a5417d4ee397ca4b8c45480bd1dc55a2ea9389aaad130b5470e56878de25a0a188c127062159a61ce8fed07353d4eb348f439ea60b4c1648f42acd359a477f4bc79fee2f1c6cc56859a9a12047765583ab0634a2b41c0f505f55a068d486189373400465089b91b0d487e2b98583243d5606ac08498acff13c45d6567d89b6)))) (q (q (ReplayFast.packedGroup 6 0x23c12994f722ca0be409c860d2c5d10764d59657083a2d22410d45714e11b861648f408b53033c4d5912124ae3842039c713076a01ca22fc4990b6a15ccac0962f215a5002039c715078605ac2d4807302da082cb3f84090a5214cc2e695fd06b616d42b981e50a3a0cc423d80190e120a7c24c86e12a7a208422f8bef185a302442f8c4e9043161402596c728f11b863708821217a56622d4c71500e605b42da816b00321c242d44a3b89325004b1745a98ae60a7c9a7849906ee4b1c62f846928a501ce1da852902d616a4b05883d019e01cc1b387ff0f7a0bfc15e82ca80e70f0c294816b0b52582c2b992c7107a0cc423d83770fd21c2414f84990dc2160ca08845f00e62fbc89084c918991b865e196ee8b5305ac00c85a906ce105c1da85290a6618f4ade86e108461c541e195bd053e167c24c45a9876a315417f835d0a52033c28e853302d617442b18a3b0596410c15d95f1015216a262ac5330a521c5438483c30ae60a7c24c8377259238942cf488f97d611045f788eb1b8a519418546e39b1236142638d228aaf1b8cac2443b803a155cb0b416b853e05aa213cebf1b4631746ed416baaf61fdcabd82a109320a4cb84871106063d8c3c383bd107651cc88188f1296e429417d888f18aa1b0c0b59293084e1ff47c04427a52611ec21d8ae108f61ff42138fb688773b9c7ba843aa527510c6f2416b819e2efc0a6816b2c5d3dd65f796d49ec71c44b7e957a8e7f3dd47b1443b8876328447588e912c2256c39f8f0525263b0a39fc66d0bf2190c39f8ea2abbb20acb86967b2bba4424033570f9882243c94a878528c55c36aee8aa8ae1355ec3b0957b0e220f0cb7e557b8e220a6a303c0bd0c0d515e128957a9bcb515c6f2523395da3e4491950ff8a6643fa55dc0b915755c0e2039128adfb1ff48ce56ef9a1a59ea9fbc4990376194428693f6add708442b18be320be11e22cfd21f0b3e15cab57d6af08295b7e6cd8d6706863532b41ce351bea0d0c6e34b9f8ba6175c2ec8b9e81030204a5f56318ca60a42b11c3a71629540e0a082290379196632c8498a4f75c2457447d989a61f6448989928b3f17442cf967a9f8b35fc7db8f171f8a49ea96acfc515c13eceb18922485ef0bdc7d94675a8921eb433a8f508cf75a0c2c546738cf619ca66eccdd10a52c265848b568bc308dc2f049c39062270a91dd23b1c892ee696a8bb8991302a46445429860250a288fc491223d4bae31692eaa583210c81a42b781da0ada3a8c0f50ea145a613792c0911f09b4a814809911e006220ec9b510110f4620e83d083e309b40f844ff8e5213fa22ec24922d110ae215845c8f871f0cb114673908219caadbc7ef2b6d50360c8940c978309bc5e045e18452178235ec0d10d7957e636986d512a115562aa95f8999f39149878f60863b0c74ab383a121a6333a505ca0b0bd95a0e119823b2dbd0c7e190831e952f10041fa8a96aaef0a0c85f55218526536eb43830299db003467653b7acd620aa9d5c3f508062caa0acc16b02b2009a9a9d097275504ee195813b06514c0e2008aa0a33b13bc12042f9aa3a4e22120c2f912e20902810d021004d466680d8302884f5b54168842684831b3c1209079233216fc29f5199891e3b2681d830284831b3c2df8240884f536cb6a424184820be42138049267e50ac0ad8699268d109e29f824105f2109c04184911d91443634d93b723393b2600c910d2b4d109e76491990a7e090417c84992dce118c233890f04be006418184271cca4c0cb4380a92b4d4c0e00c829318520774ad34ec98a7e090417c80192e060ed4764837100821244099910d004d4666120816d05f14436181829520761bc405696829d930ed47644cbf8b0e0912120d69f221a32fc17c83b506ee18e4364869917fe4a54620890f0d9e1fc4120510d8a7e0be41bb8cbf076a3104367890f06060a8414f8293084e5a1c378849908c61e143f89069847e20aa65fc37905f13266b7e830285f31b3c2df906919320eec17c808f206e0c0c1508293084e06bc48786cf003205940aa8fa518324b8c31c910d103214fc85f8cbf2a41326664c9069011e2bb417c9037121e1b3c00c9199261e430489590e50646363495890792e0d4666834808f22564d4a886c7e5233141a636785bf19320be4576814327ca41a41d283c9221a48ca834d037019e41a48659238a4675bac5745069884a40dc12f82f9019e0c0c64582ef20d24c0a64cc6cf0b7e48cc81b82f91932023c18182a1052655dc31c8049252a2ffc0aa90beaaef109c17c81af036a006429f96e7197e5a1c122952181524892919c6cf0b7e0be481b8c99053e0be42b6903705f2326414982a106060f24212825f0d9e14fcb7396871e961a6c0068ccb1f020e349194c99921e1b3c7b08cb702664c3c5dd8ec90c622ffc64c90dd102e08cc97f8302a713430c24c92852b314d4e181930385060a9c31892e285f30be40479165037e4c0c31c830305264b8a981c2f9011e06fca8e8fff0d9e16fc48787f10fca0a848ccc4990a7e1434231967aa21b51f429f50c5933e400e110857a9417093c5054dbb8cba01a413a82a685f336ec17c4ec9854e37fe141830299332ffc94a8c41121e00641968bc1193208d47644dbb8c721b2434c92950d9e16fc181853f01ea4d02191d19915b50be636785bf0646) (q (ReplayFast.packedGroup 6 0x141c4fd86cf121e177488690fb137b317c92b90e728124bcc33289bc98bf4fe47e24c55935e0bf428c847308e2005430582bf179713bc16549af84b215640d782fd0222059c18084110846529c50094788ebb383c7454559878215623a5c1bb030e1f14b6c45599796315412c81bb030e430ca8e808b05fa0a8462f85590a3e14d49c4860b0c1a0af4b6c826121ca17422accc5f04b206ec150829305fa0f1c5e58c55030e060c86191652a3a4a140458197060215642df960127f22de467b86ed9dba3eec6c189af1e3115662ac85d1108e098471495f112ee32222acc5392a4e03442ac915d0e961d743f087ed0dda3226b0196368ab315cc397956125aa21dc2ac4c5f99162f2e1e08259037631540c390c322ca5474942808b060203e420c841113321f0443b8e3905fa0a84a9387fb14021fd42d98ee717964fdcb01931713562b8262ac3c10116096402581bb2a5e0344a5f8c55015a172429592850a324acc0cb8293054258046be8fc498ab135cb604c4f80ce472a626c237046a1044a5381d903ba30ec026802698772fac2278c3b18451b1e40e88150d8d2a5e54b83228117047c0458eef011613a4626890300fa40c43008635030e0bf49184c4d811606fa616c44f184612046e04c098c1a1814345923094775a54478cc13054d0f961eb95592709022e045811d07ca058412c830111e228eca8e9165218646fc09b90630b9a0d6cb6c83272a460f5ca3c4a3b91e20f940b0856b237e173451d849309120c045008c0898334ffc3654c09860203e4401947f07822cbe9e48aea94770f940b091bf0b9a1704478856b04b245941808539250a167c4c0c25921864a14a8e8803078e0a84a3c8301108e096407c83c105fa2bacacb93c92c0651fa478c5cb07c9189642f8f030c4a3c1242fc6230c3e187478348219ad235441a18d9e8d0f3fe441086871df92086b4283431ace12047bb4721884609bc1ec927118311a1e1a18f7c87cb15b41f2459f8c721b2494a8c41299e1a64005922687d70fac30c43e5823a0f940688259023e06ec180859f088a112422585a913f51a0e16b8dc88b3f096408f81bb22ca0f940c292850b3e27ea2d4c6c917fe568a2cfc3010c7213ac36786c9252a31042df86991fc915668bd83ed06450f961e083e4889f3d542278eb28aaf1aecb28444f9a823d5220ec6d922750f961f2844b0892111423d8259023e45948619063250a54742b58197060203e473982a105fa106420887cf2e1e0f2c20e826d18f6549ca5f80a11a2e200c2278d9700f217ec44c84bf1e0a3c0c7278ec30c4a268225fc27327e636f2227cd170abe2b8422796191dfd113e42a844f113a58546b2444f8c46215444e889b10c2258403c87411ad62fc469f441d87ca047c8b2825906025474861906308320bf471c96d90e5a504428f93b887cb096408f81bb030a060c8b290c320c64a14a8e856b01f20f94a9782a105fa10643e7841d0c021814304844f08ee5a74a5f8e392a4e028468b855f10062b84a3f8ff32c320b54390441d883209642df916521864a14a8e8301208211440068539083210443e087f52c0651e4a93966b0a210f96180863909d62ffc94a956a840b091409b8c88836f20841268a32828308ec0a091d880e701cc20e8205107a1c4c0db87090ab106de20e8557036e05540b281b5035e05840b58205107a16cc03980190a52147424c8709078e0eec17f863d0b3e104421187c10ca2158c1f28de7097e1a9c1ee96c687cb104421180cf02d60f944d58ae122425a0a2cfc0cf2bae1f04af882ca8aaf08142e685568ab33ee47ce9293071e1eba2abc16b00e61c24299829f0d0e1264102883d0a3a0bfc20e825f0ab2104421187c10f5e19442ab96eb07911566aeb87c12be23d4a102c41d0ab23ee410280730e2a1c2420996f525251566102841d00e614cc28e85290ac60844b57904322a912fea5c960d204d0f9623c801500be12fc90086112bb9081620e80730a6614a4102816102aa0f947dc87150e123e746f28c090ba10f9620e820502c214a4299807302d61744a7a83f718e20f9486d95f487cb4b545979121200d081620e8073040a510c34383e5108251cc7478de487cb3ee429496b302d60f241c787150e123e7441583e50595081628e841d00e61a1c14f84990ab235d440d95370aae08145f1455980e610742b1853302860e941e4905f1f0248ca2abd53717c607e4118445f859237b220ec16b003215cc20e883d0e261c2422f96e50aae0a7c14984990c7a5454ae245578e12107441e871308be5b9471285cd0b6615cc294851d078e157400e84b9002e5b9441e816b053e0eec55487c10fd216a222fc713083a01cc0b5801908be1a0c1e484250f06163c4c0863d2729117e20e85cd0a66097c3848713107a16cc2b9851d00e6117c40d910305fe313222fc3c9084a0bfc627441d8a521474299807302d6006438987150e1210742e8845f2dca217a22fc45f0d0635d44788773053e28ea22fc5730792109414f82931c4a117c31e855723d21e0c80f441d8e121c5438985290a661074b72808f09320f1c2b985b50ab20eec2cf441d80e616d420c8529019e15cc2a995eb0e2a1c4c28e853302d6097c20e8e8f103623c443b829f29ea30b424c4c4f9c4a31365e5937f0ab930b6a3d8478981324a41c794f490bf) (ReplayFast.packedGroup 6 0xc0441f851928f21ffc401885d95d64f245f0483fa14e1062347c5fb00ea048408e82fd02221a3c180885d107e1434a3c85a92b35217603383c9081e102c14c883f0a3251e4af08aa92bd120fe18089408d1f17ec03a8121023a0bf40888301108e1a3c412c50d28f2565ca538fed10551a3e1808847270e51e22fdc0750242047417e85230a6a51e42f79386884f54646f795191981022e1c6808b048901d603a807c82c720942af858880fb04744fd4075823a048417e8111052601f41da83bd00ea058c401838d294e51e20b1c30102c6147c5cc85a9162d058e07c8adf185a529c1c6868e80eb0dec08e8d170242044407c852302c62e6472481f31d1a4cb4028807510be21742fd901d11322ec42138ba71cb64c5c291852f0a6a048408883010bde20fa5d3c2c727392e6607c868e907f566c9eb93e12b61058e180838d162e20fc0b14b17871a04dcb0e83252b7101f608e8d1702420bf40888067060203e458b83c90f0e01f45cc87ff174e2bac5f086b715c214ac2748c0897c3019c5748a5d28a22af25cccc2d1b82113c5cc8c2280fb019c1e487871a2e0c0407c85350a46210c03e8ba717c23026aef8ade97c3019c1e488430602148c03e852f0a6a58ec3d2877717c216fc9674be1abce529a5d3ce4903e63a349968b998c82014403a885f21c12c5e08e82fd052603e4198835b0d1f51fc3478d572d0a0b54ac1468f9a2e51fca3c945f2a4e2c5c16a8e9f1d823c047268eed1dea1c7409380970d1e51c258bcdd71a5251846e34b13974e2e7435a8b989517019c1808a8b00ce0c04b3c4aa9a43e2aa42b94add8eee4952554c72b282127e654e83fb164504e62b981390b6a4e4480a855c8cfb15cc24c867d13f129ee32086471e51298e6ec86431c6d27e64fc847894772c5c53d818114c5260632182808f0b0c04295851f0932310423c472b8b06195439587848fff0f5c714474b921e3104a02472f8c7a56920cccfcf1f7e35fc6568f671f123edc0cc8f168ddb20fc3ff46e38ca211da32ccd270dc516a63fa8846897743cc3c941c3a78e070a117d403045d12ae48684aa87d71bccb2443e39baa51746f9435585ae351a055c0ab09750cee13a8059293a43ac68342f998462fac241844e84b30d8cada40a9815204dc1f1955a811702a41f18c0d2c6901f609b8aa880cf047c08e806702c201f415081be80fb019c0b085c10b9a54748df808b04b20c049df9047108e0be428f807c85f3022c03381610b9641f42e68cf704b206fc9df874b05fa411c8df81850b824a141808539130213ec8888bb508ee0be40ed80ad19110be615f81da845f4f0461940e981d2351a0e0c3e31c51043658983ea81d3354c19d83551ad5039e2008a9880fb06ec0c1928509320be4328872f0fc64442033c11d00ce1bb4068807d0476039c0749225021a43f203ec11f00ce0964860906317c2019c0df816504b2070437680d100fa022c18082fd045e147c29586590c6216a2117c1c1037e0594604822f211e430451d8adc9813034431b90090b521364a10910d19692b7606881bf02ca059c56e87ab0cfe13bc2d44add95ba3022626c301187716fc29786ce981348e464593990d364434a19900497c31bb44fd4bcbaa4e0b2a56ecc09261d2aa6b4e93b91bc926f6ad784188ddb047c03386ed0b7e520420c46eda77e1bb24d7cc2317d611fc6e046ed88321ff4376477b86a22b72376c77b02ca104420c82fd0dda019c045825906020444831952f135e147c4de826d1d5e410ca1b82b90cb21a0433c953b0de649044d59621295e2b8232cd6990cb20a9a4ded0630822108c12284191c7209bcb4e94210c2216cc25b49af8822108c1228185204e418c20c8a3b0a7226bc6c895a9107616cca74851117ce38e24d7c7c1247e3024a1b8cfd2a4e26ac59988a326320b54b108e008ef7019c0df47218d6e2baa376c11f00ce430230bce7f2a6a5952033c11f00cd16962d2960c8bbb4fe42acc75d1665019e2ac80670b7e14bc0458167032e0c0414982a119ee334429a960127f22de437640678ab206bc033861727760bf43bd85dd0e420c0427786cf10534434645472182ce532a33ec58328ed185e2ac81af05fa27ec0b382590222185ca3c40678542019a0aac67d2769019e033851f011614ac0aa849906021c84620869b08f200548ba472182aa156408881af05fa09640b389fb0c2f104421194a682ab05541808a01191505562ac93bb078e0bf40aa8cd10595055616580670ab205540b281af02ce104439081670822022ca62816504b203e44148617189920a620887c1084603e43fa8aa90af3013461d4383a926205c40e857883b72fac2278c231b8239ec4c340678ab205940aa83c705420a4c17e93bb135e06bc0b3808b04b2065c1808383022203440338027179614e40ed9527015214444148be083b714e406889fb0d9e243c2ee90fb137a2f0c0ed4bcb84b22f2c0548bc317c10e0e2ac816502ce05542088721084626bc0d7808b04b20bf4149811118be529c0338be10a324ccc0ee92250c2a0e0c25e8c89935640145994c5f8ab2059c208842308320f1c9dd89af02ca06bc12c830105fa0a4c08894a700ce2f840ee92250c1e185ca0a878528c651e262acc1305f65a1c9f749af8ab2304c0b3808b032e0c049dd83c705fa0a844d78c550a72))) (q (ReplayFast.packedGroup 6 0x14542bb44a58e16310442740df825200b4320902d124657e44a88bd70aa2129406f85028c1308ecb4b43eb9a821824388863902d60faa6a0c711040a1c446a086092dad359661388f09aa7092405c91349a831c4414d86310c6e1c4430487ab2df9182638886390c62180408f8d5305fa0a9c13a80590c1214ac28f84992e021b3c9f08d6b220d1826abd85bf0c1255ec14c8631023e354c153827500b20bf46a087111ace35949708d6b1825359e17e80670d52359a6b5c7831e61359e9f38b3d158e13f459d4d658c6218e48024d57969202fc5504d53823e18dc40dcbc30181182608f86310c6e13bc304809380ce206c04946098e2213bc36787e51402019c6a086390c6e18c430486050c0618043d5811f023a044409082fd054e355c5f182910ac6417c3c296ed1aa5355e153827500b21eac722804b15da363419192d92bee04dc1c982892041206e212881b0791354e09a90051f1d351e08f80c09a8313bc81e4d3f872e5b82693c251201d348ea5183029a0f58046c64c6398c657da039c30100e533f638595ba99db3404ae84cb58b8214ea656c55f0931324624e914c9913135c81d4c5f9292088c8a543b98f761ef4a4383b88ce3036c36c8670987720c4359925a98675a3c2c741cd81ba40fc0e68866981b10c44368949270130265f78fbd0c5a0f9a5f0d68d13f52f462478c1086530c9c194801d18192f2e9d4839d0e5218625d3d217276d2e666d28db30592368258bd63d2b7d0ec646b83b09553364c5a445919076164435f961e94f7146456449bb86022daa4a0cf9319423b3a447d29b11e121d680b810090bb18c49ad94c0905b193424792b8905320ac1c78f568d57047435547a3868a4b7207bc05501ed1e6e7128f688e5b29ec9f48fe68a73098429c86370e5a05ac275871117fe5484b7d472d84c214e431b87110a8254843b08cb48bbb00b443a45cf823213cc93185c70a8515e606e8f448ab3107c58245398e220fac50083c323390fae10296d6834b20dc0d24383a7f24f3c168950684c31c44102c5bf053507e65f28d8683d70124a6741db849202ec0f54159a66a1aec10241318d6a13f2097c44b0095042e2628f1e8213019c09840c180fa13bc049407d80fa03044fd407d8e5a0844049807d078654ba060c09300fa0f0c085872c8127024c0608301206d030603e83c30e5a019c5f18ced01260c0408480c1077a1b3c487883b261e52dc17e8111024248dc0978e6521f60faa084c67f0f361e8cb0740c18af2024e15081090b9a1cb403e83c30212047412a82fd03b609842e0806703f20e0c23d851f0932114c11895370f4a20b404980c10806173a060c30110b9024e06881e5060203e416595270eba4cd40ac8e151f76024c06043838706526c9e782d705a23bca1c1cbcb0bb909862b6872c83b70424108872c82131cb403e83c3077a15640ed806702120e0c068815519da174417e853904c2481229cd4f5057657d21c1c301070658042b693f916f23f320edc72d00fa0f0c1de855900ce04245f183010832104441d87c1296e16cc2b6947324aa1dd4b3885390dc613ec7f88be703b51566033810917c60974291853529d616fc23984192c0215b42d58d7d2d4e1562085c067008a0314085811b1e951a3e3478ae880fb01f4277807d0b961cb403e811d17a227ea03ec07d06021b3c2e6872d105201f403382fd111e0474676968c911f0c04500807c87230afc15d86a325ed01f61c8807c8f231b643c843918e5a08443968111024220a403383c905fa04746768cd128f2529c9eb8391282120a6180888f0d9e1cb41ae8367023a0bf4414488f8e5a0d9c03e483f9e9e27e4ab49146904b0cc44e4472d854201d2366c80f192119f631a84508b9f4af45b745a99bc611421f5c5b303c50f9e76a8f1328c235ea1c5cb75080e2a92117c0630329081635b8b7280eb01d410288250b520fac1c5838d071e044417e811d024213bc122804b06021b3c487963507ce077411787f128ed0fae2d4820500ea019c180811105fa04841e495f70c1a1844302872d23ce243c28c83ea8b5308142d485cf00ea1aa4033830122f6044417e811d0242394c9f38427191516161808be115d5081603a84ef076a16a41bb86cd0222048409b9105023a0bf441282990786173c03a8301121e31042c2851f0fe259043a5940d040a103433e4585876a0c041bb829900ce14e464592372a4e08147f894f10b0a15ca412c5a900ea047427583010c722ffc64546cd80ea0c0414d468f849e29722fdc3012d3d173e1808c3b00e916a603a85798602280203ac11d13f601d42298121023a0bf408882930bf6173c23d852b0a3e15e43c383c3077a16a441d883e8b532094a3c8ff71dfe3a447fd8f2b0ffe1b344dd457980ea173c244851f0bf6048408e82fd02220a4c033830101f2250444783c90b521fa43478b170ca247a42bc8478911f044417e811d024201d42fd85cf091225043e78ee708f6345c1808331076a0a642d494110d1e1cac44749418602211c41fc68f28f120960338301174a4cd435d946b25791a3e244851f0602565ca53865100c6086cb38882b0b0a1a7c9a545cf8bf601d4090811d05fa044434783c3077a20fc41d882510760c0407c8539270e173c227885f184613043e0956d09d2013417c92fb17d5173e2e78410907f) (q (ReplayFast.packedGroup 6 0x3b3a373c6e72cc139fe3c58e9296132c245354e7b8c5227c2361c6c32766294a72dc07f010a009a729c62123dd393e8658067267910be66a87ac859b0b34a2c41298a7e11142a04123885e04a409147198a7601cc29f41398412028c2ce87192972184409c4e498e3a42c271cc8390af51b8634c871109b21b22213d6e9084d0b3616682d30dc10b3675582cd1da905563a981549c570aa46124e0f849e45226fdd2910d6a20c485a43559a320d546a843b98772562a6f7c90306f137b618080590d9d379e27a8bac898f3fbc2638e3109823bf46f1c2d31f6a3f2a6e9c1e5176d31e6093871d18f136deaa0905f0655369638485429b2f3ee4a64401f803e365a0ecc23503b108de34f823680b31fdc02c45e19786178240ac6212835155e20385568877003c21d423f902a08fa6bccbc3222932e65e18cb882272f0c0894c1f9786307a1c7c823071d138608e84e08123010c0484151830605426b5c1171ad518264118608962f10e458b42f781de52d20dbd457036d017602e82f69acf358c0a642b78dd60ada6b1c3011781032602280c904022f0c83843d19786359a1e7c5e327ce019c9c7431d879e0f42137c26f063932fe198956089ff18cc27f431f84de0c7a64bc4d728893186b40841898ab09b4b63442388463182604cbc323ed0ff61fe8f38847f207c11f4be9a072325a4a6c2212861204e20f882f0ed6204a0edc0dd039612740ed8883122e24dc281880b12992f8683382be97bf317c92449e58d0227925bfc83510622dfa361c247049228322c8c6c31b6e33542c84bc189de2ef61f58bfe93f355a457140d38d86034c8dd48ef8d2a1bca474cb3f106e2cea431c2512312074241fcb4b10622d3a3d0d0c928d21a9a3c2c3752aba4b1a3a5c3b506e91d06367890f177e2f7c06746fb89da03340679499196919ee0518019007e2ee433d901127211a6e01f94e68d170cd46a0446f88de53f233dd425177a015402b93908ce741fc5e093488b43304cb4394a118a91616051967c878b441c1ce4323a5de3e14345418f831e0e6a152c8e711de23a480e88630df5021e12980670032357c09e8087218508e69d58aef07fa2b6a0d8c25302c20c8c1528161208e0f141918161047608e412991e103aa019c0d8829d086656a42c283f105f64e7ca744585810a058411c81b108661614ad483230476094c03380192022559415c8673060516160d880670032456c2c29242878b08e40b08409078a0de211cc32302c2094c03380190f4206f40df8239248e00fcb62814d2b0e52b211cc32302c2094c3d081bd23c208ecb26832303aa019c00c86770c66108c11c95b4864705841e381bf010a094c0b083c7037a47843d590c904760c8c2d088950eea019c00c90110ca70ae469745a182c20f1c0df808502c2094c1e381bd037e47843d590c904760c8c2d0915b00ce559418145a180ce00642c2c03f2d8a0532191c1d5295a0c8a26fcad924062b92212c0672256029407b437385da0a9a191d64d07e108de178948483b308cc11b94a6833332fc41541099af20d0c6b140c18c561d0202cc059052e030202cc0590fe203043f2819880b31224060827500b21fc42e483010c724a545ff8109023e137c2af856d0896473c3fe87e50ca603442e680f903b21d2c1448bc11b4a0dcc8bd83232c35076608e867a83330bf413a80590ca6047c1808f6522121e143c197008213030413a80591a8d03062e4811f0602042434d92b52b76030415341099bc61ff4068811f0332437411981d903ba500c013844b0932378c08f87fd03324374119940303ba172411a83011ba603443f887e50c624ac497182a10212569c1bc4109a1ba07640ee842318c24d2408f823328060344013844b0b9a16840848be0833320fc6f183011ba61ff406892b10b9241e47f8865d0b9a16fc354806705fa0a849f389f917d2161421281988b0b48ec2c241998542047c0908111092658d40cc4be98ffa047c07c847b06620de42b68c091db120fe3fe85cd0b7e047c28f811d054e030403393e70d520c0441f8be893f3451c7a78e2b13f1378e6ea848f1bb7047c1534dd5823e206a6e9d1e70b92243a6e4c77721aa53f2631ccc918c537166e282d505a6374a6e2cf1905a2376226fc69909bd34fe12283ef1a7e20aa6dece4515d936968da90dc9b430d841ce4d9f98920acc18c8823103e4eba6cbc61921a60ada676c823103a205c005800f19d9364ea789066871f205c1c78de49b0b09d49a44d7b96822ce4b228a989aeb214c7a380ce845b5b6c2c44147845a08ec0de4007800e01ac0a34c49803a003415990be8bfb0194609414f869a053a03cd1a1033e01e227bc62d005e312203cc5fd00f1024602d848d0121137e31c84df0d91138627587111e7a498c02384f709c22efca1585c7268d35066a08dfb1aea59dc7b64d75823a3b1c16982c51f0e3cdc3888d749a833b1c16a8f8705a235026bad4bb023248d49314d6b807e5a6a6b3c10926a533de1068109260913e68b584f90ffa33da6a0d6a11ed917865f18055001617841008c8692a31c44931409d807e4c7c826809d19e64ba2427c50709311fb6068883b0cee19fcb6441d1820610c40db415182a207423a2c745290d006e40b801a8af31fb43f087252d210a1e14382fa8aef176436b857885e70bcc153455197ce) (ReplayFast.packedGroup 6 0x30fa04bc007044a338c01480970c3e2fec25496a119520b4461c41eb8e222ffa04bcbfb19ce079c04b8ccd09de1c2c31885d90baa4b4467e92950f9e1a3434b8cdf095a1e1c6378909192625841a8873c83cf18ac2544029800e08940148ce303ce050c31c85d7285613ac64094cf001e07ac625870b19fa4b4466f890f0d2e31bc41d9547061a06fc8008c3121c60d4452f41eb86b23174388889b12c2225c81784eb0c724cfc3678bff0f9e1cf43c38cdf19d6026c63941e783ce07ac5ec41e789d618e44818c2118161c2c5ff82c7181d00a60f58c1d044a338c27594cf0c7232042af8bfb0c72001c2ea802919ea41640f3892d29de30fa0f3c5d520b224b4493887b113e241c0f394e5013630d46008c2a805300a45e244a9898a279c2544ba38a322d5a450c8a108b1274e421830c844b047438880b10d523cf4931821d9022175410e8225100e174c2e385bb17464254526462f88fa1162003cff91a2a001c3178c070b9f1c442e7462f98a218bc1638c771ff23454482c711177918be6288ff91a2a13042758cd309b233c42798c07095240bc4e940079ff234540038ce319e1001e80f8ff91a2a405c66980071a22125c24786310e162f54672901111ea241c5ff809b18ed001e6f58c0708f63fe468a800717aa12446b58ce518ee1164482809a800f37ac6038c511ff234540038c77058a13e465d400798a2405c669862f1bd6301c80f847b1ff234546b18ec71ace05ac0f28045194a3a4c1a68935000e01e280bcdeb180e3fe42708d149bd7314423d8ff91a2a175c01a901719a64854244849317aa339468884591bd623d448380bd0951407e628847b1ff2345427984eb09b2301c6698cf1202f18bc349500789b6447a1e6c03707993fe67fc8c50879b189c1e64ff9a00e3fe2808c5d90bae014423f845a894f130c253500785a659dc65d4ff985aa301a2c2c03f022e16127f7c5ab168d3f9e6608f808b9f04742e7471f808a083c67d433b86765ae2142c78b0e3e0a127f2c3fb08e2342c0ea90bc8103002c00a8080810f357c0e980869fc754945d34e6d866a3ab47364fcf80ce0064042807f1dbd323e03380190a1e016c76f43fb846211ca0d4c071049a251c4a4887d10da06a41118ca283d3093405c81c907f604040cf81e8982308c460840df849e05dc3b488350bd6477c8c78947128601444bf891702ee1da412791df236220d49278c8f1366463c38d8663005a037c9944d3397ae01446994db59b8a36d2414c3d710513d7600c830321a633a2748d41f284538fe5cc82cf05aa38fa25fc855097d38667488daf05aa3932143c287060517fe70c85ff1eba3a4a2ffc3430bfd0f4e0e483d2850f1bbc1434bc3828a39f2069cbc301a510be5e1842e8b232f0c2c84139978604e269fcbc31a7d06665e181989b272f0c6c9467b978619ea03ecbc300f902765e1809c9f8b2f0c7f14cf7978633da6bacbc31ae93efe5e190668af32f0c2bc422d978608b25d3cbc3174d109e5e1842680eb2f0c03a485d97862172414cbc310511b8e5e186e281172f0c0454c639786318a3cdcbc30f3507065e181c081532f0c05447ff97861ffa6d6cbc31b5938a65e18e289f7b2f0cb7a4acd97862b327d9cbc31f653ee65e190689f3b2f0cb704abf97862afa64bcbc3192d35c65e18d709e8f2f0c7a34f8797864e4262acbc318a908fe5e1823e9f0b2f0c8e44f81978658d211ecbc304793dde5e195ec826f2f0c09b41ff978607fa363cbc30d8d07ee5e181fa8fd72f0c3f5469d97861a727bacbc32c9d1a865e186a09edb2f0ca534f67978649da7b2cbc32c053d8e5e195f29eaf2f0ca084f55978656da712cbc31c493d2e5e1958e8fcf2f0c3f34f45978655b27a0cbc32b193cfe5e195129e732f0c9ad468597861a12399cbc30e6533765e18cdc9e6f2f0c95f45df9786177a118cbc3046119465e186509cdf2f0c79f4e65978639926eecbc31bb9373e5e18dce9a272f0c6894d0d97863432392cbc30e49342e5e18d0a99e72f0c6794cd597863352664cbc3199133165e18cc499672f0c6594c879786321a637cbc318dd316e5e18c5a98b32f0c62c482b978620aa122cbc3048939ae17793da9cd30cd41a68e6f1cd211f47354f29869e3a4a651c24d23291f1e0338302876f340c88083bf076e3ca46518f37053a06fa1dbcf2922020c941db8d03077e019c00c87571e6e193c3e386190d3e46a414e90c09e6f340c1df877900ce22546ff47c79786193caba8c58876f0efc3bc87c7036249d41db47c78f8e462c2094f318362104a3e3c7c722020d8c794c7791a060efc033942d1bfd127e375849e9e27578c6cc46cd98ce19943664f058b5e2d1a3afc24914d2019c515474d8e9a1d7c30c4ef38f5a19fc7a84ee79786419caf94edf9786094c9734ed584b643e26a3c83b0ea62f0c3bb8d470f5109e628382789d8f358c0674013978618c43ce87970cee3cfc00995a09d674b8482f91069d5713bc755425984b2105a755c7f725a1338e1f586e097c304742e7926309e61a243fb824094f31d6ca274a55942a019c52a80bf14f12a0e0738ade9503012467140238a32008a53eca7d15023b7c16a8fd295030b4416b8f0694fb373471d82d31c2d295e5e18be086670d1c19983491c8106e603f81b8941f29f45408a57141e525c5414e8baa7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ea26bce99265d12a617782ba82bf3f3c0af44a781b6218a24bc5c7023a3b2429f447f85c226fc869446f85e225da001c00310250c76001831c88c3000c84d445980064712221c003175d10d6001903287ff000ca8f43d380064a3a187c00311210a960018954844f000c113429d80062232112c00313390876001895283d71fbc3f1882a83cf065c21a414f809e190c152412d80ae483a08bc1871dbd02769ac84188137000c0c0841f128e250c4988857271615f204bd44d1b022d045149213055a251411091e280a30c0405088532122329cb5c40078c661c9430c4003812e014438982251a0a000c0288007013215bc2b08c1d013600ec283844319cd026e0018051091e193491e94fa8007000c66d405180a2026c0038097025a326c6228cf5029e15bc60e4051812e026c67f8c4500a233d414e81e7183901460038051130e281c47383310682407464288770e060dec5d88c568137026c14f8bc88137326c5e4809719fe1884001830f19b6311424881170136243444f8bcd21e20d1c60e809d1961026e187800319b60874673809b094e07aa14ed4d5130d08760519006825b158400340998c66193404c402986622fba001c0290006001c67a80518ad23072014c12d00a200a467f41eb9a0a35ac636412d825a331a028c12d198e0c3c02884db043a07ac47a89071a0a129c67341eb8cba40440f5829c843b13cc1874051800e014410e870d0c661c1c62086c718b2530210ec3ff1a0901461ff8d0507a60ffc18780b10e1a4b44028821d019d0f4e1ff800307a50ffe151812d198e189c1ff8003000e079c2a9844111ce40b4808856117890ffe0968cc708fe2f221e9c30f023a02c467c84f31e7a1c4410e86ce844b0894187412d800e000c2b28cf480070c3c0038545000618ec2b884ed17a63074640847b08b22f22001ccc70006239c81683d2800717542eb83ff29a604b42a6854b000617dc220909d08f611fc260830f000e30745e48c85022e011460f83651af217848b443ff924a23141e9d01103d618bc14ecbc918ae0a7467f430f800e2fec04b81e707a60c3c66d83ff183a534c0148925204a33fc46288eb202207ac4c48bc918ae341424b846087ff001c2b08cf4861f001c2b08cf5000e0c3c1e9850709ae168c2f785f10b4a08c47a285332d4611ec0f3809717f6307468284c929ad0f4e5fd8097006e001c6738443095234143108eab19fd0c3e2ea85d3061e138c55a85d917422fec1e98519017229321e9c3d3061e138c64f800687a71364187c5b109c62fec2ec85d309d62e0c187851f14850c3e2e984eb0bae2e2c23784e317f6001c39b8811101a201c5bb830f0ac245e482f8b2d163616cc5cb83ff0fae262c4c988d912d20f4c1838af70eb62e549aa861517250c3e2e984eb16ee17645c185d71716138c5fd8811100e1674283830f163653f45ca862b1726150c332935500ce259c53f897f26a118ae2e986158602290a275c46f017e2fea237c4e3012e2fec00388110bb2175c2e98aad15662ac44e084c909d6285c18080670a3e2adc52c8aab0ac247c454a8c4315721d5ca7e953108de141c76d44eb97f6174c27180bd1559138e2e5800709d61fdc31b809717f617542e985b5171a131430a84e319cd18562e985d517f60c0405e8a4c89d716d426c44e58e2a20aa26cc09717f617542e98b8d09923412009d0530c2a004c66f44618c9e09ac38594c109b21a643a286c4812f025c663445988b223dca6c8cf483cf15bc003412d8e4604b44c740978ad6001a014c47d114246aa003c09708c200a4003855f17ed001e04b846103ce2f6400385d520b224b444f8c5d17b91186014855f005223cc2308cff03ce001c60e8cf529ba24b444f94e51889118667a81e7005213b40038bc9092a045c6408bdb0c36065c60e8a031889032e06581af036a344a22cc5d90bae53420f3c56d005104e64ad8814805300a4663411b9f0e59d2014c45903ce001c09c8bc9006200a460e8461023644c48548cf511ce167481690a32022141c66d411b88f611fc2418cdb08b633fa014cbc9006200a4682862b08f611fc2418cdb19fe19342218ce709ca141c08d84ea8c57001c89894de8aa700c401d8bb289d716942ef445b8a0e20b42d2853b0be208c209cc45903ce045c09c847b17b635e422d84618052341460e8ce70076110a22dc117177219ec2e0850b0a7504e60148d0508b2045c00c803f03ce001c45d8c1d007644c42218cf519ce04e45dc4443894e41d42214459812e2fea0f3c0970052001c26084f109ae300c5f68bf3094e2424817902511ce41945ec94dd29c5025e04b81e683d717642eb846083cf00a4682409785aa3112014c22500522fea028c5d90baa174c0f54029805213bc028809703cd07ae29a851f1742154c5cf41e78d320fac36440978bb2174c180851d0a662e0c05e8a4a80a31c440038051198e18ac014847b0d2613bc36787fd0d19014631c802900a21b8467340518926122423d8cdb0c7213ac64085d90bae025c22c845b00a22f3a04bc4eb11ea241c04d890518d900a61f584ef0d2e025c0148225000e1cf42b181e7198653744938907013607ac63241e7800e089434b81e717f51cf660b81e717b11c3e277870f0fe21b3a383c70725291a5e6718ce6812f338c1128bfb012e5a84346ccb105a2) (ReplayFast.packedGroup 6 0x19dc7a88611120606fc2e083db001a15ac21987a91a0233b4007853d0b7e16ac12e82fd022212e412286a703b258b47229601165e3f32007c1910456210c249863508a2002c15087a90bb24b0c48181bf19da10cc68080111ea218442e0800f001a10e429185f10b560b0c2888245093643bc0e281e32c5a108c6f283f310062b8450e8a8f251202ec443891309990b0e115852301ea4aea115c4930a860bf4249853b0a86004c0c886770c6a1144005822b08ee3fc4a9383db11e651e2115c1910926150c33b853b01d6019c15083db0c6a1144008890311e61ddc6a384a50ad6157ca7e858d20be0b0c119822b0f861744a8c83f30c9a200c3ff81591bbe1c1c2a683511e0d19363478b2f15ce2ba49298aee894b124c31a82a107b623cc2af875b1bde240c1ba8451001e417c1f2947883230a84249863508a200342a38cdf25ea4bbc325864d0d9206442a1905d0242044425e924d00ce16d42b584510016240c1ba8def1ece3d5cad741918abe12942918493054218d42a3811102421b2432592f503221144008800d1daa15ac6f7890306ea002c7b385c10b7e56ba383ce3f173239441638e608d93124c31a85470c9a4bbc66f83db08a2003447986c90b7e124c31a8451001a23cc1ed8cdf25de151c32686c9094a114400682fd057e246416546c98a86417417e84bd2a4e16d42d984190595129695d86350926114400685430a7a151c3268cdf207616ac25e43db85421b24249863508a200441ed92b10e164b44252927528921a642df905c8d93124c31a845100220f6c958800b0c9a4a6c2a3877718b64b4223ac3590a9a3eb21edc70b121d0cae19396dd06550d5e41583db1b9d04de1bc8377026e0e3419740ef86ae3942066d31b19ba3cdc23a80cd019e03bc0fd468b90360a9a20ec6931f2a49b420e930a8a731a4c93684e389fa4c2a120c34f0d1505ae66a8651093104ee09d814189de37b209dc4ef0f7e5a8c12083eb177a1c3c27187791f9213bc36486990e0e1b3c3f2890f140214fc00c816b0a724d042b6855f027608d422581408faf39141bc8d0715d9160e8bc858312511efe2df90fe86270c0c14b83128f4b441c2c18eb284831b3cb5187fd04811af635e8b288f43425c82490be8eab2324a6643d589824ff2113c1c9044e23841ea41918b1a16240c88bd08e8b4dbc992473d89d204d464047038e7a1c0c6d4473d8e7a39e4388873d1cf21d1427cc4f909de04742e796ad0f5609023a2c73d1cf213e43858be08e7b1c0c6d4811d09e22eb473a82d31c851c0e72182d50e0639e2392c0a30e3313b438bc04710951c0e16386491cb910a61cb95f683170f5c93280a12b921844254832d23f63e04007818b1e6e10a2379c40b0ea91b1e79884188d8b106450a930d019e3842339c717243900de01b8031007a346215cc2b90a9a34da15ccd45256e34c20eed5ef2c02077488c8619057246a2145d349051619ca1e2d07f08f219541e246c1875a2d5a35ecb0314c91a6e419962889d7125427546978512063a349d2cd15a907360bb824d00e20732346c247075a4dea342cdb51d420b5c74e467dab0e432233dc3c700ce14f404792f91ce61a247e486c10ae2086c24c464f8452450a324c711178107ae0f596591e7d18de229903a8c2b150c64485408a13135428842379032208c4fe4013802614bc29186148027142418082370026047432482fd11de0b2a284c297023a0c0437485090a3256ec150863680270a8432795a90cf60a5c009811d0a76142431b464f85fa0a5c009811d0602208c0338cdf27c64fd428485190c9d19ee2e58d9080272064411811f0602004c382881b0f5119d68a48b4a8c6f1ba43248819060218dc9fa867d0c6a00447a846378de21ba432488191046019c31b8ef30c9f26ac4fd947913ee55bc9c2839c8c6f09b4a3c461585fa14ec2e0811d06021924379869f11de0b2c18082a127c63644ad4439195e61ad4578433b85fe0cea104c875270101460288195860259fa028c2ff0e2613c4180819510a61a1415384f106021c4438981950a6e22543ba80510f56006434d8614832b0a7c31b8391078e14dc17f871309e208244208301093237244298bbf032a35d231bc39109e23e6c29d4391878614dc38882ff09e2082442083010dca52640678bbf1bca0e447a9462fa9da58ba315c1fb212e097c1228d1307c21efc0f146158f4234ba2f0c5cd2ce911b65d68f52841313c41808bad09e20c0406785b50e262104236830109e2214c2ec87a50eb61c2441580cf196a143c35e86150bc21c4410481fd18c618ac7c282ff1a6918ae3518f528c2b11b43898c130eee0a4c44a446d8e26210428e846d220e0a4c81a446d88da210438484890a66147424884f10e220c0400c96b90e3236b43cc87530eb61d5c62384131ea511b6b6688410a3a13c418080190c02182c234846d0cea0c041e38bbf060214dc17f822f1e8d17de384882a8bc32254a3796b88bb320743bb86e28baf13a429d45d59a5a34641698d2080ab015428840c9a5d204b49078055019106ce0d98ee68ba7417c7cc40cb808a032cb58457d86b644ca2b4c02f1a71154e974803f284a4c7c49e8c868a17142c07b454d869a3ca21ccc3990489152e1289693270113ae24982a688df11bc6e7801d095204da271ce6f2b761faa26cc75121b6)) (q (ReplayFast.packedGroup 6 0x13363ad96c2898b35dc16996771ad912e641590c9047a1ea2257c77922fd125e1ca82a688d7120c0188627115240744768959087e1adca8544698352470221ed2f5223910ee24a84e9258618ec2b682a3053e0de46c687ab1b79108ea348d94882b491462e43f79cfa3d641a683371d750fb6411872b0a210e06709838123d63c0a1c0c2d30d050cb603f8f6280ab016c02a430f93f6192464542f38a82150c25785108587476428440f381e6051a10ac669130d0786a908c9883170074624832c813f072c05c830e80b3028c3fe80590fee062c3d587f10fca56a468087a90ee60c0466a81e101a221742c88d6306f230a4645816f013e46a20f0c65d00ce0c04aa286a90b7e23444fa418b8b7e078434c830100b2337c3f88e6f0d7e1a5430580a30b9a062c3c18d6520b907861f583011a55062e17e806727ce0c043548538826b284454d4119879e513455040a3814635cc14a80a31ae6047c09a811913ed04d627786490e2204eca6d853c81470fb405185cf02333eac08e82f31d9d028e1618fa90022046483783ed042a3e8405182c31f521a2433c8713026a436ca93966b05fa062c260904317ce033c28d81e10b760e0442396a4831704647d5847b07da3b3c4a082d3031508561618fa9052e3c3c08c8fab08f60fb476782151f26130c998894120de0b4c07c818b86623e24876818b1ced085616180111f5104661618fa907da1c341fb82150232123c279849724c50fde273907887db3b3c70289f7058e192479d42c385863eac6dd8f0f026a0fb476783f7082a2f4c08e8f9320de0b4c85780a105da0aec7c48fa1209a0f5c26187031d5a250220ac2c313ed0fde1f682c3026a120c7c98bd313ed0fb61618ecf042a3eac16a8e0505e70b4cb3f8f88858b1c4409d42c385863b3c32484e11e760b1c70242c38cba3b3c09a8f930906192437087111e763e841618941058e0b141988e051f1213cc08e8f3d24c61d0410687f90bfd0b0e38884c509f23812115c4d5001d085608e8e05060204ec8408faa821304246a241f783ee080c12241ed8d123a920c6d0a104ae16bc8518214821b149c2df85ab0a361efc0c6846b08d212240868535108617043ad87570e8e1ddc0f680190ac20b0c30c858d17a236dc1198423258236b4a96841507ee44b43ae410d8ac20fb4179810d031a12243df84910a6a149c82f856f250a39f411583690e0655bc5d687de87db063429385ab0a360fb2179c18d0a4e16ac28d82f307db5254b06948b297217bc0cc42f385e60f6e29a83da844f089c1e443db8b8244b218bc5c115350bce0c6849102864a1408684890f7e149c4d5842305e60c5c1b48ed8862f050c8008a6885e7050c1ed8527031a12449428423091211ec179831687b706342488527250a089cab7431786622502179c527031a1244942842306620434244847b06d22fbc7db42c38b465834a4594b90331072601e96f0807700ec01c9312821b07241f9818d092214d400c846908d6149c2df85c1019e58043b1874f06be0dac30c812f0219089e2b0905e839314d429991990b8215bc2b0818d092211ac29a80190b7e17bc0e48823044e08d416191b52cea04ba161c3f31f3a0b0a113c18d0392161c411881d0bde1244235851b17a214d42df8245044e0bcc9bf422787e6089c6ee82c386de0fda113c24507de39ac62a41c98bde0fcc0c68491211e146c29a8019091211a429385bf0b563dd42c6843b044e08cc16187270f9218643b1967503910b0e41583ed07de1ca4a05869f2ca5089e1fb874f0ba60dba0f6c5612a6507262b0905f0ade17043df82c32196380a086d5ef03ba04344c691b52a7106362b08535003207b43b1822d0b12208c40e85ef29fa133411d82330b1e4e5c0c685330b7e07243b2832f097234fa0e4c5610a6a07b43b1856f0ad61704a7e84cd0b1e149c2df85ab07b659d40c48a9b233e006411683310b12208c40e876702e61cdc299851b0f7e15d423d854f0d4e0aa421e85d91ede3b9401c822703921b2470d42279ee60b546f941c995361c8c3aa9299083e24b443d88cb02960c5c1e581c9173a2e1c5238aaf1662037411341c98392402c5cd8b911712292441a87b90aed10f658b843d11ce248c0148ef925323b02364c0b9148a291c5208a49147e289441a86b50f6a1b5c20f84588a9f0cc428d857508f6410c3268bef162e10f447389231c9610f447389231ef6596c2a78ef88c9b3b9470e82c71e910f6e29385ab0a361efc1ed9043214651e22eccdab1c8e0b5474343db8a6a15ac2e085270f7e033c4d541ed8ac215ac2e094fd099a062429a858f0a4e16fc2d5851b07b62ed425b81ed21961efc067829f1c0507b62df85c1099a062429a87370a4e14cc2d5851b03d913362b0858a89730ad418144a58e9e2792211c7370b7e16ac28d85350a6617040f6ca9b233e283c0f68afb15f22bd4a4b8a1e83db051420081ed17222e2452481cb094907b621181cb03da20c45228b85094b03744d64423971e29045c080b913850f6e2b0856b272e53f488e8498858716fcb2b8a9b14d22b840a284191cf908ae86583c90e05078e30586030a8d0646129816125090046274800f8e2606441158843092618d41508451002219dc7a88611001e124c31a84510022004cb71400f8542124c31a92c308a200440c8822b1086) (q (ReplayFast.packedGroup 6 0xbf4b698301267216fc1f4c5cd0b9226d49f389572d6d034e033878301a61d8486540d38b7e0fa43bf878300ce17344118817139a0bf4069833e87d316fc3c185cd003617241e9c06727ce0c04985926d21963e54ab785eb081625144cb86bc867f019c180841d2add030638e833f0fa203021d4c2510bcd0d4615096aa860f0eac43f43058b922b8209ac135091a15c2164c5ff0b3e0d3c1a841fb87a6258a0dec4c1200a141c4d541179066253491640c780ce06d40d78c088187045c39b85c1018e2ba406181bd00d20c145b680b100ce28cc3b08b6f1f2216d42e58b6316921ed435d810120ae1f4a08bc5c1018e2ba41e081bd02c2084c1bc40c781860a7c2e080c300fe06f401f830502c2019c00c80a3028e045c95240c38b9a170406193bf15d1030e2e0819116b62dbc0de80c301420c145b6825302c2469c587876b01620ea49938b6f08062db439c83a906620aa44bd897d119a22cc90182d905ba0d0435a8e9316d62ed4ab140c382c245940b093bd00ce170451980c31692094c0b091a7060a2db457480c72386075477b8b6f0306100c351832b07d1031e2e0825302c2469c5878ae9164a0c1c714840f037a173c7bf8f3505923b02061c5c104a605848d38b0f060a2db40de80670032030c06396c526ae057c0fd85d3164a2ba41fc83f5060e2dbc79987f722f5103e2e5897102c2094c8d385c1060a5b2c5878b6d0ed617345a48ae916da2dbcb1386bb08064c9c8b8897c860b103c1c48305037a058412985c100ce07f4b5f8542881f01440de438982c239ca182c21303790bee42f866a837b17340de86bf05f60f0420942fb8b822dbc35f83f300ce28cc0d8840916da172c3518b48837b1afc03385c11466058412983050b9a16d42e58b6f16c62d240de81bf028e061c17d8f3115d22d245b792a50ce602f435d8e0885f70fcc204874f0ec62c9405e86bb03420aa41558ad108fe0a5417d43058b820c142e685b50b962dbc5b18b490f6a17045b78ae90d7e0fcc0338a3302c2104c05e86bb03622db4b1390d71d26382c4c9834d21650c1635f83f300ce17045198409081e2c945b7830522ce0edc0348b6d1f22172c5a480bd0d764a2c82b8100860b170435f840f16de1024592816104a643345ad83f300ce28cc58781810ee20dd418285b50b962d8c5a4905b017a1aec46e88e10342233c47182a905560e245028ad104ea5a1c5a946bf82c2357ca8c96e91f9e430a351c0bd0d7620bc3e784190b82094c0b09595039e26444ca897f10de040403491a72d962c3c3b5878e800b190c0028e528d3f14fca3e85428d33257c0a4408180ce0064040469590ea179a2e9ccc11c510e862e983a08d0735f43ca83471add19a698480a286ef15ac1bb460fa54e49722d1c5cd2d99121e0388ca31202121a285cf5508790f8e71183e31c3d06e612089c4821f043c285415f8782057a0c2c185037110be3ba842e82ab03440aa4569801a168a270cb1709c10a3e307828e8953029425442478ff61d9201ec03d0ad108a6123875e83b308a40ec41c1846a0702054c2350151034e35f80d28af318cc2bc424b84965c0a31cc331199d070611481c0815308a4054462b84da3eca2d4c31907350d5e6f2839506ad0d4619c83511c81167e7498d41066e17fa2a7c7dd0482153c6e645718172287a246c0bf0269114605e80bf14310ab61569213044248244a242bfa27249a2145c40704961ad446d880b2aa503ae2b0801a819b033407582ff00ea002c5a48301169a29a45648a2b106e4c8c06d84a7129202c44368193194614745994193a8f20aa4079cb4d14d22d0c8a78ac8819b033418080f3008e033c384970b0df503ce77782ff001651e4a9380eb019a1bd4404870901e614ea075c7130dea202418080750a425aa407585330b8216fc2d58ed5001a15b42b584510c9e051c3eb929f0c065232075c00b28f2064c38980750a662ccc4da80eb05fe033418095e108122a6c51580b90516180c640941c85170afc974941c8327002c4fb40eb85fe01d40058743059626d4ab780eb0a665782075d15f063215c41b740cd86020bfc06680eb25c201d400587090e2a12246a78c132dda17f4290850f03261e0c2b285671056028c4da831906f25784315947881d70a540df84890ace5bb2066c71305fe0c0407582a70016010c048805b091a11440b385a90c02180c31d83792b960624066938528f103ae3898075054e010c02d848d0b524d24b10873c8127308c6ef819f0e0d01d6007955080171c44b4f82c50ad618e4228800b1206003c90a87110a86024c95780eb0e1e0bf403a868b05164b82075c53b0e22150c075859e812714ec388854301d6019c00780930f56028cab7858f0b3d024e00792150c72024ca1490771fe1175605093dc86ab17541aa82d505a2360a2d1c01d014242fa283c5070a7616942d185f10bde08c47a24649869a0d1c73e45d986a20d3c72845d3a1ea1df465b459195862af41d48ad48b1b2c4457583a916e1161e5a489cb168d15de34f86a318dd0a3e300860b051e3ada2a7c3391b7114e63bc867f18b5142650e8aeb15ce2bbcb398ae881e703cc2884277835e06d41224037806e09dc6a4802b1b7d13e614f93ea825b06b409644f3a83200e4acf44e7ac02106421d42c380321504161854289c358f46df80331c8d) (ReplayFast.packedGroup 6 0x188c66b8bfc827704ecb6b43ebae0e150a1a4c2051ea615dc22f426d85e23ee211ecec106723c0211aca8f14a6064e1d38a92821b2a3c04cca53075a2a92003c19309263aac23d810d0546001c3898099052e0a840518235047a3b9477f86270ade400472683492226158477c423d800e1c4c14b80990546064c23d8eab09260a84051810d046a09b4790802f047a22744308077033e25ac0c9847b05463aac24982a101461c4c00382970132043411a834717dd09b66cc82d31a9908f61a3802f179a4fcc7ee42359afe3c847e68fb70c4e3b6449a89f2845b1b64a5841938ad615bc15080070e263aac31992ef03c6043406882a301320a5c2bc843d066208b492f89a3032608f476b85c10d5654620c9c0070e26043404c8eab0546064a116c0070e26043415080a31d561cf41518099192a064e8cd931905a6228a086c0070e2618cc14b873d05421cdc32e8247021a064ca8681e30a8e4bbc7aa822d1d6e192c423882b0f620fcc051930b24da4f7c8928f95081209b20c9c10d000e1c4c14b873d054219740c9934901460fac260852b04690fae00382a10e260a5c0c993490e7a028c936810d26161974ab787fb11a21acc9ef426d89fe1af211ad30b24da508cab78513240e2c220c9c1930982124c755810d0e2608d429f811d04b30f54a3c423583261d3c33c8eab021a1cf428f8019036e043439e82a30e26001c11a8b6b2d6e29c41b686b7279908d60038633048e0fcc3898099052e1cf415087370cba08d45b891490db2202c56a940f0ea213645ba82b504d908d660d87670ed21dac1ce8b0a8327043438980070e7a1cdc32e81930a3e144c0db8b490cea203c60d8b4c8327197439e80070e2604343a784931d5611ec15182a1046a0bf408e852b03262d2211ac737036e08d41f5933906620db44dc4235836e08d44b3896d12fe252c2f58b5b16da1da49f2878c846b06dc11a86d70e4645245b6423596a62d5ca598a2c821b15bc086422d8e26001c285410d846a043431980070e2608d404c950d03c61584116410d8be2043211ac56b046a1fec48c42358662001c31982470e7a0a8c3898099052e0a8475585c30812102c12c950d03c63adc24382fd02420474088804b046a0914a78942e890f001c31982a10e26543414b824703c63adc755873d0546026432e84a52632228c6ad8d3b2de618a474881272546433c2438515019d121ea11853d0982272458480dd090d129639e8007192a1d3a12cc40b0812001c151871301320a5c29a852700324aec067804b046a096415a84a4846b08cc11a8c4e8b871fec20b80070e2602642e192bb09b24c1a2e1c713000e14d47aa85c1082d0966319867904b10fae5438a89150a1da460d426d9d6e1d34865423d9afe0fac76c87391e2d004e41c86d90e0245648a440078e26001c009868925761d4483940079d561cf43ad8013000e1d5c67b9478802719dc3cb879d054209b47bb8ef2800f001c33b82a30d123aac150811d002608f404944b994ee0a2c52940078e7a1a2400382fd14e61d4c53b89b714b6266c532958700263162003c0070d12178c2a092bb0cee1e5c3ce82a10ea21bc425c44ffacc61edc4b2897311f1001e39e800714e217046c840078eaa1d6c3af86330f2e1a2433b800701f2184427f80d118b6170cb7144ff8e7a001c27f865d14ee17049f6876512da598a3b2c5c114a603e4344908714d21454935475f81a20a8433b87970f3a3bca003c0d10cee1a243ce873d0ebe001c0098a0c8ebf3aac39e8f77141a1d5e08e82ca89ff1d5c33b82970d121cf43ad8797054218ccaa2925f13de2f2c11984ff1eee46a23abc2a10cee3aac3cb879d1bfa1d0cb3684b88eab1cf4538474f8542028a3a3c11d1c051d0607a97048e7b0a84151856f037d1ce678a8e7b11263eea393c9c327bd1c8e36b8722807700ec7234723906a1c02262cd45098a347a387c0bd05b91c3600b8d708e1719fcaab408782c2021a370c18920d91b26128932118be3f1a351c80110161c02102c71104090f467188dc720c2375a102c13b0409031e10780c707a1081610296d72d5a3752339c05b0dc519ae7a7914725e61b3487345ff952e1f04b004405880a2f0a245c6350916260a2e9d4a30a81173e3de87bb290e1e9a2cfc16122b5008641d87ed004102b63b786470afd029605280ad0a21025e9868b3b012e2a622b8c2351f45158e61390c11e9513962a18da509c9077e8b4856303bd138e26d8510892f4a7c1bc448d836a097a22fc9fb24ca3d4a20ec30b05aa117a207cf4d241e3f144f643f58c5251b203ec11f00f90fae8d98f8887d3019c1808a731546051457543d383ee2f8a069c3010b7e0fd41f4840f0816034c5b885cd06024f945518b6b164e09ae8a285c91695034e1f483f5081e16fc06985cd04d617241e982fd158e2b2435b8ad111a219741f5440f80b2006a135c6d900ce17342df93e704d62cec8b683f98b922cca135c3e908160b842e685bf07ea034c13585b30b920cfc3be878105c20c0440e881707d6047c0f18547052e0af431a831b0aba15cc1b086970dc6228c98c86ab1c590fae08f88f1200a15b424b837484d70fa403385cd0b7e4f9c069830110461aa43f384e304d62b3408f88f107d61b8482e426b84d6376a1f4c5bf0602019c99c82fd07d25b4a1fac0670ec2)))) (q (q (ReplayFast.packedGroup 6 0x24544598162852301340de80d10016047c29d8b6f16762d4c41886d70dfe25b448f82fd15a245f422984ef114506f603e80d1037a09e6180946b00ce01349f385ed27a6251440586d912e609543a482fd1519095617e8ad68497019c02693e70a32092c145956916b1092eab48a9c837b0c04a3580d100fa019c02693e70662002c08f825508f615e40de932112862514551909f122e2214459891112e6101c12592110f6609e428c8b5505fa2b4c63a917d0552114c27784f1135d09e62038b4b0a7602fc0e384d31d5213ec268906b17990956180807d06622a8c5b98b3d242614ac4a28b4b1166244405f816389a62fbc75440d180fa0bf40688255060251ac2bc81bd26422a8c0ac81631286101c28c909f16aa31d4167925904bb16c45b2425586020344a3582fd0d5201f4033800b023e095435a84b902b2058c99085190db2250c5ac8e0f213e245c63a917d0cba0aa4229811d1a49095618086b5168214ac0ac40d1809a03420dec067060229ca03ec2fd00fa047c0de8369103506f603e820504aa047c40d836b023a109c3ab407d8602173414d807d0b9a06f203ec07d0146047c0b693cc844f29ec565407d8b9a047412a807d08120754925407d80ce0c0417e807d14e506f62e5830102b10166102805882c72b5c35a8ad281a70dd4aae95c707c903464dd86b516dd02ae35a8b4080fb296c53b899b14c9018627e95691595002e274800f0ad601840058dd51d15002e00581410ad6003c08f806101a201f416a811d1c6101f62b5811f00c201f40558d9a80fb002c244856b00c203e403e94831fd602ae3c580aa80fb047c007800b028215ac03080d100ce0cc403e80a303720eb42a68a8b0b9a2a0203ec14100f9034640d866880c3002c2b5800f0282122403080ab9baa028a030c11f060203e41d287ab23da3fec77f834f28fd002e005811f0ad6206a005c061001e047c08e82fd054e019c180800b00ea51e419395e1061e0f5c599840b0bfa05645e3406180c2028c2e6800f023e047417e82a7009a15ac2b680590f563864a3c80d3067e42bcaf08fd11fe60e7c3bd4061801e047c090811d05fa0a9c026853b09f6019c18080f90d9e15ac2b6855f0f56345cb768061215e57847f891792aba208c37493d70ba2162452b8d9303ca028c70c8ff307260dec94b877b1c923df2030cc2d1b82308c699844e809b047c17e80d10156089c02683e1054e163ca2a806105221804305816280c30184b21404d8a5e17ec0558351009a047429a811f0379089e1a880ab009a047429a852f023e089c626900504f226aa113c0ab044e047c08e83e1009a507412e835101a2019c2b5856d0b820fec05f8f9487f716fc2e095af08321f5a1f0c535015603442918d4f1bb50d46055804d01a214d4291852f023e0d44421807507c10d4629783011696019c297825d2ade013406882fd0a460c045648b43169a039433a8d851171097606880a28157034429a85230a5e019c1fd83512d1e02acab780a2815714d41fd81e30a5e148c12e8351182202ac67e800f08e304744d543518a6a0fec29781e319fa003c026811d0a46047c1a889ab208626ba1a8c52f0a6a0fec0f18cfd001e0134068811d023e0d447668e0105aa3e5a1a8c3fb0a5e013429180672ade0d4435e43fb908614bc007804d01a2047429a8523023e0774003843313a6342c1f3c8a326320b543f943e1a58240148648d0a844f0344aa8404d8a5e14d45998c4d0099077618080590d9d0136033853514ce077408e89ab0a6a0134113811f0a5e148c08e81e301a2019c82184b70b5a028c04987571f1e05b46304227809a034429a8523023e0c0411386b71679089e03380f9054e353c0518f8f066251fa0eec0d10a6a047c18081dd01462cf435b856d279907760338a66809b03442978075023a148c297811f009a19648218c22809b0474291852f009a089c6e1404d83ba210c06882fd0a6a019c18080f907c25b0c59e83310d6e0f9c86494071bb610bc365804d05210f9e198884301a214d429180f9000e1b2414b84330386342c60c43e19d4a1de4003927283bb034408e85230a5e077470190431bbd0776068852f00e9034629a811f10360a8410282fd023a0974291852f060203442f7856b0d420f9c8028d0b04f211c41fd87e10c16169c7f287cd07c24fe4ae981dc87cf047c40d85350a5e148c08e856b040a2ccc4d58227a08651e2068c73d023a089c08f881b06d20cc429a82a1040a14bc2b585bf01a2162c28385c103bb0c041f340d184ba047c08e881b044e0da4068836b0a6a15ac0258523052616fc18083310542081429782332a3240542d5876303ba182c25b83e787064c345bc875d27190776a0380d1060203e42ef81dd200a0f9c5bc8bef1db91cf608f85611035089e39e811f1036019c113473d823e206c08e85350a46210c3cc873d1056158498a94fc8e7b0a84b2583c3040a170420c960113fd1ce62638ff48e034c943a293648d931d6c4e946c18ff64cea35ec301169a19d65a58b4521a22d0a193c9b50145080e03886c8811704cc75783d7040612a404583268c971fec63e45c386ce031a2bcc30116e515de38a88468a8f3c7c0128fd68a171b0457144ff9542051457444d9824217c42a1442d885a5be2252cec51da1124e16a952b090f0d3419a8e70887b) (q (ReplayFast.packedGroup 6 0x14640a281a302ee30cc5af40c580b2002c12785eb128e21f403e86cd034e01862e68aa480b3037c1bd801300ce03e4030852b0a322cfc7c789d913ae2cd402c824f0bd6250c48b909f0189018612785eb128a22144a18917213e037c1bd807d0026019c07c811f01e6147c0308b4d13c227745a182fd1592031664e80c522f9018635b806081e72ccc4ab80588017093c2f58945110a01f400980670016146408f86cd169a255c079411f8b9a26d49af810c801711ec12780df0026002c08f8121074a142cb4786d7229219748024121849e17ac4a189170d9a2d5c36b9149090245f4079c2fd15a9037e009806701be0f2453080a281bf01f408f80df0ea6206a06fc07d0b66028c0098067060217341d381932a8a2c342008e96818b037c337407d80fa01e4009800b009a047c033830102420e9407980c502622d244fa8b6b0a561464b4786b511462cea098c04d00ce0c040988519155205645a584fd05fa2b22098c30128d60314009804d00ce04c45548ae12c22056492985b5168d04c61d2801300ce0c0429581312a8a29cc59e93f116aa4c8417e894315a6427c07286df238e0bac6c28b5c8263019c35a813114d61b5c948928312d904c6127806185fa0182062c3a500f2004c005804d023e019c1808b4f15de2dbc5b98a770a56146406283a728d62d045ac82fd162a4c8436b8ad72d1e250c707909f0cba31d41548d2481e701f4026830101e614ac5a4815904f22d2a079c0132c02106409083a500fa01e4005804d023e019c18080f3169227d459d8b6f16d6146435a968f1f863eea079c0132c0201f4180946b026203cc5a583e913960972079c1310026106409083a500fa002c08f8067051612e45a78aef16820e9c28c8b152d1e03cc341865d1c1d04c603e830103aa2a6a090c301024204c40de81c7039e07565518aa70d6a092a0e7c30128d6004cb008067039e29cc6f88b72839f4d0c25c41c78026580420c8079009a047c0338301154229c45b78b6b080a1ad42b7881b1f1506f600981312c021064090806700fa29a454d81451cfa047403c811f0ade206c3a1413180fa013403383010262172c5548b4902b22d3c5a58c6b225104c6090807d0b965842090c11d01460a84098852b00260c0409083910016047c9e782d52a0d0506b0081d504710486090813180fa004c570412180260134574851900260134033868f060227e4575407d80261304180807d165e0134033868f02422bfc58082fd09fa2b02090c07d05fa004c02680670d1e0c045748aeb02622af203ec07d00ce1304026830102b22dbc5b98a77049e4f4c079c30116e61b6412a407d809a0c0403e8b6b052203cc180804d00fa2dac41884030d7642dc37f8b6312da22242da935f154101f607984030d760c04127807d22c2494c40588db0b6a2d92079c04d00ce0c04538807d14e603cc088c6d905fa296a079c403216e16d453740e188f6141c80240d185662e9a03ec3010982056403c80130832580408e8e15017e09e4551407989de08140ee4017802e16cc2ae8998802701e41808013167a004c0e3405985fa2b1a009c01302220164154807d00ce01349f380d105fa03842f586cd12862b5484f895718ea2e8c5a640e1809a047c5688b6d0f221cdc40d80a281a301341808b6b02220134033830116e229cc9f2932105fa250c84f830100b2358c154952715a631d45aa851902822d2a009c11101a201f40268301002626ec0de8b71164e2a8c9f2826a80270bf40e38059037a436c0888d63055201e403e8067009a4f9c15e92a903c603842f5801312860dec84f8693067e31d428c8b0881c301340058ad10db22db407993550e72258c5a4909f0a3231d45a94013838e06f40888059055201f4033804d27ce0cc400981211589004e2f58943213e1b640098c6705d20b9c07089810762229a0e3c059037a0aa403c807d00ce01349f380d116764bcc17e85eb158e250c58f895711b245bc59985b7167106f6068840b023a0c3a088c0590786358c06881bd0cee08643b9867f21de1d9c03380792b5a0a64088807d009a4f9c0a0943b0b920134033830116962d14534905d163259ba0a0c00b08e10486033804d27ce17ac4a4896910722b5454686650e46451411340f3967619945b6405981e601640684111a4c20ee203cc14100f203ce08e947880f3147c29582a900f21a24026806702220e9417e80f30a56147c0a0807d0016001c1ea93d1255232e4aae411185fa01e415486890a56147c088851f0a56410c0a080d10016047c3b0881b0e8d0446026806701e501e608e82fd038e0a4c0de80790a3e14ac154800b0282013403383d501e501e60e38293037a0bf40908111023a14ac28f80d100fa013403381cf067e0a2482a81630a56013403e81bd067e147c0a0847b01a20a64005811f01f20b2c611844f00f2370c2d283991ead01e6165833100f2520c3838dc106c20f120e7c1c70526028a0e3c0d1023e1d8434540f381e62d220ded51701a1058e59091f881a3013418081bd16d6013403e81bd2d9e034403393e702c613ec28c8aa116de355c5a48831182a0a4437f8dfb12da25943d98889122a22cc4b981c70356134416f81cf20d63172148c6d905fa2b420b1c04d00fa06f40688331052211ec2958aa116de2d4c6ab8b4910621b5c37f896d12ca) (ReplayFast.packedGroup 6 0x15409b828305c2019c0a98b3b01da268c16080d482a70bf417089bf25d2003410c413785060c6c17e82a7025a010497f85a91f4a208c4ba82c12b8233cc974405582ba0e94141831b05fa0b844df86eb056e01541538e5b025a0104064839b0b5242fc1b08365199629f41c0878b167d01561708067167616fc02a40d5874a057417089bf01aa04dc07680550ec24dd209bc28306360bf4153920f00825bfc9534031874a0574170800d137e406c14181e30546001c160837106f21684137861b0c6218d41658031008a2074822405582ba0a0c1d280ed05c200344df80d52036299c0298b3d16fe2d041d2815d1346089c35a8e7d033e04dc59a86f12d0e528c1608ccb21b6182c6c1805508ed04de36b8b3f166e2c7c548876903f503b617089bf074a057407683190b82054a076c283073a0e6c3a5882304761d8c3b085c112ea56cc75b400d874a05744df8067015603549d182fd20360a0c00a92e9001a208c40f941308fe4bfc30d8233054e0bc438280070c6a00c42df85c11bd100c60ae837b074a135c16686ed10ca00c41138f1504f64c04454400d8be2057414183a505fa03549748d9f001a0c6cabb82b701da4e8c7df81e902ba0e941ce821d1f7e4ba41538007026e3d5c2e095ae843b4ba41d28361054e014c2df94a908bd07a61cb9567054e18cc1ba837102da054e2df841681ab0a0c18d8187089a096c41180d5001a3efcabb40d5889a208c14181870b520c6c72d824b02a502ae0ae8283074a3e3c22690f510461df40c58ed51675019e4df8053158e02ac7c7806701aa2a0c5148b3d037b45dc54c40d5815605742f18f8f089a1df414183a521ea061c1298fe701aa019c10e8a28815705741d2901b0506014c17e81bd28ae07a42e6824f04aa2cf40559569166909562f1945711d2528c22985ed167e251c533954d166d093e20489a2844f0fcc4d195d883d3057417e83a50506014c0f489a30816089a0f4c5e311d2515c2f68a99128a25245148a67163e221443681e8837b057414183a50bc6061c22685a9104608640a981bd04970b040f182a6844f2a6459e828b168106f60ae844d10460e942f182192b12014c17e901b002a06f41794219874a0574141831b00a6113441182fd20360214a8d8e5b1f4a0bca029c053019f0bfc56340538432033c0ae8053030e0c041d280db043b23a459d82510bda25244368105020601a48748d8084330c0451440cf82ba014c18083a505fe2b1c51485c1032e033c2de8a54819f170438887130a42089c0d180db2d1e0c0437a837b0206219c84f821905d20aa429680cf1b82575410e42278dbe2cd210ccc9d1669014e180815d06f60bfc5638219166628a4533824d044e14840298b34844f2cfc1808a2904322ccc17f8ac723b62cea029c6df01b61c4c38883010dea02f48d18867213e245c4bc82e922fa014c3238281055240744ac821dad524aac66c844e84330bfc563852d167623a459f8219166e1da453383011452108406d85170bd246c49918b35038a15144a186df2416087424d85950f6250f210cc15d074a30cc1808a29167e05741d2901b158e148459d851723b62cca0e3c517166506f660984770caa458a0aec1bd158e089c64a8067145208645a0815d03462a641458b3b167e4c346c086b50b5635ea0aec6f5043206f45638b3f160a1dac64a8067145200641d280c30b82058412981c704a2061406a822302ba2cdc8ef84530c2908662e68218844f0bfc59e4219837a2b1c17f8b3d0b7e2cec64a806714520e946c08a99215625144a4888510da26946848143039f01a40df41c7992a019c5148b41039e09440ee41bd992a019c51480db037a030c2e681c704a22d042dc8b3303bb02f491541bd992a019c51480db1b0206f4474857b1675075659a91a5237106f62df8a99192a019c51481a3037a2cf459f8b050ed615645a0882f03aa2cec2908b350dbe069c2d58b3883ab2a645a08c9500ce0ab451441c7967232540338a2901b60e9406185cd16821ed40e3859f07e60c240e7c5cb1665071e64a806714520944058922a837b0b8464a86f50f8d069e3da81cb01b6089423088c106fe25e20d1c2491531064e1b883752c0a105a098c31b2b9e4832090c6232bfd01960329106823f0fdc199870306a60cf475c411d8c5a1052088c4750e0503ce1e380f281f318b41fa40f38022554206fc7990f3e50d434e8f84818b31ac940407d871a593203cc4ff14e101665348a9b028a2b82026d62b15bd004e1f985ff2769002e03e85c9009a019c0058a710026031427f830116d601e45a48d570d6e0164026800b06022dac5a486b7018a355c033801300f2164c7194059823a36ca005c0670016016406f8a6880b3019c005830114e6031452981112275002e0058013018a2a3c1808aeb01be2b8489d86d900b1037e2e4807c80b30bf455e400b849e016406f800b00fa1d4c3bc883b1d1e1ea432e91490da2562c7ab87c106910166127830100b22d94062936115464df473140c58b9a01f202cc5b300f9002e03e801300ce0c04005933916e24c8c4a3894510fa221402c8b650b764d845519311017e16c45a540598602002c5b8804d27ca01f42e6801306024d8455183e91395002e06f824f00fa004c03385eb128e251443e888500b211ec00580c5074a17341d6811f021a))) (q (ReplayFast.packedGroup 6 0x54c180852d012d054e0678301145205345a081531676057417f8ac701b607740e3415d81c6054e1808a29029a148429682ff16662b1c05e81d50b5e2ce20a6c2510346170459d40cf8b7e0bfc5638085060228a459d88e90c0e0fe2042c8410e2605440a680cf010a0e941de83c3078e054c2e68753296e28ec59d804d2236299a0a9c301036e28a459d8b411666036c0ee414d829a054629685bf209e170418086c4810b0abc3a9875b02a215bc0424151860214b42e086c4810b1c4c3ad814d010a14dc82396c3014505362e48b3b060228a412880cf0e26145c59a86df01b62d0481589431292427c43682eb207e09d4034814d07860a9a0a6c3011452094428b8b35168240ac0678943213e31d406d88330af6053454c949b059e494c2dc8b38829b0c0451482ad1681052e00392c0828f002c2a14139800e0a9a09bc2d305a23882009c0132c0103de28d818c81db0deca844041803204b402040238046023c01c4023814603dc076800f0602173417f8023136a509cb5b96d3017a50fc253402381da008c24a851d01ee014429b95110e22096207bc529004503b601c808f0072147401c8529014603b414a800f01ee55bc12782ff02c503de01c8711092a09643888301007e053423640ed8e26486a071c5cb0a75034e7618df705aa3e0a057c3010a761824272403981ee038c01c80af0146008c007830100d201fc17f81370c56034cb65933d0b22349c38a886d01da2524164938115d9038e15780398e2600e4057802324363644029c5cd1e6100e617f80f7055204dc051800f060201a401c96cb267a164412880db1a4e219c436909f1292038c1744039815e0db401c871102723bfa01cc0af00a61c4401c814706da38620a3c039026e014c388814b028e1c1a0a5c167004500e6389871102960b5401c8ff6828f0bfc0694039852a1c440a582d5058e00e40a181370662028c37a8623028e3fec3c58285023a190c79387851e15051e05191a11136235c14a871102960b5419880af0046065c1b18151028e3dfa0a8c71105aa065c5f88f0c8297014c14a8dd70e221c4c02992ab014600e405780230dea052c321828502a20d8c71a4151832e0cc4878889b11ae051c6fa414b8e26014c718414786fa0eba09cc0af06c60cc402982950146008c0cb87111c3213cc6e38ec113a2049c0a5887320a2230c47594cd13123be42b28ee4826f02bc14a8023001e061c8b1949121ea208c09b85a906c20d8c07b84a921b6144429d815f0b9226f209bc2950046458c40b90f5015e03b407bc71100a651e2076c3d7211a0f5c23740af80a61c444fd405380a61c440ca8f5280a700fc18090490142008c0b083010032424a011c30100a6032438894790602014c064812d00460bfc14a92e9001e1c4403482bb014627ec20785a901ed014e011830105fe0a5438992e9001e1c4437a8069015e154c07680a300a603dc9a48137280e1384a3c95630c16309ca878d4b04e60b5444c8fe91fee04e47ee413780d20c0400782ff004602bc05180f70aa60a549748711266e063c885947881ef06dc865869328464c2c06d8d2710ce21b484f89490a9617b440296bd05d2102c1558b2881db0c043888f4d015e154c05194791c324a5c1a68337117a3b02057c30f06024ba49d0402380a20c04389808505fe3d3497487112cca14dc9e5802301ee1eac18794791eda082c6c84041808206ca042c085190218ec3d54085810a003c42083011b4a14ec00c88950f564324217877928de42640a38511015e06c41298f9d0ac2054469784b51cb502be057859d2192210421787ab0602006405784b11a5d02be8e785d0810b0144089871100a20bfc29b968b014600d690d9510801f00d42b6852d006a32041808533010a4cdc007863b0c0a1eac2e085f10b7e321c1fd962d09cd02162968301006a5aa417f85c1190218ec3018521003216ac2df8ed50ada12dc273864f028e56bc06980ae806b17040a9871305fe04dc29683010a665aa4051852100321c4401a8197010a096c212807f01da3b9c00e81ad0312061c9598d4b2a1e057416882d513b622f40f481fb092627220fdcfe11ee62fc474341e98e220f520aec54d026a034e0698378806b05740a9871305fe0a5409b852d060214ccb548711280e028c29092e92ac60aec305860325be352ca878e9103d200d41eb8241073604d40968374806b028c18085330a5a5aa46a58e9103d2091c01a812d073507a616889da806b0c046a58e9106f600d42908711048e39a413983d5112e0b544e4901d0a8d05760a987130a5a0c0429996a9108a1eb43d5946f0b82352ca8782d11b22276a0a9c71305fe04dc29683010a66028c29088450032014c29b87ad0f56432421787730b82054c042825b084a01fc0768ee7003a06b4329832f239e0c049ec86c482a7133402941378a5a0c04b5481138e2251e2076c08504b60cb2064c0c902c204b4089922081ab0d8c63e40b785da02da02ac0bb23ad00c60058a28801b01540ae828305c2019c1d28b3b001a00c406a80ed10463682006c15d05060e9400682e100ce2cec4df831913461a5cad380ec81ab0b8403383a502ba01540f1800d16760a0c160803112ea03b411d95fa801b057414183a500aa0bf480d82e100a600546cf800d2536174a02ac15d05060e9415383a502ba) (q (ReplayFast.packedGroup 6 0x82a00bc0210ea649548818add0932005ca9b42eb8ea608d41758b7a87271d4c5bd42358b9a0084a9785bf0a7e146411a84d514d200847da8393053e02f49e7453f846a135453480211f6a1d4c3c3856d0abe02f47178daf1c6a04746e3451988f61c4c0a344d5878e0e4e3a987ab05d71c4c23d8540846b17240d1847b0a7d068e0d187130b4601c42e687530f560a7c2df82350a2e34a405e8392846b11ecace85d72009068e0d185cd05d601c42f3894910da06a605c81008347178c23d80710b9a0bac3a981a3151e2df45bd8aa30cba42e447f84d51519068e19885e3004204ec03885cd0ea620ec0d18aa30b461c4c3d58411053e308c1eb96de83470cc40cb90ab107206a40d18c8d04691356229847282ab0a440a384d5207500860aa8753004208149da87c10a82168c17f95f10a3115062e4853f8b7e051a010c75309fe008229ec1832a0514e601f811519f656aa29bc0b91072431229ac0bb0d2914be3bb83c724e914ae38895c28a4755fc10e4055849201520f6c3bd03d9147e41990de8a330814165445b891e116a087c6f10e81032e10780ca814f029c087450f8e22581a0aac2c502a912d61ea84b4896f13fc4d541eb8f3207aa202c04708090c4e3898312868b0d1463c44778276582a084cf5b021107f62408d3283af0d6c41441d38cee12da0a0c3d50d99037e23d80af0b82172c0a340af804605848b285c10b96037c10981ff05fe0504a939597015d050609d9478827b173420940df82c20504028951920fa05840a080511abe1c4c0eb96e904a604f40d8884101e617342e087090b96389429d862f0f32037c2b08f3f218e144485e8c2682830f042e5816104a6050435f85a303fa08c40e98183031211dc300860d22222f4cb1741d382821afc2e0853b0a1e3e1a0a0c5c10a761b940b0814103a6357c2b886031902430a0e9c1410b8214ec37294990e2d05062e0853b0dca1bd4389815d02825264848900482831c4c0b082531abe04f40e984e71afa17340a0450b8e2a17da179d18705e514262df8a76872b0e547a045078b92082a135c6d704d508f605181b904790e9e1d385bd08ad13fe130813a88474a5c2a68e4c874f1c441d3430988460c2209ac13515da0966ac88e0482771c4409d415b88a22a6c05c8258813b056c04e44fd89361342277c2990489127e12f9489048900663778018850f39146fe871f0e8502de6098795016e0a1c3888efa85f703cc24c41c99cfe1c0a01ec7110dea308c22782fb0e0100ee0e4803d007506561428b2724fa2c8a005c00b0329006600c849e8083002c020428780160a1a055c0190155064e00c81928277002c09d43eb80160faa246c00b0919139e00c8e5a89cb002c99b44d780165aa2266c0190b9d103e005840e8973002c34f44b7803214e225ac00b0a11114600584508963006439744a980161752253c00b2c710b0e00582c285e7002c17944a5803219f208cc00b0231124e005937e890f00644f44135801604d20f0c00b03c111d600587a08627002c189447380161852238c00b2575032e00580ca8193002c064446f8016154a094c00b025104b6005812c88db002c748446180163d7222fc00b2da1113600586c2885f002c373442780322792212c00b1bcd1086005907a883b002c6ff44158016483a202c00b0df50fee00c958683a3002c0e843a380320e8a048c00b01210fde0058d2287eb002c67443e9801654821f2c00b18e106de00581b687c3002ca2b43d5801649ea1e2c00b14150ee600c85548763006475b405d801601721d7c00b26810eb600c8abe874f002cb6b439f8032569a1cec00b14290e5e00590968727002c5214391801636021bfc00b2d690d9600c96c486a7002c42943518016293a1a4c00b18fd0cfe00c8e26867b0064ab34333801655f2196c00b2a950c9e00c8f508633006479c430b8032521a184c0191a5d0c0e00594e086030064a2442fd803244da175c00b27650b460059426858f002ca1142bd80164f6a15dc00b25190abe00c922485570064659429b8016436214cc01920250a46005854084bf002c12f428980162872013c019004d0a160058a268503006430c42798016286a137c00b145909ae0058a3c84bb002c51a42598016291a12ac00b14a1093e0058a228497002c509424780162832113c00b145d08760058a328433002c51b420b801614f20fdc00b0a7d07a60058a2a83ab002c51c41c7801628c200cc00b003106ceb008d7e823b0d6408e414b8296274a0d6d52b090e12920d1c3bd078e2a4c8c88a52832b11cc87b8540831f1ad40ae418d85c2058e005830282bf002c8258f690a7d05760428b3c82a73ec41a18f5e81c70c2c20e86b880470a7c011406180c20c04519406186020e941de8085036e0ed40a9806102ba054c1de8301074a0ed404281b700c228dc991894512e6287451c8df12706284c515851701c5057618083bd146e4c8c4a28885076a28742e68a130802398c2d98a3080c301c423480cf287e2bb417f8ad501b64634030415386020ef45068a752702252443681530a2e29a48ed82ff14b5054e1808a0d14d649a405c80e314a5045e3898711178e507416a96851fa1033e5ef9322812f061c01190e8810b033c0a98a99060228a404b8b3301762d040a68085167e4c3435d81171af616ac59d4097819e) (ReplayFast.packedGroup 6 0x1adc26840cf805a2bac0678288839f00b457582892692406c13a80ce8027013454781450a3600b4575828915d242ac4a28911005a2bac14480130172144c81d8ae10936068c2684145805a058a067d4bd157901e6571807908f62bb40168aeb138e0a240a28a5d049a076c5749323019e073c4a3894900d6198c32f893112d207749b38ad928fa2b948d891d526d21c6c357842b0da64a420eecaed14ba07741bd83c90145077623d8ae315b22fa49b4947d15c9076e571851b00f10516144804d151e092403c8aed005a2bac0a280ff039f31a42f5880f09750516144804d151e09240168aeb0a362ba42f589451222051436c86f7157a004c05c8513207613f4570414595d20a240268a8f049200b457593d3028a068e016872081ff146c574407995da00b4575828915be03fc03c8a5c81ff199441a80ff12de2614a61935481ff21c44408ca30446486203ccaed15be01e407f81518a2a2b8207fc04d15da2b7c0168aeb0cca1d3c07f4141805a2bac35985bf15dd03fe5478289017613040168aeb176e1adc70382051c6d01e60168aeb02822ba2026c5c1039d00b60268079005a2b8c28e81da805b00b407f85cd15dd03fe14480dd01fe2b8403c8ae90512013452e824d03b903fe28b8ae3041214a456f402d80f22ba40268a5d051200b4576883702a22b7c038820901fe2b8c28b8ae082a301e4574802d15da2a3c0268a5d051214742948ae326462b844a480bb237900b603c8ae9009a29741448151034600b2104c079009a2974144807109a9054603c8ae9151e01340a841db87262b7a03cc289009a2974126853315be01c4290852d0e121c4c5718ae1039a40fc572886710d224dc442807905d653ac0a58aef1e7e170454780bb19562fe43e58ada80f30a240268a5d0a662b7c038824d0a422b8c81f8867126e21ac43e81cd15ca14b45708709108a2bb46f08ad90f0620ac2e087b1151e46042d58ae6809b01e4026852115c5013614480790b822a3c026852d15c2015443389370b5632aa03cc04d15de0a2457481cf055a2a3a026c5bf15d2073c54780eb15be013403c40eb95d20a2411a8aed2702252443680eb15c2145c57180b924d103ae1e98289017615ec06d853480f3178c0e78a8f051214a428e8ae115c602ec06e857a809b20cc1e98aef005b2b7c29485b308f60a245708a8f01760924573802d0a3a2b8c06e849d03b61d648fe804d09a2065c31391130b2e24ec49b891d1286140c4029156805b2a3c57381cb0bc604ec1448ae10f9e02ec5758547107245444cf83f300422bb403c802d23ea062423180eb0b1500b65708289151e02ec57381cb15d620e44cf8079049217ac4a3897f119e0824016806915ca1da40cb8143037e0e943c9878f0c3e0d147ff84de80f301e454741a18b7e03165708aeb0a8e128c22b8ae715de1ed43598831051202f42a58abd0de2031456d82390fb6068470a87d9132a264c15483e913520f9421c886f116a25a43a88f8b2cbe39f408082df0dfa579484140c58a8e2b845738aeb15de152c55e8289292e2a3c05e84a308ae1ed435989c705960aa42a985e304a217ac91593d30a3e4e9c06281471286251411080d901ae1b4c36a88ab0c3e11ec49b88b3122216642a482db1cbe134a2a9c5c115d10b2e16589e28a970a24a4b8a8f017a42e48e680c3049a2972165d687083a0cac4d482ca89472b9c57786b310620a241f99211216e26544c986d30db221bc48a88b512d21bf420980bd201a0b7c16e83cb0202128c0178855115a0ac22a3cae105122bac5738ae31922245c4b1854718762bba2a3c28915ce2bac5708ae31922245c4a190ab15d2248443885c700aa2a3a2a1c16104a606ec1b28fb4839f17342a180b1039e2b7c0b08ae907aa0a24577902b129221b49348ae30a3a144c5758159018a1cdc57483d5205625144888943126e0a242da85cb15ce2b840ee86bb0442134c2ed912e8a872ba40e78adf07aa021c1f985cd15de16d42e58ae715c21aec929453585fe2af20e7c0df02c2073c2e58ae907a60f541448ae10bda25244368101017a0a221c9cae90512297403884d515c6145c57083d30512297403880ff0b9a147c57740ff85122a3c1c980fe857f2bac0f2851915be004e0f28ae9051214d42298a8f07aa2ba409d828901720afc571846315ca15045768753002645da15fc2bf24f915063b491df044638e228ccaeb0512146411a8aed0cca2ba41ea885b0609146628c8a8e8a7f2a3c57482890a6b4b5c577451995de2bac57492d70511135657483d3197a0a221e9c289106e20cc57682eb15dd01361448a5d089a0f4c026807103460e4c576883724450f4e1448a8f0a3a14a45718ae101ba02ec89e439383520a24547844d01ba2b8c28b853515c106a65478aeb03524b6a0a2c51315c101e62f1814500f106a64a4886d03520a220a2caeb051204ec2e48ae101762edc35b8e3280f301e40a88145048e0ab453b415194ba0a2457780b925ae20cc9178aeb20322b8c28e8ade802f005c17585bf010a051a00bc7530f56005c92a877522061474244816307d240ec22490ee802f0e4c01082eb002e1734208875310760f4c042815087a714740a8c7ab040a058c1f4805f856a12c200bc7530f560a7c17587530726054492a8021093254dc02f806307a6005a0a8c53b02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c02687b5169a000c3b5882f10da24740d382a5020a45f44bf848125f900ae01585bf002d00ae54d802b00f2013654d8b4703961ddc00b884303d202b456480db160e4ec40169657088629a41e395330ac20c32015c017169a3fbc583876b0dea20fc5a780ad15921b6420f80170f6a10d400182250cca21b4015806b166500ae0f480dd083e27744f08229039640fc081829d07fe00ac059817d009902b60368a9b002e0bfc5a581e900f22d1c2df9497169d01e62d5801680db170400b406b8a362d0a00bc1e9016e005c28e8b43169201e44a4886d24d202c44a1909f02760bfc5648c75006b0aa4a3c401783f602dc004808f006a2d3400b868905f5005e00480b7006a2d343708b45169207a45a5883904a217b44a3893108a645cc00b8b06806b2d240f480b7169620e412885ed129221b4004808f032e11ec4ee89e1006a114c2318b450ed215048ef822302e605ec0bf810520fa00ac54d80b3109900d60c68ac92076126c37880f509f62d240f480b7169620e412885ed128624dc4a388cf126200240478035168a01b417b80a500d60fd4b85406d959211ec07882af186e3ffc1d28b0722e652c4933406b95360634564903b09362d240f480b7169620e412885ed129225a4004808f168e2f9c29296870d46197424c82931ddd00d60c481912ae2269c54d85450b2e2d1a00bc009016e023c282818d15922d245a58839030e0efc6819101231641f40df828d2cae2a6c0a18165055e161c25981de80132d245a5883903d209442f68949129e21b40358b4d006a088408280170b9a0022035ca6900d62d140bb8b4903d202dc5a5883904a217b44a4886d1286245c4a388cf126221f40c6847b0f0e4da405a8b07163a4d9caa783851366013c05694b100da049c934842d229902d60c68ac9050602d40f48b4914d201ac5a28b4b107209442f6894712624da4229818d159255a45a1903b2d0e5aec00b406b80d602d600b85cd02b101ae0358b4d016e15d4534818d169607a45a4847b04a204ecab48b430972118c5838fe926ee4d9a035c0b7169207a45a5883904a217b44a4886d129e1a2401a87770442524c08280098f0e05645a781e914d22d2c5a48251027640acab493d3128e25244a7880f0daa233c4368969006a598c1108cef03a202d400483a500ea3f72004c21f03d201b4035818d15922d245a5883904a227744f09279024a002413288fb070e2f5c58391df274a2d1200bc1fb09f62d240f48a9b017229a45a58839078a38e44a3894f0442088c43e8035169a1a3400b8b4903d22a6c1568b4f027645dc1f99257034a1d84583801b288d02de0a38b3303d202ec1758b4f169202dc1568a9a816f02ec0f48b3300a221041758713004603140388a6903620f1c1298161076e3dac2098075054e0cec8ff9185016d031605d82ff15922d240f48b3305d62d3c4198251201e21b49b540bb828e03140f48b49169a4e044a4886d04a20bfc56480db020602ec05793d4817707a45a48b33169a4e044a4886d04a202ec03482ff1592036c08180b10e26250c84f813b019a5ae413a82e505520be205dc1e916922d349c0894910da094405d8104818b07a45a48b33169a4e044a4886d14d2328c05dc0db15920bfc0a3407983d20ea45a4403583f6051c23d8a6900f22d140bb878703d22d241288b4b0bd6251c49889dd13c200d4229857f101e1db43b7914927a6187435691f2806b063456486f101ea13ec3448035077a25d414180a5095e02241b940358d1211ec03c8b4503d22d241288b4b0bd6251c49888d3031a2c1c8b994b1006a499a03cca69031a2b245a48b4b107207a412880790eee03745a193a5160e051c2318689275a02ec9b98069195902ee3448035874a00d203cc3ff274a2c1a026c179109900ce3a98fc8805b0a240198a8f002e13ec0168aeb01ba01345708547017616ac71c8ae8809b0a240198a8f0b7a172457482ad15dd00ce00b84fb005a172c2da8546802f2b8c00980330a360514019851300f22a3c0268a5d006611ec3c38289018a2bbc3448016818b2b8414480bd005a2bac35b83d515d21f3c2f5851f2abe03144a2806d2282216c36a88b3235a0fcc11c8e2b05b501e6019807900420fcc0168aeb15d220e4144851315c202ec801943080f32ba40168aeb05122bbc90989451222144c57086b30176134424d82bf207500ce0168aeb05122b7c1758033009a14fc1448adf05d600b428a85ab018900ce019802d0a2a16ac0d0403385122b7c52e8071005a2bac1758aef1062271c57482032032448c0d4803301b2035c0f281230b6a12d2009cae3005a2bac1448aed106a01e41d2801315be199407f86f101ea050452e90cb00e2406c4ba8ae502a2114c28881cf1292470457485ab0aa1073e0168aeb051221b44b481012cc602e457785cd151d05469b488fd09090506576804d005a2bac56f866502a225b437e85190a2a05045704151851201345478249005a2bac4a585eb15d214546e98ae1028202ec2df83a71c6503fe576802d15d60a2455e80db0db2527c338896d14ba21bc0268a8f0492319c0818ae901760542009cae3002603fa067c281064a0ec2009caed00f22b8c0098a5d0756432c23d83a5005a2bac1449323128e250c4a28931213e24440e78ae526d2114c5f480cf0a2640ec570849b017a) (q (ReplayFast.packedGroup 6 0x17040db406f843a135c2998085001e0bfc13c80e50dbe1c44a3c82a905d222fc48f917d08a6045a019d11705d1008e00180130bc614ec9148025023206dc011838900ba08644a185e4804b0094047805d128640ac0ea85ed106e08641e3803280bb0bfc13c80e50dbe1c2438a909f122e4f0c1748c9d237246dc14282a904ea071c24d917926665ae4686813f07761032012c24705fe09e407286df0e2200949918943213e245c9e182e923720a1415481c700b33094b3b9478804b0bfc13c80e508f601d437a85f312b240b480e821900b2250c84f8917278632748dc917d236e0a140e38851004a126c3e5809a80b340ac0ea904f0042173402e401380de004c28b852105fe1c440629479016208740ea80cd0b9a046412580bf00b2143c2b58072819b549c28e87112bc226aa058c7110e26145c28e808500720bfc290801300de0314a3c80bd016257849e740b185fe14840588ad101b614740428711002601bc01c80c5019a0bac5b680bd28f20aa438485cd0f5e04645508767234621ac433886912fe427c44288b305ca0ba413a88052d720e9423b80eb26060b643c78359035502c6128851d010a0bfc290801300de00e406682eb017a01d42f3894512922214488886d234604040818ad5090601c4110883709a6296c0588a8d26e24d8c56284770345033605e8ad716de036c128913c818b168c02881d515ae2dbc8ed8b748163168c17f8715015e058412980971ed65ae40c287e92c61029e09b8dbe80e7147401c8517176e021438993ce80df145c00140138a2e004c0014065815e43a2009c71100ca004c7e096771ea5004e35d8711002638ca032c51d010a01d403284830d761c447ee4013817a004a032c6bb0a3a00e43888d988027148410e86bb0e223bfc28e8039272625144b984fb00de1e1c9c18013277e13ec28e80390d764e4c4a2897327061e1c00983fd050a021438985210e220194b5c827506664de46098bc680df147401c86bb07fa4e4c14282ff04f225144598943213e148403a87110dea0864028932b28f20aa42ab824b00de06c4b5c81b704ea0b9c40586dd22c2100c090406f8a3a02bc01180658f9e1c4c29081b7074a147404284fb0e121c5403a8711043a091c419902b07fa01844a38945050a093c43e8931122205d49b9806f03fa120c8b984d30996089c24d8bc70162160c19683f313f501669be83f323ba16cc0e3403d883220f420887c100ca023c01e80592d72430461b83f102661c241ab40658a520174001403d88321fec0398419011e01643fd81970a522edc2b68d1708f61c4c149803c80b31c4c032805909310176299825f00ba1c2420c84110f5e1dcc3ba87fb0f8214a428e871505fe1c4c8e7807300b2029c1f8838f0926318a053c51d0b4a1124295405d8a66097c20c87fb0e1210443d787c10a522edc28e871505fe1c4c02e80c5026a033425b85a507e20e5466496b9014e10a412240cd8ada13ac16483d90729031638a852908321fec2088bb708f61c2438986f500e60a4c14f83c90ada345c7de80c480bb2edc28e9043083212dc02cc83d05fe565c3848529176e11ec38986f5092a01643a991cf16f60a4c0eb856d1a2e200c0628ae080b3125441e82ff2b2e142c38481d90a522edc299851d08f61c4c37a80590ec225c42b6825f1a2e0174b5c81d7018a000a02cc49518f601642b68c3705261fec2948bb71a2e11ec38986f5018a200c18240c590060dfc1e84059907a0bfcacb850b0e1207642948bb70a661474388825f00ba5ae41e480c506f60af42498171019a016470c40cd8a522edc23d80750e261c4437a8f1306fe4aac7848dd680bb017439983992c610316acd83c880cb1224248851d0a66019417f959703b2117c28587a504365ae4122825f036a0f1c1dd872b1331019620b841907be0f5c1ee82ff092214cc28e845f00ca142cb5c821b0782097c12240bb89ea2eda05bcdd10682368a05ac4190365003e14f800e80730a7c01c40b39bbe038c3bd8706815b3abc1eb83610279027e093809e80eb02b42788074815b1c443898fd0813f4bac1a1821680f30084b00407580ea1c4c3888efd1bc63f4203ac7130e223fda036c44d08da0b1c9368727161101ae105800f0a7501361ac87028057011c6874017a4de325ca7c82448007005c2df8003168a00ac5a68769002e07a402682ff0a422b245a180db00da2a6c0358b3308aa45f405c90ba80d701342998016809b005c18b81e903ca115c5db8159017238ca015c04d00562ccc00b853302c501360018b4500562ccc00b81ed160e1dc40c0841f03d20bfc5a5804d168619ec06e86d714d209340358b4f107e05648cb845915361ed4782406b802e07a42e385ad1536027c5a3404d8a36005a015c0171086000c0f4847b05d600ac2e0825b078e03cc026856300d60bfc54d81e908ae2edc05c81591a960a8c451406b802e00ac00183c704b611ec421804d0ac6170454d80f303d22edc05c84711a95013633b87750f5900ae0f482eb002e11ec0018b4514d207345a18521169601c45a7884308ae1ad46cc82a3053e432403a86732689000e001801720be15140368a9b03d216ac2df8b47169e072ca20893f1116531a001c0170b82005c2df80170b562d1c0158b4b0a662ccc0568ac90a422d0c36f8a9b045207a406d8b07083e) (ReplayFast.packedGroup 6 0x1fec41d81a100be3a34104cc7b2d0e057a02fc4ff0b8615b402f844e83432cfc011809705c207ec20c815d0342080e35b83f8834313fc20c87fb10be20ec01681a103fa35444108ffb18f60d6461180c71a79068601684ff03b63a847978359068639640d08f0c83fb025c17086431ab907ee27f81db00423f2c6bf81771dba3c64a3a902917c90786b43808483bf172402e41dd83ba2a620edc1df04c207840ed41ed873e00b20f4c52703a1029e0538e0c83bf077c0f0c2ed012d077e09d81db83b651e20eec28b1675076eb3b81da823f0dbc08f802c83b7076c09d85bf12a1076e04b82ed1ea507661ba82c9005907560df81d1817a29a20e7c5c9176d073641886b52115071e07a803c8367124432d41b19c8a06ae1bc802c82cb0d9c6d040bd80de091c05e81650d6e294c5388509034f20c4203908712da26548a94165817a170453840d98a362c2205ec247017a025c2f184c100c21adc26080d902ca118c81d849b048e42ac1238945129224444368969099e040437e843900d2197424c40d994da091c260816501b224bc46f40d9848e11ec06c41a58b0a1c9442740d98d6e474c12888392156216c86f857b2af2251411180d701b222ac40786d50da622cc48881a509a6134431081a7093618dc2c041718b8205c20d4d0c9000e10ca0d3cbab235e12b20d2c26304ce0b6a0d1c8b1113e0ac497682da83434024a398d96832b2f940278d8a80fb08ec03e419188ce009a0c7c6510e1a1b8a0c6c5b316ea08642d58b6d0b6a0ab455241898a2a000a059c1851dfa12543d5818901460cc416482c5069615cc89996770165062624881851c9a06147808495030a3a2c3d58aed06f259dc27082c508f63bfc7768ee50c82443c35a8666830b028c0c2847b092a15340c4878b17de3f7a0c4c54d03110616051854d058a11ec24a818503132fbc7ed4185a82e15348d6944b097e17e414a889b09423cb20c0c13d13de02fa0bfc527025105f66ef834d0e0d05ee3a8809682f30a848c94177831e2d020bac2e1012d05cea3388591ef105c62e5805c82cb178c02e406d8dae08b2007c00f00d9058e007819482bf003c2834009801e00220aac00f02a9002e007800a82b3003c0af4151801e13620a3c00f07d50516007866a8283003c161413f801e0bca09ec00f267104d6007858c8253003c5894125801e0782091c00f0f8d04860078472822f003c0944113801e1182085c00f08410416007841c8207003c19140ff801e0fda078c00f0d5503ae00783e881cb003c97a40db801e0eba066c00f02b10316007926c8187003c92f40bf801e5512058c00f27c902be0078ba48137003c14d4097801e058a042c00f052101e6007825c80eb003c5b84073801e2daa037c00f14e50196007820a80c3003c0fd405d801e051a02cc00f16e501560078be707d2522c1fa40519576095201ec00f09e207ea01cc299073500d63db82b0806715342ec8f06804b3c6c0858f2480470fcc03c401389523d4a007c2ff00ea003c294852d010a004c0118279043a00940db824700660e94030824f02ea179c4a3894310fa245cb0992508067003c294852d0046087401281b705fe09e400980392d7209d464e88bf1296179a012c00f0a5a008c10e82ff04f2004c2948039010a00941e780af00ca025c0c4824f1236089a012c7110e261c240078529010a00e400982ff004609e401289430a5a179c10e40238026003c2948039010a14b417f87090e261c4406e802315a200cc0cb80c3004a00d408c8867195d00ce0db8523201e219c84f891718ea45f415484531ab213b461140238026037400785290072021417f80750e220944019803d004640ac9c091c100aa1a6c53b8051039a01c45b08c2306aa1ddcacb850a80ab037438885a305d629d40388ca318465824433403d94b6358441b883315aa0bac56b40338026037400785290072021417f8033007a2a3415680b915ae30341758ad4807b02bc0328097031224ca019c2510026003c294808500ea008c2f34025a13e245c63a917d0552114c6ac84051859008e4a18949122e21b48be84811a4d004e0078529010a14b400982ff04de2b2c5a980db0046172c54e402384de0ab405c8b59181a0bac5ab400f8026003c0118b590b7e003c009802316b217340018013001e09bc05e82ff1596036c5a9843110d2221429d802316b21c4454e93710af62c8c41b8b5700421bcc01e402380260bfc0078acb04de036c00180bd00462d4c15d922a8047000c35d8013001e09bc05e87110b822edc719400f80060bfc03a802310ce21a448b8911001e09e405e80dd004a2b44299808500662b3c24e850108fa1d642678a8d0d76171c56b403385fe003c0128ad1004621a445980030e2200cca3c85af176d00ce15485af0b5a2a342ab8ad6804b003c011886d12920bfc1d48278801f008c4338917213e000c00986df01ca4f0c17491b922fa0aa4007853b0066087401283e1011e0172019c00f000602f401982512456044c2d18b2b16d23ed461240338e222c9402c8b62801f01d43888533001e021424094791f6a2192011c00305fe01d437a802300de02f406e805523ae04041268073013600cc240815d0a6600d653880c3154100ce38880350065026e52d80c3151900ce36f803322f901ce011806f000602f48eb8bb70186))) (q (ReplayFast.packedGroup 6 0x37646fc8dcb24fe36ca03fc5150a22063425e405180da015c0b8805f082e0f7420c809705de0104226846f2a521a441f982a3053e001412f8577190e0aac1228ba709ca125c7f687372a1e352c028835105aa30f2021c15f012e015c03680412a5205c4151829f09fe076c20c841707ae0ad403f8039051e033c021934c80ff0a7c007c00f0145015e036804108de05c4151829f012e001427f81db2d0e113c6ef80850b7e106420b80b51b8211f45f584e500ae16a4007404182e259d427f947900fe0a7c04b82ef008205c403680c9012e0a7c3fd8419082e0d8c15984e70ac214f2064c17100da0a7c02f929e81871704042805d0de203d42718365191d02d6229968f018a4f7c16381cd161102760ed80ff012b02142e2806480db0a7c04b830f00da024e064811f03621ca401f81db022a0e5c1a484752a52208c40f91630cad01b62e080f080bf16fc0ef4035887600ce27f8ed91c1a0b547dd402588022a92002c025006a001428a85bf09ae17040bb84ff261a0e7470a40058066017c035803500660a8c04b82e1004a16fc0bb84c1000a1714986400589fe076c76e8fcb1e3210ec31180051f7500d601982a3012e0b8402f80250b7e2d040bb815d07e62cfc0a5809318a60274b3b883109fe076c2278ddf0e0237043218c2f00da229480e86ff115e25644b294751d0219b44b98dcb1d6a1f542fa809500690276049802500660aa41f980690b7e2d040bb809d006202e42e08a98813b057416e88b7116621bc4b2810104d64a42049c025167e00cc151809705c2017c2df817709fe076c37880f52d0e145426b80930ee61dd4a37851121de170430d8419073a0cc471b8dcb1d063762049c8430f5900ce02f8025016a034c59f80070b7e05dc27f8093005a106436380330186038c079409381da210c0a580070b7e13fc2e093bf013a08dc3cd849711e6024c53340ed8cfe19dc4218007012e16fc0ed85c1013a05bc193965d082d034e05a800700be00942df817709fe06c47e68097004a16fc0ed930d2bb2526c59f93c502d2055cb2e830a816b076c153805f804a16fc0bb84ff03b60a8402f829f1b3a35546a88623012e0b8474183310b8202d202fcb3f004a0f0c2df8069012e0b84a4d891903f5009627f805f0b9a05dc77f8b3f00be173401283c3053e0a8404b82e1293607ec209802d02ee13fc138810901da170c08e87370686034c6118c7d1041034e27f81db028231f406981fd1e19047614f809709fe076c08e814105e207ac7fe81fd1e5d050627f81db089e07f4380411d89fe3fec611879f0f320342084cb3f004a0f0c016827100be0a7c2e682a1012e0b84a4d81fb077a05dc27f834106b204240a081fd1ff604746b4414189fe076c7978f0d023b1e7c3cc936d2aaa20aa084c413012e13fc7c18ffd18fa4db48ae844f1e7e081c17a882681db13fc0ed8d3d1d2a07f472c4025967e017c2e6809705c205dc0f284ff03b6009400382a3021200cc0ec81b1005a10240a08149098a3c443818fb1009e047462e8fa7112e03b4963414980be17340bb8025000e13fc7fd805f03ca2cfc2e68177004a001c151810909fe00cc0a0865d0c5a054c69e90f1113a21e49e6814882a718b404b82e109fe076c27b8897203a054c72c819f109224d20a9c15d009e518413f864518d22cea0a0c4ff0066076c6a88ea11da23944027819f0bb904262e68161021205b4061c4ff02ee3b4433b867f03b6526cb618edd13de030c2098c7d04760c4c0674109800e17340bb84ff02da00b4a4d80f301c60a1c1a78fd281c700b427f820d18fa377c1a780e281e709040a94025967e017c0ed82a7021205b459f805f03b60a9c0848a79167e017c2e681db054e0424198809705c205dc27f81a1004a03cca0381411d063ebc74a95431fc1050627f81db1e223964aa18f1e804b068402f8b3f0b9a076c153810908120cc404b817709fe11bc2798141235a4d7442a944b0c7e298c44e87011e4607c44768091004a4b4c78f41418d220cc427f844f05e2436c0d68043012205020d6cfe10e7232820d0c05f167e17340ed82a702120cc40bb84ff1d423c0c728864303423c0c0f2819701e6501c34c866c834313fc76881db1d42025c17081a10eb63fea0d0ce8112b2257480e88ed185e42a477880911dd1042604b85cd02ee13fc0ed802d293604240d681a118fa07820d0cedd1f160d3473e410989fe076c09680c902c24bc420796c30e85017e59f805f0ea6074a02fc05f053e0a8c3d58b3e80bf2cfc02f802103a5017e02f8b3f02ba04240d0820302ed068633f81a1012e0a8400384ff03b6074c41d8487056e0c0c71985c90739074e5a081dd02b9068604b82a1000e076c083929f03c1041e00382a103b2025c41d84cd003253cc18681d31992097c0838f650241042604b805f0542001c0ed802d083206840848209059104260ae86b10d6e10643e7802d167e076c2b6820b13de042416a85e10a9d04260168109042e3b4c75181e71dd5085e01682171d723b2c38e8ea70e75085e01683391a863a6c75e81e7809e079cb61420b8832025c0ed82088343001c27f8eff09fe00b420c81a11f62090463d85e101c5068620c802d09fe0d3c1a18f5f18f617846ef403380663b440268fb080bf2cfc0ed82a707860ef404b802d00460b840fd84190822) (q (ReplayFast.packedGroup 6 0x7600284ff1fa21994a3c83a5053e007402f8c7d18f616fc06f807480bf00b427f8fd11e26120c028856b0ada200a024c0491d81007627f829f1e2619941e0805f00dd00563fd80d4801f00fc27f947900f200740b68167001a00fc15082a305de00c4002878701ca078c032800f014613fc789805100f60054163846d00e2371c6fa80bd13a901ee27f83e6801f00143c381e30542076c31a8167076205b40028787091618d4150822b02aa040c2df800e80f300c4002878701ca078c00e8065000e0a8411e802c80cb0d8403c401d806200143c381e305e2001c07282a3054207641eb892b058200741978015207604fc2de8064807f59dc018c031061e00fc04992cb06a613b403d8031061e00fc04992cb00b6003404289da812700c414f830f012600fc061408580620a7c03d800d007e024c06184ff2596016ca8782d3268900c603d800d010a4fe427f80311a35026e06285cd01231ad49ef4085801a01ec04292870ad60e0a042c4ff13f6021414f807b001a13fc04d809101423d4a04dc085053e01ec00684ff0136346c0ed8fc109da5a1c032409b810a0a7c03d800d05a6541c04acfc101290216002807b1b1a13fc33482d31d1501ee27f89fb05420254003871f036101e617881db07ae062c1604075816201bc03c846900e5017e038807880bb13fc7388e4105aa369a018c2d32a0d003603a82e1000a1e1c006805f006201ec98683f30b8213fc02e84f113f501ee04d85bf00ba130404284fb16760534002815d106a1e1c1c880e7028a2a641e5807b1672072c8ab8943128a4e9cabc8d090af624dc459880b0da6035c2cd81a3095501ee2df85b700b901d6018815d00ea16fc59d809b037901d6018815d168201d48a08b3a80eb2d0402f8031029a057403a899300f60e4454c89c3034e062459a407b968205742d58b39263a172c0014075800a017c018815d106a076c45a896924b62cd4b43851505521c3c599405f80be05da033c4ff1b9638ec6fc8d2d013e36ca006c2e100ce0034055406389fe076c1aa8d17032a371434240418b92074200cc4ff03b6371474e401388d62f92002c013016a025c02085bf1086018c20c8417078600143858052800b076c0028013008216fc05a806308320f0c15384171086025c27f870b003212943d694790a720c02031c5c10081001602085c10082004c150814b0cfe0a8c00388430b7e025c05a800509fe106420b83fb00a605ec2d08065002226bc03184db03b20c8423f86a70615014e06882b50601010604b80b50026076c02080750d8e014c208807b0cee19fc04296870de20ad418c407b8082004c1e380b500ea1b1c3a984cd107614bc04b81db054e19cc09040758082004c27c850480a313fc7ee96891dc9012627f8f7f05aa37d2020c097016a004c27f80490082001c15082a30cee014403182b9005a23cc06981f11a9a361c21b89c880c7076ca7f95a90ad1014602082a300920142020c0b50026076c02083c3239e0a9c348952900ea01ec03188bd07ae4a7c160860b0c220cbc9a48d65013901ee00983c3016a0db43d54063802626c402040439bea49fc6eb4041816a13fc0ed802d00c60104153846f00ea010c0518e19066e3ab47604043816a010c63e4041812e03b40204063809202d427f8cf7081e3c4a024c097016a004c00281db00d201ec06782a700820ef417782f101da01242e68f5704be52ac5f187771cc901260ed8069054e022c2e1809705e207ac177802d09fe10642098cc503ee0acc3438fd100c6120c013804927f503b600980b5012e0bc40f5802d01da31f440140ed802602d404b82f103d600b42e680e398f6200a067c07b000e0a8406785cd005a02d4105823c819f01ec01680b501a631f4067407b80d2004c0ed83c3054e01ec069c17b010901ee0ed806900260f0c15380b500f60d8406985cd020d034e00983c303b601a409c807b016a0f5c05183610662105c10984ff1c32408c0cf806f14ee1ad477f8ffb0c5a0eca03dc013078606a400983c303b601a409c81d9012e0bc417782a700f6436c069814702da004c1e180b5082e097c41d85b72b5a063a069c09703b6528c042407b8026076c1e182a7012e02d409c81d92a020bbc33f8677000a13fc15a83dd094e0c2c18082450e6a159c03d83e6819f001c150823c8193076c15340a789fe029a05ac4ff016a27ea053c137014e0b5c77440b582e259d204ac4ff1ea501d6020809680db102c016401380be004a02bc1db027101060ed81e0802701b402b8041000a01d415080df0782106427f93f9002627ea03fc3711ec200b203ac04103b60a9c003804100ae06fc0b88167005a10647c6406d80ae0104002807500da464c1c5407581be0f0403f406d8b9a01d42df8b6d1072086402b804103b6439c0128aa5005a02e4862814321d62d9c09c955c80af00140368056812313fc9fc871913f501fe012802c80af01fc2df805680ff010403f809100af015c02084ff01e20d52048c4ff0a2a04a46cc407f80ae01046bf815f012a0e2a02bc057000a01b610c807114e9015e020967700a313fc78940438b9a31ea00ac1db269216844478015180a1a5a020c09705c213fc0ed829f00da05c4020952908de015c17882ef0086017c20c841706620f5c15a805100fe016c048841509c214540ad81291c12) (ReplayFast.packedGroup 6 0xd545f28dc4807b00042b58001006615b40d84033800200441ad805a800300f40008033000e0a84037403d80660a8401980070002025c002847b06f213fc198816d17de004c00a4033812e0b84000805b040a00cc01e800508f6012c394900922ba4b9402683c90f3e1e641368f42809b005c0cb907d072e018c1c0404b805a08144fd80c7139d00f6000805b040a0a4c1bd8097007a00141ed809700b60e341498001040a0dec01e81c7023500f600b801507020d5410a8dc4806b3c740fc8fda8067005c000809700b60ed4102833100662fbc0028015059a126417782f1047e02a401a85270a362edc12b82450bde086c4154035812e001400b849900b608141af863d076a0d741498097288615cc3e2832f08fe00d415a8281077211940ac403586ba025c00b80eb063e00f4025403388f6001200ac0a70065000600a800106c2022c27f85c328f10056000805b015a0054000875104220d8420c85bf001d0056238805a800300043fd8363267600041b180350526005427f82a1280e005c01d803108f6013494e844f1846053c380404d800200543264035802e015c000d67700020d6c102947918fa15f44cc4001800200c423d805f17dd000627f804d006211ec00b803b038609cc44e887910c20174a2d826900ee000414b80348003000472b4035802e516c0e1803b009a09cc44e886108f601dc44d896110f23f6c0008034809b15340268e8880bb005c6c3405b802e032201ace93039210f200bc29f002e00b405180350c92235401880a3002e00b401a8649068e0d3c2b782c51c2e0b547fd4035802e00d401680310146016c1088bba80b715bc12040358062028c00b802d0a9a0d3419a82c50d8200b40be864b00b9005e033816700ce15b404e806707ca005c04b84f9053e028c162808308f60a54151806706620e7c0b6934f17de0adc03a80a70069005e04e8067082a04b402d8295053e025c03580852076054400b409fad1651e204ec031088a019c151829f052a00c4260833108f6328446a82c5013a04dc01a409d86c20db48f2407586c20db41f183b108d9019e14f8031092a00c4047803100ea074415182c5030a1cdc051847b06620a542488bef00cd021607f82b52d0d019e7ed940700d2505c7428fd51fba3c74033827320c2067437c830713d501d60188491052a11ec19884c119420a8c1629407012e0b84a0b812b2ded019ea0b872d2c7d01667ed94751e3900360f296750019004e0d890891ea5003600980b900e601b401881e500c2003409d82a1012e27eca3c841708320bbc1ee83c10786097c2bb824501a2086c89f400d812e11ec0ed813b054e04e427586890d0227ec03a8419253e105c7578331056a0ec451086db0019004e05c808500e601b401881db0276079404b82e100b2576c20b94a31c2a35fc24784890026383202cc031010a144c02c806d0276079404e82a100ce33444fd406780da07942e887cb03b6025c3788c4907965a1c0398031017204ec097809f109e15ac4fd83f307ae45dc0578066813f40ec2ad8190813b01b4018807301720214289809d0286016429b80af16de069c5a4409da19e075202cc03103ca599c03680310a2602741568058813b01b405c813b015e38ca042c03103ca599a039c06900da02e403982ad1a120162039c031053e01a404780a3007e3f2439b806d03ca5b3c05c810110d221bc4b9896d16de5524039403f812e0b84036803108f602e40ed813b0492079401f800d26920404435886d126225242f68b6f2b9a01cc4e194b10d6a3caa036c0310172021403d83f300da01a414f82a30166050c6a9822101f901b604e807b012e0b84042803108f602e40ed813b03ca1fa43fa806d054e027c058947905de0bc40eb80a11eae00b4a55821b01560912058d13f00c102ae68e825f036a065c6d88d171d7e065405b40a180f6025c1788f5705de0aa43fa87e907e600c405c81db049207941e0840b076a0f0c12f90db01423f8c0558453033207140f7888311b2245c0b1845d22de018406e85b716a102ae24c913f01b5028615b8d931f7e0eb4a06844701b5027e0ed82a70fea025c0f29687013e0f0420583b50786097ca5184631b263f8a04fc7f50fd2076c15380970de25a1c7ab80f50276079420894ab18920ad404f851301b618f4258833f07da0f2413b8572813f213c26e959280db027403d8097010a00c405c81db0542003cb43810f1256436c2a7806c813b07940e74093812e55cc09294ab048902163fd807b83ca59d409d89fa80f325c4016407589fe51e2038d21b005901be7c6802c80cb0cf41d1405f8846028a021cd8f1fb100fe7c8869b16d900c600280968033153408840139f96004c00c4025846211e200ec119004a4c0c20091d5153d003e2e48060801b3e5416380c527be4b5c985400b851e00e49d1801e800b00c40028787001a0b8427f81db007e003ca3c8fd10cca0074051878b00be0054005818121ea04d2005c00509fe51e47e8801d0146076c3c5805f002a0124198836d1c3213cc093800b1dfe106c795400b809213fc70c812709e600140ed82a71fa2028c3c5805f0cc21994a3c878700863a7c4e88dc704fa22a4453890b118e0c54188965b0796159486d950f1dea59a402d8ba9018a13ec005404383b60b54021405f89fe3a2c7fd82d504b1)))) (q (q (ReplayFast.packedGroup 6 0x3e1c00e83bd135208ba00ec33107920e349504017800a084c004400f801211140238d0f000a17040194009800a172c000800f002e006400440178b820012007c01d0ada000476c80030ad6005c16b800e803b0014108856b00320a4c2258449088a00140018331012e170401982ef05e200741de803d100500761e480610912036c05286a51256019200cc00508f6000c198819702c2094c0dd85cb0b9a060c0c382930032150c04b82e1003a15ac03e803b0c2e03340008d51032a3a8200ec331197e45ec015832a8033000c198800504a605840dd818322ca17342e58081010e16d4097802704a6025c02a84132aca3e7a007c00101de3c1a002c00500060cc4063800500060cc400c8023004a16fc010848d005200741e485c90b660e3400780612dce127a00ec003066204cc1c7849907765b6443b860d218e003c0e0801d04ed00a60008023006e501c00c8005052611ec00183310ade005439f80e915fa1104475814f12c23a8474d80c11d450096001833100320004b008ed88033000400c85bf004600942e4800980c2213c6e18008804b008c00c87e90fea05ac00281af093216fc24680030662172403084630a1a024a011c56d00090076b738024800b59d400080051dfe371c16b8ed8800b00a40028003066218f400c801d012e10443e087f5001e0bc415a8053067e0f22007c5bf01d6003a00ec019000a000c198916521861044071863d298a1f1408940199906000a002c00100060cc400c85650e6e00141d2802f1db2008cb0083c90b7e417c00e402f803200a650480028033000c4e78003066210642df8097091213a4058964701d5005e0008dc6800b15ac09180010c4a0a4c00189cf000202ec68b82e1032e11ec198841908221f3c1e5801718f6001200bc4190b7e5a1c08580b0800b3a340f981951c7a3a6c4d08ea280070a7c000802d00060d741b3836b0c4a025c14982e11dfa3bfc6a68ec11db23c0474f87d1009e05ca001c0970526000c002800105c2353477e8e9f17ca22a44768eff28be393423d80170032130427692c51dc90066000847b05c23bf474f8be5115223b421780610ad2069438b8ef50a623b9200bc00108f6353477f8527176e3ed407b8ef50a623b947e08f5280070004149809700063a7c77f8dc7000a000404b82e11a9a3bf45f288a911da11ec1e68ee509123bb4a5884fb0161000e04b80050002025c170829308f63a7c77e8eff1a9a371c5f285270a3622a447683cd059e3b9475882432c32000a00aced90003005c02880110002361c018847b0051000627f8001000e0142000c03511aa00040218019009213040254001802a00bc000807f0092130401a86690f565294719821108a1006601780170086228c00c8331230500a601480188093010c0178019066227247ee402f80b21304021802f00320cc49f98897203a00d400a8001002e076c02b82d500fe5294051809f0092375c170804c80b3010c0288297012e0b8400c8331139200bc00c833127e6225c80e80150002028c78e804d1ee1014600a805a809b013c1be827a8097116c4d540438ada00d600a80170002015c0ec401580320cc401a801500c6081400b82a11a362fba01ac20500c6005c00a8d89005e006419882a10526501c7f08f1f009609ca00ac0350542005400c833100c6005c02184c9279e2fba021c04d002b005401ac8d50069005601a801906ce005201ac06300320cc401a82a100a201345f784c3002e038402184c680a3006419889df006901364128018806b018c01a82d31f6d00d6b3b8017291e00d416a82a100320cc45038e30806b00d400ac063002900d610282a11fa2005ca47829305420064198801700c600ec9f9889d11da225c80e804d00320da4033829305420cc400b806300764fcc44c895b112e230c80e8629040a000426089ab01c22fbc02c8f1d17ea017c7ef80350f122ec44f894610f460b840cd80fb07964ab40288f48809b005c670804c80cf081470c40638ada0064031800106ed018e212820500c6019c00b8d9880cf018c16a80171a51017e149805e8097225c80e804a80c7004410280631fee018c00c8369066200441028367002e345c25f8897203a0a4c0258f2a80c700641b48331002208141b380171a2e12fc44b901d0526025c16a82e11fa22f946eb405f8096375a028c2e30639012e0ba8be480330064016804b0ade014202ed1cf21924b3a025c019009600b2028c0010371012e0008e6d0145006600c804b018e00b400092a0809759dc00cc0190ade012a026c1750069012e102802d000238641a08048806703ac08b401985260a8400c8033018e081407c802d0002474400b803b1cce07cc7468e931dc254147da8343098239540a7843e806700b410282a100320a4c04b82e10002005cb6f80512d063f440248ee32c6500662b6802d10060006000856b0002004400b804d00960a9c08281b100020064019802d002e48ec31c86110e62239492183ef21822a02025c04d00020064019804b09da032a026c019084a000200cc0010ad6006400080330ada012e4e7802c80330064019809700960e34102947918f60bbc0ff404b840a51e401ec3d7065100660008033005a15b400c40338066000404a8001002200cc01e82050526025c170835f0662005c1ae8d17097e225c80e80170702) (q (ReplayFast.packedGroup 4 0xa601882c505460a540158037011a00fc0148047003e0cf40d94057854601c202ad62314ed00b69cd802c80a70594016405186620e82027c19300590136307802c80970cc409e40498662062c04b404788fe025a00fc01f012d010e80d8096807f0adc04b403dab5e00b201dc33128710006000900080730cc405f4037863600b201ac02d05fa025a019c3311c9d00be19882d08057025c9d1802c80534d3c0164027856a025a011c361005900860b7802c803b0004750401780023bc2005c0011db900260018009012e0a540058017239e4cec00e8c7d28f100768e784130f56017415a84910611005e0058009011e000c051806905a2005c309803f0422043200bc009011e000c051800b05a2432c14a809700d202cc49c803f021a17342098131011a0acc36094788017000c9cd800901120a5404780970006028c23d8017004200741b0836d0c7a008c0058024803b008404480a301660d8c002801d004b0b1c039809b1f29008600080a308f616fc010836106da3a2c0bf802380023c0c7fd8ec128ba3a82010c5bf0112028c0598363000a006400ed3a3051e00e43b1801e803302440624017892a0022007c2c7001a3e52004c003019100160008efe800700c414f80050b96000c00280190012083c00780170b82126403096e708c6) (ReplayFast.packedGroup 3 0x6000800f840a000e1508002800300c400082c50b7e001429380cc8003028c09d801d0062005c0ed80250d02001c33c80110b9a0004007802b0026007c00d80210099004e011802b0d2e007c0f6400180020102008c0050cf21a0400c802b0022007c0d589fb002608040fa8045006a13ba008c6790d020044021802b006e109c00f802900a6008c40e86970736013c119802707e100a6b17803c804b076c00b82a6803b00b4018401780d200c40518057002e16fc01482c7018a00649ef883103d2093484280d8802f015c01882c5014611ec14a806902ea06dc014930b058e03140128839003a4214a588491002d))) (q (ReplayFast.packedGroup 2 0xc000808f019100160008079006100060078001001200c434480a309fe00bc02580050d6a449c2df85cd00da0262004c00109fe004401880090146012c00591270b7e173403d80988023000427f87ab239e51a401880090022028c01c805500171ad4201800a802304144f792f102721ca402480890531) (q (ReplayFast.packedGroup 1 0x5e40df912b000e1a0434480a30016061cb128051004e0c4a005c033001a00ea003c13b0006000400482a302f2001c00281df19063e32004c13b0062) (ReplayFast.packedGroup 0 0x280010b8216fcae98c830029000609d80050002000c00482a3052e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36258 : (runProg 6 (evenMask 217) (s36258,get4 s36258 0) p36258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3232 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z708,Z4590,Z708,Z708⟩,⟨(R u22 Z1517 22),Z6094,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2525 113),Z6973,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z176,Z3439,Z176,Z176⟩,⟨(R Z941 u20 20),Z5026,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1828,Z6418,Z1828,Z1828⟩,⟨(R u84 Z2689 84),Z7127,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3660,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5585,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z1999 u40 40),(R (R Z6680 u44 44) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7286 u44 44) u82 82) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1355,Z5791,Z1355,Z1355⟩,⟨Z2215,Z6836,Z2215,Z2215⟩,⟨(R u127 Z3062 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3256 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z732 15),Z4822,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6159,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6999,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5144 u32 32) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1879,Z6486,Z1879,Z1879⟩,⟨(R u113 Z2743 113),(R Z7186 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3688,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1268,(R (R Z5654 u32 32) u96 96),Z1268,Z1268⟩,⟨(R u104 Z2064 104),Z6720,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2930 49),(R (R Z7365 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z582,Z3884,Z582,Z582⟩,⟨Z1392,Z5828,Z1392,Z1392⟩,⟨(R u110 Z2328 110),(R Z6884 u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3112,(R (R Z7662 u44 44) u108 108),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3295 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4871,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1736 u42 42),(R Z6210 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2597 49),(R Z7040 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z269,Z3543,Z269,Z269⟩,⟨(R Z1074 u86 86),Z5430,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1924,Z6546,Z1924,Z1924⟩,⟨Z2790,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,⟨Z1296,(R (R Z5716 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u104 Z2081 104),(R Z6749 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2990 u42 42),Z7434,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z616 u108 108),Z4174,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u84 Z1434 84),Z5998,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6908 u82 82),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3154 127),Z7702,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3357,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z811,(R (R Z4980 u32 32) u96 96),Z811,Z811⟩,⟨Z1791,Z6306,Z1791,Z1791⟩,⟨Z2655,Z7080,Z2655,Z2655⟩⟩,⟨⟨(R u15 Z317 15),Z3595,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1129,(R (R Z5533 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1957,Z6594,Z1957,Z1957⟩,⟨(R u127 Z2834 127),(R Z7248 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3823,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1320,(R (R Z5742 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6791,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u106 Z3010 106),Z7577,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4519 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1483,Z6042,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6935,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3209 110),Z7766,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3237 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u110 Z712 110),Z4694,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1532,(R Z6102 u82 82),Z1532,Z1532⟩,⟨(R u113 Z2529 113),Z6980,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3456,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z951 84),Z5054,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z1845 104),Z6438,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2693 84),Z7136,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3666,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1238,(R (R Z5600 u32 32) u96 96),Z1238,Z1238⟩,⟨(R u104 Z2006 104),(R (R Z6686 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7296,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z545 79),Z3868,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1367,Z5795,Z1367,Z1367⟩,⟨(R Z2236 u108 108),Z6846,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3082,(R (R Z7638 u44 44) u108 108),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3261 127),Z35,Z35⟩,⟨(R u79 Z742 79),(R (R Z4849 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6174 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z7007,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,Z5148,Z1023,Z1023⟩,⟨Z1893,Z6495,Z1893,Z1893⟩,⟨Z2753,(R Z7191 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z415 1),Z3703,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1283,(R (R Z5661 u32 32) u96 96),Z1283,Z1283⟩,⟨(R u104 Z2068 104),(R (R Z6726 u44 44) u108 108),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u113 Z2947 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4006 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1398,Z5879,Z1398,Z1398⟩,⟨Z2347,Z6889,Z2347,Z2347⟩,⟨(R Z3120 u108 108),(R (R Z7679 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z760 15),Z4875,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z1752 106),(R Z6222 u82 82),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2621 113),(R Z7044 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3560,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1083 22),(R (R Z5455 u32 32) u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1943,(R (R Z6552 u44 44) u108 108),Z1943,Z1943⟩,⟨(R Z2802 u86 86),(R Z7227 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z482 u42 42),Z3761,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1300,(R (R Z5721 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2102,(R Z6754 u82 82),Z2102,Z2102⟩,⟨Z2995,(R (R Z7448 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4378 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1443 u96 96),(R (R Z6011 u44 44) u108 108),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6914 u82 82),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3165 127),Z7711,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z141,Z3393,Z141,Z141⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5003 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1799,Z6326,Z1799,Z1799⟩,⟨(R Z2669 u20 20),Z7097,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z331 79),Z3633,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1153 u24 24),(R (R Z5538 u32 32) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 (R u104 Z1961 104) 110),Z6618,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u127 Z2846 127),(R Z7255 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z502,Z3829,Z502,Z502⟩,⟨Z1327,(R (R Z5746 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u106 Z2172 106),Z6816,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3024 63),Z7585,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z692,(R (R Z4530 u32 32) u96 96),Z692,Z692⟩,⟨Z1494,Z6058,Z1494,Z1494⟩,⟨(R (R Z2477 u44 44) u46 46),Z6943,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u110 Z3213 110),(R (R Z7789 u44 44) u108 108),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3244 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u110 Z716 110),Z4754,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6118,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2534 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z189,Z3464,Z189,Z189⟩,⟨Z969,Z5111,Z969,Z969⟩,⟨(R u104 Z1851 104),Z6454,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2707 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3672,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1256,(R (R Z5605 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2029,Z6707,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7341,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z556 79),Z3876,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1377,Z5810,Z1377,Z1377⟩,⟨Z2241,Z6860,Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z7644,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3266 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z746 79),(R (R Z4854 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6187 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z247,Z3525,Z247,Z247⟩,⟨Z1049,Z5168,Z1049,Z1049⟩,⟨Z1911,(R (R Z6515 u44 44) u108 108),Z1911,Z1911⟩,⟨(R u22 Z2766 22),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1288,Z5700,Z1288,Z1288⟩,⟨(R u104 Z2072 104),(R Z6731 u82 82),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u113 Z2956 113),Z7411,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,⟨(R (R Z1416 u20 20) u32 32),Z5954,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6898,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3124,Z7687,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3324,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z767 15),Z4903,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1761,(R Z6231 u82 82),Z1761,Z1761⟩,⟨(R u113 Z2632 113),(R Z7051 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3578,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u22 Z1093 22),(R (R Z5460 u32 32) u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6566,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2806,(R Z7236 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z486,Z3765,Z486,Z486⟩,⟨Z1304,(R (R Z5727 u32 32) u96 96),Z1304,Z1304⟩,⟨(R Z2108 u42 42),(R Z6762 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3002,Z7459,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4470 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,Z6022,Z1465,Z1465⟩,⟨(R u110 Z2398 110),Z6919,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3195,Z7730,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z159,Z3399,Z159,Z159⟩,⟨(R u22 Z882 22),(R (R Z5008 u32 32) u96 96),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1812,Z6338,Z1812,Z1812⟩,⟨(R Z2673 u20 20),Z7105,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3642,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1159 88),Z5548,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z6627,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u127 Z2852 127),(R Z7263 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z506,Z3842,Z506,Z506⟩,⟨(R Z1336 u82 82),(R (R Z5750 u32 32) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2182 106),Z6820,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3037 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4538 u32 32) u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1499,Z6070,Z1499,Z1499⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6960,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u110 Z3217 110),(R (R Z7810 u44 44) u108 108),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3250 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z727 15),Z4766,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6134,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),Z6992,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3489,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1004 84),(R (R Z5138 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1868 u108 108),(R (R Z6474 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2732 113),(R Z7173 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3682,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1262,Z5619,Z1262,Z1262⟩,⟨(R u104 Z2060 104),(R Z6714 u82 82),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u49 Z2917 49),Z7351,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z573,Z3880,Z573,Z573⟩,⟨Z1387,Z5814,Z1387,Z1387⟩,⟨(R Z2318 u46 46),(R (R Z6876 u44 44) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3101,Z7651,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3272 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z750 79),(R (R Z4858 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z6195 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z7035,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3536,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1069,Z5188,Z1069,Z1069⟩,⟨Z1919,Z6530,Z1919,Z1919⟩,⟨(R u22 Z2771 22),(R Z7215 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1292,(R (R Z5712 u32 32) u96 96),Z1292,Z1292⟩,⟨(R u104 Z2077 104),Z6738,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2978,Z7423,Z2978,Z2978⟩⟩,⟨⟨Z612,(R (R Z4080 u32 32) u96 96),Z612,Z612⟩,⟨Z1424,Z5978,Z1424,Z1424⟩,⟨(R u110 Z2383 110),(R Z6904 u82 82),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3140 63),Z7694,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z789 79),Z4917,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1786,(R (R Z6276 u44 44) u108 108),Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z7066,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3589,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z5510 u32 32) u96 96),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 Z1953 104),(R (R Z6582 u44 44) u108 108),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2815 63),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u106 Z492 106),Z3793,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1308,(R (R Z5731 u32 32) u96 96),Z1308,Z1308⟩,⟨(R u106 Z2115 106),Z6783,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3006,Z7567,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4515 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,Z6031,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6930,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3201 u46 46),(R (R Z7743 u44 44) u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3418,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z935,Z5012,Z935,Z935⟩,⟨Z1817,Z6402,Z1817,Z1817⟩,⟨(R u84 Z2683 84),Z7116,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z353,Z3649,Z353,Z353⟩,⟨Z1171,Z5556,Z1171,Z1171⟩,⟨(R u110 Z1970 110),Z6667,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2870,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z524 15),Z3854,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1340 u82 82),Z5758,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2204,Z6828,Z2204,Z2204⟩,⟨(R u127 Z3051 127),Z7604,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4546 u32 32) u96 96),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1507,(R (R Z6082 u44 44) u108 108),Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z6969,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3221,(R (R Z7847 u44 44) u108 108),Z3221,Z3221⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3233 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z709,Z4610,Z709,Z709⟩,⟨(R u22 Z1518 22),Z6095,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2526 113),Z6974,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3451,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z948 84),Z5028,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,(R (R Z6430 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2690,Z7129,Z2690,Z2690⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3661,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5587 u32 32) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2001 u40 40),(R (R Z6682 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7290 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z539 79),Z3863,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1356,Z5792,Z1356,Z1356⟩,⟨Z2229,Z6837,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7630,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3257 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z735 15),(R (R Z4827 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6162,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z7000,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5145 u32 32) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1880,Z6490,Z1880,Z1880⟩,⟨(R u113 Z2744 113),(R Z7187 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3697,Z406,Z406⟩,⟨Z1273,(R (R Z5655 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u104 Z2065 104),Z6721,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2932 49),Z7368,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3885,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1393,Z5863,Z1393,Z1393⟩,⟨(R u110 Z2329 110),Z6885,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3115,Z7665,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3296 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z755 79),Z4872,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1737 u42 42),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2598 49),(R Z7041 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z282,Z3553,Z282,Z282⟩,⟨Z1075,(R (R Z5432 u32 32) u96 96),Z1075,Z1075⟩,⟨Z1930,Z6547,Z1930,Z1930⟩,⟨Z2796,(R Z7224 u82 82),Z2796,Z2796⟩⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨Z1297,(R (R Z5717 u32 32) u96 96),Z1297,Z1297⟩,⟨(R u104 Z2082 104),(R Z6751 u82 82),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2991 u42 42),(R (R Z7439 u44 44) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4326 u32 32) u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u84 Z1435 84),Z6006,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 Z2388 110),(R Z6909 u82 82),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3162 127),Z7703,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3359,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4981,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1796,Z6310,Z1796,Z1796⟩,⟨Z2658,Z7081,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z318 15),Z3613,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1142,(R (R Z5534 u32 32) u96 96),Z1142,Z1142⟩,⟨(R u110 Z1958 110),Z6598,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u127 Z2837 127),(R Z7249 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z499,Z3826,Z499,Z499⟩,⟨Z1321,(R (R Z5743 u32 32) u96 96),Z1321,Z1321⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6806,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u106 Z3011 106),Z7578,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z669,(R (R Z4520 u32 32) u96 96),Z669,Z669⟩,⟨Z1490,Z6043,Z1490,Z1490⟩,⟨Z2454,Z6936,Z2454,Z2454⟩,⟨Z3210,Z7767,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3238 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u110 Z713 110),Z4733,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1533,(R Z6103 u82 82),Z1533,Z1533⟩,⟨(R u113 Z2530 113),Z6981,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3458,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),Z5055,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1847,Z6442,Z1847,Z1847⟩,⟨Z2694,(R (R Z7140 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u104 Z383 104),Z3668,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1239,(R (R Z5602 u32 32) u96 96),Z1239,Z1239⟩,⟨(R u104 Z2007 104),(R (R Z6688 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2897 104),Z7305,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3873,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,Z5803,Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R (R Z6851 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z7641,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3263 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),(R (R Z4850 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6175 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3506,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1025 22),Z5153,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1894,Z6498,Z1894,Z1894⟩,⟨Z2756,(R Z7192 u82 82),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z424 1),Z3704,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1285,(R (R Z5662 u32 32) u96 96),Z1285,Z1285⟩,⟨(R u104 Z2069 104),Z6728,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u113 Z2952 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4008 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1404,(R Z5887 u82 82),Z1404,Z1404⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6891,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R Z3121 u108 108),(R (R Z7680 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3318,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z762 15),Z4879,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z1753 106),(R Z6223 u82 82),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2622 113),(R Z7047 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z295,Z3561,Z295,Z295⟩,⟨(R u22 Z1084 22),(R (R Z5456 u32 32) u96 96),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6558,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2803 u86 86),(R Z7228 u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z483 u42 42),Z3762,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1301,(R (R Z5722 u32 32) u96 96),Z1301,Z1301⟩,⟨(R Z2104 u42 42),(R Z6755 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),Z7450,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4380 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R (R Z6012 u44 44) u108 108),Z1447,Z1447⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6915 u82 82),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3166 127),(R (R Z7724 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z146,Z3394,Z146,Z146⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5004 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1800,(R (R Z6330 u44 44) u108 108),Z1800,Z1800⟩,⟨(R Z2670 u20 20),Z7098,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u79 Z335 79),Z3637,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),(R (R Z5539 u32 32) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z1962 104),Z6619,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z2847 127),(R Z7256 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z503 106),Z3830,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1330,(R (R Z5747 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6817,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3025 63),Z7586,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4532 u32 32) u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1495,Z6062,Z1495,Z1495⟩,⟨(R (R Z2478 u40 40) u46 46),Z6944,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3214,(R (R Z7790 u44 44) u108 108),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3247 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u110 Z717 110),(R (R Z4757 u32 32) u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6126,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6989,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z194,Z3465,Z194,Z194⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5116 u32 32) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z1856 104),Z6455,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z390,Z3675,Z390,Z390⟩,⟨Z1257,(R (R Z5606 u32 32) u96 96),Z1257,Z1257⟩,⟨(R u104 Z2057 104),Z6710,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7343,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z557 79),Z3877,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1381,Z5811,Z1381,Z1381⟩,⟨Z2295,Z6861,Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R (R Z7647 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3267 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z747 79),(R (R Z4855 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6190 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z249,Z3528,Z249,Z249⟩,⟨Z1063,Z5179,Z1063,Z1063⟩,⟨Z1912,(R (R Z6516 u44 44) u108 108),Z1912,Z1912⟩,⟨Z2767,(R Z7199 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z440 65),Z3721,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1289,(R (R Z5708 u32 32) u96 96),Z1289,Z1289⟩,⟨(R u104 Z2073 104),Z6733,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2958 113),Z7412,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z602,Z4034,Z602,Z602⟩,⟨(R (R Z1420 u20 20) u32 32),Z5959,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6899,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3126 63),Z7688,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3325,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),(R (R Z4910 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,Z6234,Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z7052 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3579,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u22 Z1094 22),(R (R Z5461 u32 32) u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6567,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z2808 63),(R Z7237 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z488,Z3767,Z488,Z488⟩,⟨Z1305,(R (R Z5728 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u106 Z2110 106),(R Z6763 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3003 106),(R (R Z7481 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4472 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,Z6026,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6921,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3198 u46 46),Z7732,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3412,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z888 u20 20),(R (R Z5009 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1813,Z6339,Z1813,Z1813⟩,⟨Z2678,Z7106,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z344 79),Z3644,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1161 88),Z5550,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z1966 104),(R (R Z6654 u44 44) u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2855,(R Z7264 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1337,(R (R Z5751 u32 32) u96 96),Z1337,Z1337⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6824 u44 44) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3045 127),Z7595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4540 u32 32) u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1500,Z6071,Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6961,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3218,(R (R Z7811 u44 44) u108 108),Z3218,Z3218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3252 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z728 15),(R (R Z4802 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1553,(R (R Z6150 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2541,Z6995,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z213 1),Z3493,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1005 84),(R (R Z5139 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1871,(R (R Z6475 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z7175 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3683,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1264,Z5621,Z1264,Z1264⟩,⟨(R u104 Z2061 104),Z6716,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2920 49),Z7354,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z576,Z3881,Z576,Z576⟩,⟨Z1388,Z5815,Z1388,Z1388⟩,⟨(R Z2319 u46 46),(R (R Z6877 u44 44) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3106,(R (R Z7655 u44 44) u108 108),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3291 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z751 79),Z4859,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1733 u42 42),(R Z6198 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2575 113),Z7036,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z262,Z3538,Z262,Z262⟩,⟨(R Z1070 u86 86),Z5192,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1920,Z6531,Z1920,Z1920⟩,⟨(R u22 Z2773 22),(R Z7216 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3738,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R (R Z5713 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u104 Z2078 104),(R (R Z6743 u44 44) u108 108),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R Z2986 u42 42),(R (R Z7429 u44 44) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4146 u32 32) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u84 Z1428 84),Z5986,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u110 Z2384 110),(R Z6905 u82 82),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3151 127),Z7695,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3331,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z791 79),(R (R Z4955 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1787,Z6286,Z1787,Z1787⟩,⟨Z2645,Z7069,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3591,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u22 Z1099 22) u24 24),(R (R Z5521 u32 32) u96 96),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u104 Z1954 104),(R (R Z6583 u44 44) u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2820 63),(R Z7245 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u106 Z495 106),Z3794,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1315,(R (R Z5739 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u106 Z2116 106),Z6784,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3007 106),Z7568,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4516 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R Z6034 u82 82),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6931,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3202 u46 46),(R (R Z7760 u44 44) u108 108),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3420,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z938 u20 20),Z5015,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨Z2684,Z7117,Z2684,Z2684⟩⟩,⟨⟨Z354,Z3651,Z354,Z354⟩,⟨Z1181,Z5558,Z1181,Z1181⟩,⟨Z1977,Z6670,Z1977,Z1977⟩,⟨(R Z2880 u40 40),(R Z7281 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z525 15),Z3858,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1341,Z5760,Z1341,Z1341⟩,⟨Z2205,Z6829,Z2205,Z2205⟩,⟨(R u127 Z3056 127),(R (R Z7618 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z705,(R (R Z4548 u32 32) u96 96),Z705,Z705⟩,⟨(R u22 Z1508 22),(R (R Z6083 u44 44) u108 108),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2520 49),Z6970,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u110 Z3222 110),(R (R Z7848 u44 44) u108 108),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3234 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u110 Z710 110),Z4618,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1519,Z6098,Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3452,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z949 84),Z5044,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6431 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u84 Z2691 84),(R (R Z7132 u44 44) u108 108),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3663,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5598 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2002 u40 40),(R (R Z6683 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2886,(R Z7291 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z543 79),Z3864,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1364,Z5793,Z1364,Z1364⟩,⟨Z2230,Z6840,Z2230,Z2230⟩,⟨Z3068,Z7631,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3259 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z739 15),Z4829,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1016 84),(R (R Z5146 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1885,Z6491,Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R Z7189 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3699,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1274,(R (R Z5659 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u104 Z2066 104),Z6722,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2940 113),Z7375,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3886,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,Z5870,Z1394,Z1394⟩,⟨(R u110 Z2330 110),Z6886,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R Z3118 u108 108),(R (R Z7673 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3298 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),Z4873,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1749 106),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2607 49),(R Z7042 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z288,Z3555,Z288,Z288⟩,⟨(R u22 Z1081 22),(R (R Z5443 u32 32) u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1931,(R (R Z6550 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2800,(R Z7225 u82 82),Z2800,Z2800⟩⟩,⟨⟨Z471,Z3759,Z471,Z471⟩,⟨Z1298,(R (R Z5719 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2083,(R Z6752 u82 82),Z2083,Z2083⟩,⟨Z2992,Z7442,Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R Z4328 u32 32) u96 96),Z618,Z618⟩,⟨Z1436,Z6007,Z1436,Z1436⟩,⟨(R u110 Z2389 110),(R Z6911 u82 82),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3163 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4991 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1797,Z6311,Z1797,Z1797⟩,⟨Z2664,Z7095,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z320 15),Z3620,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1150 u24 24),(R (R Z5536 u32 32) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u110 Z1959 110),Z6599,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u127 Z2840 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3827,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1324,(R (R Z5744 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u106 Z2170 106),Z6812,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3013,Z7580,Z3013,Z3013⟩⟩,⟨⟨Z671,(R (R Z4522 u32 32) u96 96),Z671,Z671⟩,⟨Z1491,Z6050,Z1491,Z1491⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6937,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u110 Z3211 110),Z7768,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3239 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z714,(R (R Z4740 u32 32) u96 96),Z714,Z714⟩,⟨Z1536,Z6110,Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6982,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3460,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z960,(R (R Z5091 u32 32) u96 96),Z960,Z960⟩,⟨Z1848,Z6446,Z1848,Z1848⟩,⟨Z2700,Z7144,Z2700,Z2700⟩⟩,⟨⟨(R u88 Z385 88),Z3670,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1245,(R (R Z5603 u32 32) u96 96),Z1245,Z1245⟩,⟨(R u104 Z2009 104),Z6702,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2898 88),Z7330,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3874,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1370,Z5807,Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6854,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3092 u44 44),Z7642,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3264,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),(R (R Z4851 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6182 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z7014,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1026 22),Z5161,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1897,(R (R Z6513 u44 44) u108 108),Z1897,Z1897⟩,⟨(R u22 Z2757 22),(R Z7193 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3706,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1286,Z5676,Z1286,Z1286⟩,⟨(R u104 Z2070 104),Z6729,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2953 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z593,Z4014,Z593,Z593⟩,⟨Z1410,Z5915,Z1410,Z1410⟩,⟨(R u110 Z2377 110),Z6893,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3122 u108 108),(R (R Z7681 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨(R u15 Z763 15),Z4894,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z1756 106),(R Z6226 u82 82),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2623 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3572,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1085 22),(R (R Z5458 u32 32) u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6559,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2804 u86 86),(R Z7229 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z484 u42 42),Z3763,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1302,(R (R Z5723 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2105 u42 42),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2998,Z7451,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4426 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1452,Z6018,Z1452,Z1452⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6916 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3175,(R (R Z7725 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z152,Z3395,Z152,Z152⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5006 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1801,(R (R Z6331 u44 44) u108 108),Z1801,Z1801⟩,⟨(R Z2671 u20 20),(R (R Z7102 u44 44) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3639,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1156 88),(R (R Z5540 u32 32) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z1963 104),Z6622,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z504 106),Z3831,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1333,(R (R Z5748 u32 32) u96 96),Z1333,Z1333⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6818,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3030 63),Z7587,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4534 u32 32) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1496,Z6063,Z1496,Z1496⟩,⟨(R (R Z2479 u40 40) u44 44),Z6945,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u110 Z3215 110),Z7794,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3248 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z718,Z4758,Z718,Z718⟩,⟨(R Z1549 u96 96),Z6130,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2536 113),Z6990,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3467,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5123,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z1857 104),Z6458,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2727 113),Z7170,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3677,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1259,(R (R Z5607 u32 32) u96 96),Z1259,Z1259⟩,⟨(R u104 Z2058 104),Z6711,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7344,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z562,Z3878,Z562,Z562⟩,⟨Z1382,Z5812,Z1382,Z1382⟩,⟨Z2313,Z6873,Z2313,Z2313⟩,⟨(R Z3097 u44 44),Z7649,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3269 63),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z748 79),(R (R Z4856 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6191 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3531,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1064,Z5183,Z1064,Z1064⟩,⟨Z1913,Z6522,Z1913,Z1913⟩,⟨(R u22 Z2768 22),(R Z7200 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3722,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1290,(R (R Z5709 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u104 Z2074 104),Z6735,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2961,(R (R Z7418 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z603,Z4046,Z603,Z603⟩,⟨(R u84 Z1422 84),(R Z5962 u82 82),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6901 u82 82),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3127 63),Z7689,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3326,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z4911,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,Z6250,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z7055,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z300,Z3582,Z300,Z300⟩,⟨(R u22 Z1095 22),(R (R Z5462 u32 32) u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 Z1951 104),Z6570,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2811 63),(R Z7238 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u106 Z489 106),Z3773,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1306,(R (R Z5729 u32 32) u96 96),Z1306,Z1306⟩,⟨(R u106 Z2112 106),Z6777,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3004,Z7486,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z6027,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6922,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3199,(R (R Z7736 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3413,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,(R (R Z5010 u32 32) u96 96),Z917,Z917⟩,⟨Z1814,Z6346,Z1814,Z1814⟩,⟨Z2681,Z7107,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z346 79),Z3645,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1165 88),Z5554,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u110 Z1968 110),(R (R Z6655 u44 44) u108 108),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2859,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z518 15),Z3848,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1338 u82 82),(R (R Z5752 u32 32) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2189,Z6826,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z702,(R (R Z4542 u32 32) u96 96),Z702,Z702⟩,⟨(R u22 Z1505 22),Z6078,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2510 49),(R (R Z6966 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3219 110),Z7815,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3253 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z730 15),(R (R Z4815 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6151 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1006 84),(R (R Z5140 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1873,(R (R Z6476 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u113 Z2738 113),(R Z7177 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3684,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1265,Z5623,Z1265,Z1265⟩,⟨(R u104 Z2062 104),Z6718,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2921 49),(R (R Z7357 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z577,Z3882,Z577,Z577⟩,⟨Z1389,Z5816,Z1389,Z1389⟩,⟨(R u110 Z2326 110),Z6881,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3108,Z7657,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3292 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z752 79),Z4860,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1734 u42 42),(R Z6202 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2593 u82 82),(R Z7037 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u22 Z263 22),Z3540,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1071 u86 86),(R (R Z5420 u32 32) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1922,Z6534,Z1922,Z1922⟩,⟨Z2781,(R Z7217 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z450 65),Z3739,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1294,(R (R Z5714 u32 32) u96 96),Z1294,Z1294⟩,⟨(R u104 Z2079 104),Z6746,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R Z2988 u42 42),Z7432,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4148 u32 32) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u84 Z1429 84),Z5990,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6906 u82 82),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3152 127),Z7696,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z793 79),(R (R Z4968 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1788,Z6298,Z1788,Z1788⟩,⟨Z2647,Z7070,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3593,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5522,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u110 Z1955 110),(R (R Z6584 u44 44) u108 108),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z2824 63),(R Z7246 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z496,Z3799,Z496,Z496⟩,⟨Z1317,(R (R Z5740 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2135,(R (R Z6788 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u106 Z3008 106),(R (R Z7573 u44 44) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4517 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z6035 u82 82),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6933,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3203 u46 46),(R (R Z7761 u44 44) u108 108),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨Z172,Z3434,Z172,Z172⟩,⟨(R Z939 u20 20),Z5024,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1821,Z6410,Z1821,Z1821⟩,⟨Z2687,(R (R Z7123 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R Z374 u24 24),Z3652,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5581,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1989,(R (R Z6678 u44 44) u108 108),Z1989,Z1989⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7284 u44 44) u82 82) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z529 15),Z3859,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1343,Z5787,Z1343,Z1343⟩,⟨(R Z2212 u44 44),Z6830,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z7624 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4550 u32 32) u96 96),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u22 Z1509 22),(R (R Z6084 u44 44) u108 108),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2521 49),Z6971,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u110 Z3223 110),Z7852,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3235 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z711,Z4634,Z711,Z711⟩,⟨(R u22 Z1520 22),Z6099,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2528 113),Z6979,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z182,Z3455,Z182,Z182⟩,⟨(R u84 Z950 84),Z5051,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z6432 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u84 Z2692 84),Z7135,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3665,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1236,(R (R Z5599 u32 32) u96 96),Z1236,Z1236⟩,⟨(R u104 Z2004 104),(R (R Z6684 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2888 104),(R Z7292 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3866,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1366,Z5794,Z1366,Z1366⟩,⟨Z2235,(R (R Z6843 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3071,Z7632,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3260 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),(R (R Z4838 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z7006,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5147 u32 32) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1892,Z6494,Z1892,Z1892⟩,⟨Z2750,(R Z7190 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z414 1),Z3701,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1282,(R (R Z5660 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u104 Z2067 104),Z6723,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2943 113),Z7386,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3978,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1397,Z5872,Z1397,Z1397⟩,⟨(R u110 Z2331 110),Z6888,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3119,Z7676,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3316 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4874,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1750,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1750,Z1750⟩,⟨(R u49 Z2610 49),(R Z7043 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z291,Z3559,Z291,Z291⟩,⟨(R u22 Z1082 22),(R (R Z5454 u32 32) u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1934,(R (R Z6551 u44 44) u108 108),Z1934,Z1934⟩,⟨(R Z2801 u86 86),(R Z7226 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z480,Z3760,Z480,Z480⟩,⟨Z1299,(R (R Z5720 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2099,(R Z6753 u82 82),Z2099,Z2099⟩,⟨(R u106 Z2994 106),Z7444,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4377 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u84 Z1440 84),(R (R Z6010 u44 44) u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u110 Z2390 110),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3164 127),Z7710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z139,Z3392,Z139,Z139⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5002 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1798,Z6314,Z1798,Z1798⟩,⟨Z2668,Z7096,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z328 79),Z3632,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1151 u24 24),(R (R Z5537 u32 32) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1960,(R (R Z6611 u44 44) u108 108),Z1960,Z1960⟩,⟨(R u127 Z2841 127),(R Z7254 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z501 106),Z3828,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1326,(R (R Z5745 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u106 Z2171 106),(R (R Z6813 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3018,(R (R Z7583 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z688,(R (R Z4524 u32 32) u96 96),Z688,Z688⟩,⟨Z1492,Z6054,Z1492,Z1492⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z6941 u44 44) u108 108),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3212,(R (R Z7788 u44 44) u108 108),Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3241 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u110 Z715 110),Z4742,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1545,Z6111,Z1545,Z1545⟩,⟨(R u113 Z2533 113),Z6984,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3462,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z961,(R (R Z5104 u32 32) u96 96),Z961,Z961⟩,⟨(R u104 Z1850 104),Z6450,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2706 49),Z7150,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3671,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1248,(R (R Z5604 u32 32) u96 96),Z1248,Z1248⟩,⟨(R u104 Z2010 104),Z6706,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2899 104),(R (R Z7338 u44 44) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z555 79),Z3875,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1371,Z5808,Z1371,Z1371⟩,⟨(R Z2240 u108 108),(R (R Z6858 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3094 u44 44),Z7643,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3265 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z745 79),(R (R Z4853 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6186 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z244,Z3521,Z244,Z244⟩,⟨(R u22 Z1027 22),Z5163,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1901,(R (R Z6514 u44 44) u108 108),Z1901,Z1901⟩,⟨Z2761,(R Z7196 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z5678,Z1287,Z1287⟩,⟨(R u104 Z2071 104),Z6730,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2955 113),Z7397,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z594,Z4018,Z594,Z594⟩,⟨(R (R Z1415 u20 20) u32 32),Z5943,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u110 Z2378 110),(R (R Z6896 u44 44) u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3123 u108 108),Z7685,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4899,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z1758 106),(R Z6230 u82 82),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2624 113),(R Z7050 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3575,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u22 Z1086 22),(R (R Z5459 u32 32) u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1947 u40 40),Z6562,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2805 u86 86),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z485 u42 42),Z3764,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1303,(R (R Z5724 u32 32) u96 96),Z1303,Z1303⟩,⟨(R Z2107 u42 42),(R Z6761 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3001 106),Z7458,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4428 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,Z6019,Z1464,Z1464⟩,⟨(R u110 Z2394 110),Z6917,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3177,(R (R Z7726 u44 44) u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z156,Z3397,Z156,Z156⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5007 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R (R Z6332 u44 44) u108 108),Z1808,Z1808⟩,⟨(R Z2672 u20 20),Z7104,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3641,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1158 88),(R (R Z5541 u32 32) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u110 (R u104 Z1964 104) 110),Z6626,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u127 Z2850 127),(R Z7262 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z505 106),Z3832,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1335 u82 82),(R (R Z5749 u32 32) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6819,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3035 63),Z7591,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4536 u32 32) u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1497,Z6066,Z1497,Z1497⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6959,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3216,(R (R Z7809 u44 44) u108 108),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3249 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z726 15),Z4764,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6131,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),Z6991,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3488,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5127 u32 32) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z1863 104),Z6470,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2731 113),Z7171,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3680,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1260,Z5611,Z1260,Z1260⟩,⟨(R u104 Z2059 104),Z6713,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2912,(R (R Z7348 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z565,Z3879,Z565,Z565⟩,⟨Z1383,Z5813,Z1383,Z1383⟩,⟨(R Z2317 u46 46),(R (R Z6875 u44 44) u108 108),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3099,Z7650,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3270 63),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R (R Z4857 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z7034,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z256,Z3533,Z256,Z256⟩,⟨Z1065,Z5187,Z1065,Z1065⟩,⟨Z1918,Z6526,Z1918,Z1918⟩,⟨(R u22 Z2769 22),(R Z7201 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1291,(R (R Z5711 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u104 Z2076 104),Z6736,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2965,Z7422,Z2965,Z2965⟩⟩,⟨⟨Z605,(R (R Z4078 u32 32) u96 96),Z605,Z605⟩,⟨Z1423,Z5970,Z1423,Z1423⟩,⟨(R u110 Z2382 110),(R Z6902 u82 82),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3128 63),(R (R Z7692 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z788 79),Z4912,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1785,(R (R Z6275 u44 44) u108 108),Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z7058,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3585,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u22 Z1096 22),(R (R Z5463 u32 32) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u110 (R u104 Z1952 104) 110),Z6578,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u63 Z2814 63),(R Z7240 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z491,Z3774,Z491,Z491⟩,⟨Z1307,(R (R Z5730 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u106 Z2113 106),Z6782,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),Z7488,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4513 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z6030,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6927 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3200 u46 46),Z7739,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3417,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z934,(R (R Z5011 u32 32) u96 96),Z934,Z934⟩,⟨Z1815,Z6347,Z1815,Z1815⟩,⟨(R u84 Z2682 84),(R (R Z7113 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z349,Z3647,Z349,Z349⟩,⟨Z1167,Z5555,Z1167,Z1167⟩,⟨Z1969,Z6662,Z1969,Z1969⟩,⟨Z2860,(R Z7270 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z519 15),Z3849,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1339 u82 82),Z5757,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2203,Z6827,Z2203,Z2203⟩,⟨(R u127 Z3050 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z703,(R (R Z4544 u32 32) u96 96),Z703,Z703⟩,⟨Z1506,Z6079,Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6968,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u110 Z3220 110),(R (R Z7846 u44 44) u108 108),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3254 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z731 15),Z4817,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6152 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6998,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3496,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5142 u32 32) u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1874,Z6482,Z1874,Z1874⟩,⟨(R u113 Z2739 113),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3686,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1267,(R (R Z5653 u32 32) u96 96),Z1267,Z1267⟩,⟨(R u104 Z2063 104),Z6719,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2927 49),Z7360,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,⟨Z1390,Z5824,Z1390,Z1390⟩,⟨(R u110 Z2327 110),Z6883,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3110,Z7658,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3293 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4868,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,(R Z6203 u82 82),Z1735,Z1735⟩,⟨Z2594,(R Z7038 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u22 Z267 22),Z3542,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1072 u86 86),Z5427,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1923,Z6538,Z1923,Z1923⟩,⟨Z2787,(R Z7218 u82 82),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z3741,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1295,(R (R Z5715 u32 32) u96 96),Z1295,Z1295⟩,⟨(R u104 Z2080 104),Z6747,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2989 u42 42),Z7433,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z615 u108 108),Z4154,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1430,Z5994,Z1430,Z1430⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6907 u82 82),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3153 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z810 u96 96),Z4973,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1789,Z6302,Z1789,Z1789⟩,⟨Z2652,Z7071,Z2652,Z2652⟩⟩,⟨⟨(R u15 Z315 15),Z3594,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z5532 u32 32) u96 96),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1956,Z6590,Z1956,Z1956⟩,⟨(R u63 Z2826 63),(R Z7247 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z497,Z3800,Z497,Z497⟩,⟨Z1318,(R (R Z5741 u32 32) u96 96),Z1318,Z1318⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6790,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3009,Z7576,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4518 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,Z6038,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6934,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,(R (R Z7762 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3437,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z940 u20 20),Z5025,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R u84 Z2688 84),Z7125,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z375 u40 40),Z3654,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5583,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1990,(R (R Z6679 u44 44) u108 108),Z1990,Z1990⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7285 u44 44) u82 82) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z530 15),Z3860,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1349,Z5788,Z1349,Z1349⟩,⟨(R Z2214 u44 44),(R (R Z6834 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4552 u32 32) u96 96),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1510,Z6090,Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36258 ok36258)
