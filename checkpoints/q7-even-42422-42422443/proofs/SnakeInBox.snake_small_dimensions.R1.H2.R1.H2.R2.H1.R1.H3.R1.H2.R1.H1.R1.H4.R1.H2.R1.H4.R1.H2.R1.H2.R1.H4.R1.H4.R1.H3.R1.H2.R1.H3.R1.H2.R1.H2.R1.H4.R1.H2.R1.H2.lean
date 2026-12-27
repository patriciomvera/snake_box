import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s35191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 1044942872669356044) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9297969740255699828752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810629) (lf 8265105214304626065460) (lf 1810629) (lf 1810629)) (node (lf 70926084186217) (lf 1044940128051331110) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1138699) (lf 3318163) (lf 945837292856688660) (lf 1138699)) (node (lf 3825639475) (lf 7379508363183486566428) (lf 3825639475) (lf 3825639475)) (node (lf 53332287348809) (lf 8265069192104676802624) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 1004411581708681284) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 927848735286345744) (lf 8117396152626348228658) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 1008901980485435432) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 138554572243056) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 1098999263142862940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129505521677) (lf 1008911876090257472) (lf 9002920942854914785348) (lf 51129505521677)) (node (lf 127008023060679) (lf 6863008546213539004462) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 115461539381260) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 8117450172732132589576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3506497) (lf 120953527566348) (lf 1204359)) (node (lf 10920940896786378440712) (lf 105562780467216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695889) (lf 9298023804341949300790) (lf 1695889) (lf 1695889)) (node (lf 7986896947) (lf 122609103093802) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973579) (lf 3228009) (lf 7231952430489609371686) (lf 1140973579)) (node (lf 134702322573461) (lf 7379535384781250838556) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950553) (lf 9298167925027583557696) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077753) (lf 1099000917779185732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 10469531676) (lf 9002920932959310135346) (lf 1499287)) (node (lf 1423205656265441332) (lf 12214255656) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 876645) (lf 105012487356424) (lf 876645) (lf 876645)) (node (lf 1153060609606975708) (lf 990866690986311688) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778273) (lf 16643981347) (lf 972886378411655238) (lf 778273)) (node (lf 57730333745221) (lf 113261375242286) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 134155384815628) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293449) (lf 972852293551194120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3457353) (lf 1098959680723828756) (lf 1613957)) (node (lf 1071961176664227982) (lf 138548129792016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026183699) (lf 7379562422871689527354) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306159669) (lf 882810542271004722) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10035172900632860393480) (lf 3539315) (lf 8560262118987189125158) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 109961632350236) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 9298122893429356281928) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283625) (lf 1004421477716131914) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416360585) (lf 138546787147816) (lf 882806689282687032) (lf 12416360585)) (node (lf 11806492703664705568800) (lf 963875879145439272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 1004411577682149384) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 7231871349203642138632) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 6862891436130552741904) (lf 8560280160873489334360) (lf 1826967)) (node (lf 119310502125705) (lf 6863008549512073887796) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255266859) (lf 1004413777510744084) (lf 8255266859) (lf 8255266859)) (node (lf 3227925) (lf 81371108376588) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 7305793440084505690132) (lf 13356032135)) (node (lf 92484965266054652776169490) (lf 1008892084880736284) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106488855) (lf 138550948364346) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 1004410481391730744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82814444134824463330082835) (lf 3309947) (lf 990899676335603754) (lf 82814444134824463330082835)) (node (lf 66524816023593) (lf 136349911810076) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 8265123242996786741326) (lf 15101305051) (lf 15101305051)) (node (lf 8389615731) (lf 990910678095855704) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959644179) (lf 13087703092) (lf 9002983986652628320312) (lf 3959644179)) (node (lf 11953940559313576148996) (lf 14362001448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 122605478772748) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 8560090965708674318344) (lf 8658034801) (lf 8658034801))) (node (node (lf 1843361) (lf 963849490866176016) (lf 1843361) (lf 1843361)) (node (lf 58829174300683) (lf 8855301945472603127860) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211023) (lf 1099000914557960212) (lf 7584211023) (lf 7584211023)) (node (lf 3457321) (lf 990889780730806284) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548869) (lf 3506487) (lf 1044943972181000204) (lf 548869)) (node (lf 100067236438150) (lf 100065222246416) (lf 100067236438150) (lf 100067236438150)) (node (lf 43435743043599) (lf 7379535399074901999670) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 1098969576328912934) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624270987) (lf 3473761) (lf 9002983966861419020308) (lf 13624270987)) (node (lf 7852171315) (lf 8855247889082935050268) (lf 7852171315) (lf 7852171315)) (node (lf 12691900407449987498056) (lf 117660629778496) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 1008913528579162128) (lf 7453367409167124955186) (lf 99516339626131)) (node (lf 137451705688218) (lf 864790088797028392) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010313249) (lf 9150593986731289870426) (lf 70925010313249) (lf 70925010313249)) (node (lf 8389615725) (lf 127558314983528) (lf 8389615725) (lf 8389615725))) (node (node (lf 6241361941) (lf 1008916280780783688) (lf 9002956971651933814852) (lf 6241361941)) (node (lf 8486466157489772093634) (lf 102266258800686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642341) (lf 118753631862796) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227907) (lf 7748524298456525225992) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3195205) (lf 134148204101644) (lf 1089541)) (node (lf 10994736874783047434250) (lf 8855301925681393827856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974473) (lf 9150485880549023481910) (lf 1974473) (lf 1974473)) (node (lf 16577896691) (lf 120959097602090) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3260781) (lf 9002839861568947552294) (lf 5301985295)) (node (lf 1098979476296319124) (lf 9150422815860589019164) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278219) (lf 113263120072776) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 1004421477447696454) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 107214061027368) (lf 9002983983354093436978) (lf 12282159239)) (node (lf 532543) (lf 1116992771199516712) (lf 532543) (lf 532543)) (node (lf 942183) (lf 666607518017028104) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 666607514460258312) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 1080981571400237142) (lf 9003056051943247773766) (lf 86441664369572614215221262)) (node (lf 12101460469257547055112) (lf 117659421818926) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052579048063176) (lf 105013292908564) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260685) (lf 9003001974662858768392) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 7453286327881157722132) (lf 2617319431)) (node (lf 16174669969) (lf 9298167898639304491024) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 8265006138411358617658) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 1004418177570586674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971768328) (lf 3277173) (lf 9003056034351061729318) (lf 1224996691971768328)) (node (lf 9076653869361651826838) (lf 8855337961075482624028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 9150593976835685220424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 111057922941002) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14563942537) (lf 927848737299611694) (lf 8560181064089500958776) (lf 14563942537)) (node (lf 1597507) (lf 1116998268757737512) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1004418174752014344) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 8560036922513145774088) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 7895909104260166680592) (lf 9003056061838852423768) (lf 2214830097)) (node (lf 13490495625) (lf 100067638165556) (lf 13490495625) (lf 13490495625)) (node (lf 137454927306954) (lf 1004421474092253204) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359007) (lf 891803990382395404) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3539287) (lf 8560172037099036901396) (lf 40134926016521)) (node (lf 102816619602099) (lf 6862972507520915324956) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 9298167921729048674362) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117027414004498612) (lf 972882535221231672) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161191059) (lf 3383707) (lf 1044943972181000234) (lf 14161191059)) (node (lf 136901614297269) (lf 9150566931048665137180) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 123159664394326) (lf 14832853149) (lf 14832853149)) (node (lf 8255332411) (lf 118754504278079) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 1044936275868319800) (lf 12550643867)) (node (lf 13490495621) (lf 16912449576) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 12818137100) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 7305739390291907379208) (lf 8657969217) (lf 8657969217))) (node (node (lf 417827) (lf 1134986279256391696) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 7896107282434980642868) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 1004400584578973734) (lf 7449731119) (lf 7449731119)) (node (lf 3244331) (lf 882806686598234124) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 972892974139195404) (lf 155659)) (node (lf 1035927981531652230) (lf 7084387473004291375120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 9150422830154240180278) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 105015708942378) (lf 17248952553) (lf 17248952553))) (node (node (lf 15944059559941) (lf 3162467) (lf 1044916484659019796) (lf 15944059559941)) (node (lf 64325255864341) (lf 7379517370382741323804) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956297288) (lf 136352327729216) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2039929) (lf 1044942878508122180) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 107212853018652) (lf 8560172053591711318066) (lf 99516339626117)) (node (lf 3959857181) (lf 963869282075574312) (lf 3959857181) (lf 3959857181)) (node (lf 12987084341976450695200) (lf 9298240000213807661152) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8389566573) (lf 134148204101727) (lf 8389566573) (lf 8389566573))) (node (node (lf 87971467575444) (lf 1008919579315667022) (lf 9002983993249698086980) (lf 87971467575444)) (node (lf 8486466157489704943750) (lf 7379562416274619760686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 127556167467020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293443) (lf 891787500258377736) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 9002758786880050085908) (lf 1409392645)) (node (lf 61026049810471) (lf 9150485859658302554128) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974417) (lf 131953610063926) (lf 1974417) (lf 1974417)) (node (lf 16577880275) (lf 127558314950698) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3375473) (lf 882796793678037030) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 105563585773596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 9298086864632337252424) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445145505848) (lf 1044957722384859206) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376981) (lf 113262784528424) (lf 9003056040948131495986) (lf 12416376981)) (node (lf 1581247) (lf 927843783054671912) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 105012487602184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 7305577260705321746440) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 1117015860944044067) (lf 972888577434910794) (lf 1564833)) (node (lf 13490512069) (lf 136351119769646) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465800) (lf 860288693830090772) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440913) (lf 81366679191564) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 801722104780570644) (lf 9597689991)) (node (lf 16174817425) (lf 810733698323644444) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970954113218) (lf 7600959380553625829434) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936101522781798452) (lf 1004423675128807474) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1204243) (lf 3375481) (lf 909828284765110314) (lf 1204243)) (node (lf 31339772813353) (lf 7896134290838605381660) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 9298276015816687157320) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 972892981051457618) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972865490509791368) (lf 1008913530592428078) (lf 8560199078488010473528) (lf 972865490509791368)) (node (lf 680003) (lf 1008916274136809512) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 105012488142856) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 882780298319052808) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 9297861653864642740240) (lf 1098999263142969436) (lf 6509830161)) (node (lf 15638143177) (lf 7379535397975390371892) (lf 15638143177) (lf 15638143177)) (node (lf 13429788193594314408036) (lf 1044916484390510612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522847) (lf 101158828195852) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152082650513412) (lf 3342681) (lf 7969885233938512265236) (lf 9740205152082650513412)) (node (lf 133603213615283) (lf 7895990175650529263644) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164807) (lf 7600959383852160712768) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 1044940129259290680) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 3539327) (lf 118754504278058) (lf 14161240211)) (node (lf 12953526453) (lf 9150666010240467468316) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520860) (lf 123159932829786) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 1098997069152944216) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 900827140340645946) (lf 7969885260326791331908) (lf 12550627467)) (node (lf 47834057990151) (lf 1008926169741606952) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 105015708942348) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 8117396129536604045320) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 113261777895476) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823)) (node (lf 3359023) (lf 990893079265738764) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1044953867785797644) (lf 1138821)) (node (lf 57728185999369) (lf 9150422809263519252496) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 105565330604086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 122608700391466) (lf 8255348851) (lf 8255348851))) (node (node (lf 1206980094371930122) (lf 3309923) (lf 1044926379994726438) (lf 1206980094371930122)) (node (lf 101716973740181) (lf 8855256896282189807644) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 8855419045659984740416) (lf 14564384969) (lf 14564384969)) (node (lf 66528440164409) (lf 107759388057668) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5838659603) (lf 878304192388087836) (lf 8560181060790966075442) (lf 5838659603)) (node (lf 8389140533) (lf 837769590141796392) (lf 8389140533) (lf 8389140533)) (node (lf 17248821465) (lf 122606687084582) (lf 17248821465) (lf 17248821465)) (node (lf 139105067245789) (lf 801715503818178568) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120956816408724) (lf 14362894422) (lf 9003056050843736145988) (lf 120956816408724)) (node (lf 40136939708425) (lf 9298023799943902789678) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 7248535564) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178761) (lf 7969939270536971042824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122437) (lf 3260743) (lf 909808493555695636) (lf 1122437)) (node (lf 11142328850567594819598) (lf 119856431841296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 9150593966940080570422) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 134148203995178) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 9002902911963730853926) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 8855301932278463594524) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 131954818023496) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 1099000917913403462) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14564139159) (lf 123158389325864) (lf 7748515317645549535288) (lf 14564139159)) (node (lf 1581121) (lf 1135009369000722472) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 860288693024784392) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 9002677715489687502856) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 702640709391581200) (lf 972892975481421906) (lf 1564827)) (node (lf 14564270279) (lf 9150593962542034059310) (lf 14564270279) (lf 14564270279)) (node (lf 7315742763) (lf 1004410478975811604) (lf 7315742763) (lf 7315742763)) (node (lf 3391763) (lf 909808493555515404) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 8117396136133673811988) (lf 11208351879)) (node (lf 30240126951443) (lf 900805692213231644) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056095482002) (lf 9298059835337991585850) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 122607492759602) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570224147) (lf 3506553) (lf 1098979471933243434) (lf 5570224147)) (node (lf 66524279136297) (lf 117658213859356) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 131955220676686) (lf 68725987057693) (lf 68725987057693)) (node (lf 9187586568371679461560) (lf 1044957723190165586) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320413320) (lf 900818886352986164) (lf 9002956965054864048184) (lf 972878685320413320)) (node (lf 1728707) (lf 13825065000) (lf 1728707) (lf 1728707)) (node (lf 1908965) (lf 1098953083654496264) (lf 1908965) (lf 1908965)) (node (lf 8658067577) (lf 74774038790152) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 837748699420753936) (lf 12953329821) (lf 12953329821)) (node (lf 8560262138234951729288) (lf 9297996781644673400884) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639378441600868452) (lf 81371108990996) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309863) (lf 828760191729549324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907717) (lf 3178845) (lf 7969903248337021779988) (lf 9731907717)) (node (lf 1089971177462849682) (lf 9297942725255005323292) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798002144061571222) (lf 8855337980866691924032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 1098979471933562936) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182836931262867980292) (lf 878297594512916496) (lf 1099005860212703274) (lf 10182836931262867980292)) (node (lf 1116998273120780468) (lf 837765192095219752) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778327) (lf 131956428636256) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 1044956066809110620) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 12885426211) (lf 9002902928456405270596) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 1117024657037197352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 122608700391436) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 7305793433487435923464) (lf 17249018049) (lf 17249018049))) (node (node (lf 56628540153895) (lf 7084360451406527102992) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 123157382692916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415)) (node (lf 3522863) (lf 891820483057057804) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 107759387836428) (lf 90117)) (node (lf 100617059360903) (lf 6863008529720864587792) (lf 100617059360903) (lf 100617059360903)) (node (lf 14765605060) (lf 8855401024664405458996) (lf 14765605060) (lf 14765605060)) (node (lf 13577380161132323242088) (lf 105014501408806) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 3375457) (lf 8117540251321749930004) (lf 2885787659)) (node (lf 31339638579221) (lf 7600869292068403839004) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 8855365002464456196160) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243022086335799300) (lf 13087408144) (lf 8560118010396182773810) (lf 1243022086335799300)) (node (lf 104466155454618) (lf 1135002771930857512) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827023) (lf 138555109113976) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 1099000919389798492) (lf 2072701) (lf 2072701))) (node (node (lf 6241394717) (lf 927851487487967304) (lf 7969939303522319876164) (lf 6241394717)) (node (lf 118210990497927) (lf 100067235512366) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 115455096930316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3522881) (lf 1098999263142838284) (lf 1597575)) (node (lf 1333122668064743432) (lf 7896071233846752313360) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 13893181585) (lf 109963377180726) (lf 13893181585) (lf 13893181585)) (node (lf 8255332403) (lf 122609640030250) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 3309929) (lf 7969822193439333613606) (lf 1140973575)) (node (lf 12416622741) (lf 102265050841116) (lf 12416622741) (lf 12416622741)) (node (lf 16711885001) (lf 9150666030031676768320) (lf 16711885001) (lf 16711885001)) (node (lf 66528305946681) (lf 909835982755938374) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1761431) (lf 13087506460) (lf 7969939293626715226162) (lf 1761431)) (node (lf 1423205655862738972) (lf 981884780365135912) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 942181) (lf 74773166129160) (lf 942181) (lf 942181)) (node (lf 140754468946140) (lf 1044909887320064008) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 221199) (lf 16644595832) (lf 8560280150977884684358) (lf 221199)) (node (lf 48933166948361) (lf 8265069182209072152622) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803301) (lf 860278798225293332) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 9002983960264349253640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3162443) (lf 6789203541226405904404) (lf 1105927)) (node (lf 1581231) (lf 9298122862643030704144) (lf 1581231) (lf 1581231)) (node (lf 12470512453668972421186) (lf 7600923351756606799930) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867109) (lf 1004410480989077554) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224988445433233416) (lf 3178869) (lf 972868786225610790) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 7896107269240841109532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 8265123239698251857992) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283609) (lf 990902975072010314) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14563844233) (lf 878301994572759086) (lf 9002893914660080746552) (lf 14563844233)) (node (lf 12953526433) (lf 981890277923356712) (lf 12953526433) (lf 12953526433)) (node (lf 1990851) (lf 909801897895477256) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 7305658325498614562824) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 990910672525819992) (lf 1564815)) (node (lf 128106595147913) (lf 7084369478396991160372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 1098959680723648524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7453367392674450538516) (lf 7305658333200028598407)) (node (lf 92487031319406406334308386) (lf 1080949679992406044) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 47834326425623) (lf 9150548933142830039098) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 1004411580903374904) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 3391869) (lf 1044942872669356074) (lf 10134659219)) (node (lf 11511308769138242388008) (lf 138548935098396) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 139103322218715) (lf 9150593980134220103758) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 990910671653404760) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 1008913530995081268) (lf 8560280143281303289912) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 15033172008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 105014500835340) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 801715507710803976) (lf 8658034785) (lf 8658034785))) (node (node (lf 15101075617) (lf 981863889644093456) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 9298023803242437673012) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 105014500868134) (lf 7584210991) (lf 7584210991)) (node (lf 3506473) (lf 1044932977064558604) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 90119) (lf 3522871) (lf 1098987168514752524) (lf 90119)) (node (lf 126456052433063) (lf 8264961079325340647440) (lf 126456052433063) (lf 126456052433063)) (node (lf 12322848423038629232654) (lf 7600896327959819272246) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 1099000915765919782) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624369291) (lf 3490145) (lf 8560280123490093989908) (lf 13624369291)) (node (lf 64324987412501) (lf 9297969746852769595420) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054346977352) (lf 119859653066816) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577781943) (lf 1004421477313478724) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 1080971122617221136) (lf 7748515314347014651954) (lf 10537312389)) (node (lf 4362559541) (lf 900818886352863272) (lf 4362559541) (lf 4362559541)) (node (lf 12987084341976450695256) (lf 9150666044325327929434) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067573) (lf 1099005865245966440) (lf 8658067573) (lf 8658067573))) (node (node (lf 6241361933) (lf 1080973874818842696) (lf 8117540277710028996676) (lf 6241361933)) (node (lf 7896134315035445444742) (lf 8264979110216524578862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 122610042732556) (lf 62129454227497) (lf 62129454227497)) (node (lf 3252619) (lf 7969885227341442498568) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3227973) (lf 6567788569145960087572) (lf 872488965)) (node (lf 10994736881380117200906) (lf 9150449830861283524624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1646737) (lf 113261912113206) (lf 1646737) (lf 1646737)) (node (lf 16846332147) (lf 120952655151146) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 3309933) (lf 7305793449980110340134) (lf 9731956875)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 8043708267617806041160) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943288) (lf 990900776048754758) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 107214597963816) (lf 990889781804892210) (lf 14429642887)) (node (lf 516155) (lf 1135007169977434152) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1004384089891045384) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 6567707497755597504520) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 1135024766928781398) (lf 1098987168515063878) (lf 1319067)) (node (lf 12101532526851584983048) (lf 119858445107246) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1117024664621465828) (lf 122605478952980) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293453) (lf 1044909887589253128) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 7969795161945964691476) (lf 4764803079)) (node (lf 1581201) (lf 9150666003643397701648) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 8855301948771138011194) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 972882534818578482) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956873) (lf 3309941) (lf 1098969576329019430) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 9150485866255372320796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 9298167929425630068808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 122609103372362) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14564139169) (lf 11677319203) (lf 891813888537444408) (lf 14564139169)) (node (lf 565315) (lf 1135012667535654952) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 990866691188293640) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 747672312182259720) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 8264843985735028801552) (lf 1098997064119713880) (lf 4362346525)) (node (lf 128107668906181) (lf 8855256909476329340980) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 990873288258060308) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408159) (lf 990883183660941324) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061023700435124228) (lf 3178841) (lf 882786898073387028) (lf 9740061023700435124228)) (node (lf 100617462112403) (lf 7084333436405832597532) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748167) (lf 9150666026733141884986) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 1004421476508172344) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013723795) (lf 3441023) (lf 1044946171204288554) (lf 12013723795)) (node (lf 12953526455) (lf 8855446047466539712540) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 131955757547606) (lf 16980386013) (lf 16980386013)) (node (lf 8255135803) (lf 118760074477656) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 13087719478) (lf 9003056044246666379320) (lf 14698127515)) (node (lf 1026930679425286276) (lf 1008923970718318632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 14965620748) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 7453313342881852227592) (lf 8657838145) (lf 8657838145))) (node (node (lf 1482885) (lf 6715398548333900709904) (lf 1482885) (lf 1482885)) (node (lf 14698537163) (lf 8265042163909842763828) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 860288695038050342) (lf 16175194347) (lf 16175194347)) (node (lf 3260715) (lf 891813885987192844) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3277117) (lf 115455969345548) (lf 286739)) (node (lf 31338833174537) (lf 7379535378184181071888) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197967) (lf 9297996782744185028662) (lf 13893197967) (lf 13893197967)) (node (lf 1974505) (lf 122607894986794) (lf 1974505) (lf 1974505))) (node (node (lf 9887580933094851559428) (lf 3195235) (lf 9003056024455457079316) (lf 9887580933094851559428)) (node (lf 7852171285) (lf 7600878299267658596380) (lf 7852171285) (lf 7852171285)) (node (lf 136904298930391) (lf 138551351017536) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 1044942872669577284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 810733704834072708) (lf 878297595318222876) (lf 882803390747803698) (lf 810733704834072708)) (node (lf 8389091381) (lf 1008905279020367912) (lf 8389091381) (lf 8389091381)) (node (lf 12987084341976450662432) (lf 9298276029010826690656) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8389566557) (lf 134155384815724) (lf 8389566557) (lf 8389566557))) (node (node (lf 990879889489084564) (lf 1080977173353726030) (lf 8560280149878373056580) (lf 990879889489084564)) (node (lf 1646665) (lf 105564793733166) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 127550328922124) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 9002902895471056437256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 801722100888190996) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 9298059812248247402512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16175079625) (lf 136351656640566) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 12818677802) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3441009) (lf 9002893904764476096550) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 7896071240443822080028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 117661166649416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955257345633878072) (lf 108858899685446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563860629) (lf 1597480) (lf 1098976173398786098) (lf 14563860629)) (node (lf 1564859) (lf 12482723880) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 860285394489851912) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 8117233999950018412552) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 1117015860944044099) (lf 9002983996548232970314) (lf 1826977)) (node (lf 119310502125765) (lf 138550143057966) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621449416) (lf 1004403881905946644) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457297) (lf 801722100888010764) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 9002812830075578630164) (lf 10134560903)) (node (lf 131954281660560) (lf 819740897712603164) (lf 131954281660560) (lf 131954281660560)) (node (lf 981902380672499858) (lf 8265042167208377647162) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250566708) (lf 1044940128856637490) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 3424633) (lf 972878680487821354) (lf 3422724115)) (node (lf 66524279136309) (lf 8265069172313467502620) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 117661569302606) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 1004421478253002834) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878685320429716) (lf 1080971124630487086) (lf 9002920936257845018680) (lf 972878685320429716)) (node (lf 1614019) (lf 1080973869248479272) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 74774039224328) (lf 7852564549) (lf 7852564549)) (node (lf 1958079) (lf 891787497708011528) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 783705503087001616) (lf 1099005860212736104) (lf 6510092321)) (node (lf 14564270217) (lf 102266661453876) (lf 14564270217) (lf 14564270217)) (node (lf 1639371844329750628) (lf 1044957719029415956) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162407) (lf 127550328487948) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300036) (lf 3359067) (lf 8560181044298291658772) (lf 9740205152083120300036)) (node (lf 102816619585683) (lf 8264925057125391384604) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 109964048269376) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 105015709368376) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 1597475) (lf 1098997064119549994) (lf 14161436819)) (node (lf 136902151184565) (lf 9298239962830412316700) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 131956025983066) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1098997064119607384) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 13087752250) (lf 8117459212916736180292) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 1080987063388209192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 122607894986764) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 8560117987306438590472) (lf 17249050817) (lf 17249050817))) (node (node (lf 30239724216359) (lf 8264925050528321617936) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 9298086853637220974644) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 1004410480183771174) (lf 16040943791) (lf 16040943791)) (node (lf 3440943) (lf 1044936275599491084) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 118754504278028) (lf 1204357)) (node (lf 1333096278779019272) (lf 9297996761853464100880) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1695945) (lf 8265006136212335362102) (lf 1695945) (lf 1695945)) (node (lf 7852679251) (lf 108864469516330) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094170578948) (lf 3342691) (lf 6789203551122010554406) (lf 1206980094170578948)) (node (lf 134702591025331) (lf 9150404801462079504412) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711885015) (lf 9298140903429819285568) (lf 16711885015) (lf 16711885015)) (node (lf 70926621122665) (lf 122608700719172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 900827138327379996) (lf 9002902918560800620594) (lf 5838921751)) (node (lf 8389140509) (lf 864791188308672552) (lf 8389140509) (lf 8389140509)) (node (lf 15101272225) (lf 107764958093380) (lf 15101272225) (lf 15101272225)) (node (lf 141304224719069) (lf 828737101985054728) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 120957017759892) (lf 14631329882) (lf 1098986069003436100) (lf 120957017759892)) (node (lf 57730333745223) (lf 109962840309806) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751456828358694338600) (lf 14966161420) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211529) (lf 8560235080896750436360) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 990873288056324116) (lf 13221568645)) (node (lf 11745419407) (lf 123154966773776) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 9298167919530025418806) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 134155384815658) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 3539313) (lf 7969903258232626429990) (lf 1187857)) (node (lf 135802102669491) (lf 9150449837458353291292) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 136352864600136) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456473) (lf 945866978798223434) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805747849) (lf 131954482479144) (lf 7969876246530466807864) (lf 10805747849)) (node (lf 4362543137) (lf 900825483422728232) (lf 4362543137) (lf 4362543137)) (node (lf 1925351) (lf 882810539452432392) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 747672307753074696) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 6420169578360718196752) (lf 9002984000946279481426) (lf 1826971)) (node (lf 15638012103) (lf 9298167915131978907694) (lf 15638012103) (lf 15638012103)) (node (lf 7449960523) (lf 891794096455729172) (lf 7449960523) (lf 7449960523)) (node (lf 3490067) (lf 972858889278226444) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 8560117993903508357140) (lf 13355835527)) (node (lf 63225878470707) (lf 927827290380107804) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 123157785346106) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 1098983324385181746) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 3539321) (lf 891820483057057834) (lf 3422773267)) (node (lf 35737953542185) (lf 119857237147676) (lf 35737953542185) (lf 35737953542185)) (node (lf 1567320846489067610) (lf 136353267253326) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445854497302006923448) (lf 115455969452114) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 927848737702264884) (lf 8117540271112959230008) (lf 1269787)) (node (lf 1613893) (lf 963883575726948392) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1099000913752653832) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 6789203534629336137736) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813469) (lf 864770297587630096) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 122605479493652) (lf 1957999) (lf 1957999)) (node (lf 3326247) (lf 882803388063301644) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490004101) (lf 3244381) (lf 8560199058696801173524) (lf 13490004101)) (node (lf 1089973376486105234) (lf 6715425576528734748700) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9076798002144061472918) (lf 9150485886046581620800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 1099000916973879352) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891726479364) (lf 878301992559493136) (lf 134148204101674) (lf 1243008891726479364)) (node (lf 1531963) (lf 864786790262095912) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 136354475212896) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 1044957723861254236) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378253) (lf 12885450816) (lf 7748542345840383574084) (lf 1946378253)) (node (lf 98531217821735768159698950) (lf 1135043453861691432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 108858027065356) (lf 16577781927) (lf 16577781927)) (node (lf 17248952513) (lf 7453367386077380771848) (lf 17248952513) (lf 17248952513))) (node (node (lf 30239724199943) (lf 7379508356586416799760) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663173) (lf 131953475846196) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 1004421475300212774) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162419) (lf 909834881834975244) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 1098986069003108364) (lf 155653)) (node (lf 127005875364007) (lf 7084369458605781860368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 122606687453222) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033271307) (lf 3408225) (lf 8560262109091584475156) (lf 5033271307)) (node (lf 64325255864371) (lf 98966515908636) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882121) (lf 9150512907644345892928) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 9002839868166017318962) (lf 10537312403)) (node (lf 137451705688242) (lf 819754091852234792) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 9150566962934502342742) (lf 1843297) (lf 1843297)) (node (lf 8389615733) (lf 127556167499880) (lf 8389615733) (lf 8389615733))) (node (node (lf 1946329101) (lf 13423370312) (lf 8560235113882099269700) (lf 1946329101)) (node (lf 127008023109831) (lf 7084387489496965791790) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 122609640030220) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195139) (lf 882780301003620360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3547567) (lf 127550597431308) (lf 1204363)) (node (lf 58827831894059) (lf 8043645186436697161744) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174932113) (lf 8265042165009354391606) (lf 16174932113) (lf 16174932113)) (node (lf 7718199347) (lf 118760074313770) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3178861) (lf 8560118003799113007142) (lf 3154255887)) (node (lf 16443187381) (lf 8264979100320919928860) (lf 16443187381) (lf 16443187381)) (node (lf 1117015867454570696) (lf 9298239982621621616704) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 70926621024345) (lf 1004413780866187334) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 8560262125584258891826) (lf 12282159251)) (node (lf 1423205656265392156) (lf 1008906378532012072) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 827427) (lf 122604673400840) (lf 827427) (lf 827427)) (node (lf 139105000128732) (lf 74774038544392) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 188431) (lf 16913031292) (lf 990900776921169990) (lf 188431)) (node (lf 57729259970569) (lf 9150512897748741242926) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 747678908379611156) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178765) (lf 8560280116893024223240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 7231925398996240449556) (lf 1006706695)) (node (lf 1433745) (lf 8855446040869469945872) (lf 1433745) (lf 1433745)) (node (lf 12470404365078690807826) (lf 105565599039546) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867061) (lf 891817741525762098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971784716) (lf 3195253) (lf 8560280133385698639910) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 8043681221830785957916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 9150566955237920948296) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 1004423676739420234) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14564139157) (lf 878304193596047406) (lf 7969885253729721565240) (lf 14564139157)) (node (lf 17248559289) (lf 1008911876090232872) (lf 17248559289) (lf 17248559289)) (node (lf 1089999768121016514) (lf 1004413776705437704) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2056431) (lf 7969741112153366380552) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 7379400270195359711248) (lf 9003002018643323879512) (lf 1826959)) (node (lf 14564270277) (lf 7379517383576880857140) (lf 14564270277) (lf 14564270277)) (node (lf 16040943819) (lf 972882532805312532) (lf 16040943819) (lf 16040943819)) (node (lf 3293461) (lf 828753594659684364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3473751) (lf 7969876226739257507860) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 1116978477548240924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 9298140900131284402234) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618513076) (lf 1004413779926663224) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10403094675) (lf 3416479) (lf 107759387836458) (lf 10403094675)) (node (lf 106115288719541) (lf 9150548916650155622428) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977949) (lf 9298167932724164952142) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615707) (lf 1004423677678944344) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 1080971125033140276) (lf 990893080339775544) (lf 10537361555)) (node (lf 1459221259480481796) (lf 16107044904) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986815079) (lf 91265840758796) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 9002812823478508863496) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 1008885487810969616) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 7600959377255090946100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 122606686912550) (lf 7449960527) (lf 7449960527)) (node (lf 3522857) (lf 97863783038988) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 155655) (lf 3326265) (lf 1044946171204288524) (lf 155655)) (node (lf 126455515504774) (lf 9150404794865009737744) (lf 126455515504774) (lf 126455515504774)) (node (lf 12322920488879339945998) (lf 8264979114614571089974) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 105015306240042) (lf 16175194345) (lf 16175194345))) (node (node (lf 111061010333835) (lf 3514795) (lf 990873289130475540) (lf 111061010333835)) (node (lf 3825639445) (lf 6863008536317934354460) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248956297302) (lf 123158187999296) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577650871) (lf 990899676537126980) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147990677) (lf 85764591607836) (lf 7969876243231931924530) (lf 12147990677)) (node (lf 4362559517) (lf 927840484519739432) (lf 4362559517) (lf 4362559517)) (node (lf 12986944728738600517664) (lf 9298276025712291807322) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 70926889492573) (lf 1099005860212703327) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230805) (lf 13826023502) (lf 8560262135479863541828) (lf 121506572230805)) (node (lf 8486430125394151096454) (lf 9150422825756193669166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139051561) (lf 120952655151116) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260675) (lf 8117459179931387346952) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8117315071340380995604) (lf 1409359877)) (node (lf 1433647) (lf 9298023783451228373008) (lf 1433647) (lf 1433647)) (node (lf 1974497) (lf 9150512902146787754038) (lf 1974497) (lf 1974497)) (node (lf 16443662547) (lf 122610311200810) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 3342701) (lf 7969876236634862157862) (lf 9731956871)) (node (lf 31339772796967) (lf 7379562406379015110684) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 8265069196502723313736) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950812216) (lf 1004423676470984774) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 107215269134376) (lf 9003001997752602951730) (lf 14429905047)) (node (lf 516151) (lf 864793387331960872) (lf 516151) (lf 516151)) (node (lf 876579) (lf 860278797419986952) (lf 876579) (lf 876579)) (node (lf 1056879) (lf 6789068426640514777096) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 7969939306820854759498) (lf 1319063)) (node (lf 12101532535098123534344) (lf 123156980039726) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1080992019110461640) (lf 860285395295158292) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326221) (lf 9003056017858387312648) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764917767) (lf 3342667) (lf 8117369114535909539860) (lf 4764917767)) (node (lf 1974465) (lf 9298275985030361579536) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 9150449853951027707962) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681396) (lf 1004421476105519154) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187983) (lf 3342709) (lf 1098976173398310954) (lf 1187983)) (node (lf 1515577) (lf 9298059818845317169180) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 9150666034429723279432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 1098989367538212938) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14564139145) (lf 11677491246) (lf 9002902921859335503928) (lf 14564139145)) (node (lf 581699) (lf 927851479636181032) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1004423672310235144) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 9002758780282980319240) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 8855139796094808195088) (lf 1044956067077619804) (lf 6509830173)) (node (lf 119310502109321) (lf 9297978767246163886132) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930661) (lf 1004423673115541524) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440927) (lf 1044926379994693644) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205138888510980100) (lf 3211609) (lf 9002893894868871446548) (lf 9740205138888510980100)) (node (lf 133602945179827) (lf 7600842270470639566876) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415315) (lf 9298239979323086733370) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982748852) (lf 990893079467360312) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161207443) (lf 3473791) (lf 1098989367538040874) (lf 14161207443)) (node (lf 136902151184567) (lf 9150593952646429409308) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 136353804124246) (lf 15101304989) (lf 15101304989)) (node (lf 114248065300118170422165562) (lf 118754504335448) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 1098979471933669432) (lf 12550627475)) (node (lf 1630279) (lf 1117010363385823272) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 105015306240012) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 7748461248061741924360) (lf 17249050873) (lf 17249050873))) (node (node (lf 1876149) (lf 7084333429808762830864) (lf 1876149) (lf 1876149)) (node (lf 15772278987) (lf 8855337974269622157364) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 1004403883113906214) (lf 16175194343) (lf 16175194343)) (node (lf 3309867) (lf 945857082320945164) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309885) (lf 1098993765584617484) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 102264245534736) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040714439) (lf 7379562420672666271798) (lf 16040714439) (lf 16040714439)) (node (lf 2105585) (lf 107764957872170) (lf 2105585) (lf 2105585))) (node (node (lf 9887580933094851559428) (lf 3228003) (lf 1098959680724369428) (lf 9887580933094851559428)) (node (lf 11363716797751741530132) (lf 100066027552796) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272279) (lf 8855401031261475225664) (lf 15101272279) (lf 15101272279)) (node (lf 66528440393817) (lf 1044957722250641476) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1237015) (lf 810733699330375708) (lf 9002893911361545863218) (lf 1237015)) (node (lf 8389091357) (lf 1080962874132037672) (lf 8389091357) (lf 8389091357)) (node (lf 15101305049) (lf 9298276037806919712880) (lf 15101305049) (lf 15101305049)) (node (lf 8389501021) (lf 666607512983797768) (lf 8389501021) (lf 8389501021))) (node (node (lf 990879889489084564) (lf 1135020368882270286) (lf 990899677409542212) (lf 990879889489084564)) (node (lf 48933166964805) (lf 8855301942174068244526) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 127558314950668) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326211) (lf 8560199052099731406856) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 828743699055067156) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 8855364976076177129488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16175079569) (lf 138550679928886) (lf 16175079569) (lf 16175079569)) (node (lf 16846315731) (lf 14966161450) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3457393) (lf 7969885243834116915238) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 8043645193033766928412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 119860189937736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 122608834936902) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416376969) (lf 117660831105064) (lf 7305793459875714990136) (lf 12416376969)) (node (lf 1564855) (lf 1008908577555300392) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1004400582565707784) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 8559955857719852957704) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 990902975944425546) (lf 1269911)) (node (lf 128106595147973) (lf 9150566940944269787182) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 882810540257738772) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 828743699054886924) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 7231952420594004721684) (lf 11208302727)) (node (lf 1466419) (lf 837755296490520604) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 8855337977568157040698) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 1044957721042681906) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 3449251) (lf 990893079265738794) (lf 5570207763)) (node (lf 35737953558569) (lf 9150512887853136592924) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 119860592590926) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 990907373118521426) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878684649324680) (lf 1116999921649516590) (lf 7969939296925250109496) (lf 972878684649324680)) (node (lf 1630403) (lf 1117002666804314152) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 122604674187272) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 909801896485928968) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319069) (lf 810727101253877776) (lf 1319069) (lf 1319069)) (node (lf 15638012041) (lf 8264979113515059462196) (lf 15638012041) (lf 15638012041)) (node (lf 1639378441600868458) (lf 81371108728852) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211559) (lf 7248101388) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9731907719) (lf 3391835) (lf 891794097328144404) (lf 9731907719)) (node (lf 837769598330101906) (lf 8855220867485170778140) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9076798002144061571270) (lf 7896107289032050409536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 122607895412792) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 1098999263142838314) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 9298275991627431346204) (lf 16711622837) (lf 16711622837)) (node (lf 794719) (lf 136354072559706) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 1099000919121363032) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 1008913531397734458) (lf 8560181070686570725444) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 1117015860944044072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 107764957872140) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 828737105475076104) (lf 17249018097) (lf 17249018097))) (node (node (lf 25841275035655) (lf 9150368766067990708240) (lf 25841275035655) (lf 25841275035655)) (node (lf 15772246155) (lf 117659824472116) (lf 15772246155) (lf 15772246155)) (node (lf 16040911055) (lf 1004411579695415334) (lf 16040911055) (lf 16040911055)) (node (lf 3457327) (lf 101162317971468) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1098997064119549964) (lf 1597573)) (node (lf 1333122668064743462) (lf 7379562399781945344016) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1843407) (lf 8855301946572114755638) (lf 1843407) (lf 1843407)) (node (lf 7852679219) (lf 122608834625578) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094371930116) (lf 3178857) (lf 8560090982201348735014) (lf 1206980094371930116)) (node (lf 12148170901) (lf 9297978754052024352796) (lf 12148170901) (lf 12148170901)) (node (lf 136904298930377) (lf 8855446067257749012544) (lf 136904298930377) (lf 136904298930377)) (node (lf 70926621122649) (lf 1098986074036666436) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1237139) (lf 927848736091652124) (lf 7969903264829696196658) (lf 1237139)) (node (lf 8389042205) (lf 900819985864507432) (lf 8389042205) (lf 8389042205)) (node (lf 9445746397716005191840) (lf 122608834625599) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1153060609606975708) (lf 882780298318807048) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270359) (lf 15033983072) (lf 8117540278809540624454) (lf 270359)) (node (lf 48933166964745) (lf 9150485876150976970798) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803303) (lf 134153237331980) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227913) (lf 8117540244724680163336) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3342663) (lf 1044916484390076436) (lf 1220741)) (node (lf 16040452263) (lf 131951059927056) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 9150666024534118629430) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 860288695843356722) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 3424627) (lf 9002920926362240368678) (lf 9346855575561)) (node (lf 101717107859607) (lf 9298023790048298139676) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 138551887888456) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 1004418179181199434) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458901) (lf 136352529055784) (lf 8117450199120411656248) (lf 12416458901)) (node (lf 8657575993) (lf 927847081589604392) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 1004410478170505224) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 6567788562548890320904) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 6641530507245635469328) (lf 9003056058540317540434) (lf 1237135)) (node (lf 13490512009) (lf 9150666020136072118318) (lf 13490512009) (lf 13490512009)) (node (lf 7449960491) (lf 1004411578487455764) (lf 7449960491) (lf 7449960491)) (node (lf 3178773) (lf 990873288056143884) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 828743702544842772) (lf 11208417415)) (node (lf 63225610002451) (lf 10469310492) (lf 63225610002451) (lf 63225610002451)) (node (lf 48934106587207) (lf 131953878499386) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028021) (lf 1099000916571226162) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570256915) (lf 3187075) (lf 909834881834975274) (lf 5570256915)) (node (lf 66524816023605) (lf 123155772080156) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567305453124927516) (lf 138552290541646) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854496202495295672) (lf 122609640243282) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3959660571) (lf 12080021539) (lf 8560262128882793775160) (lf 3959660571)) (node (lf 1459221259681833026) (lf 1008919572671741992) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 2007269) (lf 105013292728332) (lf 2007269) (lf 2007269)) (node (lf 8658067553) (lf 7231925392399170682888) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319057) (lf 900799095143464976) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 105565196386356) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 1098959680724000788) (lf 7584211051) (lf 7584211051)) (node (lf 3375401) (lf 909824986230177804) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13490069641) (lf 3277149) (lf 909808495837659156) (lf 13490069641)) (node (lf 1089973376620322962) (lf 6862999529118679597084) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 9298059838636526469184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 891820491177246788) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243022086335799314) (lf 878304191582781456) (lf 7231952437086679138354) (lf 1243022086335799314)) (node (lf 3959840811) (lf 927837185984806952) (lf 3959840811) (lf 3959840811)) (node (lf 1843423) (lf 138553498501216) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 120953527591004) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830101) (lf 13087801408) (lf 7969903274725300846660) (lf 2214830101)) (node (lf 118211393167559) (lf 7379508373079091216430) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 122608834625548) (lf 15503777959) (lf 15503777959)) (node (lf 17248821441) (lf 7748515291257270468616) (lf 17248821441) (lf 17248821441))) (node (node (lf 56628003266567) (lf 98965710602256) (lf 56628003266567) (lf 56628003266567)) (node (lf 1810635) (lf 136351522422836) (lf 1810635) (lf 1810635)) (node (lf 1974385) (lf 990883183862710310) (lf 1974385) (lf 1974385)) (node (lf 3227955) (lf 972885277557686284) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 972886377069330444) (lf 286725)) (node (lf 127005875298439) (lf 7379517363785671557136) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028197556295) (lf 7084387493895012302902) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 1098983323579875366) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033517067) (lf 3440993) (lf 972858890620960788) (lf 5033517067)) (node (lf 3557187605) (lf 8264952078723155656732) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769417) (lf 9298086860234290741312) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880247) (lf 945863686705791044) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 981891930814890000) (lf 7305793456577180106802) (lf 12147925139)) (node (lf 1126004372998078618) (lf 837768490630152232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555800609) (lf 9298167937122211463254) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727732019293) (lf 127550597431391) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237020685) (lf 963880284506996808) (lf 945863681135755332) (lf 51129237020685)) (node (lf 118211393151111) (lf 7379535394676855488558) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500754985) (lf 118760074313740) (lf 66527500754985) (lf 66527500754985)) (node (lf 3219847) (lf 9002893888271801679880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 873778601320824964) (lf 3178821) (lf 1099005860212703244) (lf 873778601320824964)) (node (lf 10994520702000933650442) (lf 8265006115321614434320) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1843401) (lf 8855337975369133785142) (lf 1843401) (lf 1843401)) (node (lf 111830139851395719213236274) (lf 122610042732586) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5301739535) (lf 3244397) (lf 828753598149492774) (lf 5301739535)) (node (lf 16443154581) (lf 8855274910680699322396) (lf 16443154581) (lf 16443154581)) (node (lf 1794139) (lf 9298276011418640646208) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 1004418178912763974) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 972875383295377458) (lf 14429642899)) (node (lf 1564735) (lf 1080963973643681832) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 860268901815189512) (lf 876647) (lf 876647)) (node (lf 140754468896988) (lf 1098953083653816328) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 778255) (lf 1008923977362178134) (lf 1044943972449714246) (lf 778255)) (node (lf 57730333745161) (lf 9298086850338686091310) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 1004393986301149204) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 990866692060708872) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 7305712375291212873748) (lf 1543577607)) (node (lf 1974447) (lf 9150593946049359642640) (lf 1974447) (lf 1974447)) (node (lf 12470512451469747699730) (lf 7896071256936496496698) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306044981) (lf 1004411580500721714) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1224996691971784712) (lf 3228021) (lf 1044926380263669798) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 8265042150715703230492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 8855446071655795523656) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641238745) (lf 1044957722653294666) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416458889) (lf 900827139535339566) (lf 8117459206319666413624) (lf 12416458889)) (node (lf 1153027620231119008) (lf 1080969471201902632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 945860934235734024) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 8117315064743311228936) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 85771570872336) (lf 1044953868054364248) (lf 8191210140627507527822)) (node (lf 15638012101) (lf 7600878312461798129716) (lf 15638012101) (lf 15638012101)) (node (lf 16846250187) (lf 972858889748545556) (lf 16846250187) (lf 16846250187)) (node (lf 3326229) (lf 882796790993436684) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541129293831) (lf 3490135) (lf 8117450179329202356244) (lf 22541129293831)) (node (lf 92487031319405306755432466) (lf 1134992876326158364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 9150593969139103825978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982863540) (lf 1004418177973239864) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013707411) (lf 3359103) (lf 1098986069003108394) (lf 12013707411)) (node (lf 12416639157) (lf 9298122869240100470812) (lf 12416639157) (lf 12416639157)) (node (lf 16980353243) (lf 119861129461846) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 1044957723592818776) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 900827140072210486) (lf 9003002001051137835064) (lf 10537361547)) (node (lf 15369576645) (lf 16643981352) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 122606686879756) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 7231952413996934955016) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 1116971880478474256) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 109963242962996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927759) (lf 860285396503117862) (lf 7449927759) (lf 7449927759)) (node (lf 3162411) (lf 1098976173398310924) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286727) (lf 3178813) (lf 1098989367538040844) (lf 286727)) (node (lf 126456052375686) (lf 9297978747454954586128) (lf 126456052375686) (lf 126456052375686)) (node (lf 12322920488879339913230) (lf 8855274924974350483510) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 122607492284458) (lf 1974511) (lf 1974511))) (node (node (lf 15944059559947) (lf 3539297) (lf 9003001981259928535060) (lf 15944059559947)) (node (lf 7852204085) (lf 7084369465202851627036) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248486510664) (lf 131954281152576) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9150697582724241866934) (lf 1004423676336767044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147925125) (lf 85766403588124) (lf 8117450195821876772914) (lf 12147925125)) (node (lf 8389140539) (lf 12080021544) (lf 8389140539) (lf 8389140539)) (node (lf 106390194929471084095537184) (lf 9150666047623862812768) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727329366109) (lf 1099005867393450088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 972885278900027460) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 9297996778346138517550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 122610311200780) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 8560181037701221892104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 747678909252026388) (lf 4630585349)) (node (lf 25841409253391) (lf 109960827043856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843345) (lf 123157516910646) (lf 1843345) (lf 1843345)) (node (lf 16443662515) (lf 127556167467050) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3285391) (lf 8560172046994641551398) (lf 11745222795)) (node (lf 31339772698647) (lf 7600923335263932383260) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694859) (lf 9150512912042392404040) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643491687329514818043960) (lf 1044943978019749958) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10134659209) (lf 109964249595944) (lf 1044932977333436466) (lf 10134659209)) (node (lf 516143) (lf 900822184887795752) (lf 516143) (lf 516143)) (node (lf 942115) (lf 1004393985495842824) (lf 942115) (lf 942115)) (node (lf 1056863) (lf 7231790284410349322248) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 1080987068958376032) (lf 8560262138778398425162) (lf 1319055)) (node (lf 12101532535098123517960) (lf 131953073193006) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1117020816129425608) (lf 1004400583371014164) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375377) (lf 1098953083654602760) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 8560090972305744085012) (lf 4765048839)) (node (lf 1974417) (lf 783712100156768284) (lf 1974417) (lf 1974417)) (node (lf 133605092909203) (lf 9298023806540972556346) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724918087124272316468) (lf 990896933328093234) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187977) (lf 3252619) (lf 882806686598234154) (lf 1187977)) (node (lf 35737953558581) (lf 113260167282716) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 9298239987019668127816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956054201) (lf 1099000918181838922) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 828750302433935496) (lf 13087653934) (lf 7969903268128231079992) (lf 828750302433935496)) (node (lf 614467) (lf 13422362664) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1044940126038065160) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 828737101985300488) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 9150287701274697891856) (lf 9003056064037875679324) (lf 4362346513)) (node (lf 128106595131529) (lf 7084387492795500675124) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 1044940126843371540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490079) (lf 1098969576328445964) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605864921497911300) (lf 3277145) (lf 7453376399873705295892) (lf 79791760605864921497911300)) (node (lf 102816485367955) (lf 95667980976156) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 9298276008120105762874) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 1004423675531460664) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 3506559) (lf 1044953867785797674) (lf 12013756563)) (node (lf 16711622839) (lf 9298167905236374257692) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 138552827412566) (lf 16980353181) (lf 16980353181)) (node (lf 16980599027) (lf 122610042896472) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 1080971125167358006) (lf 7453376426261984362564) (lf 14698111123)) (node (lf 47834058006599) (lf 1135024762163740712) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 122607492284428) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 7969822176946659196936) (lf 17249050865) (lf 17249050865))) (node (node (lf 15302295684) (lf 7379481334988652527632) (lf 15302295684) (lf 15302295684)) (node (lf 13893197963) (lf 9298059832039456702516) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 882810541465698342) (lf 16175194287) (lf 16175194287)) (node (lf 3326251) (lf 972878680487821324) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3326269) (lf 990910671452045324) (lf 1106053)) (node (lf 57727112241161) (lf 8264979093723850162192) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165199) (lf 7600923349557583544374) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 107758515421226) (lf 1990771) (lf 1990771))) (node (node (lf 1206973497100812292) (lf 3260771) (lf 828753594659717158) (lf 1206973497100812292)) (node (lf 12416622771) (lf 8264961085922410414108) (lf 12416622771) (lf 12416622771)) (node (lf 136903762043081) (lf 9298122889031309770816) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440295513) (lf 107764958199876) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3691175955) (lf 878301993364799516) (lf 7453376416366379712562) (lf 3691175955)) (node (lf 4362510365) (lf 1135006070465789992) (lf 4362510365) (lf 4362510365)) (node (lf 15101304993) (lf 122605479125012) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658419804) (lf 747672307484426248) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120957017759898) (lf 14362001475) (lf 1044942872938086468) (lf 120957017759898)) (node (lf 57729259987013) (lf 9150449847353957941294) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 12818677772) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 9002920909869565952008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 891794094777778196) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 117657408552976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1080987069697294480) (lf 8855446061760190873654) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315699) (lf 134153237332010) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3482023) (lf 8560181054193896308774) (lf 13892968591)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 123158724870216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 1098987168514957382) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563860617) (lf 119859854393384) (lf 7453367412465659838520) (lf 14563860617)) (node (lf 1564847) (lf 1116994970222805032) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 828737102455177224) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 666607518889443336) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 1117024662070427760) (lf 1098989367538319434) (lf 1269903)) (node (lf 110514274869385) (lf 8855446057362144362542) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 882786897200971796) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 882786895388639244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 7305739396888977145876) (lf 13355786375)) (node (lf 32439284441139) (lf 864776894657396764) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 9150485882748046737466) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641320629) (lf 105015306715186) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422740499) (lf 3473785) (lf 1044936275599491114) (lf 3422740499)) (node (lf 66524816023607) (lf 9298086840443081441308) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 123159127523406) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812229816) (lf 1004423677276291154) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320429704) (lf 900818886352863267) (lf 8560235107285029503032) (lf 972878685320429704)) (node (lf 1663171) (lf 1135017065582231592) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1098983321566609416) (lf 15638241477) (lf 15638241477)) (node (lf 2105473) (lf 1044909887320309768) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 819734300642836496) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906121) (lf 8855274923874838855732) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639378441399517284) (lf 105013293449236) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227943) (lf 134148203560972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490004103) (lf 3490139) (lf 9002902902068126203924) (lf 13490004103)) (node (lf 1089973376620331187) (lf 9150368772665060474908) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8191327264458147414166) (lf 8265042170506912530496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896983) (lf 1098983324787834936) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 107212047712272) (lf 127550597431338) (lf 1220629)) (node (lf 16711688377) (lf 810743593928343592) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 138553095848026) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 1044956072647655516) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1080971125435793466) (lf 891820485607211076) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 1135030259721961512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 107758515421196) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 9002839845076273135624) (lf 17249018081) (lf 17249018081))) (node (node (lf 30239321546759) (lf 9297942718657935556624) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206509461643) (lf 119858847760436) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 1004413778718703654) (lf 16040911023) (lf 16040911023)) (node (lf 3506479) (lf 1098979471933243404) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1044956066809085964) (lf 1138823)) (node (lf 1333122667058085896) (lf 7600923328666862616592) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1974479) (lf 9150449851752004452406) (lf 1974479) (lf 1974479)) (node (lf 7986896979) (lf 111063492804650) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 3211625) (lf 9002812839971183280166) (lf 1171471)) (node (lf 16443154611) (lf 7084387479601361141788) (lf 16443154611) (lf 16443154611)) (node (lf 15101272265) (lf 9150593972437638709312) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077785) (lf 1098986069003329604) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237127) (lf 10469269532) (lf 8560199075189475590194) (lf 1237127)) (node (lf 1423172670513905692) (lf 927841584031383592) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 843877) (lf 122609640030271) (lf 843877) (lf 843877)) (node (lf 140754468946164) (lf 891787497707765768) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 270351) (lf 16107724912) (lf 8560262136579375169606) (lf 270351)) (node (lf 57729259986953) (lf 9298059828740921819182) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 134148203995148) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260681) (lf 8560262102494514708488) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 81371108556820) (lf 13221666949)) (node (lf 16040452239) (lf 136349106503696) (lf 16040452239) (lf 16040452239)) (node (lf 63227757748243) (lf 9298276005921082507318) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867123) (lf 1004403883919212594) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18143082815497) (lf 3506547) (lf 9002956955159259398182) (lf 18143082815497)) (node (lf 135802102669479) (lf 7600959364060951412764) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 8043744296414825070664) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775325369) (lf 972888576562495562) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942549) (lf 138546786926627) (lf 8560172056890246201400) (lf 14563942549)) (node (lf 8657575969) (lf 12885426216) (lf 8657575969) (lf 8657575969)) (node (lf 1892547) (lf 891817738707189768) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 6789149491433807593480) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 6715317483540607893520) (lf 1098993765584830546) (lf 1564823)) (node (lf 128107668906183) (lf 9298276001523035996206) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255266891) (lf 909808494965243924) (lf 8255266891) (lf 8255266891)) (node (lf 3195157) (lf 1044916484389896204) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 9002839851673342902292) (lf 13355901063)) (node (lf 63225878437907) (lf 963856087935942684) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426915254343) (lf 136351925076026) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205941) (lf 882810542673657912) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570453523) (lf 3219847) (lf 972885277557686314) (lf 5570453523)) (node (lf 66524279119913) (lf 131951865233436) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492374438441861148) (lf 8265105228598277226574) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056315) (lf 1099000918718709842) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 12080144436) (lf 972878681830260792) (lf 6107144219)) (node (lf 1459205866317692932) (lf 1135020364117164072) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1876165) (lf 81370235961356) (lf 1876165) (lf 1876165)) (node (lf 8658067521) (lf 7305712368694143107080) (lf 8658067521) (lf 8658067521))) (node (node (lf 1581217) (lf 9664004112) (lf 1581217) (lf 1581217)) (node (lf 50033081278475) (lf 8265006135112823734324) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 1098959680724262932) (lf 7584211047) (lf 7584211047)) (node (lf 3424553) (lf 972875381952888844) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900799099506311300) (lf 3342685) (lf 9002920916466635718676) (lf 900799099506311300)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 113262583201856) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 891820484734795844) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243022085866012676) (lf 900827137522073616) (lf 7969822200036403380274) (lf 1243022085866012676)) (node (lf 3959775259) (lf 11677319208) (lf 3959775259) (lf 3959775259)) (node (lf 1827035) (lf 136355548954736) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 122610311331932) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830093) (lf 1008911876090232867) (lf 909834884116725828) (lf 2214830093)) (node (lf 113812943986823) (lf 98967723868206) (lf 113812943986823) (lf 113812943986823)) (node (lf 9076870068535266164902) (lf 111057050353676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482761497348356702400) (lf 7969876220142187741192) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 88859811084653856798556166) (lf 7896017190651223769104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 138550545711156) (lf 14832722117) (lf 14832722117)) (node (lf 62129856946281) (lf 1004423674323501094) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277107) (lf 990899676335603724) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p35191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8e3e288caa6430164059820ca63f15ec2b986d4a63b078424f8156a637015403083d8a63301842be8390816702cc057802686c70d2c1b153178a7e008c1065315866a1a0c09082c6a62713d43b5850e88ab0d6422a531182464bda987c1dd029d4c3637a83048a2713d4289436b80760daa985c50109fa1292984c5730b5d4c1e2f685eb0a894c1619a812105854c0e44388d391aa234a799cf330312062c78a4f339e66061479053018ae616aa97fc73b0e861c7297ec34b006a03fc8f2836288ab18e422a52fb82ce064297cc76f0e3d4bde2808689070211ea22ac0f308a940b61ec841107213f2e81681851f954bd627e849f03c21dc428e430786660c1a979c1ab036a053a3f7c8190fdd4bc60d981c1029d4bbe97181d5036a0652976c0e908ad4bae0b88308a5d3015410752e789fe140422852e58af615dc3aa426583d20992971c1d5029d4b865708c5f061a324296fc35901d2115296ec6f5060d4b6e2dc81e724a549863b79260868f1dcc1a352d986b211523d0c5670096166c03888a311021e8296bc12105914b562b9820aa42b0cc40ef83468fe348543f852d3814a08e2184c33306114b4619986f506114b3e0b48196a59b4aec96252cb8a9a166a964c5f70be61512963c45d091d4b160f3808304554b0e1ec841507214afe95f918d073e45c2960d1df07b14afe1d28399233d4af61d2854d06c54aee90887a4a5731d0c39c86daa56f048c23c52b580660d92959c1ab036a0542958c3330c5618bc18252af83ce021c11543658aa20d92956c5510b720d2c0f38083006608ac3f38364905f220441752ab835606d40ab52a98abe4a9e02081eea54b157433247c591021f12951c6110c1a1d528f2c8310f8f20643e347018a6a14dc38047e98afa47923d9c3310efa078c1a346798ee61c8a0adc1d10ece13d42f1832f014a0bec441888911d222dc3e487f111ce1ecc45a92a10472031406386070c1215a40248083005616e42a4822b0fda1fa444088cf0f2222543eb80150a62080408b867903521cdc0ad86df06114a862f1832f014a08da94fc4f50ece144294ec2a702b1482e2a7920aa5371fec3de5299a4fa1db43aa529786aa140c2808390a52b021c11447fb91ba1fea949c2a302b300f40f7415582aa06b40ac529181e61162159c32d05650d86017836100da4a3e3cd8828a4d30ca4934528d805e0d82945c35500b602dc1c8528980c208f4106528786521d9c93592711037206c942c8e90fe14a0e0918156a4cf19d493352818ece13d42f0840f24ff182490a884ea4fb1bc43778544a4f717142fd527986620d1a93bc5550d9216aa93ac15f096d49ce2f18608a4e3178c0f98238a4df13d40e992690a2249b6410888b911a222a935c32d05aa49a60e98340a4cf0cb40f985e30472069415a52658242077c1758156a4c70ccc37e92618bd61d5292fc4ff06661bfc3aa52598c7203cc13c419b8c52151433f8668833306640d5819aa4a714c492985d6a48f0a2c91dc0d3020148de2b5804f06f11e6e46f879a8f171e2c91d48a7809601c236ec6f50ea91b6636e873b0db11e2e91b8f6f0a8e157c89d83a5248e457c415878b114e434c2ae91610b72496292ec70f0bad496e3c18826a4b3151c90552478696491c1b052578a7214cc1de838ca4ab14c4929c8a511ba2242928c70f0ca1493e2db85d2a46f48dc2ae91610a8e157c01c913b22be0d2c0678fef21a601fc01985b90e220e4c922524d86960d92925c5b90ba549260ea8152a46f48dc2af913b248f00cc7f75237a1a6157c89d915f0b72015c8a28397069a15748b08547246d49161b085d7248720ac920c8cf114d48e638886508fcf48e43f3478f8f1e2324328523f8d1a04b4163523d819e01fa91dc55922b9210e421923991ba209a91bc36110561e2c453920aa46b007c00c807ea46704ec09781c6a463154c01a8364a45f0354080522d8d1a04b423c522b839a06a428787c911d2220a3e1c8af0f8548a642188dd0f49489e35a86c10ea948960c3809c8d9b1bcc26546bb8d761b343aa45d980ba083a2eac5d90a421752911c13d0262071a910c5b70bad0f2e1a983cb06d5487e37e830481c7039407181c6a43b11cc34747278a0617e420c47258e4a1ce4393521b8542477290cc12105ce053a3edc5590aba46623cbc7970fb520ee440883aa3fb47f43f352178e6e1824473921591d222c2909c8dd108520ce2ae81ee8f071e0c419521191ba1f9a907c0250225483609181c6901b1e5c40650dd8b7216dc86e485d8f1e217244fc0610afa0aac10747878f0e227a905c7110bad1ffe3c787fe906b1e1c41a520986a60daa903c3bb0b5948163c987eca4070d4c1e3836aa403175c8ffc84323fb237445247d591be1f528fdc6130b59212e07381128f271e4c42551f986a60ee41b547d391ba1f4a8fbc7fd23eb233c3f451f381d2044a8f8c0c923df22248f6c8b70f6547ae093812b004d04960948125004d47a608f811d004d479e05280c6a3cb018410751e3853219b607382788ccf19b429b86669653478c16e82cf05b62ca28f1d1e3183e0b445a451e385a60b7c58d51e1947e28ec2418a36a3bf0e3c20d8390a3bb039c3178278a3b706b40da8196a3b307540908156a3af06bc0db81969f170e5c1d283a11f15475607380270a8609ea1afc34b06bd) (ReplayFast.packedGroup 6 0x14d42a08668a7db1554334487590ea22129f5c0a701894fa62ae8668a7cf17f412953e5824611f29f1c055004d1e363ff878ca7c305940b38026a7bf05ac0cb53dd8c5a4b7a9edc8b10c0d4f662c9806926994f5e0b492d0a79f13bc9e753d58e761d0c39153d38bae4f463d688aca79f066494e8724a79b4ebc9a153cb909e10329e4c6850ea94f1e2f4840ca78b1be418393c38c661d529e0c5e9046d4efe0ec92cea68f4d1c20153bd9042222c28953bb8066026a9dcc6fd06114ede37984e30e454ed607b8152a7671d2c12053b189b21d7428853af911222d48f68883250a02942f1927311ba085c06353ad8dea1dc42758722a757156c904520d8a024832420c84111114ea60858105004d4e9e42a88bca74b218c23453a3892a4a0a9d0d3610c0d4e7e8f78512a73b4a143d7539b837a053a9ccc1e10a394e5e054840ea72b1bfc267539389020dbc33d811b08d14e4609082c6a6db17849b6538f814e103c1cf8608a71b058c25b538b835e06f40a853898ae64e1e02a820ca70b15cc10653838bc210329c0c069018d4dfe2be838ea6fb057c26b937b8dca12da9b8d37108194de61f7808ca6ef05d437f84cc8c171d2c23d46058c161cb430253758f6a20829b9c03903dd4dc61ed8402a6df222c3fb536d814e10329b5c5550b5d4da645a8608a6cf0dbc20748bb904622ea9b2c781104d4d8e01c926ea6c34d64289535fa4ce01fa9aec5e10c114d6e2889359911622e29abc7b7018d4d5605385e106de031c207884f0f5d4d4e2c99272a6a317a411c534f8ae64ba29a6c0c726971edc304534990ba20b296bc1bd02ad4b4e9a192bda3de031a94ac82f0f994a363f787cea4eb00f4937c55903dd49ae44c8882a4cf014402981c6a4c31e443e651f1a3e24d0a92ec1a911791ede3db88baa4a3154c995524786fa11ea922c0a7018d48ae3ae84d90a1d489601a932aa3cf03cc31c827aa3bf005c010811282b70ccc0ad502d86ae40b2478c4f5245523be1a5924491db0cd496b47a1873e1e821b0c34b06c123ae16c926691d300c491248e78a9e4942472c54f24b9238e194926e91c300bc95e48df8de2498246ec32f25a50c1619b830486cb0d2c1b248d586964a32467c5c32529232627b9274916f1dac935488d806a491a130c1e904c10d061948340846f0cbc11b422b83ce08aa114c1e7045122060e791e68a2313d42884373869a0dca1bcc34d06f10ad619682b48403079410041ff83ca07fa11cc32f047108ce197823287cf0d3c1f342b1865a0ac211ac32f0469089e0f3822684cf07a4133426383d2098a43bc35523bd209601a835e86bb0d2c1ae444786a2111a1bac34d06e90dde1a6837686f70d341bd444386a2110a222c351088912de27b84b6881b13ec20644b389ee12ca3e4c8250f91208e41288229017209440547f9904a1fe23f2c8250fc91ede41287b6835322340d440e1911a038242ac88d10a9206644688768f6b22343da40159032005240bc819102d1eb640c87ac8f4720643d1479191021e423d5c8810f55217e440885e916b22dc45a4853916e214a420c8b710811fd645b87f48fc322dc3f0489791aa225a431c8d510c520fe46a883e8f2b23943ca48c191ca238a43ac8e510e9226647488988f7323a43dc487391d221ca430c8e910c1213e474884e900b23a440248af915e232243ec8af10f921be457886e902722bc409487b919e21ea423c8cf108d204646788108f4f233c3d3486d91be21b23e8c8dd0fa11e0646e878090af237442b473791da1cda45fc8f10e6d22f64778736913723ac39b489991ce1cda376c8e10dd9189e4608626912f22f43134895917e189a298c8970a61224e44a85309123224c29847d1912214c23e7c89b0a611f3644c853083531f3c0d447c98fa206a23ddc7cd03511ee63e481a881c31eec07047958f72038200ac79500291e463c880148f1b1e3400a47898f1200523c2c78500291e063c08014a68f10441fc44b589ee12d2232c4f908c9119e27c846688d313e4234440b89f6102a207c4fb081d0f961a783e487d30d3c1f443e3869e0f8a224c3510891143e27a850e8a1713d4285450d89ea1432989c1d326254c36199930c86d70d4c1b546cd89fe1b321a3c331068d4ade28092b6a5bb0ccc96e52ed86b24bb29a2c2f124294d0e0e8929ea4d31dac93452af8b864aba948c639252148c61a59230a4af015c92b5237869a48da1e5c5570795487e199921e8fb7157c3ed4241866e090220cc5030831132627f84c887f30d5c1fc42c5866a0b12164c33505910b2e19a82ca88a30d64228534186660c12181c333060511661ac845888a70d64229438f86aa0e3a23ec50108f911ee280847a88f3140423c42c3866a0b0a163c335058d0e461aa8390871b0d541c6438986aa0e221c5c3550715115e1ac845688eb140423a44778a0211da28ec4fd0a39133e27f84ce899713fc26544cd89fe133298cc35526314cfe1779314a623126498852e786b24b9a94ec55d253948b6280922ca47f0cd491f533d81a6099494d8100a6771fa4107857307b14a262be92888f971f2c0d45339806a0d8a99bc101266b47941b153338aaa16ac29e86648fbf23543ef4867911a219a403c8d5100d4cc60b48190a65f0824105932d802e14cc0f7532b8c9e4ca61b19327905e232a992c0d325f9)) (q (ReplayFast.packedGroup 6 0xa0ca5287490e8206c40dc83370662094c2158421085e3abc17e8e4f9c8235b472b84010e46065c7278ef783161c545664eaf86660cd419b8331165e31046048b8718a6315462880a9250d3a4696a8e911b220a0ca5292d51ca63c14a4087ed0f561004a41818b1ded396e96a828304220d6ca2e8e5b1d5e353c1cc94a911aa52944138e2f1ca63c146c892112901396e141945d04220cd419b83310a9a34fc1b188310f5a082410580430a66396c2fe8253017652b4a518d21296e52eaa56c54d06c620c43d68d691a620274a5b81851c224a4c6d44e5b85060cdc19a820900861534108945d1a7e0d8c41592411cb634c471994b70baa384438894ad1c6d396e19b8283066a082c2b0821128ba34fc2a6836310521e1c2cb8599265e529441392112976086472d8d5129023482a5dc283066e0cd41058533294a0d8c4139211297652f4a5f92931c7a520473954bf9bae52046d654bd9aba4a4c6b854bb850652941b188310f5a52ec0698337066a4cbc13f92fca97735b4a5cc185290552de41887a3043201c2a5ac2fd1c2952ce3168544a9631a442d4528f805e0d8c947806ea957170c94692ae9cb70b340df81b10d4252ac72d54af843200bca4f54a1805e528269fc397074a34faa54d4a91d22154478254ad866a0cdc152932ea9570a9c0a754a9a8ba06fc0d88335066e15342a58e9d265e4a74152814ea94f0b546194e019c020be2a3bc335066251daa52c333066a0cdc104802104fa14f410554a38106025aa50c363293f20c4a4ec7a300e1526e2dc87d0a5ab4b5414154998b860f9aa4ac54b05165252a4bc54b0d3e1e82a4ac61d1c05084619a83370afa018410852d5866a0cdc96a54938f56026aa48c45d19d90dce2b38372a91f11aca46c057071d522e04385c307d15226042809a9c0f0c3418d8c6086d7156c1e4836a9c071a7c3274deb8c5a198a6f3c333066a378e079863904f90f2e01f83ca9b47000c002822b23ee099a45fc7f9117d358e07f93230c9d0a0ea448da31ac60a0c3a483330e8206c40dc8e030322378c0c2948d291637ac15282971c0e1c7c6f3871105fa2aaaa46ce0305061d24199874106622a7c17e8de7053e381c38f87111579522e141874906661d04a4682d514aa0bf41878de72916299aa46c2830e920ccc3a08335151a0bf41878de7153a522e14f871ea9130a0c3a483330e820cd419882a705460a747038deb1bce380c38f8de30e220bf46098b3905aa313aa43c30d17b152169e8809aa907020c04d548185fa51fe2dc92c494ff29fc53e830f151551f634f8bfca8f30e7c2b3804b06f14b2e1cb8567259551d623592dea8df189406f84469bdf156c696c3cd06d50a0e6968333066a518c6f38def05062f0417e8de29bdf518c6f392a91bde34b4703946f1b4651d401a94790c3a0994400947b8f8a03faa3cd4630516379aa37ce0706660cd4198940d007a51bc6f381ef050a15646f59477a8da0be2a38c3cf28e151d6199833501a2034c13a8de6a8e72c3c16a8bdca8e3155c1b5546b8c26094aa33c62d25d934b6a3881bf036234b494e855d03de00e40a78e01837e06c4a334d2da55237bca38946b0e821d3ca37947328ea3804369814d094634b41d28be6a8eb06fc0d886d10ab24dcc0a85473a8d651bca3881bf0e8206c43a786d50ab207bc01c814ea8e351ac19a833117fa0be46f582d705b22c22a37ce07066a0cc401e81ef0ab23804a368bfd05f21a846f5546d8e821d3ca34d4690da951ae3a083350e9e0cc4a318de70506381c14582851b4637ac94982f90ab251a60a286d28507518c6f381bf03620cd4198929d0aba368c0f78283007237ac17c94678d960542a32c0391065518e199833528c309dc13a853728bf006c0f7545d866a0cdca2dc055041151662f18606a8af0cac3738898a8ab06bc0db8190a8a7514c5ed830f17a1514e18983191881514641188bea89f2a045f7831517a15136227847ca78718dc9e142578cea095c16982b0a8970784091851d0e7611eaa24c673090a1aa2a08c0a9278d2196091815090c3074405394110a25214e053886510c2214c441840f0e5a510a0b2c3a1259502b6024802f00e24a3c1af40ab8eee1b5a03cc0ab015a009a03ac16702ca01e403a8026a6eb4dd41a054478d160b2aa22c75d09a614429f5c1d127d5510e0e88512a88319ec08d82b4a87f13645b4480b9016223aa1ec125004e09ac163543b89ae33f2a1cc675056950dea1b91690d46474aa1bc69f0d4e45b2a1ac58f16e550ce0c4818b1f754d762c8935ca86304b423e542f8ce61ab2a16c165032150ae07880ed038d50a62c983aca84f0f542d8542585e2053aa11c33302d2071aa10c1690611507e0b583f109994de60589378a80b046ca0253f7a7ee0d8a9c6c6eb271950760b492dca7b718bc33445b391324f6a2d8c5b10a6616caa0dc3f908054ec605381c9276250668f780c4a82f046c33d81a910120acaa0ac0490401504e0e693b082b74ebc0ad5411881a503e4298888a81b039c13a540b825a11eaa04c12308f5501e05380a51749501633d82b2a74b0fcc0b984cc90a34e944285403823619ec92e540180ca031a9ffc123248d4ff60f88220a7f7025c9fcc7ad10614fde2cd93f58f0e20a29e2c33327894fce01b9267004d4fc6090815289cb05ac2728196a7df) (q (ReplayFast.packedGroup 6 0x33b467a89a1087a11743e7954f0029555e39f874d078a4c2c0a286d4aaab140428185690ace554e6ff93191d59553eaa78eac95b74a7456d555182863532aa7c0430a02140c98c838b1bfe0ef40248d4caa8b4d643034adbaa1e06cc0dd84ff1b9a37040c98dc30952553c56d4def9bde5512aa7c18b1b99552e254818b09fe2b6a787c2fd255d3c2631780e7054209ea77dd48327f20d9276cc8d3113501bea8f806e9d8f0f249044e95809e15ac1bb4e558c364c8c9174e318a0213fc22992e7004214f494b4dd38f12211ca6d4d95a6061ac23ddc8630f750f7e7188ec71e1216dc1ef8e951b2a3bec72a8ed90952552c6e98f0f0c361124008800507d255364218364aa9716dc42d885d108e20b41f4800306c9374eaa5929d1ba5552e1ef8e951b2a3bec72a8ed91e1200d406a954a9cab365477d8f0907be3a5428084ff06b24a4472a95111ba600d4069954b86ca20c43e3818901f5551e02b92969b2b13f427f954709e205e41ef8e951b2a00cc7188ec7010a3c241b2954990621eb404d55479b2a1c0c1ef8e95006638c47638f090aa216dc2eb954391563b9e417836487bf10047738ed907be3c3c7848e311d8e1d1c39f84ff1df61c7425495218e1e33da773d511038214040d984ff08a64b9c00d853724120f241e2815087bf54842ad83df1dce34b4aa19545a5e21b2c1e2930aaa87156c01f8eb1878a48221efc55b07be07040d9847f08ba3ac4aa08151007e0ec490455418a02140caa0478f8f1e20b2aa0c057076e0e2aa9fc54108b138c628084ff1c623b64281953f07f2009422954cfa99e20c2a9fce311db215049734e319c623652a95c4fd09fe2b8c67b84d519f938c60d981bb1c62065c7848e311df654ac38a818b15c554aea978e31aa56374c784874703760c24a9f8e31010616e427e84ff09e20ffc0bc810d020a3a54019809b18a21eb472a88ad04f6482c3178f0eaa7f1d1c39f929d0e3d54ee317827aaa573c24a9d952b2a7b00c406a83512a4a4ad2a9dc18707fa3beaa9cc70309e154de28084ff2a1554d628084ff0a060e241c5853b2a67007c1fc553181fe4c8e9918650aa5f1d1c39f8722aa5b18bc33553c181524f02a95c3fb1d29549e1e0950687bf549c1ef8e950802549e77d850109fe339c27e8ce909aa2b644cbc1b30376065a1efc3df07fa3b1a1efc4d109fe140467384fd19d2140c669899707be549c67585e11e12365495a803310621eb4a8d8767012a54a60e695190a21549e2fe8f091b2a00cca7f5525a3ca03eaa91c48b10db21b44145521aa1e3b62a8fc7a70f3954763b485e1039e4da69b48340aa371d9c9a19519a6b218229b4d369103d545e41887a3114d545628084ff0c2e186c6c280e908b1544e28084ff01a203540698d851ade18e422c55118a0213fca86550f8c5a4b9aa86c0e908a552f630e80d306c6209c418882d0ff61f1ca5e550b86b24a42a84cd7d2632359aa83c05707155416571950389a62b6aa80c6ff02ea0c22a7fc5b72473154491c537f80c24dfaa7ec7750db51b763b786dca9f7034c30e828b01fe4a6e94d8266a7eb4fd42cc54f98742153435382150b35380e2a58e02a9ef1b442d754f58ae653626d1c0851b4553ce13391f728fd53c62958448a9df15c41c654ed8f861ea2a75c447001a0de2a74c293030a48baa73c71315c5539634f8596a9c7021404b54e1829604e40e354df83aa0642a6dc08529b553762b3839f00960ddaa6dc5b707cd3a461498e91030a232c3e2922ea9b30adc10754d78dea1c7aa6ac5692829534e2b3839f0b35534615b8278a99f1f1c07f54cd824611daa65c39506c553263a1873b298f198438f54318d1a50c2a62c0850b6e48041f354c382e20c0a9edc2a127b553069a4924ca97f1dac28854bd915e4986133888d062a19420fbc1e503ee07e493054bb8022099aa5bc5b90bad52b63658668a8f7208c46d4c6598ca31a426a8aaaa8c71d941a0545d8a6a150433152d5862a31126c0c7810f793576a3192d51b2e5294a2e8de71aea357413f8d8101aa00d4748947b11954a1e1998335250d52a614b9462a94b0ccc19a829d2819517696a85531ae94b5619983351b3a4a1e317829f04ed48e692692430ba53abe2dc85d7062a4aba748c61b2471396e12785ac9c9f1a843274e2981aa03fa70fc5b911c9368e25483e89a770e5c1b14d21873e229a141c08507cd096e2dc8e2e84234b54141825b04223644a2e802b1a9d0846141945d04b634ec2af8211005a00ac6ae92931ae208646b88e1f25aa1d243a0874f253a1c7c6ce86d50e221a845bd421184b634ec2af835b1c3e00a41418d210062349ca5281ef04224a74699827f0b72355c30e82fd1b45387e12d828328ba387a69dcd3b005e00ac6ba4d3b9a7600cc6904e1f9b2e00ac6a8481b8ace166212dce5b1036084670a8333066e0a0c19a820b1ad2529470681e90422386c1a692d51c5e15843a48741036206e4719854908020fec7148723032e387c0c587150b6e2aac54e825b24a5206e141945d0422206c7488e4f1cfb34ec1cf8e7c9c9f0a0c1c98337066a082c2998209002e4822628d48118131fb45c3c7ab2905206e14194a51d5e093c2168429083e393c17e8333066a0cdc1988a13165e31046048b8718a631442f488dd103622da727c7490e8206c40dc8e4e9d5f) (ReplayFast.packedGroup 6 0xd8c38687070ce2209c418882b24221eb4920947f0452520ca5185d30656135c26c80a50bfe33849d393c69ceb3c0caa782a71ce9389e01995111d7a3b5caa7861b1c6931961ef8c650d3e389c7458ee51d7b0d2c70f9243256931961ef8c651c4e3a2c77a8033054e39d41c983972a6a3aa273ac5b90d2215244778e350e06185c9524c6587be1a9c6328f031cde39662ae929298cb0f7c94e8c649c6b16e40f3854906960d8c413882b0fa249042c185d298cb15247508e3b00660e842dc8adb8e2a23ba0b2c3df1bb605942a5929d1e2505960038ddb02ca00cc632416587be001c6ed8adb02ca0d8c632ce9b07fe3bfc71a87470e7e13f40d981bb09fe4a749548f130e3a0a7418481971cb20bf43898c6482cb376ca888edd105a22bc0b2855f253a4aa49498f1304fe39d430d8e4e82cb20a43c388310f5a376c01e8adb1a2e38d427f85031d363af42cd869102ca3c4c2ae82a70cd21504a4183f902f2483a0b2c1650d423bbc0a28e749d7b209ca888edd06a238d40f38adb1a2e13fc281929d1e26186c3e885b507f2007c75e827f05464cac3508e749d7b209c42b8783007a07bc29992971d6a53ac22e8eef028605146aa82191ce9345e28085030ad2159c68b4adb872654d475a839f073635540a18eee8a130fec6dc43dd87ba0e5c6de41818abe34b20b2c5010a061a7c0b292cb0ad2345a084d5492499004e27e84ff258d00261d288d4800f004c0c083df15b61524a88929d000e3af4ab68108800f004c0c08adb0b6e0214a8884010012001c1ef854909fa13fc28492c7906220ac3d692410136175c765c1792a7100261ef85491d0a559c744834f253a3a8430d80089c430bf4a794009801238620e2c17909e104261a8929d1d9e388430d80098e224b6a003c029006600ac0038e8502123512003c03315b616dc004800707be1524a8884012ace3a2494e8ea10c361c4492941098abe0d4ca8887510e8e071439f84fd03761d3427f9541253a07bc14e871f0c7602342e484f10a8a04249f1857e95b72b6c765803325523a6a765d2c71aaa51a47658adb010a0d3ca90882710621eb401e94af01a2039c3c081e91cb1548656d803d253a07bc95485470a123a6aa57c11302f2026a963cadb07be070439f81b30e9a4b1c02a8143028249e436d8eef1cea0b2459486a717f94b1e1ef81411cea00dca888edd02863bbc35380cf00fe0e4c1e483bd1d363ad42a685bb105a21bc96354698a02140c02580491a2f3ad498c8e0495b70a9c568c7470e7e13f427f871f134304342784869874a52ba3e4c2ad1be514261ef873f0e9a51a42dd83630a120e4c98545bb87420d8a296c1d30ed60d0493693128a1349347454181802637040c084011b7200cc1ef854d072e0d8c6ed80851056490427e84ff0a1205e42788703244114266dc803307be15341cb8465aa920d8a0c0c01308ca0602220c78108821f42232c0131b8236f41ef84fd036606ec27f854d00660f741b18ddb08ca1c0c0c884f088cb20ac920854d24410f76280850307260e941c580571a5506062008db880270f7c28081b30376140c56d89a11b9a37040c98de10a96004c6dc8033249a20c43d19521030236f498c95271b4e34ac02483a5042e01c20c0cde11b9a36e42a58033249a209c9098085036606ec0c9847f07ba0fa42df85bb0a5a14ac1f295630f060d3c28084ff072e1024232818106f232fc02583d31a5506062a58033249a209c1b881810f0111966e681b30376064caa541818232152c019924d105a21f44578d170a0213cc27f8dc306b24a446d780db030219ccaab418188ce21a443187c91136060428484dc87bb558c2a58033249a20b445788270f060d3c68b850109e613fc25484ab1b860d649488daf03d21874aae86930d361f442dd83dd117a219c568846508ce0e5c026837695a313f4280850319be135456855638a02140c2b485671b4e4c646de555d8c3a555e3898648aa4337846e683df0e7e13f43a69520a923524467a40139bc20f7c39f84fd0e9a004ca90cdc90da61a7cab1949199f613545704e659596135466440138a9639946e1861b078a52446de856700255246280850307121584009c0130b6e376a732c50109fe4b9c229853700363ac24d0cadb1342100c73295570e7e1d3436987470e7e13f427f8cf519f6134c38e8d029ccb268456d84031cca5444aab84fd0a0213fca488ef52aba3b7aa48c3df0e8e1cfc27f869f1da612a438e95211ddd3b0676086a10d3e39aa760cef50d4e39ea732c3df1d9e55bca4886a10d3e39940a28ec0aadf1cfc3a695570da552461ef94912aae3b02a48d5111d7a524465d83a707363514aa08ea4a92314041d894911d4955b628085030ad2159c6fb93191d4955ae05e80bf24b953ae295852729d5549e28085032a4d55a605381d1273f4e7c063401389520d3c6d188490f2621743e680130891559e28085030ad2159c04acdf326323a02037c181017e01bc04a55658a7a0e22ab1c4ff19e9558628085031bf64c64754555f82820f62aaec4a919e2120c673555b8a02140c70593191d715566073827a93432b6c4d05551819e10daaa7c3a52aa126864d08029006600ac7478ec79a9a157c76349a19e06544476b861b07be55542a58ec5010a0d3c39f85010e9a13fc2018eff0b6e555c3698ee50d3e)))) (q (q (ReplayFast.packedGroup 6 0x14a204ac09506960a4469788e110621f1c2c083dd0ac600b407d858107ba06147094d17854a07ba44dc1c1036605422e8c55f008247e204ac5010a0602522b1c0d501a6158c96386390ba11eee15b82f88b0b0ec421b4291889237d402a8291038206cc01c8565253a033c03f83d302a5158e28084ff01a2035422c92c685230a44224c3bd1b350a46aad82910a664dcc2248e270b020f74148853326e60a5c2e880d30c3a09fc0a69561292a230c3fd826705fa3872224c27f0b020f7407b955b0a960b3435082a92a6e4b1c1a8861b0c9e230c0228e1d0a123ad2148c73f0e9a1604aa38df500aa11242e895370ac64b1c71383dd00724ba49c3822d23e2556c36a82910d42186c5fe826b04da16142a5864f1d02230c1a9855f2422009c2a280810b6a08a470e45858c3603542a680351ac51126aa38df500aa07043a6825508920b1c1074449aa8e37d497491dd0aca556c145825508911596152946488930534173933f2ac251945fe869f2ab501162c085610ad2159c0228d2f2a8e11241ee4563aa8e4f8a224c5690ace0114697856304fe15849b994650a6e556c148828b1c4e11242e84529838206cc29483dc808b011423f8065038206cc8ee852981ee0542224cdf500e70adc13c802129b101162c083dd0ace15a4039955b1136559c1d2802f0ac634742b2851f0a52149c279828b06c6209c418882b10ae1f1c3d192410ba254dc96380d5088e03ec224815f008a16142e98d168ba3140428193a680e7159c2b495611c6a0514ab186cb1136559c1d2802f0ac609fc68e85650a3e14a429384f32a1e199c963870301aa0d8c41388311056215c3e387a32482111c22480fb02be01142c285d11a2d011603980710392011c02287bb08d138d62c083dd00ca3bba44dc5630b0f09fc95445638ace15a42c08e751c6a55840a68d2f07ba00b42b385690b0e556c2b08e352ac2158cab38ebd1bea39d491292c7113622ac3e294e91c254896954850109fe114c01082e7041d226e2c3889a9d7b140428183b3071139560c487131ca9226e2b385692ab6149c9058d168e0b0a9495445878ace158cab380f70ad238d46f795608ac747742b385690a3e140428185870ac64c649928de92a6e4f1c9634563a3ba00d428f8e750ace15a42b1955b0b0e0d8c41387fb0a5215846fa8705264a391c317829b04f20084107470585560adc72380d304c9161e2b385691c6a55842c38e748ac7159c2b48e352ac239d42b18587874a05346974563a3ba00d42b385691c6a558473a85650ac6147c294856126560d8c34d858710621e8c3828df5252e549c02180711a5d1c1601a8363105a22bc32882cd1a3a1404279850326321c1444d8807264a391c1588297056e2c1268ec5010a06347498c8d189c6b159c2b48581254e556c71a9567244a0f7271ac58107ba159c2b492a72ab611fc71a8e750ac203dc0e081b302a20b9caa08ebca7c737d402a94d8a44b1a7c28f852907424892953c5670ad24a9ca8792c6a54f51a49f1855b254d1efe3cd87bea8d30a9473a53e3aace0e842c083dd0a3e4f1e06a92fc9ceb160473a83dca74f391c98c8de89ceb07040d98e7527694b1e28085031bf24c6475351dd8b020f7273ac58107ba39d4777c0f725e139d673a95370ace549c75381432ac63bbc06a85691c4e03fc3e288cb23ba556c8f8c55d053e4dca8eec51f0a52393a777c5690ace16041ee80311c2539d673a81c10e9a0b1c2b385690ac24bc4a938ebda5d237d273ac5811cb303dc1ee4d2f8a02140c6a093191a5d38d631e85670ad21cfc3a685810da651f4ab04e278a02140c73193191bd9384e28085032a11366e28085032a0d31966e1950b1b5d19c61cd83971d150f760038d610ce20f7c1ee8d7d0ace366c2a48d9b1b421c44a8a95111b0a0d4496d8d6a8ce3396433843dd8ce2366c1ef83dd0a06140498c8d670a9254446c283512a2a319446187110c921a7c0a28d8a98cb15a4713467187be070439f874d1ae619c41648d6718ca1b546d086a11c25389e2848d6a9c2731946d08c33055a35bc14e828f17f9319615391dd1ade0a041568bc88ce335cc1ef873f0a021d3428193191afa4a7436a867095b707448f84671a53a368435095111b0a14046768b6708ba08646c581431a4914260f3854929350f7672c8da082cb039c14e827b0a6e07ba009c18b0135001e00383df02ca19c42848dab0a920ffc6dc803307ba004c1b1450987be059433880071b56373428485b90a9200cc1ee8ada8e1b135c383c4d919e119c60b2800707fa19c2009c5b9010600cc009467187f60f7c2a486710e0e38b470c834b2a22388c95a882d115e319430d870c98cb4a7471d470d8e1e1922383c3fb07be5444383870d253a3a82386c3df07f654443838c650a921c3430b8e131dbe18949568e5d05f6039c14e827a9c271574153952f0cd531961ef85690ace4a74aad470d869616e40f3870c8e0f16e40f385490e0e0d2c75e95551dae186c386d29525691c1e2dc81e70a923a24ab387071d1d19c61fd83df0a921a4463295110e1a19c470c8e892ace3a3c75081e70b721c1e1a8870f0c36494a338c3db0e0e19c471d86a1028a384a386c2a72a5e199a338c0331c4e19c473a470787260e5c1d2953502863502338c5b9010600cc2a484fd09e613fc28188ef1c6a) (ReplayFast.packedGroup 6 0x560e0ba816d08ad560609682c8aaff124c36d557d9f56465c1cc91a6818347bc060557b900a0ad2abcc88b10aa142c28984d1033e4dc2abbd42b08ad55d6aba8fa11f220e547c25575aaea45dc1ce918eaaeb0e641d191a0aae71b442d854c78e8a1cf4a63557185b23072593cb4705ae2c9aab7d1691eea0e948a0556d85ee16c2ab3c7631b29558e030820c9f1719146804f7f9f3e3e2c7bf4f939f263eb41cb8f86aac31d6432286acaabb1f6441d9236aab71254a0448419082144aaabc36f08d155561cf83a522ed553e35091caaa970f4c28a8436aa931bac9355547a85611626cac487013b365428940998cea1ac2001c09d00060262aa0d295246154d61e1805729dd548698185129db33b64358551791a622ca6c0cd81020154560eb8190aa13015c1c655058c3a034c13353f5a7ea0d8aa7cc011013553c60698e04a9d7008413e54ab869e52aaa0bc4f9282d23be2a888eea8d31a14a344e4f8a96393aa74c035249916ee01985baa99700cca654e918a9e3a428eec0ef23b93b760e68edc9cab074472a4dfb8a9a37ea36ec3330db953562b494f8a97300c4a7454af8066493273ec551244134fe69f8e7ca8771354a1d542583be5092938c32f24e147e615191f8a95b085ca6a544d8d0a5132a25c4952895507e274941e89cb076c27253a383c24e8a95ac34b2569233e0f388cea68b1dcc9a240098a9a0022a4dc0830b7208a2a39c55307460d8aa34c54323d6009c1c1847aa833038c089540b8d1a502a9f1c5550d8e0f5c98453a78ada15bc3aa538f8c5e0a6c334532b8a7e14e42d452a78dee4a9a963c05f07154a9e0b5844b09d2132a94bc5c507f14a462ba838ca4771d4c3a58501025611ec912c05b038d42de1d28399216d47e694e92930ab251da8eec1bb03723bbe9e1827a9dbb1354287485b90f6216a75ecbb9014a291a758c30b061a2a1a73ac5e1014e208440f87b510aa22d49c780c68be317c42a24e55814a50649a148e38ed6238a71ac0a70bc2103a713c1e30efa1472711c5fd086d38763b686d29c271784a8d4e058c3a09926fdc397267110ee2c0843b07b937e642b84469bef1174a374df5853609e26f6c0551a3b033c01c807e8877347421d80f71bd315940e081b302a5379617581529ae72d842418b629a3b03dc21d889a914f18bc332443b8b020f7407b8def0b0210ec4538d1c9acf0a3407f4d1d87ba35e407b81b3037606440c28a5c8877229ca87843b0e8e06cc0dd858107ba4a746b98e8901aa347469e82191cc20a946b381911af2390c1838185050e386417e8a7c9ae74a746f74d6baa0a2b72453c8a71ae6379410c8095072e15342c083dd006a03546b54de59ae6229c04a83970a9a16041ee803501aa37946b5c363104e20c43e387ad1bd247c46b54de99a4a0a3468c4de5805e02541cb854d1bc935ce2c08d7307ba00d404a83970a9a0d8c41887ad0f8e209c453843b1ace35ae3fd80d5006a37a4312828704ce040417e81851ad537a601a8d6f2972383a6b9c8a7012a0e5c2a68747037616046b98007006203541b188310f8e15740c2810104fe0a1c0f78e3f003618bc184827a9bcb545c1b14d19830a0402453c095072e1534a87843b0b023614003803106c6209c90888a71cce543c1528d191c923b74a408e22914f16040038031012a0e5c2a6836310621e8c3e388a704323792453c031114e37966a4946523e209fc72481852475345e2ae8d169acf0a6c68cc747037618bc15b84af861209da21dc58107ba02546fb8de91be615341cb8df51c16379430b92fd04fe10ec34893e8887737dc6f48df30a9a02541cb92fd1bca37d470585811a320d8c41487871ace37e42578dfb0a0213fc9658ded19da10ec67a4ded83821d343658ded05920b442518c229bff51cc5e44de5812a37a46f983970b0234642a683631bca209a6fac0951bd237cc1cb854d1bee0a4c97e4de5812a0d340228de50a123812254c4a929e2368a6f4c0f7095e37ec6f784af1bf61cfc27e85010e9a16041e284a50daa0bd49544d67895e37ec6b38de9078a37ca6f4cd670726140427f8359252237a46fb854d2a1e382c14592fc9acf12bc6fd80950b0212c46f9854d1a320e5c2588df30a0213fc1ac92911bd213f4252950f25ce1a44705861705164caa258c50109fe4b9c229853700364822257c1c10366160423f84af096237cc6b380f71bea05426b3c0071acd12c62c083dd0b0234642a684af012a0e6c2808363105a22bc2588df908ba32ca258c50109fe12c26fbc50109fe03540698df92a1637a268cc03507b9339e0008362895f359c7098df30a9a02542c08dff1bee0e6c68c804509fa140427984ff0a06001c01885bb104e20b43c18857115e12bc6fc84b186b24a44a878de9292a382a257c0d508ba33a46738cd306f2111c2158429096212bc2048407009a187c51b8ceb03a21d9c92e4e139ace11fc0e081b30b02001c07b8e129bff0ff42c08d67000e37fc6f28095073638746f9854d006a0d8c4188d670f5a388604180129c3b03dc23f81c10366384e1e481509beb00ec04a839b08fe1cfc3a6858127561b4c65d8e0b0d3e37ea697c55d054a52b268ed1f128ca390c13f86251c3235e47108e9a91c31c7c278456385263952294c02507f10a462af80411d6102562c08291012a157c0209209078a)) (q (ReplayFast.packedGroup 6 0x19cc2429556ad3332a465d8a2f197231cc5a785912a395a5ea8b8608ad2b015c03f45a596ce163c5b2459f8b3e169493e562d8ec258b2b49c1df068d5a4632e872494731bcc51c53bd8eca074c934848727795a3e2d1859d24f9040e42a87f681fb10ec1ef40058206001407e568d97f62f744fe951d17e10f0e2b883c30b5954a63b39528ad170c3c52a568186aa5a02b44cb2f14b20c3459d4c43955e310c18a8c86ac37295c5a5831516592bce1878af2abc7586caf156878ece1d746525685999631dc18d8ac6ac3b164c302407583ba043403a81908b7715342dd54cb8aa2532a748c0311d2157a63b195e8abbb1d84aee55cf8dde573a9cbc5e9272d51ce01794728e571a1c39555818d1a5602ab1c57d2ac55136093944ca83f1beca0f444186a21102037c02b00dd4b06b0e92c0a587587496156839fe63fac1cb8fe8acc358dcac64c29acc230a416c82e118292db65b68b4e985330a416a8c7aa523105494856818aea1512b3fc7630a1d59f665b8cbb090632cab3dc2212cf31f7c40e5509aa1248b2b3bc2fd29f559d66468ab109aa322ab39c59119f559c692684db10f721ec415566f811613140bb566d952a07cc537566b97122e4c1868a6ea653154c01a93290ca559a616b8b20accf121456c4c1b98360b541708c38aa2b0434a8a55458ece5514ac5535b958e0c3462945778aee082a303c76726b6181ab32c18518a1598e58c830d14a5598659d8b5505ae2c72b2fc40107b1545695995148adb15b42ac85aca1a316dc2dc90d09e773d5c10a8f3a9e2f3c8c10a8f16a18f13443914f4ba18e3eac10a8f4aa18f086410990c68beb15642fa565d8b7200ac477565b9e360e947f44c1b993e0b6460d5659968a2c9416b8b74acaf074c0e68a56acab3c7c1cb8f22aca70e941cc91a8aca316542c98cfea933021ca4c4f55810602147aa564fa3d24c3a496c93d12560b5c496564d805e4942b25c4e702ed592645796478c361942b22c9a3090a26629f2d3e50949590e5a28a61061a2cd25b6cb6d090a121c5b55641a146457410b8f6eac7f15242a8918cac7b47a40ab4fc9809601247e4563b806a4942079c63901e54f4e2dc808327a6025ab1cc7450e7a1c8ab1bc7672a3158d624c9282ac6712949555631829e055409184a4ac1f1d94b078340ac5f50ac229562dab1a163ca8c562b8b1e1822abbc7530ea255dab14c76906810ac633a82b0ac4f562c9acd3590c0958969de9268ac470e6480453a18ece4e82b10c65d0da9587e32e86d6ac3b0d541a983d8ac37586c187831b1549586e634830d15dd12d6372815f09ae12d2a63c7450e7a1c7ca638659259158661858c6eac2f585c187831b1551585e57a830d18dd57c63a595f0ac2b27045165613836a06f404691e8ac230c3c501560fa8f61abab06ca2d063a27e2007c00f06f1582e8f39430ac13013c10055fb863257eab03c7450e7a13bc39149c19382270c18a8a10a5ef4bdc2a24abd86220c4c55e560586320c4c62655e98eca57a25d1c0a7014a2e8a4e0c30f06362702b01d47b285d580624a8152956b134c55a55ff83a6144aafed34117ad57ee1898c4a8183030428855f98e8a573ca639306813b1d8c339848301394ffe24c93fe81e703cc22b44e389c61c72afbcf770732450aafac10d25c556f613495bd060d5616027958494030744ab349bd94020c6418d89bc9403274418b8a00abe70e1c03155f1882a556aaf7c37f00c557b601985b911dd57ae1cb881aabd31d6465055e7a28a45741cb913aabcb0c44620484190820eb2af1cab718920c5465055e1861e2a82aefc57507212a265448be118960c4455c55dd8ec61d9464e55db863a329aaecc4d51969575e2ba83888bf714cc2fd55d5850e4412ae9cca515720c5462555d1957a135464d55cf8cb24be2359d5ab0d652aae185831706322aaa85ac569216957366448c91090a31ca961d2c30aea0f62572c48115c931d6243848318e917ee29a85faab970c5c18c8af4ab930c5c1858aa895135724544830d17ad572618b830b154d468e18b831915e5464e8d183992325571e00b801901714afe02d838c88d319cc1b792bf08d12db65ba848116d957169ac958aab871264a04523b8e7a1d2c24a955b0a3a15d491d55b7a3d256dc01355c18906046c47855bf84d24b74adec1b5058d542609695090595552627a95491db923c626a815f11e156eea8b86aea81f0dbca078512ab7315b42d6540fa81e4e5aac8c1f31e9148eeac8923aab6f041c0a7472b85ce1caaadac53d0a8217eaad9c7450e7a1c7a2fac56d0b5517c62fa85f0ab6309c418355af89e2100aad6c47908ea04ac1c655ab86b20d5423a550986b218e42a2472b84da4e420b1c6eb02c612d2359d1eb08f51abe359872b0d5d48eea848389071a2194010923b031a044aad4c16b0325569e0e689c2899b139c26655a58c8a2da2ad1d2d9099d103e054811b081d19ee3228b0e881f0dbc33d840eab4342dc857559f8b2a0ebaacec55f0aba466aacdc5150da556663b18512ab2f009401080b8ab2b09a491f4b79825a0b2a428c76316f1103e428840ea0e3419483883972109564e13492dc8f371e6c3c25591802e0e32ac7c4cd099205bc96c558d8ece144aac5c7670a154afe0d2840e9eff4afc7bf5589a4224b12ac3c7150e22459aac2c56b06f5) (q (ReplayFast.packedGroup 6 0x393e6ae8e4f1d2d3b1e72f8333066a0cdc1988b81170a0b5457c4e8f882254d2743c031030a026a737c7ad115a482a727c333066a378c94394a51d0e3a747488db494d306440c28a6885330ccc19a829904e938b6363936a9b37048419a87551b3623b26e6c121066a1a34ac087551b370b2c173830123b936562f4840e8133121c3b1859505b207cc04c8d9511a20674abd4d8f8cba4e526a6c35d264e393a100c569055a08542cd889d0fa61fec100800d04c912c69e89482844b12c47478dcd07be0894b898d9b1a9908962588e8f1b9a0f7c2a683dd006a0d8c41388310f5a20ac920921109623a3c6e683dd006a0f7c2a68e2d1b1e3bfca3f949b044a520c18a85d69ca3079c04187809b9b12c47478e5126c6353401797132aa615641a58e2d1b1e3bfc0f380830aa2235441387812e1e05646e64e5189623a3c7288e2d1b1e020c77f8551256a16e4737882b1b9a490415385d70e223c0a762c8311d5b1f1c68c4e6fae1e09fc0c281010f821e9c04d4e5189623a3c0198d8e8963010425883df1bdf0f1c9d9478580824eca258c0411d8e363c2c083dd00625c3c77f8549008a0fec76285b7010a0d3c28084ff0a06554c2588ead012a0ec40f2838907161e1400a853d00421f543e78459295a5c4476b82ab1e061894728829f04f112c66c7858107ba00c472c83fb1d8a0d3c77f8e6f1dca0f146f784b11e063a4476b4e6fa55216041ee970f0a92011413f8e6f042e03f478180ff1c5a5c4428487bc9cdf525c3d08f030d4e0a947374d9b87260e5c6cd8eaca7f74fec46a55538a02140c024804b2aa5480e01f9202ae270e4c2808503074a0e641ef970d1d595c3e06a80d32e1d5c4630e861b2e1f3944a9b8ed6a4db5abc9369628ae1b15c41c441738c5a4ada0b7c17302dd5c2e0ea8150ae1321ec26e5707853e0c1ab81c1750df61154b81570582ea5c0e37f8306a42b0bdc90a52478d02125c9235701a8f61aaab7fc2f704a505be0b78026ab5b0bd40aa53958eda0bd436b444b88961a14ad646fb82ea4e5237bc6f70df61512b7ec03f24115bbe2a996eeadf713ec27b8cd4ade35b9c0c3884910fa1372a47c0332dce210c1b143c19b065bc46bd8d230a7a36241e0948eadf3004404956e187c65b8426d56f78eea5bd634086d2ade751d476d56e789f613dcb7356f19b06357c6bd94751b115bbe1b19349088713dc27c861b0885216e27b84f90c36136c42d844289b713dc27a84daaddb13dc27c861b2dda0d9226dc70f09b55bb69a48442add721bc41c43e389f613dc2db83e286e713ec27c8372add321bc24556e7810a0f92b72c18709b9111627b84f901aa1112b71c3e52dc3484c43c56df81d2009a97bc35306ce4bdab6ec04b06e95b6e3128264adb313bc39256d7897a115c229868528115b562db83e890d3012443456d389365a72081c0a902055b469b98533270d236e01c805500fd1f960f98099043a1f9446d56cf866a1a0c3aa56cd8ed257dab64c0612d91168e2d1859d0a895b2e34086d4a1b7436c871839f1ea1401e7fe9007072e4062b64c57d07195b1e344847aad8b4f0c13b56c3997a2f9c3228cbaad8318d43188754ad7f1a143aa863508f95af62b9820ead7718ac3148754ac07073c3b2960306815ae62ae866aa6a3073c9c04e6b81524d42734ce6b1cd2071ab5bc1f311b958963b581d32c490ace0e782b2ac57545cb1556b582420784341933f05de054c78480aaad67073c05387690bc24d32b58c2f50b614dd617788ec85674dd4063425984b20acab56c5a12d595abe3b39442ad5b169c93e56ab8eda1c723f8c5910ec2029493987f124e15a8e3b09443110e222446988b50d525a7e3998608ad3b1a0423d56978aa6223430e9322abef178c05293d8ab77155c9044111822206622d2c5a5169d56961c495d72acb15e43aa555bab4a2d9aa9ed4532d45506e9598192a29b57dc8a653b38abe4822995c48508d14a5e3bb84a10a3947560858105066e02cc0e3816727511c062c78b1483b710bc27681db2d3a389a272c58f2b7658aa0edc4ed03b65a7c954423fa7660b2a0edd1d50a321074b4b84ed03b613f42728701032604cc11f4701836a08fc0cc44e589da076c27281970e46100c0b386f107f108fe085969f066e08fc3a5932b0476071c0b5816703de14d4a0d423f866e1c0411f81c702d6059c94b84028e035a7c08592cf066e1d54995823b038e05ac38081eea657065c8edc1b704814756b4b833709da076c28e873b0e7a0664082810b23aa56acaad80b3241a059c9d480610481475621684ed2d2e107421381992a7a04340ed851d0eee1cec967819723b6475c995816725560be4085810d23aa080c9d451d585964754aac956500c554f60ed84ed2d2e147439e84270332042c8eb807f00aa09028ddd089203a472c8dd953d23215a5e2769697085a389c2178252ad53016c1c556a78bc658aab52c31306323112995c35506a656ac9958984ad2f10bcb4b569f821a0662b4bc42d2d3e094aa24c58f0bc65a5ca2456a398fa0c2c62c56a18bc608e43f8962aad3f13b4b4ec7b3028a0662b15c7612c55040e2f49411020608e245fc4fb065e17a445f823888d317843b0858f0c1222cc45c886308d15a6e090814e88d321542345367909e4d9a2d4c53d0b5159162c786b0a6574cacb228f7eaaaf) (ReplayFast.packedGroup 6 0x1b5a480c76d2c3d108e2138422916f0484177931c88470d541a983d90c26256c1aa835307b2184c21189af0ed657fc447882324d20b34534893b116e0b6c4b789650d064e448ec8d8f04d22a9a211c35506a60f642c0861312022654211824b048a26444be8a69262e24e44a880a90ed249cc458928524e2392c4b6499586aa0d4c1ec8613132a1da4b9d975194fe25f24cac9011212265419c890906aa0d4c1ec86130b0229a4129893927262644a8e82cd05b60b540aa896312da0a7499f499586aa0d4c1ec85812e7a25f44a885e3014a24e430488b1250a49c4932896c92030d541a983d90c261d9c48095ff12b725f453f8a6892031d9c1aa835307b2160444488b50c1217842f1888f1046184c215841b120225240e8973d2c5229a449882cd05b60b544ad89690d0647646c7891d06362652b04c56b2c1125563a1871e927b141449e897d0ee60e4c2a180230a720d4c29f801d06aa0d6403f85af1efe4f949a287430cd21c7a49ec97d2e7a094449e895312aa26de2f0962c927b1434441884f272e0dbc4db97510b26163c49e49b786aa0d644db89a9286225bc04c893aaea317a4a94574f814a5d360e880c4ae8b048cba2574b8b261822ba4c761269b029c2f0859126995d1e15f820e8c0f0744303434783be0bac1a349b5a82626d2ba2c35506b2125423b574385e21ecaba0c1ab24f15cfe29c801d03dd5cf6121897cae775cec4da8767136d5cee3b08763135d5ce61ec8436922f245ca188924a6af58740349356a74317849d055ab8d0256aab16c4872c595cde1aa83590246126423b529783c24a5ab9ac35706b21bcc27384c8a72717e4b9a485386de4e4c2408852ae6b0d541ab80b708315cce8b183a51ee15cc6aa989a6a2e70e7c8b9572f86a60d5c201572d8bc22632b94c35506ae029405397288e4f02dc393572b92d650c44cc5729931a1c9c4a757278c6a11429f8c2ef27e15c960ea9422ae470c6c0fe548783fa2aaca4355a983aa56a2b90cb4f16c6121c5b3571f890e3242b8ec75509864852b8dc48717f142960f990a4813319d404c571985d65602b8bc17101195c562438595108152ce04583f887030d541c094b32d3d54263469508ae272b7c64795d386363402636c76d0db52bceae98aa795e62a9c18d8c6c95e70c3457946cd89ce1b32b88c1272d3d5c3e3168456add31d2c39e86daadbf195432d8544aa9f553c8e340af866e02bc04581c6989f0c7462756db8ee6535a335c55d054e19aab5ac52b04cd5a7e3408478889f0d541c08127089d59162a9854d22d5582e30e8266889f11e42278544abdb00ccae0c54d0ad24fd2ad8c9db05ae275a5a2cb4505ae2c92a5dc2fd297608aaaccc0330106025c3d287ad242220c4114852106c54cde01a9336aaf71c44af6555382461a0424d8478aa33073426a851097870b645e15429ab1a221c41f9428a9e70744acc54e782421762100c61d050a080299ad33500092de63468b7898133024a3f54b583be5a6aa54c04b06a21e0c3c0843f28f1525e2ac9292a793104496353b388225b229baca7f04a54856b60845690735ba441c4ef18c2616c2775c55b0cd53b8600680fa9da312e422b4e698aba198a725c68326e93896b5a8dc584d24cfa6c3c673090a591254fc5d723fa4aba53fc77924291c86b05923e83fb29fc5558abd153d06560ca81fd255208ba0cacd871c960654a528dc4832b38947708d871c961d243a081b1037203dc0c48195250e3bc439094e69c4b07f4200822e9b0f08440df874903861d040d881b9066a1d3c1988d87054e0a8c7788e690dae0ab4775871f0e2230fc61082e11655361e6e281b10372361c0c881851c4a3bc410887490e820cd419b8eeb0e3e1c445338a9d03e629e2712c1b1037e0a940a94013810a004a0feceeb03fa3bc471292871c9538966c380331c4a07f47788c51030a4a746e241fd83fa38926f3c55904fe07ba0fecde703fa3b429cec035299d379e6c38de71c960bf495641fda73a392c30e80df03fa4ad46c341fd8b7215441a5821103ca209c90887d11b0e020ca4d81fd00661e029cec5b90aa20d6c1a5821103ca52946f38d5d1b8a3b440198083256a035430d88270f0248443e881fd29354e5628093c8a6d74f0c13e4d638c3603546b151dd84760832239c4730721032601b96de8187030c0cf80c89e071d8440e881f11a622d4b4f86b090eb06c40df8150896f144443a84b69dff1d8cae04ee58df256c276bc6f50cf13b1e2a683a5251d3a76299853d0cd53a5e9ac93429cbf0b849344e4f83e602942f188dd273a031a131c61d05fa098a3a8c7450ea21cf49d392769c831a0c36d4e158bc636d63b395192d5d19ee33d8b169aeb03cca1842218b22088268dc0df2db5301e2a8854d0aa6474a5e0c53b0a6a16aa534c53f0a7216aa310d40b2ac6560219ec683058d0c9e9f0819084630a045e0422f9c9e39045348d1b04220ccc1938335066236d472f82ad1aea52d474b8e15180e0a04a40833b067a08c411787eb0ffe098413180db01ae188c310925c9b6b393c72091f91b6a034c763827f054a3a7430e8e4f1c8252d474b8e1529e635d2763d1f91b6a393c7208333036206e4a5a81911aea0a1c0c28a7c94d33b1c53494a91c8129a676391f91b6a0ccc0d881b9066e52d45348d749d8f3b1c72794b51c81))))) (q (q (q (ReplayFast.packedGroup 6 0xd641ab890712e61bec4cd84f7126e268c2168427133e26b44c240dd934a0d5c2a185390cc60d4c38b80dd23021c448bf40dd8e2e13b44d189a506b20d5c48389730df6266c4ce84d32366220c427887326f6068c20586e50966037427b8759126e0f9c44c85e1133e179c2f2888711a623cc1a488850c8618fc3e887cd104e217c1ae81a5088d22164d189a50eb224dc27686a908520e5c4c24717933a4af449184ed134626941ac8357120e25cc37d899b09a646cc27b875911061b9449b83e7113217a44a7973d063225842f085e70bca221446088f30a8614e4331834906aa101c9a68717252a5cf40e989a30eb223cc1a486430c7e1f44413835d249a00bcb8a8932a69b0d4c1aa91790e2245da38bc6e50eb200d49a694ff0e2d4d36321863f2a814af61ac8357120e25cc37d899b09ee268c4d2875909da267426991b311061b9449b83e7257a22621f3c329065e0f9a95ec5e9129e0c6cb9e526baa3e01b28d9c7630a15264e3b794d6920f264c0ed8906932746cc4914907ae5e13444d189070eb21b9c19584ed126e267427a926a929346844c98948a52b043483b526ba3ee263493588bd0bd2253c187973ca4d7222c28551f789da4e4c210841f129e240c4cf96af0bc649aa483c907134946ce4838315134911a64cc898508d2267a774c515080524f620e899c920f5cd4483479b8f3601c2483c32b1346241c4cd84f70dd624f42168427126e26144cf8761135b17842c79216927b263420e8906926f268c1aa83592365241e4d184ed1dd224f44d68763049e241c0e88513111e208c49b9722a3731d2c23e49379cbe24da8d8ce5f126524f6774899d083e46b4214892309aa26344c2830d039a13b449e4ee9933e266c4ce973b1dd2240c210972d2e76268c1aa8359236246ce33986752e5546c619584ed2a92248c8d6c4ef2e5d3ba637584f70656268c27696af110646b43398ee8a35b13b4b57888309ee268c1aa8359133250c44b586751dd322642f085e31dd226328d0c5e10bd2254a7c6cf811f1a0e5c7d24a018b2a0b6450046af89da1ab435786752239460e2a68dfb0ace4a520d2c883109e221c431955706de06942054edd8bc654a248ec7631db9244e05380a5123a4e4c489517d8ec2512288ec9670b1e25ba85dc1d1257941962f4940e922f0d541ac86730cea245a6a6c303268206ac39c927893571ddc28e44ed89da5cba1b8c62506e1263e0ea81910a4b06d40a944ed89da11fc4c789ab0a4a26624d5c4831345263e276847f2b5626ac4c78998935714e400e81ef0d2226ac0868d4d124526ae23f95ab13562662808c1d5266126ae23f95ad05ea1a44276850507aa1b646a6865d202124961ea86d8920b164490b44ed933a419427684eb084e26944c284851356268a276c47f0a4a13b44828924a0f31d7c15949ab86365d424d4c09f2e51263e2408984930f1d9c2f088bd11165462482c42d084e261c4d484eb085e10744d58905131e1d6c0e480a70bc24f6449a5011924641e44d289a303aa404283cc483133941962768922a02329fc4be8319061e25844b9810d26613ba69c9894e9a9b268c53f897d061a0c6c18b8973134a258437a89b58eda197438f49938bc6264a292c35506b25332220c1bb0ea90f9eb9e894e809b0d641a9804d23060d5c8be8539003a07bc13f83e7053e4434312837121bd0f9e29c801d03de09fc1a9804d232201341a983592306186c1ab917d1a9a108c29c918f202259242db920b1d2222a483288af2526192c89d97590d42587a026c357009a108c1f391b30aca453c1ac91ad1a9a00cc01185390a7e00740f7929d04fe0a7c83c911d01aa061408087bd0ff6346c15582ad041e42ea1f3c357009a35341f392b523610f9e2a9804d06b20d5c8d68d4d0a7220c441687c7115e52e483c9293229e0a3cb23871123610dc606f82fd04ce47dc957404d9a9a0214019842306920d541ac804d0a4214942a985510a9a472c8d091b9238e4d8c14f91272eb60dc2026c04d2eaa16dc6a680850066108c0328539003a0d8c4778827106220ac90987ad24820f9c04b809b249e07bc3ad81c9014e031c8f688892d5e0c6c4be82f114fe1ecc49c934d136901366a6808500660d548d0975b06c65d7c413883108121eb404b809b039202ec9098eed1dd20d648dc835523423534042842300ca008c00e807f07aa471c2b380c721e21ebc0bd81e70b86522c3dc804d08815d7e6a6803306c6209c909949921e15d7642194daac931c448c750118aa6153c8c74ffdac9222a27efc169060535366a6842320320f54bae4d4d8a7200740f7827f06a60d541ac85811ffa153480390112ebe3fbc7ef97611a9a4072bb0c54d04fe4a749e38fba9fbf186c312901d053e3f7abafc35306aa1604803854d0a7200740f7827f25260a5c7dd93251fbd3ff61a98ffcaebb108c01185390a7e007472d807eaeb70e4c29c853f06aa46841cb91fb238d5d6629c83530a7e1a4435085af23195d5e03f8422aeab0e4c21180cf0846008c00e807eae4709344be5487ae46521aba9c42709e123c63ae88f086e3037c1af88272426215c3c083e706e251bab0fc3d523194c761ea85ac8847108c29c83530a7e0d5498e91fb1efd4c762118984954f4c5c7254a698eee4e624cac55111a925962a885d3248623524adc7430e72) (ReplayFast.packedGroup 6 0x29c159440f839e1da42074643814e190a3bdc1cf2c511c5e170859100991bf60de82408df71dec93c46c385e249e2357c5f3048119be17b82f10ccd190e3b282b28a7f164429f45438e861cecba083068a7f074c29cc5e1009913b635b86c30ea911a66658ac709ae330a1acc03506b110d63a5873d0da5109633f857e884700d406a8359aa4a0d8a1abc03b00fd0d5600e86f90dfa168a1a9c02f11dd0d2618a8be2849f07340e581c9144d092600e81bd016202d40ab80c902a507e60fc8319062e2b8a0fccbff06362a1206eca5d167e0c6c5b4404d8ed24da200ec1f90cde13b402680dd069213b402680dd0942093c0fc89910492258c29f85390cde007423480dd06a60d541ac955305ea269c1b791351cb6033c4798f68849f108400ec1f90cde13b402680dd06920d5c9c9801d0df61da40fc8469049e24244c881cf081f39d4b14424f89da093c02643578df60ce49f3801c85e7154c1b1425189421c5a127c4a101b9092613f973e83f3244c37d4023873e44d200ec2f308520bcc0fc840f049e221400e8903084a092421a8023122625b2011c25103e6008a128c91312a1008e489895108d203741ac89911cd61fcc40394412e6100764be801d04a223fa00ec97d2e7a008c29f820f01ba13b41a9801d06aa094447d807f11f2108c48381f30da23d0c7a483971e810bce0fc890b05e6092c4be42f3819e037427684230942244c4d741f98cde02ec1278023110a03742768539003a01fc21181f912ce25bc48382f301ba244c250896c83f3007401180bb00fe103c12788850a7e083c23481f90a863cfc0f9894706ae5cf22a1c01d01ba14e41ab82f392fa0bcc0f7435789da007401180bb00fe108c06e8543069312844c441f989da007401180bb00fe108c12780dd0a720d4c1aa83590c861b2c3688f93069207e47c481ef05463c7c7c88e911e610d2629c8353003a0d647be81ef05463c747c28e911e5d07e6127840f0046221429f820f072e3d240f281f91f560d647cd861b06ae3e542a983490b6e1f4441394af1e45190e127801d004602ec03f853f08d214e41a983551ece3da41cb91fb1ee5103e1278023110a007449d892b081e190c03f892f01ba1abc49c891312fa0bdc4834643885224ea207c2491252190c4978425126217a406e84ed06b2554c2078934849f221406e84ed06b20194211955309461284127893b125e24ac49a893910a6109412489311b2a24a2429c92f11ee214c460424f849e0374276806508461284251891113125d44489c46909da5892488c0691205093e12784ed00ca108c06e84a30046221429f820f0a720d4c1aa898b0b5a25bc48881f3048a254a488d5a1216e0e7c855490788d20d4c1aa8f671ed20e5c3098f7291fb3da41cb8f7291e711a41aa88d987320e948a44885933e03747258247262d1ab62508e2488d323f423480dd154e23ca234c6fb08d20ce447e8253084223f444284ed0d5a1bec0e9958d111222d43b4846911b22524ba548fd88d21ab41c984ed009a037425088fc910b11a4276804d01ba12843568393110a392c98b88fda726091421b48f5861209f2479c4690df624ec16a896e91b31bec06e93171c9622143b581d306b2554c35684ed125224d4832893088d3037427683592aa61bec356824f048e4c5c725888503a61dacaff888923da11a4494893520ca230620f893088d31bec35682d511f611a49c0488589da013406e84a10df624e416a896c8d5f03742768023003a10d4357471789d629a237dd75101b9150e47f81cf09da1dac28985431112260c8f693931102251a357c07f0942108a356c9850cdf13b406e84a30099190e06e84ed00fa128c21145e78eda58820d6c1ad24f1150e053939e89670e9487444699286029405488fb084225a21f3c683059106963ae850e81bb069421580dd235a0374b9a83e708d2268c276899b124624744ce43e781ba5cd423489a3111e208c25983e71336240c491899d13523bfc4b58347236225f2259c1a52e6e26620d2c1a5096611a44ce44b3884226344d1876301ba12cc37a846909da0d4c1aa83590862092c122804d12fa468425293e52af250c4337873b11b21c7c31e86af0d520b5c88e44b3920e25ca0d2c1a5235a03720d2c1a511ea11a4493891b134613b4a79888923da221c46981d112260d541ac84b327ca500421144b38e76037448389190dea268c23489270ec6245c276871f0c7a1aa42ca8910834b11a42768023003a06942529756834b11a406e89a309da150c29c835506ae0d64a18812308fa19bc39d874b0e8612cc26885e72e7610dc9c98419034a027c0db81af0e3e0c1c31e866927b64e3c9a2814f12fa01940e58643223a0b5c29682b31211190e234973b134613b4354960f11b20b5c445896d2b1625ba2f3c4b306aa0d64091847d0e8619bca18841f09a211a406e89a309da09344be92f90c7a179c46c888b0f6a46cc4c889891212029c9a889388bcf268c4be876509da1ab4170892c89670d541ac812308fa1d0c39d872301b906962348907134613b44ba897112ee23f40d2894488d35d14234841d131911a64d184ed085a109c23441a58b1e385206ec90713460d5c1ac893712e6269437d8759133613dc37283e701ba26348fb893c81bb26941ac8357120e25cc37d899b0dca268c3ac80dd07ce)) (q (ReplayFast.packedGroup 6 0x34ac06a8ec523a934ae1a58d491a56543ca9b8e3103d2356c80491831a8138ee6ed84ff0a06345c69780190a820fe23a3cdaf07ba0f7c95e88f9036606ec71f8747054a543c07e8d850322238610b818514a11d1e6d783df07ba140427f874701a2544c2298e3a8e8f002441887c7006a23e438682250e8e1cfc27e84ff11c138fe1d2854d11f24f1a470c10102f2238271dc03511f238ec00488310f8e1eb40c2810100223a1a71dcd5b1a9252e48f291d491374af444d4daf9b5e0a9495e8dda9c1f0f442d84ddb836606ec0c8870d044a1d1c39f84fd09fe23826d7c559257a1c3411287470e7e13f40d981bb09fe07bc00b801b03220c246d786c911c136be6d78db3a70a091c9804daf836606ec0c8870d044a1d1c39f84fd09fe23840e0874d2a760b2c17c824d0b5636ae29e86689a6b0d2c1a68e809a57140427f8d352a1635224cfc393074248ea47ccf951a5623e4a8795371cb923e66958db31f2a09fc4cf8e5d1c9215942ae8d3511f20f7c07e8dab2552390a6d5c2171e8236cc95e8f951b5e00b41d2949f001123e66d992bd1f2a36bc01680d506a209fc95481ef1c86005c9698d6f1c8e061402588f91c1d267e6958db3257a09fc3a381bb0612267c9b18559255207bc973801700364b4ca9d8eb91bc23b7c6d08e3b1ab63a841a6804b01aa061447cce510f4a23e24cfc74703760c24695827f1b564aa41ee8031030a376c1ef899f1dbe38ec6ad8ea106a203540f380831e824d940044ddb9b6609fc2b292a91c763a8477d8f129b571d1c0dd83091a5636844cfc27f0aba267a695cd2b05260f72695c29304fe15646d981ef002e4b4c9b192bd25524b9c6958db91b7a154c1cc8363105649046ed85530e2252dc6d54db3a62e09fc71f8e7b052636cc93a83dc9c7f4c5c7ca8e3f0c5e09fc3a681c1263a03f40f882c9266e09da98ec1c103664c748748152a66f1d1c0dd8308a63b4c5c7ca8e3f0e8e06ec1848f089f2b4c5c1448287263a3e5494e8db2a63b378498e8e589f2b0f743648f9507ba07040d994970aca0542992c01703dd4c86386840104494c76a4b8e7aa62f0a0413f93170ab207bc00d931d0e8e06ec184953b253a0a346d7531d851e4c5c13f9275051a378298bc28d07b912be3a681c105921d1c0dd862f095d4c1e01b81129a370a2c99244a9a426215c25447c99cc207043a682c71c864d3c3e48d1aa5cf4b9c01a802f1a554b9e6dc802d1a794b4e28085030ae20e42964c5730b594af6a4b8e58a5330114a725295830e4cda93ed53f07f149b629d9386a47719c428085031d163a041d395071a79489601a9334a3ff117491b4cc1890e120c66051f78ca214ac90551eb85165a5a8f4c58f0b262992172c2e5159947562a694e8a3634e7491851ad85c2529a8d0c61309fa140c1ea9550a23b2b747a1cad909062b82386cf430e19265e43480088e1b265ca95899709fa13fc386950315b91c3627e84ff0e1943a60e081b30d8e4c2c1eb814ea16f13f4280967d090e41962428ce8a013185c30d861d25ce39227cdc6c71f2b0f449854f898906340a4cbc4d1132d2416339876112093d266d983dd0da237227a1c4d12a5d3d06024804b0129197e5bb864516e9150e30d861d1d1254dc72142e5abc22ab20d6c2e50a8656f416387390359195e32f86570a893c8e30e854f0e2216e432888c314d348443fd94ba8f1f154c387878f06c9049e534812708ed229e2aa86c9114d3c7e3b386089dff02945354e75a96e47fca454e5b872a4022712c96102a1373602f92248b4f169c2d085449b0f25b40c94abd83aa4bcc0c84ab3816a009a11fc203047d2a9e0ea81b503212a7e0af81cd096d29ae0e892d294d311d4a05868504f10006000800d01fd28062b9857100c6009a4d7c1bb1b9926b6379871e935329ac5478aaf1b2a2aca390c7212d9256024d3c74b0e7a1b524d2d55d2c11268e2b9931c933f517ca9d499d805a01c24cdc5752ac9007600e96de93330074a6340c9803a032237bc01d0ded05be00e816e864f00741934991803a4f824c6c01d2d59262e00e968e931300748ea459f803a167a2d1c01d0b45261600e963c80eb007403a4983803a593a4bec01d2c2525de00e95f892eb0074adb45f1803a17c203cc01d00f125ce00e943c92e300749d4496f803a4b224b6c01d27e525ae00e932092d300749834967803a4a620cdc01d0335258e00e927c824b00740924961803a47a24a9c01d23d5009e00e80268a8b00742a249518c6a12ec22c48e98e1e1752472c8e90e1e1ea43d688af115a194429588e4929f0efc2d649498b223c0a4a3c4d92a3511060dc84408a7f0b8429f49458cea28024a1c339290d098e14482628ea31d4c3a8493d8ec2361a225c53d089524ee0e9926c9273073cb664259822e096249bc0a726a124ae0f0892a926b12046ca49338ed657fa239c57908e5133637984cc9263154ca57492f85d652d2496c76b2d0d0a6607382988167007405940c183a20302495d5f1247524a62409064924f079ca554923865a505a48ec30b1579246e05a95ee923315442e74917a50a2372489c6c90cd124463b893b69217073494f490989aa2322483c81f0681240e09082ca91ff170c54f48fb885e10b412948f98066520a47bc1d927bd23ce2c886089183048cb6948858ece17849a593ea90a7) (q (ReplayFast.packedGroup 6 0x2c9c170957093ff07840919600934302cc120499f88224c6202ec05d00b2025a4cdc28b29e1223644691e505e52626340849b0dad261e05385e127b125b60ec933092cf1a0424b86da8c530ef41e9847a8b53198c2d486290c56117a2d4c5a90cc523e65948b0517fa0b5c58440018002373246fc001133523160008d8689db0004276485f80025b12057c001015d1e36000971c8eab000490a474d80025c9235dc0010d751d1e00094e08e7f00049b5470d8002366a36ec0012c5d19c600096be8c9f00047774619800226222a1c0012d81140e00096ba8a030004ad244ff80024d7a27ec0012d9d13ce0009418895f0004919448f80024e9a22fc0012545114e00086dc889300049e1443b8002508a1efc00128550f76000896c86df00049e242658002499a112c00111bd071e00092e4838b00044b341c18002489a0ddc00124c506ce000922281c7000407140fd80021d5204bc001038d025600096c12a8d01160008dcd0719001e3bb84932de9000602280010a0614043a380070726541c1b788f90e7e1d341ee83df006a0e5c985814d0daa543c75380d5299e4752022c00707261d1c27e85030c265542000c001000e0e4c1b7835b0a0614043a395071d5219c48d083de800f00041b7874711f2011404b83d507be153404a8ed3278e001c6c540958002025ca8880951b91025e02283d30e8d01160008045012e13f428084a5036607049da8d8b000e11243a3409780021d1c07e80970282372207ec14d0e8d025e1b7803500021d1c0a6809701fa3bd41798831105a1f1c45781bb012a3b4a0ddc36f006a23e4386822509fa13fc9178ecb2c8d03f604b836f11f2543c9e38ed2812f0dbc3a385530aca3bd204ac36f2a1e54dc77a889b1c990116000874711f206cc0dd8045059a05340a082f51e92362c0c2819115010116348836f0e8e23e439f874d008a1b5c0a18097012a4f1c2a885531e2502561b788f91bc2186c04a40978e8e1d3439f80450dae050c36a86910a061404a83800106de0d2c47c81c109fe025ca9b845308a20b1c06880250c2e15049a783f9038a37847a48dbd18ca369c6e081e9055a013c6b08e05006603f20e2c5030a021d1ca83836f069623e401a963b1d7239ec72e8e0b1d9e07a4156804f1b42099407ec0850f19025e1b788f90e1a089427e84ff1dbe370c2a99329006a1c0c0e29334808b1a441b788f92a1e025c1ef80fd008a15341ee8035278e399c10a93f6812f23e43638096812b35840199250800300041b78095072a1d1c1ea843a8893184ca13443b88fe23e427e85012cfa025e2578be680030f7c04a800108be11741b783950e8e0f746fd8831105a20a43e388af0f0e025c21d950f01fa1594a6a8e6688770dbc1ee803507be11fc47c873f0e9a1b4c21d8edf2a6e397406980fe88770dbc01a854d11f213f427984ff0a061a7cb1d92990c32185c21d8d1f19b633ec67a8987266910ee1b7803511f2140427f845901a2346204bcd852a1e54dc6d094951add025604a8d7d08921d1a04ac0970e8e11241ef809506de0e842a6803306c620a43c394d51cc620b4457800708fe1d1c47c873f0e9a15943698eb90d3e52545fe82971c8d025e1b787470e1a089428195351afa0ff47528eb5010a4ad41b7855100661d1c1ea850309fa20c441587ad2482025c92780bb1c450006000843a820707cc081443b8a02140c66940018a860dbc1ca84fd0a0259f41b7839506da11fc1ad874711f20f541ef80450a9a0d744138831105a1e0c3e3886f246e0de4247843b00023b0434f955f1bc1150e1b7839508fe1d1c47c84fd0a0212bc5f48c0100fa27fc3278429180512be3868225038213f40d9874d09fe363c17a84f1021a054a1b7d3210e8e033c1b78e8b0e8e0f4ca938e811a6a12bc75085430e1a089427e8503086e236c1fe85fd1be63a1474d81e50ad6153c2db87d1114a493a3e4c53d0a6e16b2327c74700ca1c343e4436f895e11fc75085430e8e019447c870d0e7e13f4280874d0a060dbc1ef86d30a961a7c4cf864f19f6336cb3e88c500fa1e1c8f092990f93029c535436f895e1d1c47c85010a0654d474083d50f92268442f836f05ea2fd21b7c4fd0a0612041b78cd690bf13f428090b710bd2686257847f1d421cfc27e85010e9a398436b86a310bf33ec400c48119d91f2623f873f09fa14043a68ad10dae59f2257d3211af2543c9908e890e8e23e428184af1d1634ac6dc80072a6a155474089a127b605043e48e431002217c6fb49a1a6423a2ca878e890a061d1ca9a8e8108ba23e42808bf50e1a089427e84ff0cba2682695c4af01ee37a43a344afa64234ac7cd8007006212ba695c0831c3112bea8793211d1203543a395271d023e6c07e804f029a39841ef821503ca07c41a887910fb2582415684af1c85099e31282669a4b2fe42418bf49a3714dc2d54c658a0213fc6324ad191f213f42808be705ea59f244dc5531a351d1e3a38d2524ea39623a3c747038206cc0a7889b0e1a2b441124d258e8e4bc244dc89b07be1d1c692929d21d134963a381c10366055a470c2e12c2d226e0d981c10e8e160472c814e895f0a7c2574747a57a376c3a38daf07ba0f7c95e88f9036606ec152870501fa06446bc88e11a791d1e44d8daf07ba0f7c95e87471aaa34946958e3b1a8934ae01a88f90b6e) (ReplayFast.packedGroup 6 0x1c449e9542b8e861ce436945f18e961d1431d85f09a3714f468d5423934e17dc32b541bad0a5894556541986363102a0bcaa315c60c3c55851e9944214b451d519d836206428c5d1c123160e5c8ce4a63a3d22bc42ca8a629693164c2c78b48a57b0724ba44a9f89aa2a7a915c2891e4509260d782488c33075430c521d8af24872777c1bf1ddd223601a888c9df700cc77d4165807a0592138c6f904e13cd63b08f349beb07349154c018c5e37d2453c12118010a6e14d88a688e718dc95e405f80be11ca0e3c1f1038d500e27c940287030e04b4e53fb805e4fea3f2c2d90fc9503e3b1971492cb16e44b2452f8a5e52a29aec76126b9500607896d6a7ef0754a0d510da2be458487f8f2321a5437e86f9191231e3c8c88653f3aa02542a8d6d1ad18320b646484aef85ce23b2483c7e1120d2a1e57793f306320c6c54353f5abb62aea9f9cbdf063a2ada577caef19420c5c60253e799260c7455853e18c72560c8f353df873a44d28a3d13d228e0e647b853c596ce59a459f53c381de025a138c27126814ede5b08b59164224d457f5065a0ca33ea64bca5916ae0c6c59d4c478eea1b52547cabb05b22a3a5c2cc43192e26a418a875d039a2e144948c46a76b041c0a953a9824650243a786709d634ed49d44b37965a2c6416b8b36954b2a947588bdf06223122758ceb1062e2f52552cab71d622a929dad61b06360c3459c53a994ce5a2c52b53a786320c5c577539d8eb219143554c4f96262ddc18e8a60979f5c7c639434986922f3a48ec91d189d4e6e172831b272b0c3462c539392d23e529c0c9ad02ed305659d8b9103e630529bdc98b25f1307e5508313159922fe05488be972f2e5c0f98c1e96832d0459e8b1b126a2bea9b5c5052cfa20062438800a6d32a045ed831b17dd4d961ef8754a6bf2a4418d8c14a6a32304091849b2a6a055a9a7d733227939ee73d80fca69b1dbc39141bb837609f29a5c05d041922fe37388bea693072c1a053378a064fb299ac2db05c22ff2994c6f301f94c8e0878107004d4c862f585ed0cae269a98ec1f10416071e10881c6a6174b1c985531791be3b02985d563288e0e22978d0a1042e3d9a973cb5716a2136452c52e5832e066401b8990a5a750fc52e52cd836a023409252bd860203bc13e52a5861205b46ad9340a54702a445f529989b22b0264bcc7d190e308464b8935173149de92f84f0a4cf1b540a68e1ca4c709a474d5249861a298291dc5030cc519c633896c70a8948ce344857ea45f2c7c16b8b3c958b0ccc04b48f9965223e200ec01d0e3d29965328a5305ae295a234c469158a5764566522780be048c1c852238a6614f433148d191a21aaa90ac961004e038c0a951a1967658945a8518396162cec1678b1ca1b71dd4369874f21b52c465888b0515ee2c4c49a8b0ca1d3376cb658500a1b71dd436996f721b5131e09083350d1a50c433880fd01e2131a86dc7430a012f0e5bc96c92815131e0da847d098e115a47cc8f917fa0b845e150b796562d2c16b8b7aa15b018c4c8506197fa5c6c5f350098d0e0b1a7fec68727210f5e0de81af19ea0f5c0a94feb8d0e0b2a7cdc47101f93e562e485449f2306c40df814e889f51a4227944c9ea7123c93b4f49966a1b9c5bb4f418ec21ac279ac7630eb23442798c74b0e7a1b5a740c5712d8d06ee19980fd03763a0277ac7431de93c4e8a08f750732452a55ac4d915693bd62e486869ddf03ac6ad49678ef2259a76fc54325b13b4e0a5814503253b3e63e8bdb0c8a31ea765d0190d424072762c50325493b06000838e9d73009405c4d739ae62d9a75ac05d04113aa60eb81929d4f49648c34ea5835e300c90c4e859d0a59541d296229d431a0c17485e69d370b9c9c84e8b838e083a744c1cd03922792742cff920020e7c78e42bf857e03f2093d259024d3a0637c85449cf74e5434485449ccf464489d910d231a08048564e639cb63fe41cd90009cb70e8472d4e61948227f41898a149cbb00744d34e59a69251ba726d4372a9d3926848906b074a3cda723cfef0d3e3fca721ccfb1a0613645704e3f91be0e3271dce3b20d23cd41cc90729c7738ec1d283971e6138ee797839f20c11a1e34586870a89171e2e380fc8d731ae436280fc9c6311248f14e29835e06f4601814e9c473c6c7f483991fd5386699181009c1755f4aaa8f85072e3e42259d0db1c1612cc7a94e0b872e0e647ab4e05996e57645604df9826604fc04b4df7acb63fca100c6a10a9608026f9c9b50e86179a2cfc76f0b3e1c7a6f4c57b2e8d37863b6871e9bb71d0c39c86d484df09bc0134dcd83aa48326e4c5030a89370e2a693f49b83051c09a80969b7b04dc0a480969b73264404b4dafa59a528a07ac1b7037a03d21fac3f50119369e4b092489b43022c04b4d9b82de132a6c5c08d004d361e06a8e2908ba37e43de481384fe09e23d4c8130f5136164a984769afb5bac2444d7990de12226b7c74f0e821b5a6b0c08b011212ba6adc44904f135564768e4b0ade16ba6a4c60d2b7135162e383f89a83131c2204d3dacf60d02474c54f0e1e3ff44744d358de605da695c7bd0201347e0b783f301192b1626c84d3158905c60b88d1982da009a67ac1af2735334e19a8121012d31963b181d100d25c52601c107021e02ca600c2e72be906b613481ac964f1dc4275851c95a3)))) (q (q (ReplayFast.packedGroup 6 0x62c9b488e303da31f491d957c9b873f346e153eb8d461a9c8134dc39bee370a953d0b714ca557cb2c93eb23de37d2856d0ad032d2a7ea0f92a70a891bae3758a9eaa431d8ca9096138ec61aa2b07c9630e3d01160008097008a02c4013560d885a1292b00c96100c557fe1849341053a4bcaaf9c68711d938b62b88e2c9403530c18181b7140155fe0868abcaa87550c2ea552592c24b8a1b7c36f2a493e76ac084a491fb1a04abf48d9871e3b0400f81768047008c46c88fc8f1b5b0c7ce446d88da1e32856d1d721593e8e7d18f6f2be644ea8fed1fd249539762f584528bdb140cb5c45eb8bd617b472e55f99bb64be291cd2391f9957c6ac3916d0e264592abed57d0e2256c24edc9e913b60c3c4ec467d8cfe19f27a6cfad042a3d32095c12b2be157d66ab87111aa106960e881a4923324641b255f387324512af8c0b52be557be4de960d138557b6a1a9368abcf276c4dc831b13d1370e6e18ff2804744fc0118f66abc3187487e5239ab62551ca9380330b7248e2aecd0d7074a3d3a966d24b2133490c1b14fc5837a4b3279dcf3b0432084c84c4dc39e363fa40178fc50ad2370aadec4490a060aa26e1cff31b863fa2ad5cb772c4a2d2aabed16b2152085c7bb504385120a4c82155518e8615fa975cb3f0a5a2d8a7ced16d21b2450c4b28f769233490c48c48e989ae3422137d2eb04de4d02219d5510866184c123824d2a1e558cabe95ab1f3a3dfc6148b5502aa041c39592d911d22d3aac9d5932d1123a6090815703c21cac13f815523b2184c2fe81ed053a4a744b48ffd272214ec77a957907fa0fc44748469043247027ced5ab0c2610cc123957d049a55440f8821125564b5cade8f9cab5710cc12395630c2617f48a495ab0c2610cc1239563229255f4a87955103e2084495592d72cfa56f60f08cd31d6955f63ba96e9257213f498e55518866184c1ec954f848e558a7a2d57d22ba3dbc1d2913a8867184c21986d9253a0552219c24d0c2617f47a284332a9e4aac96b81e119a646b68d693c4aa9f553cabe9551169d3d1612695bd0c2657642148f4502aa107caf093052aaa3dfc14e8b54abc309349e255db8a1a47bc9f555d9849a091c2148f9ca7d75d349f580a515f956f630985fd2a9e55442149720aaa35544abe95b7aa8e549ca9b835d1056490492595b19eea429c10b9168aafb55f489f83a71ecd55f61d083a31ee555e64b192f8a9cf539c0ab555d91c25852a88d1ad2e414f7eabe8b4e9f4754449ef8f6696ab557459d8b0b05ba2d527ced721235a18849b595cd05c233ea7ccc15523b255e2474cfa11f323e744748fa2ab5744ec7b7915f12ca434aad2c22f1c2239cc4b28d38989b585c626554180425502aaad6c92aa9182e075827882e7048c73d860b0e9605ccb4055a1807e13ca167cb21167e0b3c5874f79874e3de2acdd22707b11bee0ef86faab17048ca0596c7041d55f65b1848116c119f63a1867d272555e608688f8aae31cf493c4b1d96aa2c74ab2c2d316154b5e0d792d6aabf56c44f3555da66a31ec16f8bda87eb009c1fa85449a4b34945fe5557891e1512aaad58107124b1c2bc82c880bf0b1402f82c2aaa359047a2d5552aa23d12aa4c5f92a91555610a82131f3d554610c82132181553e7b7915d22760e947b790a322ba3fbc89d82172bd9552605b8240aa4b4ee42a24fcdaa4a3c5e78b821904263f32aa3d2f1227d550600f817700b954fe34382c4aa7b00bc03655378a9a15448b45535805e00d4796552f830a4892a95c5550b55549e86b8f4f042e425aa92cff31e36085c7e2551f81d609f26bcc3c7007e56ea480c9010eda19744aa4653905a1a7c6bc464d8ca6148c32647bf8f7e0012723ce471fed176691687e908ea11dc2bd85d8aa271a04a7e551187460e547b4550f8c420824ab1820b02565b1aa85cf710e1e3dd2a81c5710b5903be0778308a73703ac13d4c6f86220c746374c15a7363052a72ceb115e653942c88c4ca9ff2b74646830d18b5419eb1483412bba343a5eacbd5061e3012626d067189a0c5465353e783f24f9c5ee5435a9fe31f418e8aac9943328465b512381a6035489154178cba50ac4da4c7998f6164463c52d5a86a2dd2703ce07282e4b5464954ff86320c5c56654f3994a134c64c54f1996e238c6394ca18a5a31ca624cc4906263282a29d4532a7a2fbaa74cc73197a0c6c56054e59d622bcc2c896169c0f381ca0b546f99fe336ca378a3ea9c32d8c6178bad0206335aa6bd717004d535629992e8a99f178c2f08a6c9f6f1f9c7ff81891f6d419eb0b8aba8fcf062c0c290668b771f9c2dd54c7ae0a13c2a5ac16f099d52ae3a787410da552a659f962516c5529e3a58ef4a78709ecada864e81d703ac9e1549f8bda15fa720c7771c812d263a787410da92d1e5a48b46a2934524af3548796125894589536597d658945ed4d458e321bcc6a284029a8335049b24ac581de03ac56282768e032ff43808b0b0b222fb2380c5950e0151be3b48852a8d31db436a545f807249bc9b9855d0db14ca63b993288b8f56d428145c58b8a171aa26cbf90a5a2f72338c5b91b5d075e0eb93308c17182c3385149a89a44fc1ca9148a89b0e6c1d09134969316545a48ca2968f2d245a350838eee566a80bd017030a420aa24c68312e51a2e3459386a87f14ec29a85aca87b) (q (ReplayFast.packedGroup 6 0x4fce5ee8c4506222ac29e2c68712054e5e25182f8a2a32ab4af28bda98b318d40fe4441882e0f62165c2b905760b2c2208096983f513c60f831d06223162172c2e522a2506417d831505c9250e2f085e31886533c18d8ba6923b572c9fa434999a20c7456541fd869207f44a1891c8aef558c104857700b210621a4c943069207f29cac5db2a89280618181b514014da679a875d0ece3452559c0b115652a861858aa082db4c34968816d18014d3e9f991e6a62f03ac39f52eb8e7a15fa481c90305f120069f2847510023dfa57ec5e30bc22bf20cac22f032a0e8c1d08d4ea5a745e40a852a7828a537a8bcc18f031a025a7cdcb791cee48b261fd2ed09763e6c8bc4a9b953630fc18a8c1082072e4c60c810318fd462651089c7061a2852845ca2114820c6c4e34d8ba312460488a837121cd0dfe1bf84170822362a180c63728410b2e04b83012735049609282caa03f422c28ec185203d12769a083030e7206ac28e4493893a124c1c55239aa92094a919c9a104a545e62a192dea2a34e5463e4c6997fe134c5fb4c61ad4a324c1858c6097ab2f54624cc4906320c2c63448bb917658a2857d2d316c532d62698cb4a133554c91682f89cf71cec73d506597ba238c5fc4bd597aa2f7a31ad50101e64d0418186352b053e76138830312de476a7ccc6f510bd39ee3a1874b1cf53e4e0cb816712e13e268f18279023a054273bce7701e53d1e1e895729ddf19b477781509deb2004b3e4e77aa02479a6fbc0f12cdd2e3e5b48315166522ee45d860496732e3c59c81f318251d3e3a1874b0e9e39ea562cac504f1200640090649beb16445fd4dc3aa921fa43934b3d967a33f269acae115be2a5453789c70fe22972626ccef1f1233f25e6cc3917723af49384b3d8626316a2f6ca19061a273a2f5c26924c61d0c9a04433a132174a157c20b038e1bd4157433b8a6614ec29e95591ff90abe0f882110416082475a81c7003e008469a4225855e184c19d95f91b86184c157843309460cec2f5865b0d6e126c2768225038a1bcc38c85ed08492a3e5838a51061a2c2219dc60f067517b620f84032a660e2a19dc613055e10cc251824d189a2cf419d85ed28a62f345478e0b16861c441478b16979b0abc725833b0c262cf4626824d0866128ca298f4b151e2d0c388828f179a0b545f14a8f8eea2d2454745ed855e1dd459e85ed1b874a747c84c4d8c260abc62685eb1326114c35b8432989b183c1998b3d0c260abc3ba8e4b189a376c9524c4d855e1dd419985ed167b0abc309824d1be62cf4abf80dc96873e4cb299179073e466259ec6132afe0934157833b0bfa3d2c6f98fcd1e762cf46ed95ff1c0d2cf685782a7053e020c92588a5115648443d594811d0e40ac10a904e8963085410c8f4686771bec30982af0eea17f4219847f0936128c25084b1253a04fc5a48ddb2bf22cf48d080232ade43a498b80dd031a561c19d4b3d855e184c3ba84b1253a2d2421984a30bfa56dc0118a8f883e43a2258c613055e183c2198f91096237ccafc865b03de13b400c841f1a8912c630986fb0bfa48e455e80dc855f0abc126957f096223e47cc9581151d12c659e82af253a5b64157957f167a056429a84330266042c0ea84b1032e475c0b3816b13221e369a3806289630abc59e818d0bfa184c0bc929d09620abcabf8613167a0564299929d086604cc23f810b020a09340ea85fd085a10a4a43878d2ab6008c73b804489633f34aa395b12afa56dc01985d50962576233dd55b0cf62ff259ecabd055d2a3e214960c94cb0414085818d016637e219dc4051bee008cab784110baa22944559213105e536c7b59151001244da157c613055e2a3c19d824d083e29949ea88ed235929963b787030bfa37dcab7934f0baa22ac3d587230e4a35140c5929d01023a1c04d953520a90cee5478433072614547ce833a92ef4a744d6446f91e2299219dc2af0c2610cc547824d0a2a0e4c25283fd167a23e4ae78977067648cc0f6896327250cee30982af049a2a3c21985150726129459e88f9086225dc20f84d108fe091c381836d08de114c19d93c5086217f47a588f118363cec2ea824f114a14349088883293651fc427830d272e305c16c8c8486773f34b21955f0676576a59ec5fd08661454268847f049a48e4975433b849e0cec0e889c2951f1bec547842d085210cc7ce8c28951f2a3c37d843308fe10b421491a0951f184c1578fcd2a8e00cc38185fd2b6254dc1b1882b24821752478ca8f05c20b5454d42af849a3bd46e18c4d083e091c2168393086611fc2188eb12bce54047ce965914ca42dc6fa831b11062bec59e8b1b16864a1419780a51cd60abc4784c4d8c2609341238ef51b864a9c216843308fe10c42fe8f4b1e7616e420f90af2496229490892c505f63134af1955d11c257a40349569188542be2a885491f06084c85752a78c2610b41c9843308fe3c5c7428431083e55549534dc38c263bd4216824d0bfa370cab793691d625404ad783fd269e062c38a8a66a6d3008c1b695472a4e00cc2a885b92496229445592110f564b14a51948305f601a40bf8c4d281e578a77ac42d0c2609342fe93690c1e10a464b8c2916aa3d2c98288ed03da0a741348ef51e760b941fe8fb712ca3cca9b4c613086611fc12685fd1b86569430a860f0852325ca0d94352d0a) (ReplayFast.packedGroup 6 0x12944db95551aea334ca1881751bee12f420149b7848a092c47d80cf0c160774b1884310f0a10840668c05054e46b421885b108fe02ec4db8ca3227e3fcc8b5916921ae00cc603943c980b16c423f88f9136e328c01e8e7109e51eeeb128c048c171e140a680cd048a1eec17b82f50d960bbc36786d10942126c09c8145059a11fc0ee80bb08424c9430580970e921c7cb0b8c148c17077421880bb0372182c9f38703261a4fdcb10532587164cb41c447bb8f764616122824b054a345c697855d1b56005c2a0862f041a4f12732c0852da9298e5a38ca31cc926be5318a591596164456447bb84961eec06687470e820ccc3a4871f1c0d1eee3c28145059a11fc21884210496091447d84a526b60a5c9f082f90f7650c48c2877f135e4a442fd9324a30b10c42d880bb0e4a13441fe95ff230a5132affc701194657fc8d055e18b72490a9adc785028a10c42d880bb229b169487b4e2391c64d6a324d14d1c463c4c2a785d7115622a441788af0a9e192495a95e0ac1b0a3c1409114a30b58548c2960ca7ef38ec74280312c1d16962d2965127ed35d66ba923e936f2d8c5a78b5916ce29745b281cd136d591e2e38d2eac832d845b38b6526562d62b1ecc73196e32ec65c853f19512e3e5c78a5cac770184013562faa025b6c278474f8e9e1c92ac7c55b2df90806889919b232e42c41009140a18b560472584a4896312c47d28213218924d66778cdd176624d461a53b7a76e2d8a47ac8f5055136ae2998daaa9db0a3471d53f98de6563a9c0d6db27011d3e986964a857f08f415f447d8e9e11f2305c0eb0c1544bea7680faa1ef4fe489790f6a7934f244be562385d623b439d9278abb7301caed91990a9e465aaedc5490a96466a7abd5db07420e8c7ab8fab1f5a48ac7b055dba1c60e9caed8f86ac434d9455296252bc9587eb0f906aabcb5794556521fa43e32fa0b6c16d25621992b0fc2932335490e2a785d7248648c28a3cf13229a1c3c8a3555d82aa49d40ac85332ab9182e30595b51ab5331e5a88cc71991305610883331829586e030857d085610841c654b3886210ac2108403287e52caaebd37f04825524aeb53f9a1c643dc01992b527f2586a44dce8520023efc813889b1fc5586ea518003030a40f2897cfd3204e48ac7f150f7a1ee409484891d3225e00c4b3b4b41968246828c2d185256a00cc41887ad29c6000c0c2907aa30b41a48c28e912331585e33882fb03f95856848829323a558367df8293204d09ee2598e0b0ce2583417d82fd0aa2152413d91108ce33a1471d80310ce1583e7058b430a9e5832338c4b31d0a19c4705560d9c163a149e984b2a4fb2d0c3888e0a81e303c404584c524f95806a538e9aa4db4c1493690088f431a9c3d04d058a963412651cca32c4a31e2affcb47062e298aae8c58f1e0532566418b95183a365464a4b4196ba58945a04b5d96022dac5928d9516b932fe138854498f32d1c63c4ca3998e32fc6514cc78b2a16446634b1196222c2a96ad0ef239248ac89248e58a9e2392732d62525a918de31b8f889a0b1a7c3244cc58242054265fc59319912b965728487090632fa572ccc51cca13545724cc5998a12046824cbf9586135465f4095812a565c22c5551944a289c2698a2c956b2ad4ae850c38e3e5544b074fa19f42430c10b91c6abf30fc42a255e9a1ca020c80155db9f0a3d74aecd22b1ea1438e8cc911121c648ac8cb4127a816049aa0dc54d06b93ae60ea8eb89ab7506c6ad55b785120a4c815516f86960d348b74cdf89ea13e427d8cde9c4b01dc7124231855a08c2975c4a30ccd2f7e39d92ea840f081c4b949f993f22f7a68cc30329863462ad8d2b329bd56be07e857f0ded300e0d781bd1806054aad3c7610eb62bd2ad2c2d9181954560db830881eb090407a89a0a8930f540aa407580ea5452532c33714c9500e1749448a6a71d9c9a953698a0a4da27a3c6131e8d23f63bb88fca6530cc4994415b8ece056a227c537089d241627c8904a1d32d2487445a98aaa16a224bc32d28050e0624b8380803b1db400e4c1b98365962933c76d24cd39361668e4ca577062c6b54c698bba177c3e846fd98d22fe213bc27715da2bd42698ae884db09b434382c912de1bf2686c18b03123ed2474c08329064aec114466d9322065a13bc8e909b2135468640ef84f203bc13b430181ce19b41808274ab373f1416355879922589467d4ca39a1e5894651558380f601dc013557d957a0f4c4c7474f8e761d3a4fcc1d113f155be0e895a6aabb566c0ab46038ec2180aaacc2e105b22812a99c97d02ad549e01e84f2943703ac13a49c1ac2a270450d830d13a1247648e8bfca5174a2c98c8240979b2f3468745778fd21c9c2bb54d983c2127c0a854d183c221922f6c5ed1455533e0748d84a78b4f1417c54ab866a52ac17c54878036513ea68853d29b1507e28c877e993f29ac64f52e583b24b92a0dc33304e94fde65c859119753d7e1cb8f5ea6172de4985504b883a0e2a31bc2750c6e0c227c9c05b0171204640888c698df58040134c3f987e42241439128862731bc57a8313155123a64748d129d733e4c9fb4c3f85260a248254c21a3be13cc75c81129827150c61f422785fa089a54ecc1318420c3454e4cb5996a32f2a0cc5c70cd12f465e88bdb061a2a02a07cb7f06162e229fac30b14a9))) (q (ReplayFast.packedGroup 6 0x24162f1890490f721ec9264dff956637e238ecddb0e3935e604284649adf1b2c9c74ca3a9064f44a5b45a38b4650aa650c2eb03be2b125d2c5e10bc62e92165c2cb158901ce29b853300e532560678c0580725a52310c2eb0c412f46ae8877a970b152c5bac61d01a638625b9c76726c24d72428cb730ece21425b9cb730ec22dd23ffd00307463c923fec98d1bc1192e2dc822a8b9f1c448024465806611922c1c54f0ffa1ffc3fd92410a62230c2e785830c952d765ae8b5081db4b6496f80ed02a52de638a85d68b531b1c1e885a896c3184c7074b1185165412579c4ef0331298e1ea96b080ff006c010807e9267014405c407d80fa42d48cf472187460e547c74631a5aa471a272c1851df5131eab1930a88e3178c272442ba866405a0eec7332acd075e3b695b31f3237820dfc18520050336a5690b080fb159c2b590c080eb11c42bc86310d1d01aead990c28007000c94e80cc800701d40668431000601f40a081431ade24ca001c1bf019a042c086926f037e0334086807504220cd4198947728da23e469c8e71042e01d41088d39009206fc0bc80bb1ae200ac035879d0f4e000a066c0750372537c0df407992e2054a03ac0cf03ae06fc03c8075019a49d40aa40cd83ae01e40ee80cd037e131c04b815125a605ac6bc94b280f3033421881d7085616c40df86d1157a042c0828d79026637e403c816b2965182e68d93ec898f06fc0988aa683af033c57981d684f7460c8d041d784f64a740eb427b837e075c085842b03ba09ec263860b02ae4a0c9e4460b837e075c0858105098e03340ee813100f2025c0b3816b252614d49a344c784f606fc0eb810d0856077421880cd098e476495586d9048a092c75a88f90046182a263c42b037e042c082813100f204c40df874d021a0594125872528a63d5c7bf427b837e075c086842b086211fc0a281330842076c263845b093603343a68721281a09ec235824b11f2298c89f8ff32206455cb228e59295d09ee0df81d7021a10ac0a28421019a131c099874d0e42126c0ed8431049623e4011827a898f06fc0eb810b020a04cc03c81db0842043421584a5019a1d3499281bf0216077485681bf021a09140b2933f265d01e603c917883af06fc0ee8b11098e12840df81d704962af40cc82cd05ea13442778c6120c9131e0df81dd162210ac0df81dd098e4bccb1885151d51131e0df84c7033214545b09185085610c423f82cd05e2298c05d829721ed2d860df84010331298e6518a632341131e12581bf033213bc2158515094a537c0ee942d28aa10c417c941f048a06fc210816902d6077421893c316f2586c26394312b6a55da588caa702a11a2e08e93b48c172d3c65d8c2305b22d3c5cd85a5214a308a217c2c30d164e4213dd63d169d06fe06781dd04f606fc305815723f221d213dc0cf04f610ac2178b11086216c430581dd04960554087898502aa0a74a6189011c0d10be217827b0c160774588824b0856055413f815702424a0c14e929d0db246b477a910c962309ec30592d703ba549c0aa427b84f62bce2158784954357b496e89349403237c1c749b796f2511c1c8427b819e10ac13d84312d620bd405d82a5052e0a8c8a649a997ce2f745fc8bf513071204b12427b83ba09ec066952684f710bc13d493597a224a6af28317154109ee30581dd02a24acc08e81210c6e0c0c12582f9048a219421582cd084209ec2c086c91252171c26884030e4a0f6ca70810324d220743ef821d2cda136449a8cbc8b8f2a9447193f284f7182c0ee8151023e21942158431256604741258121048a0be431b842107160c0c16680bb13061b1468b85c7003200a4b5c8d450e061c8c13d84d11c4645424c1d42b1bc207f2305c42b0c15250e9818f40926716c419a83310b4a46b4738492996c62d6459f8aff16c22d3cb2b876b125119c6b208b4e8c930ab458c460b819a033c30581dd136e192419a969b267e00f414e84f28c9326dc24d8785048a092c47d80cf0842182c23f84310ce200f494e89430b021f24a1f970d24ea15642a28107053a28045a0864905ca5a44268898319411926348824b048a033c2188e0729fe59ac381969109a20ff43248933192a3b744d4493392660b544448c31116a4d4a324cf1321a219224a1c671253a00f44db849b048a092c47d8421019a182c23f81dd1692376c2798de1053a4d045a082e5084210c4af18b8515e624cc2c989432c6d0b466ff82db05a230624c1cc2305aa31ca338c9b709361e14122824b11f6033c21080cd0c1611fc0ee80bb261e4bcc7c8811f258e3ad458881eb130625f468f83db07fa5a4433886c729c22d04a748935228e301460a8a9505aa26a260ac4d91f9530161098f332cd92d069db8b4e8ce319c460284b19e2e4aec25846719d62325c17d86709623091430592f303ba3e4475a842109364c3c963811d049611fc2188b41162216043e486c7158a0c0c0fe8a89154a1c943b384d10a16222445a8f1f0bc249cc5d04b1196223c5c60a95ed25a22f4416d95e4982b10c405d8e3b2c2e00c4381876d27ee171c13d4b11962253b48c14b418c164bcc0ee8f911d6a126c98792c708fe10c405d8b41180a1f24562830329fe58949f94c058046551c7e695352a6e0d8c41887ad2946000c0c29034936f1e14122824b11f61084066860b03ba) (q (ReplayFast.packedGroup 6 0x1e64407889d28f220f43f788cf0b3616640d4846325460cfc19287590eb6165a2ccc7f71cd5118e19584fb1f110a561cf804b0a46021c2b381e7069a13ec3c880150f021fb440a88a3107a1e643de92af119e51e419586e90cee16643d788030b364a8c73587f70ff20bfc17e88631036165c10c869b0eb21d94313846303520a547848324852b0c4414a4863869a021c0f3804b0f221fb495782fd05fe233c2918e6b0fee1fcc4318015107a51e433b86e925461e043de87a50f3221c446588a3102a0e7c3b087670eb61da4a6982191a420c4414a806d0922119c0ce948301890a5630d80fb05293486374832b009613ec1928d2108c63e260d48f09839201b2690c6770c9a225a2cdc2171a4116661cf856709f64a1444c8e6b042e166c3b085989da713a40cc4b79866606ac0db81692a4d25b614e803d1e12157442580b527b5042601981088d7b062401a810123ca4932319c55116f10d5600196fe8603075425192fb03270754a6f942d2b064aca05ad011060202d40c98131021604140b4874d01660d54a0e83070df219aca15445fa49e0214a42435585de0bdc0a0810d03aa000c7c4921b0c661b4c3ba82528603064c098874d0216041405982f70666000c35e825306aa117a0c9c10d032609ce0b483010605064e0858105016a05a40ea8e4b23b2334c05993892572508205cc785044902d60c980b92a92064c20f81690666000c05a8df912da094a05ac193016a02c44b890108173064c25184a1017205a40ea8577267e334c1398ab302164cc20c9c4a3094205a419981d5000610dc3ba901102860514082810d021637e4769822512d64f5c0c94ed388024b3a0c9ce9d263d02e60b4833303aa000c1fd83fd1da6064c0a18105021637e40598ab3011202e421b8059044942b60df906a85971124165509f82de115a6d0c5b924aa492a160c0eb0582535c9cd42c181d60b046d08026a0a705c49684687a9921a1a80bc613162b15649644af78006115c22892ed00fe21924eac9d516262c5472a8af685771cec15d8d5a9fcf19743fe8df286531da419482d70cea51443bd498d931a505a73dc763090e01a49cf44759cf611d27e2c1af037a054a7b2cfc5294e0b2269dc5b126120892406c3b92d911f5617392e887870ee49d9435787920d5a19ec39f10350ba6174833c85c73f9c1e18f650faa02ec1719363226200e49549373226644542a38033215a20325cbc36316f73e6441547d585c60f0c7b29363226200e480b91050faa0854954909f222a5b4402a822d247a43341c995988fab0b8c1e18f6526c644c401c92a926e644542a3803316f648f43ea8057105234ec88d4b7b85c64aa488a803307863d9489993730a8e0e4c406cb9706c51f563c387d505c64aa488a9363226200e480b9105247a015402b909f22360e5cb04956525950f0e866802b2266203488a85511f3220ac00483632262156430983c2901b4aa4171d017220a44cc1718f6520a6203488a83c7078a100489891290db244b439282190d4e1c545bd5053a16a2036406911b1fce0b8c7b2802b226615441cc8b9711a926562ac9502901b0b8c7b29017220a203484f899520a644c44cb90b58f0a4452829c1ed132a267e2b891fa932b0b8c7b29017220a203484f83b1077644544cb9130901b0b8c7b28fe72266405c03087e90afa48fc1c8840526fe0e4c4cf83b122424454bae899487870e4c1cc85ad0ae2446a171c0cf078644c480b9105101a050c36c812f021a0b8c01c91331fce07b486690531a9a090cb49926d28b6427c10a8b8ea0a71524129822d2936484445294b70e0653947ce80551a310f0e7f39133101a0b8c2ac83c3223651c488a85510066050c89494cb172f43dc415480da02e0aa2171d017055207b43099017049a17f48998fe72262152412390cd249622944569211101a51fc17181430db10b8e80b827f220a04340a1812f24da11bc894945b061a1a9c84f8b9705c5405e80b8f65216a414c8769131255244541cc83a322360efc89450eda0a642d480b8f65074a43b2829d0b521da44cc82994972262152480b8f65005e23544158fe721ef3e6486650eda5524452829d05322663f9c0c290ed222a15442328083219943b695490b5854642d488a840120a63f9c0c29133225a066439290c38e2a2b8a860c3930f0942d615190531fce0614899827f202e3d942a890a5225242d41d2839922620efc88d50b58aa2414c2328011010a4a5489083fd225942961d19224877f15642b883bf29ed405e8999017226215248529115219a3f9c0198f99105605048ea9052a15b0e4c1cb96952235429680b91310a924aa415190531fce4334018818519461c54200912ca02f4d8ca4b8fe720a600c40c290cd29061eb445690a50aa2405a852d24b0bfa298a821c20905ce5b4280bd47122293e6604191f50f4e3e62450c083113a228c45092110f563e66920947f01360c54a5b4f918b7216dc8764f8f9f1e0c7418d8b089f1f294418c8a569eaf00d40198fc2833703f427693ef03353c5e82195d520bd3c4e37885c89dbb2cb4b128b3492ab089412946dd83aa1b72168c73b12a90b3e16882ce936b26d45794ea9837246724dac10d24e926364c689b49ce31c6c38c85032aad39663b286aa9b9336ac2ae8dc89c47155c9644e198e4a1c8c6d5855d12c5) (ReplayFast.packedGroup 6 0x5934413882d0d2a1a743c187d1115e0ddc1bc86510bca11843718361117a029c42a840d07c23f043c080bf01b64972020c2a50546005413f87110152036402085098a9e194499392b4808303640548041054a0a8c00a87110a9e09fc1fe8fbd11ce1e3c46588c7005200bc41792411e2a0d742ea814d019e0e4c2fe8fbb2d2a298c72d40d98546036413f82a5002a0a5c7d98f231f61036606c82a3054a0054388850907fa0102284c1990e4a1f9c57140d987f60102054c041054a0a8c00a87110a9e0a5c295861d1f66175c455882f256a0fec8224041854a0a8c00a87110a9e0a5c02080a90a5618742eb8fb3208a22ac0198ee681530a8c02082a5002a1c442a7827f0ca2232c463882f2482175c2db8fb9256a418a020c2a505460054388854f04fe02a40208f2301b216dc7948fb10056175c45587ab0026100481d40d984fe0a94151801501523c8c81c4041854a0a8c00a80a90c3a07a4020854f052e09fc433947101b23ee483d903920de16e4a40834d0ace4a3206cc61d03d21c442a7834f0b6e3c8c92988a10ace40da054c2a3052e3ecc82482a5002a153c38885b70bae22ac3d588a3114a4844a62834f04fe0b3481988ff293608b42f480a9114222fc81587972ac63cac823802b0ace036428448bf85f60a8c14b8fb3054a00542a787110bae2294908949b115a205c13f840103321c94826818b064a299c19c81f305ce2a72451d4711e5600ac00984012099225690887fb11292286827907b207a225e17e88fe912b1874a5d487187921e12433c057076e48f2431cf371ec63ebc4468f8490774a1440288ea9037450c10a90b2902b2d0c408c2931c75203e61381ad18a920360e696608473178c11c48098ec223ca401c53d0e56083a3fcc9630e451fae069861d2a611b860dc86e0889f15042274299853238c23ebc551249d1efe2a695ea8f6f0bc465047a183be588a271c77109c50aee3a582ba86af033c1ab405980b247723cbc05520851cde1a7916e8e17074c001956e82b707440ad4705a4d2419a236c46d1dbd10ce2a884328dd30ccc95246e183563502352c01f1a3d19b619894aa8c4f13ac392461faaaa502a271c6f309c517ce19687590cea1cda2f8c1d50cd9174601f91f28b87115c8aa459b9f1e2d2c58b831714cd16666868ff1030a4162297c47908ee15e41c644d7818e1edc78f433f867e1d8c3b28c76867f33243b58c7a81c300c41b188310f8e038423241ff80623a1c0c280e1802203ea00ac0e120da005484481ff1e720e8c84a85512082135c7e140158a5e07fc79c80e120da42542a8801520820cfc8188467212615642d68fc30ae241dc1cc84d688cf01242a883a5042e528219fc1ff1e72038483680150a5e2c548498009104e484c0f8833f20ee119c406433f81c241b484a8551073223544159241104e1e0c90885b90696159ca6e94790a1219dc7e1833f29364b1430088bf296d14be0ff8f3901c241b484a855106960e4c1e883b911aa424c83b88271056159c02592110f0649041bc83770a5e085c7e1904112ca1424a4d86010cee4a8c37094b68a5f4254070906d0aa25282256d21309e2129cb6a433d874a153419e4467880a1044a4c907e81c3038421fc3c70f09038607081ff1e71038684a90931f86038482f8065087e41dc2e88154887f1524015839f087e42241e28401211e06643928ef6887f08643d040e18056038482094810fda1eac1fd907f0802004c847433da51e002c9fd4015a08242540ff8f39002a41b42fe8965074a12b200ad0411f86425430990930a9210fc0ff8f390bfa00ac1fd907f002a2284aa7833d20ed10fe256909503fe3ce42fe8219042e152482f90312a9e3f0c8209077073e10fc836846723fa51fa256c6132125119e17e80e088c7015491e41ff83fe424c84a854920823f0c256846708c6135e7ab8b96895b3f0c82081ff212642542a483c907a60ef4836908920ee3d5c5bd94ca88cf00e491e805720ee07fc849839708c71e14836443fa0820cfe7ab92cc83ff07fca38906c83ff184c067942703fe4dd212ec3d5192907fe11690951f864ad4413921129364102037c3fd0e4d005681882170ad216dc0428015282a1f643eb87ab0f264904200809b2daa0cfc2eb4015a18240c421f80150802423a00ac085218240c410b80490ad2377c6ee806f002a22b438a9220802b0214b6a84ad0b6e368ca6d834f03ca1e5c3d6801503fe026c08b80a909ae1f2c929825d0f2910fe10b8049293a213219fc4d7211d0cae9bf95492d52575a162c95308f90a562f8841884bf4c6416242298a6608320cecb790605066e2f98f1282fb529c9c841638e761d0c3a5819a82c3000c12940e1a5521c1414b82e281b30a542e1808709f60cac374825f01b203840b082290fda1fac41d88af28f219dc44a88bd0e161a6c326416182c2166c2cc416190121e643c187d328f25014a56859881c30a5406c816104be1ba4195839f009613ec433816324221e0c4679479023219dc23380e1035205f43df817d133a01b410b8e6b2546073c3f986a5112e1c2c19288110c99058e3d2879910321ed414a80d9073e012c19f819d023201b4a3c80c5106e004c423816329150cfe3de879902c2097c1cf804b01c2118c00240d982c21ba4195839f0096148c043856709f614bc06c843f0c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10406d8527010e16ac1c9849d052e0a94151827f0bca465c4319195222607a406983fd22fe0d3c042869d119a52548c783b922ee012c6c045e58082021c20682a5093a576c06d85270e220a5c13f86e307fa1794884440d8b6e021490593d11d0d021e06d8041052e0a943c38087200a06143214087854a12743c395db00820a5c17180d304fe1af40208693005a0a5c15282e3010e408c8e8840d0d29021e13f82a50082127414b82e301a61a4c3c395db0b560e4c99c882724220ff43c79029201e021c7eb478f87264ce4418802d1d591e1e152878720520a943c380410d2600b414b82e301a607a42d5827f030a0ec41fd91ab236e14ae1a6852a8f0f0104152878708021032295c04b0a551e1e3c380410d2600b414b82a505c6100434a90228f0f0a9426887250e2a0a8c358c19915c51a4e14b82a505c616ac1c9849d01b60104151827f1f5e1a4c7c384010e4a3ccc7d4819921851a4e7d6854901a64ce441887ad0d7a3ea41fe8f270d263e5c04293ba8c97085c858408785fa021c32545e9874a085cae045d78312061481045cf83d2494a2d5c0db00821e1429385ab030a1e142eb85e91ffe01043c285e9054a1274aed829704fe0ff4802900320023f6c7fd85cf03d218741a785b70b06266c15592530ad2159c7e387871ff116ae15282970082036c3c285d70bd2190c13f86b1232a3e1488983fd03d2034c801917f069e02146c085ab0092012c15590b122ee1e1e2bb96c88d630a5c3c285d70bd21ac4371d10f1ffe314487046b187fa0a9414b804101b61e142f486430d623f6c88480850b6e39bc04d46b1854a0a5c02080db093a1e142f4864304fe576c38885e48c870b8c8cd8f87005a190c802469598a243d22f4c27f054a010406d849d0bd20a5c17180d30f0a1a543588041052e0a9417180d3006a09fc34e883106c91ac601a91d31f5e0024418869d8f8e03e234ac6950d3706148144695abb610341fe8693830a403c8138f270012209c415921124823abc7eb45e9808248c441887c704fe0014020829704fe17a4349864d830a3f922f4c27f052e010424e85d70bd20ff4918882d115e00d434986951fba3f8c38885b70c9a246434885fd0b491a560c280408bd348c44159241105a22bc2f4869381a646c22f4c3e12255175e152849d0f0a576c06d8041052e0a8c13f84d10bae149c0cc85e90a4e134439295db04fe1a4c34a91130e262dd234ac52704fe1c3c5ba8acd1fb63d74472806914cd1a4e17190052336190e62890e68bd3493441887c7000917968f58b75005a57647c245d7831201022e0d1cf0e2247322dec2fd21f114760c4851c8b57187499e45278062149a2cbc5710ab2481a295c0851b01149e01680351e39127630982f501b60a8c17880030ab24c042fa8e0f27161186120825283b307640c8440fa03a1c4480d40db85e2036a1bbc0032d2a500427f421ba6d2144206dc37710e2051c09a82f500060534173803900ca010414b82a5054609fc166849d043610a42078adf15c22ac452e89c70b22036a207c003059a0a8c152829700820b9c0a682f5026a051c4388377007209fc24e821b0852094c032840f0836277c5b38b3f0c862d62207c2470836103c5108c91191e4af463f440fa8de1d94284881d0fbe088c2c88a3d10a6336210dc00300720194b4a88db08c2103c6398b4f1976308c284881d0fbe086c11181f30b4a091c5cd440f8006149c4ef8b67167e142441087b50a56091caa48b65081e2d62295cb3f0006277c4408afe8a4f149c6198c91147e072c29587e30fc21ed440f89372c52336c20f8cfe8a57086c11181f30b4a091c5d845278b2a088c3f187e11032207c46b85091442306433a8945191a189c2708c9319161d6425a86b1087211dcae645098396518a24ec17903b6537c193807700ae500423b8ef521be46ec89191b088c32b845588a5d138e2b042ca8765039e089a1bbc13505ea000c0a6803900820a5c15282a304fe066423096950e4a3bc470383770c6a127423b8ef488c30a8c15281990e4a00e414b80771a32381a206c189030a408a1bbc42b000a1f043e2924111960ddc1f0901b2386471c89380310e262e121f0c7110a9e47da1bbd1c52396472438a89af0bfa17521b0c5090a56490a080c1850062034c30e82fd25360402191c55301a61874930431f8aa20422113c9070445036e3bd80d9acf2088a06bceb100d22702054c22d0415010615180d900823cdc7e0802b052e4144152801504fe02a481f82fd01ae100484640d78e26062c71087a9064502a602082a31f82000c15180d9015201047248f37054a424414b827f002a152c835802b06c600542a5906b207e020c82882fd1bb237544138831105248443fd88950f461e1c113960b0a4e17042de822d001a035c06d831f04a617f42cb953d0d361a4cab5431fa0a240fc17e882724224abc83e8831102e0ce418f818b07fa423206cc0d9054601041528015052e414430e80a92122152c81f803910ce41d42b382fd124e0fec83e40d9829a02a402082a50546005414b827f210e4144848906b0c3a1a7c1d0925100663f02054c2f51de2184c17a82a3008202a45318f36815301041518559260240bc2d5857120ea013c1a6856107260a9400a829720a218740f48dd91baa3d1c843827f078e41ac2a99473005e) (ReplayFast.packedGroup 6 0x3fc34f87bd231e1f4c0a68f85019a51820b6c04102d905ee05e906b00820a1cb0f911302db345c00d953a805b02f4020802d23365674a328d172562006c0b682ef0cca4b449868d6f256505b60b68c010d960622016d50105f602f4835800b232e01042a58293005a444c07081010d221a7c8c7814d02723e1473b918701aa158c30d80ff232a1ef43e287d31196194438180cd05f2093438094d909e1033615582b7019904065fe8d6305de3a9a070c0bd20d600c4801402d962253ec3fd802d11863e14a4a814d231d02f600591970082056494e85330a6a56740708101017a05ec9a087430e720514369947d231d05ee8cb8145231e1a7c5fe942b003a29fc0fe410181c201040ac959d0a664a74872822f0016465c08091131fbe0bf4583817b031a063c953814102624b4c7c280590c9505ee8ca87250e262f62080c04102b214dc872800b232e01cc8f190b10556400c08081411f09038602081592b3a14dc00591970512444c0b2807323c642c405e93d701c104060bc802b295a2e1c3ec40e182820bbc7c282172ab502f602080e7007a044a005c0412552002c05e949701c20664080919523361c94b0f87131515040602092a900164394a4b80e10332400c11793631f0a05ec05e926f0052005c2ac86c91b6606a485891130092034c14389151ca234aa070c00b00824aa411781c50016010495494972c3e466c801817b017a49bc014801b002e4d8c87295e901c2040488940e1a1ca079cb0f8f85289e42c40248e7700db461c1a880d51b01002e05e804126c6002c7928f59010601b47d78553021101b6005804126c649bc00d8029017a3c947ac806d1f4e354436483ff054901b60418e2102121e942908553242208ac7d782fb05fa54ec7b1400b9e8e0104a4b936310ea002c364860b0d920ffa005c041001605ec05e926f0052038417190fb23960e8c0bf400b84c601b4020949726c621d40bd80bd24de00a400d80e10352472c00580bb0c260a2c0ec95b3271611841a296db0c9d076602081d927ce0104a4b93632b610766020949726c60a6c95981d88537184c020926f00360bac13a82792a025d4c3e4428b80821c940cc93e706864acc175863681c305ec2a98263017a03848788083021103862a983a301c1098e0368041292e4d8c43a817b017a49bc01492a920361ffc7ea817f1fca06a48148553052642920d4c04124de006c15d855907c254ec14d80032c723b5c9688453036e11820bfc0d3050e03ec1ac87bd0a42148c534406d82f602f4020926f002e4aa42ac936329ea01b480d87ff1fca223481486c91b6501b6020926f26c605ec05e8029255215640bf400b874606a4036800b001a44bc04941a98f3e1e743e187a72df203ea0bfc17f104a20c43e387ad29f203ea0bfd5752a9e0a8a0bdc041292e3f0495480bd24de00a400d855926c605fc00a903f010605ec29081a9258a524c3f641c58c260a920d4c2fb05fa54ec828417f80824d8ca4b92a920d602f42ac8553207e05ee7e0906b0106184c1518464817b0104937802900364aa4a4b855926c616041458dd71e6e41ac7e0834b02f6062c0bf908d038a02f43098f47207e0a8c84382a5002a0bcc413878304c640bc0248e510352165c83a4263a92e0104954828b20d64d8c2ac8fc10c260a8c93780291bae062c84682a5002a0bcc41387fb207e005cb5e94f50556098c82841a9a07e37646ea923723fe116c08c908112a206a43e588b90f2a181412a82fd051257f2152c55900821b2424e41c5a92e0a2c81f9497051601047e0818b211a4aa483593631e6e375c0bc926f0052006c2ac81c5205e0a940249075077e421c1d1926b29450a96041906b1bae0e649fd85210aa636bc00a82fd07c241420e2c04124de005c2ac85731bd24e146d98245048608f40e295ee85173d1c020926f00524aa4a4b936306460ae422c828b030a42b43ff82a488b31a6c02085d7292e4d8c43a85590d92116424ed3330ea22f04738445980821b24a4b936310ea0ffe3068611266d0ae615c864d0082525c9b1887524de006c2ac85d70d360f8615d862f05361c6c38c80fd12d23d4a15cc323008249bc00d80172552525c2ac9363030a42b4149864d1e4a1ffca398553289e209c97e93c724220044809925923ce18e415c82fb1faa540411584590b6a3a04a844323830a406a152c55329790a8e1c985ad0b6215c43689574852f0cb433a8ed883134acc18140db8ab2267a043c4832cfd010602080db010e062413f85ab072612741528c07267220b4457882b24820f820c4c5ab0726127415280db180e010499c882d115e20c43e388270ff6021c14b827f064619341c9922481b70a9406d84d10e4a021c02082a30e26062435840db8a56036c020849d0a3a021c14b818520023f8c1ff902481b714ac04380db00820a5c151827f0a9617940c287110b0610047998fe1005a1faa2c1c0870bca1c4402081850a960a5c151827f1f6e3f6c0f4861d07fa3fec1a785b70b9e160c2b4856713363f1c44f8ff88bcb01042eb82a3080242b2295c0870b56036c0208297054a0a8c13f85e507620fec20087250332190c8108fa7225646d48d2803103d2034c29546438e222b8a1ffc54f0e220ffc80688971fa5179602080db0a4e0a9424e95db010e0a5c13f85e51fb6400c3888b748bcb)) (q (ReplayFast.packedGroup 6 0x19d4196859103a213d43b085e1110a4d74ba48e13242e00ac45988b900ce201c469885504b21aac9ce936d0c8e190404284ab0b7e07dc3c882570dd902765d88baf15fe164400189f103a2077c31f869d16fe0b7c04e8ba9024658d424c815300ca01dcba48ba127fe0df43a594cd04921ac632180c88d3b2ebc9a28bb30d3a134426c84d314de23dc5d5469d97622bfc2c8800313e218fc709869b88362e8231fc00313e218fc5d080a717362ec434d8bad000627c40e88e7b15fd1a6e5d8863f15fe10b45d7876117422e6c00189f1175e261c0ed81c914dd092609184770492106231fcbb1173618fc243841d175918fe5cd8bb11296253400189f1083a2eb43b181d12886221c444883f23da22d420f8baf0b1e1a6c57f80692c3a5984b5181c70186567c2a782df256a2dfc413934518d218fc5d9469b800627c43b19443111e208c5c98e5f15fd1a56013844d1b351a4e5fd8f8b19fd19b6322916a8ccb109c3c2457fa7aa15fc3fc465198e628bcb018cba8c9f27ec5f28bdb2a3a2fb2326c41d07190dde31a8df681af035c1bb40bf81ae02fa325c0d71b81192606b951e82c7035c0b142c181ae0b02321c0d71ac118e606b8dc88c1b035c36e447581ae11d22d4c0d70b51075e06b81d68bd3035c50042cb81ae0b2a2f2c0d72831175e06b96468bab035cad045cf81ae549a15fc0d7057d171606b8a1a8b6b035c9a5409581ae02522d5c0d72b5d165e06b8c128b07035c8bc457b81ae30822b1c0d7262d11b606b846c8a87035c46c404581ae0112295c0d72b7905ce06b81728a47035c9cd452181ae5502075c0d701d5147606b85c48a07035c91d450181ae485227fc0d71d8113ce06b8ec489db035c6fc44af81ae36f224ec0d71c7d123e06b8e8a88b3035c35c444981ae3ad2219c0d71b99017606b805c8003035c00043ff81ae237a1f0c0d711890f7e06b84ec87bb035c42f43bf81ae1d521dac0d70d750d8606b874686b3035c39f435181ae193a19ec0d70a850cde06b8502866b035c280433381ae13fa198c0d709e50c9e06b920c8647035c25742ff81ae123a15dc0d708910ae606b83de855b035c1ee426581ae09920e0c0d70381038e06b80e281fb035c07e409781ae025a152c3eb0e4d0a8e647831b15bd0a6e6b5943b0e0e33da145cb0f17ce2fec54289fd17e21d840e4898683c71df40f18b270c4e13ac39192790c5634ba131c019241d096e01b884a845f04344c7422b8e222d0a103c57b040d08460f382e30526411479583a5209d079e14382890029077606b8105021606346ff41d998f22d1c59d41c7ac5a163c0ee41c581ae07546dc41c383c2486201dc03b10cd06fe69686d8837305dc0d9c3eb083106c62a3817a83530754193419585261c441b0418f8c5a34ba0c4c0d7036501ce020807303dd05fe02082a882f701049b9416d8aa20d8a080c5570ae20ed42d640e18d42005206bc0e10f0a035a07fc34f010a374a070c3370662000c214825281af0384117834b0422079406b80ff02023c146a78551005e01249438d911c5e394c0418c511f3205e40c287891b9e034401e82a70225040607f80d7045e0cd4198855d250e040402092931c010406080821102f634e40bf80bb02d905ee10889971a6205ec69940ff81ae0384117929d250e159407f417b85fa05ea07fc0ff1c5e36447828dcf1ca600ccb3240ff836206e40c8854d020200cc07f821106660cc40c48dad1cae38f40c2821519461c0c758418985fa05ec73996651b6105ee1088333066a0854324410184220ccc19a8d6d1ad235c415682fd042a2c6207fc211066a38346d48e11055a061410a8a5281af035c6ae87410e921c7c1088333066a0cdc6b68d971b3a35a438882fd1671035e070822f180e1d043a4871f04220ccc19a833101ae03fc7828101169239cc10a88f91d62043475441018082053433640ff807203fc717825b1e16482c38888a52bc248446e79481294a394a07fc033066e0cc407f8e370e22033c12985fd0baa22ac417836307260e5cb4a8e1a81ff033c2dc82110ad200cc1a581e506660cd419b833104a617f42e98da10866229430b8393072e484403f96950201035e117803301c2301c3a087490e3e0d2c10881e501fe05ec06b8d4f1a62355cafa85690b72578447792531a4e065469f86170c3651d46a340d780660ccc198817f1c5e096c7858711194623bc0bc80d682ff00cc10881f10ea6070c19885e90bfa11820bdcc070e821d2438f821106660cc47828d511c660e9410b80831d6205e423240ff980e084405d80ff009205ec78282171d8d05ee019821102da38bca1e8f0a82db085c19e412780061182080c27d2902391207fc0331a623544afa855127a5038619b8331000651aa066c7190e36071a05fc48f0db502f63b493488127049c9a7406d80824aa2016c0bd005a404480190e5059a010400580bd005a05ec070911323ce05b45e982ff2336461c30d906b01aa05e40f39197010600c4a5c806d0f7a1f043e287d310ae1e9c46584470126380c051918f029a3e1403380bf019a248c58240e182f6439417e802d02f202f483580d32006020c01880f90f7a48443fd96b5045500b605e906b21ca0104016817b01c2444c17e81bf14f90386016817b017a41ac00591970082479c8c380d502da466caed80e10202) (q (ReplayFast.packedGroup 6 0x32ca06dce8f01b50e9e01d84f909ea0dac2ad8d2305e635ec1d883fb241235fc00b84891b320e9c1f18d93109215c4a77886f083e52c424644db872e12e62718dfa84bb10046bb803507fa036e6bf827d1b3100ee12e803b1b32036c20083fb1b1a5b846bf43c189f613e4b6e425d84ba12e42ab83c0897300ec6bb43c1807635dc06d85530ca6097401d8d991b1a348c42d84db097221e443e80350f06484c41683e306ba35fc1c988db1aca0dd41e08d7b0e0e3a3c6c946538ca600ec389465384ba00ec6bb8557805e12e606d8553007636646c6887b09b50e7627d84f909ea0e54245886b10de1e0c41686ec84fb55341f1425d8076036c1fe8d991afe16dc1f19213114a482a01dc0db0076153c13e80332dda4934329882d10fa136c12e8ebb07fa3b5212ec27d0066036c01d854f249a209c3c186530e7e13e427a84b904ba0ff46df8489073a3afc28a8ce908d6050c75186bb1a850e762a786530739122627d84f5196e1074654439d87460e546a18ea3006e033cb4a425d8066153c926882d10fa136c43788270f06194c7618dcb09f213d41ce8ee30e0e3be4a4b825d1cda352c35183a3091112e606d803b032a09f212ec25d019e236c75583751bf90e7607883fd1d561aec1ba8d4b1bda37f213ec27d07390f960018a3a873b00ec06d839d1d1a136c43e88a91c3e385a1cec39d01b600ec27d94db109221f426d873f0f0a3a3427d84f707ca1384221c41d19a90f9627b84f519e2139c3888cfc879733e451d93d916c50e761fe8e8286eb13ec27c958484fb1cfc3c2403b80763bb413e8e990e7e0dd475983fb1d9212e404280db09f613dc1b983e51bb2212401f885d2412110c29b96f286eb0dd4783803b1dda09f474c84011dfa0e741fd8ec8873b13ec27b84f9010a0dcc1f28dd9108a20d4a3c81431aa50dce04284fb09ee0dca1bac03b1dda09f474c84fb09ee0f2c6ec84011dfa0fec764808506e75b8c371403b84fa3a6406d803b1d660dcc78383fb0aae1d1c764437389f213d41cd837285e713ec27c84f5073a012c41c8374807709f474c83fb1d920bcc01d8d528e8f021413e8e990e7e13ec27b874685e7021413e8e990e7e13ec27b82f3074e3c1c2ab874787ca212443e96fd1bb21b8c25cc4011df90bce27c84f5091621ac90996e684fb1cfc06d8553006612e4776827d0ca63c1c76482f30e831d0475942f381b613e427a83952a460bca3a0c4fb1d1e10446a983a3195112e606d85530e7e12e475987411db603c43298ec881e311ac208838b19be03c428d80008e83036c221885d105a24c225cc03301b6154c25c8edb2982110a25cc7410732354c06d85530e8e3bf428a84f709ea194c67884b91d911d1e06d84f709ea24c4416887d0e8e13723a0c03301b6154c39f84f709ea523cb778ec91db61d0477e8931104e20b43c1887d0d7613746a98747830e050c6ec474189ee13d428a84b919850dce1b9869f1af91cfe27d84f5084e106c66b4721897603f2389c0cf1a451c1e27c84f50d3e0e84244886d28351bb6673837484fb13e427a827c8dc713dc27a96e48da713dc27a8d432de2352a329d6e7108652ba271d25b06e509f61d0865305e5036e78884fb09ea09f43698ecd0822036c2138cd681b709f43698ecd0822036c27d84f709ea32ac65684e307fa32c438a8f008dbb015c1de8d1c8da7036c3698e9f0aa2523c6cf46d384fa1af61d8878481b709f41c980db1e1a0e4c35e8d59074a1b4a35ec393192a09f675b827d07261af478683970da51af66cf8eb704fa0e4c35e8d5907321b4e3c28e9e8d7b3adc13e839309f613e401c9471019e48f474f88db008638242b5837b0f06209c95a427d8d7a35643698783104e09f4a388e9f1b3e05b6019816c84fb1af46ac86d30f061bb470488271e1a09f410a8e79029a01b477986dd1d3d09f635e8d590da61bb4704856b1e1a1524371802103ca20f43f78835069a13e44d282ab1b3e38e4a4085b928fe0b8c44882fb0c2e09f2371c6bd1ab21b4c3c1882700721b8a376c6bd1ab21b4c3c1882700720154371c357247a3a7c1e98ef30dbb532c6cf46d3807213ec27c837506e6010c78683d524791af66cf84fb09f2012c1ba8783104e20dc423802b29b63b340b683fb1d3d1aee27d84f900960e641ba46b984864cba34ec07b00ee25c46d3443b8876148a328d6c30ca11a6e6308bdd17a60c3c5ff46518ca232ca323c017003e389231fd0e71f0e00ac62845bf85ea55f20ded4df02ce064a058c10b025e071203cc1d5037a0144058807889573dfc1bec37d07421c821bec37d073a0e6c7c1437d9ef245d212cc001071509260918629250507de0fb824905ee2e4c17a8b7f04b202d418b8a6e84b307dc12482f717260bd4a07424983ee2bfc124847f09422eb412c8b932c4a0b5416d8b8316fe1a0c9318b892cd60c3c0868af31765096653f81f6849307dc53f800328d62e4c12c8bb30ebe000c4f881cf15fe09245cd81f706fa1a0c5c182d50682094c41087b5126e107c5d0437d800607dca7e825284b32e4c0fb876d04b25ba463692b90db21a0c32e8b7f06161ba45c4425983ee2e4c4da8a6f12020c5c5bf4249800607dc214937483ef07dc214863e83ef058404ec63f084e2ebc31f8bb11296253400189f1175a2bfc04e82cd05d60bc45c18b7f0d36) (ReplayFast.packedGroup 6 0x10041fd915b229e457c387922111561eac00940ab876a3dbc3c586130202451402583c707f6388c2d887c90b5a3fbc200914f214615bc015915b22be16dc0f284a922c2256c36b80ab0e1e5aac3bc8ccb2c4a31f21dad0c1076912a6042834f2b1e19ac0c3809b0f4a484c3c083e91b46034425385c2876b0e4c7b7913b07320ed42549144876b1e2c1cc83a5228a540c8ae42a5854a10da17fc3b505fd1bb63b2875f1a2909f620b827c8dc70d143bf46d3a6d2144a35ad55f2ab21ad235ec04124dd135e0e884d68d6b279c51582d5141906a601c813b0c861402058c0b10351033e067855900721ad2233c031030e119a335c6d30cd6100482a466b8cd63ed2037c06f2a9519ae019866b1e5a1b5435e905a8dab033c01c85590c260f5435ac9a32b72509c03f8a7f246519ae019835b00ca1ad436a905b0ab2184c2d6857120ae0e6433546d580661af635e866a8da73ed436a9055006641742a886d28dab417421f905b0a923ed44388f2d00561b4e7da90590b321c5465190348d7b0e941cb8f2d0dba415a35dc3c502a91ad61c990552a6a19ae82e8fb5206a194e2a88b968c3315c44a741a18d6a14740d045038aba140a12fd23f072215e412f45f3a6f60b44a3445b38e321c6c07e45af93160ed22d4c4a105de22dc1ea8e408aaf120cb57455383a2071a292c1df02460bdc923935112cd147e47a81ab8356149228cc771273113ee0ef81211bc913e601e82a70cd64f3c08944f780de10da27ac00302464a0c95b815300ae48d406444e3ab8a3c7a26fc2032805137636a8ddb09b71a0c98e41bb92d206ea1c5c49b071512e630780fc8953553c112449380a21062244c34b069a45c2233c4a90f4a5222225c413126511160f08cd288872a3c2218a5706222cb2221c31727e910868f796ae878704c430c403b807617ca14bc03b052d0ca601d8328878300ec92e43a3807616ca1cec03b242d0dd601d945686e700ec3dc436b807622f21afc03b1131071608581c485e732dc94c8cbc84fb14bc1c541a7a8a63f7caf641a18aaa0cdc2a240f183be219206dc6c716c100ee0d383fd034e0bcc1b580f101b6371c01d83a1072a0e8c6e88dbb1d1e34a201dc03b0e7e068427d84f7083a32aa01dc0f105e6036c6e3836b1bb2154401d839d1b7500ee01d82f301b609f46e885550e7e03c40d384112e1a15c422595f884fb0dac17980db01e2371c39f83a10911036e39f827d01b606141b580db256a20b443e84f709ea137477d8e2a84fb09f407880db06d600cc27b84f51dfa3bb478383c12e12097213ec0f1034e0dac27b84f51dfa3bb41e084dd10fa20b441283950e8103c606d836b006613dc27a837504fa0dcc0c384dd10f221f442b882d088a4ad41af8393034e3acc0788eda86e7069c179836b007636ec1dc93b3088636946ec8d2908ce38b46e8427d81b60dac179803b04fa0f0c6e88dd9256a0dcc41343c381b60dac01984fb09ee13e427a818709ba21e443f887d0f061f1c41694af0a3e3b841bd437585e60dac06d8dcb0786110c75584db1df20dd43c188270841110e1e981a10a32069c01d841100ae4a4492b8493093a0cdcb7d86f30cc50f0e1798dcb06d6036c01d83c3031e3b54222885d105a108695a8efc8787352c1798dcb034e0dac73684211df20e9400484b910d23aac1e18dfc884300ec2ae836b06b60f2e1e886c71a750dd601d86bb06ea352c9f18dfc86e71e0c35d83751a524f8c6d2427d86d6153406d8033072e138c1b141a7834e0bcc06d836b09ee13d413e8ec31b7e061c26e887d105a4ad4764427d834e0bcc06d836b006609f41b941a7834213840d084fb09ee110a0d0c73509f606840d3872f09ea335c20d8421083e0f2c65b448d80720cca1e0c2f301b637640c38efc874f076c8ef43739bb23bf41b98ec886d70e9c860836a874f0dac06d83c1091a3a4c7468613007615541c992c91be23a641d388790f060dd44ca8e7e891b0f0474680db1d32152438a83a710fa22a4a5b8e1687830f0474c42ff85fe16ba1e0c03b01b60ff474183c1253a36da1e0c4fb29b621343d680851d0d0dae1e0841b09be036c179836b0782123427d84f709ea3b4c67044df884e0f02246cdb7084e13ec27a841b030a2b4a1e0c2f306d636dc06d848d09be3a340c383c089bf13ec27b84df083a138465544df891a13d41b582f31b6e036c0c28ac6891b0bcc27b84f503b63b4c661436b85e610040cc836a88d748a4a44436b81b60dac0c283c189f613d4235842708362b4a1b5c36b07f636fcb738845106a0f0435e8dba86d700ec246836b1a51123620083fb00760dac369446b89f613d455f841d158d0f8e2aa899e87630ec4ac743a789ee13d40c5871509bd036e06d8d5f05e74a7401d425d874215341b140db807609746c680db05e6364c1e885a90e06366423584f709ea00d42a8967085e70bcc6bd83a709b635da1d3c03b09f60dac69183fb29ba36646bf8837108e0f8a179c2f31a46036c1dc83a708d71e146bb43a7874a1222179c0db077200ec27c84f506d635dc8ea882710ae11146c1846b2a0e107467440db89f213d46c483a71aee00d406d8d930a9a0e84a91836281b7362406d83d50776348c1798d7a81b736241d38d77006a123406d8d7b072a1222246cd89074e35dc07b84f909ea348c1d18cb729a2)))) (q (q (ReplayFast.packedGroup 6 0xe4c04e80ad818202b47b38f7b1eba3d447be960d06e1030678d8fcd13aa3c9c1428f18815b3d54232409da552576c04e80ad0cf652843ed40adabb63f3401580ad010611941008c51222102b679d90d6813b027433d8fcd042e086497884650106425a04ec09d2942450cb068d8a813b085c10c90a880c700040a281330286042c08681ef0a6a02ac0b292a903aa475c0cb85f102ce05ac03192790e764e4435c878c80c70434031409b828a050c085810d03de14cc95481d50006063453285b512a90116086804480c702ac34d4001821a0004022c0ab14fe1a6a000c10d01561a6c000812f0282019408681d5048649e40c896d10eae1cec03b869d038a4b94040809f0c5213441c9810d24ea4a7495495db000602ac0b281db02f2018c0228d73203a1e248c84045808a11948599143042a4662031c04508ca399c692828f051243f2022ce6101822cf45fc4001821604340ea8001008a055c0c8848d0ea9011608680010486499499781d5049a0ce408581ef0a6649d494e92a92bb6000c0558165020a03dc0ed81790262018c4c88971038a3ae4040808915661344b9c804507220e4c22d80ad0136119404e8e6106ba1a4c4168e5510de33f4245840e813700b486e8711241622ac45687ab102e0c941448fdb013600ac7ae40adabb61d440b480ad005a18fc80240ad88ca3c9c0568fce82d305a423290271e4e085c7e74169a166466410b8f8680c7043493a92a9020a042c0ed800300c62acc02d973880c7007c098810b021a07bc29a92a90312160c0d38062800302ac0b281050216043400080b302d204c417c823f078505a6085810d03de14cc055816524ea4aa40ea81572506047c4be8169205a0e3a000c10b021a07bc29992a903aa000c129800129ce0892000c10b021a07bc29a85330156059493a92a9020a075417c8169000206340b381a782d64d1a000c1310b6a06245598001136d05a625583d9034d02ae082810b021a076c0ea800302d202d43ca80ab059a05140a08189156609cc17c92a924ea07bc29985b51f36094c9e7842904b23bd4255865084e7043405582eb04e502ae055879582d20414085810d03aa02cca10830319a61be456240ab82d20414085810d03aa07bc0ce853304e602ac2da88ec8f23080c476478f97c20c3c5eb478b83a607445154789980e1192208c411080519fea1b8e4d0011112e0e88e7a8197032c225407980f24b5a2dfc10d0b7d02fe33f80be8f0f00bc78b46e1836e1b82352c0190d49113e342844e8ddb1da4376477f8ab24c023bccaf1139e2bb49a1888310e62aa49c68ae885830b04562474fadb21d3a3aad2a92ab90cf63b99380812b0cf404a42bb85763bba3a9c50515c91c1619c87048e3b1db438e442f824210ba212c26905850e2e1c584248ea30b8ca06801482e305c4955474983be58c23a3c2f903c233123a0ce63200d1cfe27592f48e6b571c2bd472f8c26033a389c1f713fa2fe470a8bfa8b3b19fc2ce949e888f186c22e84468e0f190c99146fb999614b463e46d7a3b60c222e1c35f11050e1e4a9802715660e1c8dc84188b6314f429b820d1fd513e697487d505de2ff21dad4a72b3508be19b8eea834b37bc36c40758e9601d420c419194fe1ecc0ef822f1f8a06ac0c88327034908be37d87b3000610dc0ef92790e7a13e40ab8037045e124c91e422f83be49e439d84f902ae00dc1da8a7f0df616c43d98003086e5a4c20883fd2812170c1178ef5277e199ca0686538b4a18c22e1c1df0df61ecc001843714fe104493c873b2812069227cc7b30df6000c21b812309f21236246896089f31ecc53f84f9034b3bd40d2449380ae124a2b7c54d000605540d583328a9b00e401e815489f3042c4c741a5834a055401e81df034a055c37d87b30006261421b848d87de25f20d2c1df24f229fc37d85b1034a1cf43d99693000648d403f848d006e0ab4b4a81b7000610dc20c83fd07d60fec27c448d8006077c0d5848c89f30a6c8c541a583be49e439d84a914fe1bec27c87570f665a4c77a82430b62000c00481a50a9a471a0d2c9af169e331c0e685c319a228c42b784d90349170e2c885c28adf28c466693af17391536001854d146233246668e1517391536001856f0b8615344ee8a33138a0b6418a8a0724c6284a2e1cccf16a62b2418a82d9101d15be5a88ac719960b6418a8c2524c6314a2a6ce152d461c445cf454b9d2e1c44b5144f994fe5a4c27a81df24f21cec37d87b314fe5a4c001854b000612a427c454b983e27ec4ab895917de2a045f58bed2826056c1218b7c89f313e4322831d158e271456189af1592120cb5144f996ae332c16f8cc1001113d61a48bfc8953048c27a847a88c703a431684f8819b033491143b5a4ca118c476417180ee01ec0b841018e16093c55b40ab8e761d0c3a5942106a100be147828d0029002605580091ede00bc1ea80ce805f457c0048f6f0dba3fbc080913b229200ba055c0091ede21c430980ab1fdd040600488711edd00be2a88033005d02ae89d803322ba15340048f6f0dba457c8a4802f972e434a009c07f260d00268af8fef005600248ae8065076a02ac869865322750026032858122be00247f7802b21a6004c954929d053e19acb3290fe801344ec8af8549005e00244158fef1f32434a009cf6f22c245747f7854b0056) (ReplayFast.packedGroup 6 0xb40ef8243049600d40028143029a005493c873b11da009c2a88f5700ae061495a8efb021220c486c80110f8e359a02bcff71f9e0f4c01c80cf2d2a409c8058215072e2d3a013c143002a34d40c281812009001653f81df0486092c013834505d6050401a817b00721af402b80150a6e01b40d88041000a024c80e84e521e5001600a90e7200a00c40028f990f81001600a8031030a001407d81e701a209e41714093802a00d41d08f5704ba209c418882b0f061f1c3d6924103fe3f3c7eb85b90c66408c04986dd2015024e29b8533246e3a548ff845b080a405434785fb0e42025202bc0150fb6409c27290f8804f077c01c92790e761ce4476802724de07bc29b80ef05c64d0402b916b219216f4118405783be49e439d88ed004e1ce401c81ef0a6e03bc17192a924de576c0c8839314fe00b4121824b012602ac00a878701a62ff497e8056815701dc0d484130e69024e013819103be092c121802d007225f40a9841b0af5009e0ef9279032201dc0f6868b012604bc383829d05c602ac1e4873d0e72172401c802701020e4c01a83bd0a92160417181e91f221ce439d8bdf08f61cdc2a286170c76543425381dd0f9a1e4c0df96d5201d06fe0f487d1104e06fc0b690e683bb15a42b390b8837f07a43e787ef290102ae01a83c907aa409c87c85bd255a4662049c039032201dc0ef92790e7209bc345827f0e7623b453f8035002a0aa428f8de30c2e346c04991c9204e43e48de81850062361c77d91a9076e4662049c1df24f21cec47687390072064403b826f0552378c13f83932d2600b401a8549079200545c7881b278e456410a90be80af46443539142806b02ac01a80931bda432c12c91d303ba05348b682150286005401c923d00ae46ac23f9029030a06fc1cb8785233506fe0018039247a01446f68b5314b206640ed802d09a22d449ca84608157024c6f690cb04b2474c0ee814d22da08540a18015007248f402b91ab2552466c1cb828d161500d62fe80931bda432c12c91d303ba05348b682150286005401c923d00ae46ac055959d072e00d4ae040ab83ba05340498039247a015c8d582591bda06fc30780aa837f17f486591d322da08541558f652c120fec3e9919b113a1efa055d02903ba050c00a8039030a053412682a9012648f402884af029211cc97c81bf266202aa0dfc0931bda432c12c91d303ba05348b68215007248f402b91ab192e11bc1cb81bf2335096601c80931bda077435e93630ab2050c91e8d55029209946a480cf0552184423982fe8403025c15c909e83bb1b540498039247a015c8d58ded2196472c8e9839b040205ec0d8959d028240a487d8015030a020c23240938072024c12c919b079a0edc1e7806d239646ac8e9916d0cfe1b6495481dd21f60a7410a82e321960bf402a88032b16346496f8c6308ba46fa12cc09300720f548e9825903de14cc29b83d3028201dc09d916d0cfe1b640ee821517fa432c140805905820b8a12cc3d523a6024c020916d04b2432c10a814303b90966049829d05c60f548e9902900aa050c38390fb239646dc2dd8f0e8403474c33f86d922da08545b3409384020f540498393180e45b400a9029051a54ba049c015008205340d8825905c60e4c814818508460ef404991be84b306c400a839301a6079c97e42018792466a0eec67f0db22d9a0e2c369089e4bda073c0e70002044a039c04100e6005ca4341a79256165a0cbd4051016021a0c9c76d0cba26220c6d1e71785062617085910e2e0d04399970082d74aac96b844482d342dc529831b1635059e0008abc82cb2cdc76e410d85ce25ca085c1db191904165fe960517fa586465340f9abf61e3a060c23b2ac502b601294ce815718542b1409d890650bc981808681371654034822280c7012c000806305e200b4a328043033213bc975402d80c60bc495482eb00960e4c00081d525f6093453f833902f20664a2a84e907fa13bc99881930b8a053424c860d07a20ee4aed809d01362ff4055802d1bea226a016d5db015a0054016803306c611944188085102e41f43888324805b00b4797906920c600ac2c8845e815b149c06980f90f821f0c3d3882d29124ce48bf917b1d224602055c09b01563ecc9128fda81570b8c0559225005a3a44885409b8136079c1498fb3015741146bc9048813b000433d8b0f0137079c17140638096016e000957c8097075402592790e7a000c0008abd049a076c21b819907fa124c68e404ba79e012c0a681d5049a55b417582f100024bec53f81990cce000c03f800103b6075499894550b8a0ff421b805b187e3bd401c80d7070d016e333870120c247248e39085235e103480c404b85d600040ea933104860664277804303b629fc17894550b8a11fc126956d0006012c38087128097199c2d28045808a0054144904e808b0a1c14982e2808756c4000d29d2db2018c27481d50002018c04d824d021604340f7853314ca06342da800303ba04cc2c184d1008a05140a1853724ea4a7495495db015605940ed817925da010c4b88081011210dc1c983b900b602747e4804b00921194855405babb602b2021c1db00c6042c08681ef0a6e4bb40ea8001028a026c93c873b049a14cc532818d0b6a000c0ee81330b06134402281430a6a49d494e92a92bb602ac0b281790086007c02d83f927ca)) (q (ReplayFast.packedGroup 6 0xc129896f1341095603f8333246a05da124c1e705c60a4c822424586de0d620f2c66927de18b423a41c5832e036c94e86d502a9070661682d5190906d626886631bd618ac26584270535068672c947b28c5065e0d080410d92065c17c81211a2e005c333876f036a150431783370bde16c20dac5550082244a0d0c0db292e0104a32938b0d92065c2aa8003260217d4230419780821b24126860a83271c6c3334171814e178493f938282331cac35a40858bc61d84304404f83263d9c78d803302320ff47ba8f6b0aa202142db804f0726109c0b6846511de209c0bc87030959013e08c8f75032e064c78d8171009d04667ba81970012064c7b38f1b006615541b28403104e184c08c92110f060e4c1dd841b1ed206849808f3f23fe48dc7b6845b27ba05520d0c5a10d82068493d8f4f045a526a0cbc1930aaa0f2a0c9c401078e0fec7b88f6b2b1e19ac78d8f750062061c042948901aa1e947b692132daa56ec253801b2e1d05c61f18fa2823315541fd81191f4615c49d982250b5904663098f751ece05b441387830aaa4b2479f8d3b1a9216b436381c10ae200247b491ff246e3db422d84c32e4d013e1fe8f6b0c2615549648f3f03ca3d9c0b6882724260214b6a94db0b6e20ac92088310f5a1e0c2a88033069634dc69d8d490b5a07042b085710dbe1f447b4846529c61f5c73e8409080e013c91b815f03921d6c3c081190cee0f0206ac0d508cd046e0c38ca2822b091412440fba3ce240a067c0fb279e29fc64680cf18b60c3c67e40fb94fe32340678c5b061a2b72067c0cf14fe02d456e8c8d01f60c5c5fc40fb89460bd47f3817127723b942d386d9257206c418340cf996e012c53f8c8d0ed228ec0e78b631272164c4c3806903ee335caa481f11a7a0b6c16a8bf91b8a30ba04ed3af161d01ee0108542809702740258adf038a34040258adf00f60c745fd409d80f62fec0258adf062e323a03dc04b15be01ec68080cf2e8603ec675811519fe2d940c982d900f634043ac8003147a012c56f81c919f2136404e81972e260c5431e825505e23174a6395f081f7064c08a8cff16ca000c51e81b519f2251465c849902360bc40ef92790e7603ea0dac07b1a02012c56f9743019d064e618811b00962b7c0d68c5d00f60c54680411b80f6340402582a2819f0c6c647407b822a4d14647807b18620b9c143407b99fe012c56f8b6505c214244108855000628f408d8cf9019e251417f88e319e632e423f848309a233ac0da807b0805046e08d84271971046e0258adf16ca0b8428488210f6a000c1468a3c822b045453f8c8e822b012c56f95d316ca0bd408a8cf9032633ac08d8cb913060b541438c308237197415884a325fe363a08acb65000628f42138cb900d2012c56f81c9252e12840f082f50d5a30c4196841d09c2336467980a7248a057c3d78373022a046c0ab8ceb0e5e23f2067ccf91116012c0678ade8097000c51e804b191e073c9e78d010ebe076c67c809309a214444478823050249a2025c25700950bfe67f83392c4a0b348d682dd050e2fea12bc257279e340212bc2ff04ae33fc2df831917f5095e0018a3d03b633e40e8809309a21d74288888f1046095a0dec00103790bfe0318c8e85634f3c56f81c5191e0ac4251898d062e2fea158c003147a4f3c56f81c9038a323c39f8cf90ed61344288888f104633fc12bce5f16c907169a281e317f633e40e284e719e65a4c1218a7f059a0bac5b281f719fe30c40f982ff110e201c12b82b118ba095498641c59dae31741868311191e4d145fd407b800628f420d8cd9014e4c4409183db081650441b681f7118211ec39d830100f6015c0e24301a99a1134262812308f61d0c39d88c107e64c4434a80b300ee10cc0e2c3d915be54ac26c89ad1a0106d6988812306d20d9c54f86f715be4e9434a84d9038a0e0c68083f103690bfe3b18003147a0744288951909a2024c56f41b589ce13340da82c1a7aa11ea146c937083a3362143c003268a323c2f58c5d051a094c1438cff058232e49de8cf9061a076c56f42c18bd631749a28c8f061a016c56f42b987a606fa155c00125c50a3619c828115be0b345b282e105aa33fc618800304a60c6c68082878cba3f9c1248ea08503018c64782cd16ca0b8416a8cff1862059c02d8ded1c95025604a80bb8006288204ac613191e160404a8c8d01760f1c20d8c7f0bc2029c7098f1f09a222e442a93708177184c04a80bb050210da142d5011c0d0a063098253162a552204ac613191e109c20e8c7318fe07841408c93164e094424a809519210a060ed8ab10392029c2f0875b27b22cfa13ec7290e621822139c0010ba1099636786e284bb26e44f284d913d1096623684c30a51092e9a1888923da074492282191c2509266f0872509d6256c27b85590c3102c603b807b016108c60f0849510c908a68ef8331022603a413e41ffa91a4aac27f41dd83be54ca0e5c1cb1ebe3d820e5c399074a44620dfc001131d06c62ae829f2a5906a60bd82ef29a9060605385e109ad03ee12484a8819f072c26a94be8157107463f4095a6563222049c0010331015e000970a806b1d1439c8502805b01ec03b89610192054a013c0010601004e000800300250046217945a800b090c00280551bda1e5c9c396d10452516c29d8ffd053a0f4c27d400594fe) (q (ReplayFast.packedGroup 6 0x37b4a2f856f0322263c0f082e70666035c01b82d105910cce0c881ab00ae09e455042e79bda0b0e001824480d7000c0098ded008215bc0c881e100d6091691c843680d7004c020856f03c206ac0c8898f058637b403591f1260a15743c286d50082000c03f9235180a00e46f686150c1e14ac331857f0e32091419f800906960d946c28ed10b9109168a487412a2211bc0c2907080d7004c020856f03c2263c0c881ab0c1e18540bf86d5058600e491e8053000601fc6028ded03da01ac173940b2d8e0912173c041007248f40298ded069646b42128e0685871cbc020890125721b64b838e0681af4d8c0018c0525520da201bc6d92292166c48e8a87266a0b7c2ca867f090e2f8c38891c88027004c0a18141032204ec0008003007237b4153829d03da1e1491e833300a200dc23082530e961d147ce896f04aa18ec26280d7080500de36a8141085a37b4001812f053a0b0c6028785054e00dc0a181910db246b40a18141032200040979149069611dc31a82e4806f000401c82e71bda000c15381ed180a00dcabc861305a2527a073c03d01cd0e662db88271056484c92083e91cfa129ca9c40e7853a039a1cbc7251c850e3e3ba94fd2572091c26d40f38852264c168876f135a1c941cb82252a9e091c0b395cf049a03cc0bf92ed0732543c255833f00ae0d2c28b82ae81e703cc1c7805709560e6628a93e4872f0e5c1128573038a1564abc4397838a167c3c2438fa9d608221b8c41f2aa90b9e8ef923c84d30b6c16e8b668397093417c418dae1e4f9209bc1cb2222441c1cf8f5c80af09346398057085a32da07ec121026d015e02b8121026e0dc202bc2ef071e589447184d104d21414001839700ae0b9cb1c847f0ede114c07e86f30ea648b420f818c80af1dbc307847f0242075402b923500fe3bd41f086e124590e5e1c788e309a24f541344371871e238c268826927aa13443b785052c720dc407e438f84d20ce4166833f279e184c34185e71cba24d2134c26902420e0c1668137826e0aaa134c2690a0a0ce419f82f311c509a619c8c97197a0c6c1c182db267e2a0413482e4870f000409b8abc8707141447184d1070632d4471438386ae0bca1b9c003145d0dc63798e0486df077c24d868109510d6627884b085730c24181829f1bb50ace774843683832fe4b12824d17b906ee0e082d905c2305a09bc2b90c2606fc081c24d029211fc6f68039085a10c40328247180a040c2ae91f10f0a519498281370eea16744608df32642195c35b841f243e14742d5840304aa13440dd8359056658941548a05143a288c50f8d9513d90ace08591e91746073c06382b320f21ebc39686fb19ca4d9c683435986b2042c16a8c3b061e30321acc2a906b20dbc5028a1d1446365450f436f85aa5844507435993d60b544f642a983a2143444491ed248a031c0528ba083772d744ed836f0ed61d745a54137820610b430a860f026e15743a18337094a198c344934d07fa4e4a09bc3370aba10c46028ded293e03f42a2896328b9040e2188c05049a37b408192a926e614dc09b814308fe10b4862843100fe10b447c82790cd61e1c5fe8b0f26ca1654b41916b227e06548b44137886201fc0a18137085a1dd41f388c1134e356c3c382cf1351040e2188c05048e093409b847f1bda10b403281ed03760f9c4608c47083e19f41ed8b4129c2040cb1282d50ed62824ab48c2a837707b40a182a9007205242188333180a01fc6f6837108e64be41ac949f0c2a183c29581ba86b310c403f824d02860524216873b0e960d64998950109e246b42cc95f115c50dc66f6842d21890dbe285888923da074406380a516062bec1878af886d7139c9fc436991f245220c9c19306cf4fbc31c41c3853e39da059c2f70f6502be0598c2906ce070c0f08121059a0a740f6930504064c8c057960085430a84330828686cf0d9c2fc8c2901663a941668003067e11840f6872b040a151410181eb1d4a0fb40be829d25e609aa1b3c003067e10da059cded1852000c19f82cd11da1d2c03f80390166118219fcc29059a2d5419f958106ce37b4453436786d230a45aa82cd067e56541b7830d06d50cfe1b88065085a0cfc218836906ce3bd41b98cc92ad2107c6574373885a3bd41b88065067e10c41b4836705c22d44ab4841f16990dc62168369185204845aa82cd055658cc65d82e12b26325a1b7cb2f05c2315a1b5ca5905c22b2a1b4c42d167631ec614833f18ee107c166955518e20da423f940b18e90da62188a1d03a2144cab4888304264a147358247172106e60dc84ae86cf27741708a3086cb4ea477a435d80024bba1abc0012b5106967c69193074a45ca02dc03f027a04fc0d292a9054e00fc09f813d078e1b6201fc06d0f0a128c01f81550c8e0d5a01fc785078e0d7401f878500b6128c36c82a706610d763c284a307924b5a0d2d58f007e06921a5cef5094a0022192c67506d50c1e30995728603128ca2442ff8d364cc49f342e984ce331a06fc2fd01bd0b1e15395da84cf163c2c98b6681bf037c13342b1836e02cc22442a38dee366a146d48b240a3c3a143c2c720120ba49ea945c8503031c3d791ed250a222410d8bcc84d7081413583f484af13c41fe94b4806f004c0018037247a01549a2825700fe56cc9194257800600dc009807f247a01543308659268a) (ReplayFast.packedGroup 6 0x3daa2b9c4011ee114962928f748adf4904905452586b63d3c78d8f67006615445bd92b483873dc478d84630cd6061c231866b00623d3c0e18c511eb50dbe292836e8a9f153c3209252808f011c0249438834f4a5c3bb969d034e5a7a2b4c0cf0db10a86150872483ff07fc2b885790db5158e24a93988aa7012427e4117822e1e6a27ec02b00e23e643ce42c391820ef411842519b6a5634399894283af1ccc02641c1819e1c7208ac0cf0382075c2f98fe71be629fc08a816083af0bd40e0c1c1019e1ff416884a31c39070612880cf0e4a378437a95b305a24f3c2008a7f058611fc27e85af0be6499c166814505de075c49a8211038113f60678de1058629fc39282512b66058427e8ddb05de10dc1fe80b70aee049a27ec0cf0da20452161c0cf04a2378437886ef2856168c58a8a7f058511661c78224819f196c2a980cf0cba0f7c22c830b8a9a07ba067c5530eda431c32a865b12d2012c4b781f709fa29fc9e780cf0786247c4908ab1039e0c2c3b4815b275a2b720adc15b0a21033e53f86550cb625bc4b4804b03ee197427e93cf062e25e49f9897b01764eb42b180ce89fb154c53f86550cb619749e7876d150a2f741868bd309fa1c8c26893ad0ad113f627e86e88ad32fe44af895d088a25bc4b481f70096158e0ad890a8aa729fc32e855317ba4f3c54286f5061a2f4a2a9c6f514fe19749e784ffa7e60c2e1858317154513be3b686f309ce1c8a262c1d503b658c20d7c1af09fd0ac60d782b086df0bdc1b7404f832e013a056c01b0159032e31e81e681130224065416b89420bbc0b58e410b521cba1c5c4a3071509b6136953e833b039c0ce437380025492082c373196e24ec63940f9872617e421b409380022bcc04980f9072612e417781db086e0ff42bb800281f30e4c02084b9059a076c0ea80010aa624b4998819928a6041426893bd090e13bc28580f9110e163c0e384e311a6131439995608aa701040ed81d500024cc45ea44ef994a154c02844b98082024c27781d50002093417f432d8c2a12e2192c32d06491086210974c8203093c080448f94fe1292080c70b091e04022b0c1df25e6053c9bc89608ab308140b045558b1e589a2a1d0bb2d5d150672393eb1d9514ae0b98ef48317062c23740e981d25c42294c6810d65148e32f8b128a3f4cbc954822489d313a41ab40e181c219aa28ec2df0b222024399939c847b08f40b0448f839e053215fc2bf091d000e00192388503000c140451780063e4a067c003019d0976001825c8a0b000c3c5450380061de227fc0030e690406001810089ef000cacb42a580060a92272c0030c9d0a2e001828a89b7000c2c244d7800648ca266c0031265132e0019550898b000c4fc44c3800617b2258c0032d1912be0018d34895b000c84544a980064622249c0030d69123600195e68917000caf744778006270223ac003246911ce0018e8888db000c730424f8006093a233c00314711186001969888bf000c4de44538006571a227c0031d7910de0018436888b000c4fe443b80062782219c00313a510c600189d6884b000c4dc44238006280a205c0031431101e0018a1687eb000c50843ed800627621f4c00313750f9e00189f687c7000c4f643e1800627ca1e7c00314690f360018a468797000c50e43c9800627721e3c00313dd0f0e00189c68783000c4ef43bb800629021dbc00314110e960018a3e8743000c50a4395800647821bbc003146d0da60018a4486cb000c514433d80062792199c00314150b9e0018a308593000c4fa42b3800627a213cc003141d09c60018a4c84ab000c50242538006270a122c003139906e600189be82e3000c4e7414d8006272a0a4c003138904660018a0c8207000c52540d78006289a03fc003145501d600189c880df000c4e8406b80062922029c003148501460018a2c806f000c4f1401d80062892009c037007207bc29b800300fe37b491e805100261e8413c8063003a05343d9824d246a30140a492791a9a1cf40dc8436802700dc0018c050daa00e491e8051003a05340098ded0206094c230806f2c7206649f34037803a1b540a68103003a053401b87b3006e00740a48003007201fc91a923d180a1b540a680131bda10dcab880510292053424983ed07fa49e40cc8bdf037207b465f403780a6004c00e814d05ce27fc01b80031bda48e43384053802600740a682e70f0a076c01b8039247a01440a480031bda094c91c846103da1abc2ed896f2be609c412a891100a61454159859907b6012c2d289c7159e569c0b840538006019447881190376072492280a705661ebc1ed93ca806f00e491e80510daa00740a68ded0006040c53f825308c21abca11401d80d600dc0a3801d00a6076c59393e680a700740ed8039247a014401b864b00d607bc29b92a928ca4d8c001807f246a3014009824d0f6e0bdc002833d2d861d042d2863121c60e548398195234d007601c923d00a200dc325806b03de14dca32936300a6000c91a8c051bda007412287b705d60bdc031843700ea3bd4329407588f636141bb8074803b00e401b814700d607bc29b85350a6651949b18003180a004c12680d72856007417f40d7849a48f40288147059a014c17c940b1dea070461f843b0a46264c9f34037807201ac0f78537255251949b1923d00a6000c03f8c050026))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc01080ad01a200cc21684a50242020c00c82a102a90346056841f01065554346832d0de635d2056c08301fa004c06a803301a202b4126833f006610b4010c401004102b6068808306e2020c3468d75015a50c2068c01301a10356041837081a310b4068829b0f0a020c00c822508060fcc1f8872b03d607b4103854481a3020c1b88033049a0cfc3c281a481731334325408380820062010c4a50955006630992a90026034402b8019004200a401e80831c163a1471d8185017209340fe84b305f6302205ccaa701a9020e20f80d1264a04b41b6801900ae004c019842d049a035404140218c2a0082041c59b123a122c6328a868043091c068841f0042007c0948083264a5b2428b95550d1a3e6c1b0860f0e19020e00c80d100ae4aa40098033085a12ac252824d01aa3164a18402183de14cc419801901a2015c20f92a9002610b4106838d044a12ac1be8b4324fa0b3417581451022020a00cc0d100ae107c9548013006610b4126801905a2264c08881ef0a66091c05c8021041a0e3411280fb100102e600c81110ede091c4c995b32db2034402b841f2552004c1a88113098e02e2088c0190e4a13444c9876f2b665b6412680d100ae4aa40098033085a006c01e835104222ff45ee844305c2419200cc76f01a2015c20f92a9002600cc216855d1066005c00c801b1a8a4d3424e84e70956058c0c640d18066072c00982470a3d00ce1268033070e12e401940838f762f72019c6130066004c20f96c90bfa045412380d125524cbc02b8e0b09663a142dc808303fa0beca3f87ed24221eac4528e870ba638ec2a3815881a3184c12381150eea00cc009841f2d9201040f584dd27564a7414f92f305720b9405cce0b09663a1471d81370a4e5992019c033085a004c05c92a9044a0b3405fc11505e653c205cc013017100ce00980330173010405c4033802602fc3078775085a4aa411286bf022a00cc93b81fc8067034400992a9017e089436587750c1e045435f92a900260894166847f085a17f40fe848b150e497c03496252cea3ea47c08fa700663c8205fc613017e004c22c87750c1e044402082568223045430986d9008202fc009841f21b612acaf640bf80da184c30783fb0eea1b6495c83370ab602fc9c940d18f0a045406882f50026184c12380d10c1e107c3ba842d044a5b241c784dd07be55fc64b90af034a13c437f8eb081a3004c088824701a24c5428f41118026184c3ba8247022a034411281b109b9034608a811101a2184c21682cd04e612ac1be86cb045656aa088c41f264a184c24d96f72a26033c14840d180260444309841f085a0aac06881c1044a5b24705805704f5070615586130c1e10040e08111083e1dd40e18c97045e097c6238683059d034623f86d9071e034411242ab822a0444148c4b90b3509ce1668115085a2cec1c18b5082230bd40098613085a09cc08a82ab02221e147058291234104463098775083e5b2487482252756100408842ab8026107c15596c901710aae3098115192e004c3c28e0a85230b34abf8c9684e711fc216951327bd097e874804f22d20e7c8a54257866e0d9c08a96b883d340640a28fbe8113022432540a38146031a0f2c2bf048100ce01987112a85070e25c835c8237042c55b40d589720aaa068d58f02a902b625d832c806b097c3f44031856225ac29d8ffc805b09fc27f400fad924afc120400d809e070c08d82730026109c7f483d3077a44d41ea8393007201dc056800d2b06034400780c9005a19ac0ef8fe90062004c214914102c2433c11685b9030a23a2007c00922721174007913707fa44f406a8ad909b233ba007d139227e45042a4834d00120f6c2db8403001e095c8a192b9006900367f4913f228215242b3834d001200940f29137080616dc27884a71cca2124422884710ba20d40f49139296a117495c803506f2450c006844683d3115496c90fd0c2e07a444941e587fa0fcc14d913c815b004c03b842907a645041de91350726116cae1958b299a1a148509237106e211c056802508ae129c1f98e65226d046e02781c3002610a42138fe907aa44fc1e991410a9200241de91350ad2046c26883fd09ce44dc0258601030e0794ae194cd015a1cec3a58025077d07963818395298a10244299693193d02b6009958300ee0f4c1de95c32b165334056874b005a3f140ef8126830f004c1ea913f07a60024213842900ee15a41de869f0b22450c6b9855d03ca4a74ae1958b268a3f143a581268237004c1ea870304e63fa489f91410a9244f420181870c86433c33580310235061e009807707aa0f4c2b4841b084e00241de80392b06061c1fc853506161c1c9ea85990d6644720c3c16f0d9a1ac4226866b030e4472139c01307a606f20e1c871009d035622e8ce8809f3dd478d804f0cd614947b382731ed6070c7b680d50ae5070e2928f6705223ddc20081c2852309cc7b5804f081a19aa007c61b0ace0e6c22e844710b2217441a800f0a6109ce29283fb1ecd013e2928f670af2013c0738f5a809f14947b3855f009e3ddc30e827324063dca139c5251ece10041488009009e3ddca8585b71a0a15bc463404f8b6e0d3c78d85251ece013c1d882a712da118c7b98f6904e63d6c7b685490ace1e4c0f486250f9909ce2928f67080209cc1fd8f711eda368c7b5457987f6) (ReplayFast.packedGroup 6 0x54dc99c866a800b00cc01283d300ae06f4025806507260f5400283a5084e106c67d8cdb014e29ac2688396800b21c4aed804b00ca19fc2a08015030a29742c8807d005e0014912918c80fb00340ca916a800b1a8c170800515610056335801501c21a8c842405787a62492012c17b0a6e010401c86bd00660f4c0a3802500ae0d540d4942b086a4fc407780f480af051c1e981bd00820b34025803300ca015c17f8243000a13ec0fb867b0bc601f411187dd0fbe4a1440288b3011223ac30187111869022602585e3074a5adc619407d809616441d28c3315c20724727405787a606f403b804100720b348298057011201cc001802d009601f45fe408980ae044403b803920a60f4cad98725004a06f40bd853300820b34025803301ea01641de83fd083200b427c807d961e16441a84057804a0f4c16892b72b6601040198871048600141a280fd0e3e1b7c1c980f301960a4c1564025828e04d403b817b0a6e14cc02080391cee080402c802500ae01f416895b32652240a03ec0570072051c03b813502f614dc100809f0c6a0f4c0de80410066019403e8243000a13ec33d846d0112134421381f700963bfc14087f1185d02261218039028e01dc09a817b0a6e08040db88710112100a03ec0410c6a0f4c0de81fc80af010431a83d3037a015a012c039028e01dc09a817b0a6e08041e981bd0a6a00cc438845108ae009403e81150a520b0c278934680fb0f4c0bd853300b201047cd81b705f2090c20d80b880af1a4408a80d0806704ec000807701ce00e468c803304c6044c9b9833101920394299853500b201f402b82432a920fe436693e680af0cc402b811280fb039c0a09305000200e408980e500ee098c06483d328be04ec438807d2d2649e439c8413099e5d4a03ec40311f2134421385c68067050403b80e707a607b4383960100fa044460180ed1e6200ccb5e812681db109c03b803902820f4c03e811118060c8c0b7870701ce07b4b008d19000221c41c9840309e20ef41ea870305a25024970867f0a82012c8d694ff0952061c00490d11e8602444774081837648ba03ec0772646020438383d301ce07b4b0080391a32050409d812f000221c403283930f66090cb49800514fe1b0c008873b0e72104c26884f108361a940b784cf077a0f54314809f01da1cdc30b95db024a19fc3888c4d0e22002403e86a125b643ba092cb67024a0e540ff81c922390496aed8e67024a2bd4232840e824b08c413d8315024908c620682810461104e438840281a307f453f80d085030a0453581c915d910365df82711dfe344a156d0511f6640ccabd904484630c5420541ffa80e0a020d3c3090c91055e0ed8495024608c42b1892b23be165c297403f8026055c17a817709421ddc20e803f07120cd4b868e9d285505de2508123034e08c201fc41d02ae0bdc16681e1007e128465e84ab0b020eec0258c932a3a33720abc4a10eee078465e841300264e8c0ab81ff023e103202ac1e10942104c20f868b252e076c99182ad09c201540bb872f2e864ae4b7486d711f5107e0aa810f1309104e94b84a108ea4b5c95583fd0119103601f84ab02aa4c8c93a4047808e028a204c22d02210fc62a9823882a70754000815287bf2c7c58685eb16610f3e584831b14a10efe133839a876359cc0254083891201f4067855d0cd2185c381808301f23e84b1f92db06c243ba07ccb2f14b20c445854019803203e211ec01904790e7e00c85588007006400142e980320ba2140c0190501099600c826480970064025439b80322d921c7c0190a05001600c8004871b0064376438780321b4a152c01905490e0e00c84e486ab00641aa437d80321dfa145c0190515086e00c821a824f006409343798032136a1b9c01909ad0dc600c885086d300642f243678032175a1b2c019135d0d8600c85a483b300640ec4351803212c21a7c019095d0d3600c936886970064382433f803253ca196c0190f910c4e00c91a28617006468d42fb80323cd2179c01908c10b3e00c892c857f00642b642b9803217d2158c01915110aae00c95dc85430064568429f8032323a148c019086d0a1600c8bca84f70064635427380322e5212fc0191905096600c83ce849b00645754247803230da122c01906d108be00c836484570064122422580322ae2108c0191839083600c8c9c840f006462541ef803232620e5c0191779040e00c81028387006460741c180322eda0d8c01914e9063600c8a9882c7006468541618032343a0acc019187904de00c8af0825b0064652412980323442092c0191a29044600c816081fb5b6c3b982eb07b903ee251815481e72ff400c804b03ee2fd4587832f120903564b18f9481a30c4c5fe40cd822a13ac3b88e18815b15749588663010704542ae8083053e4c32041d2b10cd1015e20984f680670bd436c401988520062010c23b0249006630980130042020c00c8785044a091c0f58209003e0dcc041801900661e1402b82250042091c10580cd01e60934216828509e1015e02b8021006609348d64057810610b4019834b0042091c00987850c1e185420f8083080608949d9820b0412543c98e85330a76005c00f825905890086041842d015a4314aa780210026015c3c28022815b00840418033085a0d2c20f861e8043004c0688033085a093420f80832aaa)) (q (ReplayFast.packedGroup 6 0x5402540cd85be182428e87330bba177c2a786aa80ff3244003807f020200340ec80cd18ee2f3c02582511c2a02bc5c840d7800e3232066c007191a003459f8007055601fc632894506da0334108822501ae09cc079c0a50895035e14885eb054a1c9c10381ef07b61baa066c0071de22cfc632836d090e01a4148810103b2150cb1696a3013e176c31e841901460ff43928ab500263e9203fc00d021607440ec80ab059a024c0258c7b002b2f3c128400d83b20f2c03f800d002a024c055c0132afd0056117800701ae0f2c2438b3f0202563444388831112234c43988b5019a4d4c12a83e30bd611dc05595210c7a1c9427384d1002a0072055c7332c59005639585eb07ea4e341ed819b0d0e2bbc10281ed0a89003603f83cb000e035c1178ef1167e020416f801500fe020416f83cb045e024c0008af300a2199c00640158202071a003cb3f000e02ac03480ba800f005494b8013002a12840f084e1015603cc1ad84270222025400384ab0656554ca338864800f0d6c0038777083a1454255942b066902ae2138c72802b02ac00a81db1575005621380ab18f6012c03f8057194e1d6c59f81c9130e0052055c0130156044c092835b084e3bc40ec80571f3e4a747d686a3009e0104949841d1d9e14cc25592bf07125b2449581268227044c055c495084e012c6398c89265602aa089c42703b23bc47cf81e10225049621380f31de2004c0ec8f831f5610047d280572b1e3eb43878c9282272194ae640f3812a07842138b3f0096004c07989ab08023e0c07ac59318e503ce009842718e6109c07985150f0a3e02079c4d1167e012c2c98427252e3bc43c28f8281df540410340ed892a0784091847b2896533434284e115ed03860d785ce81bf0c541d040db80263d2a01cc6910071034e208829081971e1c065400faa92003a068d5490521032e0bf8080816b488ca2e8ffd041d028e1f58290813b05d496840818102109c040809d17ba02cc5fe81db083a0a2a04ec09d0102076c04080a30672015c2cd40a3888a073c04080a3266a0b5405a8769083a02d4040816b088a2f144c38bc6816b02040b582848147028c05a80cb0096111404087690ef6164c40e8be5100e214c032821702ee05ac5f494411789032e20e8080816b020420e844506720e0c03480810146073c02b803f0ebe089a051c445039e020402b8bfd28c6076c41087b5014624dc20e8bf306362a0a051c08100ae0e345fe8445039e012cb618188813b109c040c44501460444025809d14fe2ff4040969305d62f243f88b0e810302045ff409d814607da040c0a303ee018c04e80a50096178c5fc81d10ece2944afb80b515021fdc45c88dd24e220243048217042a29ec5fe82ed010102765fc81d100961d9c04e9412816b2fe444594131509028e1218bdd016a028c26880d1150a045406540d197f20c6c26a8bff09de2fda05acbdd01462fe40e88bfd016a012c5fc84d10ece1c9431e8189161d02d605184d1016a032e1ab86fc816b2ff40258bdd01462fe40e88767016a164499a853f031222ec9de870f019632f205ac3cf162d028e0258bf92686223c411824317ba1dec0519335161d028e1218bdd01461a6c05a81f8819f4ae40e2895a81472c3c1218bdd20ca045499a406780ce028a066c67505b216447a040cb88362fca064c4870aa902e60918152811b178440497491162084c48b4089ac5624f2040c005009d01f697694670dde1c7a03dca7f1de1004e002801280ef1054aef405789d61dc42b186270a32036c28d87230dde1074213866503c604540ed80cd002634bc153811124320cac02b8e850046062c0d24057815e0bca01cc595077d00be1ff807b0bd1005620e8c848023178c4a3400d8b2219b2002c393000a0044017803900ca15940069465038a4a7413f9537002a19ac413883124221fec40b80570e064c34a97804b1fa23fd47f98fd90b720bf4a5d85ff01a6098462f83a10642188c19440578cd60714a9b855d244a06146f58fd11fb2037c7f64039805e00142b283d3019e29fc0e2811125720c140df8e06802300142ae8565005e015c00881212722529c1fe8286802300140e2805707a600e42b282a71f8a01dc0d5807d0f665a4c0ef8501064e0234044800500ae0a9c1e98565035606fc00886910aba0ff40da808108562b72044c07d000a015c2b281df054e0f4c0d580391f8a01dc280808d064e1ecc0df80110d2202241fe839508560f0a044c00500ae15941e981bf00fa1ecc121969303be00e403b82a71f8a14040d58327011a106c0e280110d22157403283fd036a0aa4040c6a7203e447203ec0110d2201941508493084e306c040841b00f902063b081810d4e55a203ec6910101015ea328004805f47c40024011800a47c40028039005e15943d983d3253a3f1403b81bf2d26077c53f850100221a9413b401180fa001494e83d30aca06ac01c8fc5005e01dc0ef8501011a0f6c53f8b67037e090c0088d4d038a1ecc2ae80570a7a18b4151838f1f96085480f407d805e00142b281df253a0f4c0d580391f8a01dc280808d2d2606fc1f9975280af00142b2802f14fe5a4c7344033826e05c4576824b15a900be0028039106615742b2802f267e1cac9c883b50cc60ff49ea402fa35a001494e83d30aca06ac18181bf004b04547034015801a) (q (ReplayFast.packedGroup 6 0xacc5818e1516ed014601c805100ce298400e8079862a06b459a40678736138cb5185e3086501461cd871101922d8a00ec39b00722c94121867516021aa4a8b96a6801f018c1c980010126004c262400d801a0144007847f0726024c05c8ef4801f014400e800d08fe0e4c77a812325c218d423c94cd0bb21d2c344800e80a3090c00ec00d0222018c5b3801d00a205840e58103026e01a40e480a5018e1ebc8f692851112144410d872d2d26237417581f302b1014600e8b6704ce01442278bb9079a2bb42f180690392393c9ec8c390eb60d1c68940518ece01440b88a7703a257da028c07f2a5100765b3804b19f61d9c283801d02e257dc53b401d8ece134426a84d9003a57dc0fb401d84e2119c33c400d96ce0034088805104ce019c03c809516ce014413380a12a52073428687310bb6178c5d28883059221cc034801d0a860db404f841903660f6c4648bb481432d9c02882670726113c5dc83cd136226cc2f1806903924f6406393570e521d6c3d887af1a2620fc9428873075e0eb411c92a10aa215ac0fa85b90522101492994b70c2e22943c1921306f6526422d88c91a12028c1b5409580a201e42688183012a113c5dc83cd26ae57dc38a87571a261c8c3799490812b598403fc5e303ed01e60b88a771c2a2bb2033c00d00c60442028c1610396040c052806903a2031c8f68889070e14343b984d10e461bcc0b184d5279e04da006cb67001a058412180072c4a4cd416a801502b204dc2f5830d04f500361c98051001a090c0688b67000e0b5499a801500ce306c57685eb061a319a033c1f104ce2d9cac688870fbe019c08c85eb0985019e034821e80a3090c0038505039e0f32006c26716ce0144121800c80a31da41a096250a7220741e68ce30fbe01a49fe9548804f0e6cae88b66802b001c1348081059a02aa003cb3f01ae002423f8015059e02ec0e880070096324ca22888923da009c558805118e612044c38093000207546448c7f035601e419340519562074420d8c7f248a0194021402781ae02ec0068015000e07446499445110621cc25a8439004e554c644402781ae02ec0048015000e012c0e88c93288a220c43984b5109e120422e8c731c6a01fa003c04b000e13a46454007802a324c06b80bb002a0b3c004800d000e2cfc0138889116a47b4441884f110e20fc0e893af08fe322c558805118e6120403480c30b26261cb0e8c89011e31fc46083eb06da0eac1ad92b50806209c1cc921129360254875405189b2322c0e8841b18fe49149b68e351c2601941ed836d0b020c54b2f93771889009ea098ab08013005464980270012322a00ec0692851002600e8ab1000e007408080d7059e2cfc0138ab50a1e02ec4418873096a003421c9553053e4df42788889116a47b4644843d00a201a463984a3012a00248e0405192f2019c9228adb18fe024420d80ff2c3a31ca00ec0bb0096007406b800d0142027c05880508143150c03280518946010a00ecc73000e05e401380d7167e007419f84cb2d5e164c03488871112150c41f91ed116a02841d780c3063e587200ecc7302f2009c06b82cf167e142c4438889107e47b445a80a703de326c00e859300a201a40618543075e028408440a781ae029c0e880ba814f035c167850b111247b46398179167e029c05d80c380d2030a053c0d7059e142c44491ed110e20fc59f80a7045e04b403486e5248a031c12f809f0346029405084b704e60f6c2fc841906da0eb41d4858d0211029e06b82cf167e02ec2c996610bba17842858889116a09f4443883f00d2150c1d781a3014212dc9dd9229050501462c585cd0c09009e59f80cd004e02ec2748069197a2ab418a95011881009e02880a7004e094a077c0410101029e06b805101de009c1128421014e0492028c0ef01ae03d409680510842029c20d8c8681eb035c07780bb2762106c0bc811a81df035c1678027019a02ec01584a7083603bc11280f5155d03be09780ef025904be01380bb0836001c08084a701ae0b3c59f812f190e178443093a11b6a16dc732858b240104be20d80d7019a02ec26c80091c26046a004c00d09462cfc10c800905ea044e18e808081eb07442f08861274211ac7324027804e0032066c0d701ea044c06684e9059e55a4092c41b155d033608880d7059e044cab481d101ea2cfc289888923da031c04f84e9155a089455794290bf20db4066411381ea13a412940f58176035c1679569000e093c59f8513111247b406380a501ea04b46438b9907d6106c3938cbd06da164c42040f581ae03d41678112823754046214113aad201fa07ac113167e03d4077c31501dd044e06b84d9059e001c1278513111247b406380a52ad2044c148824f0a2622248f680c7013e06cc1b6884118e5044e2ed951b04be17e413940cd800e06cc1484015822a00360038c8d192202ec0258b3f0b22003400a8ab10226324c26c80cc8227012c59f8591001a044c23f84831912048c20d8c7f014e384c94084d106da0b02089c1d116e601fa00ac59100022bcc6498015019b384c03fc41b18fd005626884d306ae322a006c1d9000e2cfc006807f0102324415582df002a08344bf8981023631dc1278069130e320400181f104421f843ef88d7116603343024015992200340e8807f01022cfc16f81d90029042e0e3804a802b) (ReplayFast.packedGroup 6 0x134427897031d62090c5b48b632366220c1cd8afd00b2294c18a8b1880b319d41ba8b3280a30f440134041857e405c120402780020104088801d0a2a009c006811509e20a4405b83eb2a921a946e1803d09bd010628a8027001a0dbc2474027804e1454268801d08fe00049a28a7f09e232f41218041158e0c54a808c528083012c02083c9078e0b9c0a485910bc62032020ccbb007332f4025854b0b222d3a013c04b0a2a134400e847f02220024000802702020454057852d2c520ba47818cc8804f0004278950105c9007600e851500a2009c00091df008200e42ba857d0ae2016420b838a80b312941c2829080a30ee40204027827e00042e7401d803a01040138041077201041d384952095007602083b32dfa14cc00e83a70c9900760208379082e0072020c08108fe00040a2813f0082127c25191df00a200f40738d19260a106c070824300122ca4b128aa480a7002413494a880830104028c13f028a00048ef803d01ce173c68c823b00b20cec997404180820144006811109420342028ca7f001901060738041028a000408896931a9a307a020c1430486000401e89350606530c0db80e518dd00e620b92be804f0ee4069401d800204fc2ea400f854e0202006c027001a004c9d18041004e003c00681db00ae0e4c00e891c804f003c5b3800d03b610741d2804b19da2b8466d806903924d52007c00f009500763be8050801f0034007877d072600740139743048600e4028c41d01da004c0ab403983b65d0c04082df00ae00e40288a71265610745364051ae86020432281db2e86020416f966708e100e653c8ae70bc60222013c01d0ec2003c0068057004e01a40e497492bee5d0c1218113083a2e9a013c01d0ec2003c01c800d00ae5d0c121802707ce0144029849524e622c441d862104f101462f1808105be0222013c00f001a5d0c089401d801a003c02b8b692e86020418e803903b6015c2128a672e86090c0408a4f010a191405288b322fa5a844698a5f03e25c64529867505a64e72007c039001a076c003800f0096009c02884252d660072028c027001a001c025803903b6015c02884ad05c21d940e781890e2222ea028c1db00ae2b8a013c00d001e012c0038039004e0b8406c80bc804f001c18d805705665acc20e8b5e801f012c006800f004e076c02b80410915009e03481db00ae0372007c065000e00e400693a3001e01a4013951d17a2121420e8b5a804f003400381db00ae0b5c758800704d202042f58168803b107452d400f800e076c00782e1003a14241e1401da7462074469893d06ed003e0ed805709190036006801d000e009c17093bd001a0074007802707ca001c08082e128c620743ef809a804f0074003800f0202003401c839b004e014416e808100ce1ccc34c966100d5019e003803902020e6c02882dd0102019c035cb450bd6590a033c4872a4101460eb81a0804f0074003800f001a009c033808104d20142033c02707360074003800f001a019c857806b06361c440648a6080d7001c5bb90b72779019e013801d001e17ac75840278c7a0e6c00e80070222003c080800d004e0b7416b86a301021c9416884d100ce4c4cb1688830e621784439806f14b601ac529406f800e0b7404082d100ce0b5c088830d07be01acb318dc3013a0f6c4848b2280d756cc16882cd11da1e441cf872b03d607b4086854507ee0352033c00705ba02041668b452b7e590a013c39328c65c840134051873602040378522803b01ac1b88067001e003401c83931de201441a282eb05e201d403e80950c7a01fc00e847f16da004c078409581020114ad996db07b901f61c98ef1001a003c03583710072014417582f100ea02041a28145012a18f414482d1135a56cc03e8299256e2db4892409587260034007806b06e20144175806700fe5c8400e407f873600e424381c72d4611cc2124075989e121c03f405187263bc4006803900d60dc41cd8067001e0644b49847f00a2199c0408c4f22d601be0e3864508e6299a035c01300ce003c006806b0142090c03781b101e608aa037c1c7033e07441f485e301325a8404481b903e25c6403a406b801a00e4037808100ce003c0358069009e0bac04a8a97049a090c3f88a72812b019c1c9800d0072003c03780811de201ac034804f05d60d140ef831d012a091c0948243055e56440e04095801a00e4007806700de020403581c9063a1d84afb809504862eea04ac0810622090c5c580ad2db501ae122814d04861d8418e831107c201ac20396db068e18f4199867510762342037c067001e003401c83931de24d1417882fb22d23dcc034809508fe090c03780a1048a0f8403585e30e120c5414b8407035a0cca037c06f07d208ac388847081430734085409585e20642033c393059a0644006806705be020404a810f020e4d1400982cd03be0e4c09984a501420a7491f40a1801e0e4c7788243013f0a445598097013e082c2bb853b0a7a1fa429980a307de4bb4162409f825605bc1ac4095801a019c16f808100260b341c981eb0ac20a4203fc39b0072025412e8e152d46510c03f870f26b102561cd80392366138c06488870e66178c46996130e2201fe1218b0280cf0dc41c9839b059a003c006803903225a4c23f80510102313c14796a3048609740334051873600e4857824300a2)))) (q (q (ReplayFast.packedGroup 6 0x19421a837300fb03a4945406582220b3404180570e4a58e431e806500f9020e003827f06320c5cae5831308be166c2c895492a3a2b5a03bc11100fe03bc13f938b0d5e020c04486c500da049c419855d07b21d1400b817300ed02361848745024d022631e92b301de09fc3a3866700fb001c080827f25a20ac4ae4807d0885020e077872504fe4f9a03fc0ef04fe01fc0418089029609fc11e8111272e08ec15b82bd0406025c13f8111093e0b3423f84d1000e14b4046930d1549023613284f109820792041c06d011a03bc13f83d90182020a046c06d07b21fa4932806d07b24c6c6f4928900e603bc13f807f09a20b3400388e3011a023c3628256811f045484193a6811b03bc13f874725660c0c552407f80fe03bc13f808985d61ae203fc0ef04fe01fc044811527cd02261668087893e001c23f808580f252a203fc06d07b21fa4932806d07b21fa4177806d07b24c6c060857d00e603bc13f807f010700f409e833080ff01b41ec92b3060601fc13f93e90c5a426443b407f800e1c945554035a63600d203ec761031101e6025810106962524ac34071933216cc1fe819b0d0d00e65b38b5125ce00e41e4406f86160094196406b85ee0032032c1b7024d0186088800d015d01263b393cc808f090c0fb403b822200de0318427072607dc1cd806500de1d9c03c8037084a299c487890d14a6074453f8b6700762954857815a807719d40e885e3014a1d9c19786e706ea00ec1ce83a30f5e1fd42c4974f00c2031a01bc42700ca01e403781f714fe07341cd87670bc6018c1978b67006e018c023839b0bc60e4c052806b09b2504c18a86071caa3bfc44185cb0122012403892850f32562411b406b873602940e687670bc60e4c1978b2b0cea07ec035888311124a141af91ed116a08dc13e974f018e51642c484fc80d70e6c8579342808f07341cd85e3072601ac05288dd0fe61fdc942880711161ed445896af28265d3c0638f1f0d4e1a5c4a0893f1656023c04882b5008e045a035c39b0ece178c197803785660974218867500d6220c1ba835f07da1b94a80803680f30e6c037876703ee178c03181df065e0bac03e8a7f035a49e45b3873b15de07c4ab195c300f2073403f82b304ba0fb421d80870dce19cc2e1407f8736178c46e87f71116504c2ab8b6e80f30e6c2f1807880fb0bac0184079884a297c46e936f0aad01be0fb8b7700de0bac018806300f22982037c33d07362ddc0318a610eb6072405285e303be2c9403782f100fe2dc4a808b351e92057403e407f87361d6c19e81c9014a178c372815f00fb125c002963516d501be0318c4e80cb109c5b18065078101ae94f839a80cb0e6c9a2969305d6109c08a83710ee607dc2f1806f00ca01ac303406f87360744052811516ce178c0628e550f6a134459086790dbe0c92032c1150ee60e4c032806b89a23862032c0a50bc64d0ca8d8eff11061524942806187e24a8202ec06d01c211042e7402f8cde015c17893ef1b5600341a281df00c6004c68b8257015a157470c80f1002e1d1427392c10a5600bc041405b838a032c1eb92f3034d01667a6821904264322019c0332202459c86a922b22c900c60188013125d00c600e9265085e018c12d402594fe0f541e880cf25560c24018802480a35454093403180020c0200ac05b001900460e28703002229fc003801501ba1b541ae4015abe20b6c04080ab063657c416d808105aa1c0c54a8dc51c0d00460e295f10022001c00a831b14ba0b845704011838a57c40ef92790e760df4476801116c633ec16c8c2e80230714af8804b0b02090c03181f7069e00441e083b705b20e9200fc04b19fa38541dd400980a2009c0a184d1003a11fc0008145093e016401e929d01ce07b409f81070946007c027806703e200c4276805d09e2129ca80816f097a12fc030817d052a002412192790eae01f4121839308fe0194037804b03ee178c1e2806b2a890196121806480fb11fc0fb807599f60ec43f28c2e80df0b8c146915280d74344388922b06a643f2004c0090a5a578a02ec4d1268a0024080852d069620743ef83b10439007e01384a3003a041c09f813303da039c94e803d00b20514000814300d6007c982891b00de127c26884f12a02238403a401f803e128c24f84d12c7600c402e874f09e2540425e84bf11c205f414a8075800e090c93c8757006701d401982d9031a06e454b824b152501d623f8075062a30d416c8d0280eb01d4ad28c6680eb07342878883250a01d416c84231702070c0468c0a80eb2a6c5c6840b04f6501c938406b804e128c00e8107027e07b4073803d00b2051424f8001028611fc4ba8d1900d600c435284ed09e2022c9a2817d001223c417082d5061a3042035c01d020e4a7401e806b00df4d14ad9837280d701640138145093e050c0288f4b1e7600f40738d19027e00744ba84a30932041c94e800109e22384253816f07e6001c9bc92790e72568c29e861707220f14163873700d61c449158e7525b6445c2b3911e80d70b8c7a6828d042642f2033c04f00ce085c8b59169220648ac86b4067a14e426c84b922b215101961a6850b11064a140fb8233278208d405285e304b1016601384a3093200740878145093e000423f80e703da2d9c1b884d108360ff41da8059261a4d140048165249214b4186846e80b3) (q (ReplayFast.packedGroup 6 0x7a004c003000201bc00280030002077c49792790e72016a002c00107aa0004001802506fa001403c82b9081233d4022400580060004012837d0572049c2048092800700041ea800314fe00041e88001000603bc6f380290726065ca4b843f05720d141a180470836015c0448249187e002c2a8836310564904213858105d6018c078911d072a012c2f180050e06022c73e84d12a3601b2002c31d1899000e00083d50002525c00080ef1bce00a400d8017000a002c0cb86d10d22001c166843f0b020e4c177938b25660254093808d0bb600bc61f82490aa20d8c416886f0922074c001400580020f449c5837d0572049a001c04d0095000600280010026008453f80030012001401081df003a4b5c07192ab0b0e00f4043837f07b10026002800f0042000c00281df00a2011c01b92790e760024476804300ce016406d8f3b0e2248ac61a81f3213a086479e40098042000c0ef92790e721cec3ab8047006e58d400280510f66010c6a6806b015200b4032853d0a424aac96f847f001213241ed841b006601b403e84d900ed00160108063000a01240108047000600c40ef815525e633d4b49814f010604740658813010a1be418440498026008400181df24f21ce402380372d3600ec029811f00e61d5c0aa847f00a229fc3d9804b00fa01d403b84d9039a012406f40218042128c00a86d9253a008400a801301f502562c3933a806f08b401b403184fe08b40184081845a027a020c04103ed00ce1168032803b09fc00e406180c2020202ac0550101024e0fb8e290101024613f859a811f0cac0fb408b84fe3862044c27f0595021e13f8754810b09fc2e2408384fe4baa03fc5eb010101f6116834e80f309fc93a407384de0202038c27f163901b611694e080d73a6c0404065845a112202fd5ad0101017613f845e80af08b42294053a84a0202028d3450101011612081f680870a74040403f820e020201dc1eb010100d60878080805f09fc13a402d845a0822010c021005a0064040402d802a00b41e9802103da0444714802f0266039c27691ad047e58040459322805f005401683d3022238a40f68021005e1abc13691ac805f00b41e9801525e6044471481eb03da00848d681210e56080c13580cb005e02d2016c02d00260f6400a92ab02aa1534010801901020a74083837f006a017c8d6402d802a004c0aa802125520a742af83fb2c0246b2010c015000a059c043802101020054002816702aa0674016402f80e20a1a010c015000a0084017849f08fe001c0b38084805f07ac00a8005022238a40b3815525560f64083929d053a0dfc1818035007500861e28015000a4aac0108167253a0a74181802e8077049c03395b31d6100be20087251c0d008600a80050d7500661348006802b004c00c806b0029006600c806300290066077827f002a006408a8057068a000c121802f003a04e401084a50076063c2ae819327de0d9c20a847c80770bac08a827f06c20252017c01501de09fc17586b90032045402b8703000601b40258345005e03dc098929d252625dc16896db0a6e4bb423c80f91dea3e8401d83650b220c4462b403b83d246347cf965d21dd00be00a80ef04fe0bac35c8019022a01b4001804b068a0d0c07892b327160174017811500ae09fc04a8c3f26d60ba2010c1151c31006600a82f701de000c00a806d04fe006401086672c5e307a010ccbd0cde100c05184690b820c741b24019802a000c0778057197a02cc025827f05d613d418e814914b22a4412187f103ed005600a8003059a024c0ed804b00ca010a00ac00301de09fc00c801d026204f40108015095600f41144021800603bc1668045017e006409e80ef04fe098c0019435253a00f407385cf02220be416880208033000c077878500a200fc006835505de006424d86cb0656205200cd38b0956006401d403f80ae003401f8319000d014600180ef059a014402580532566019623f810480a709fcaf692d1125101460778003008b09fc02b95ec80771fa409340038026000c03180ef04fe00ec001801d154e51543a684a3093e0b340cc84d108fe001c2968053008a049cb038c48808b0b34268847f000e14b413f801d047a01cc0c983b1008900ee0de800380ca0d1400180ef04fe128c01d855d0486106c1b4403b81de000c032849f094600ec175827f003a11fc03f8051048607dc1a7831d00ee56cc07e40778096007c2c88d028077090c01d406581de000c251849f000e11fc166807900a5017607586368007000c1a1806501de09fc02e406580060bdc001806500fe03bc03683d9068a0d0c13f938b05d603c40a8864725860b2c121803b00a213cc19b921d0b65014602281e705c60a4cadb82171e55000e03f811100da000c1ec8077253a4a4c01e853300a210d403e89a080a301dc94e805080ef001c03284d1059a01b447183d900fe03bc13f8077000604449c581270d5e17dc21a92271066157400b8381072101de077827f0e8e4e2c959808d1549014616680ef00fe0444041805700ca001c13f84d12b66238c55286f500a10196077827f00ca0d0c03b805d8486017203bc0ef00ca0d141a1807f00da389c13f82eb05ee03c432392c30576386413f84f3008a30fc88e8d73189a3ccc1d882171829019603b811100fe03bc0368003253a4a4c01e83d90a66) (ReplayFast.packedGroup 3 0x77c23f92790e7600e40058749091e00fc09980808017004c497804300d5002600280130006059c0008a7f022a001c64b8cbd05aa4d7c03f82e4800b004c0018001001a001402a84a100bd00160008013001a29fc20487850006024c0208007022a059c00482d50016003ca80863505360012007ca9d06360c3c546400b8026003453f8003022a059c03f8e0680130004009800d08121e1408a800302ce3ac485795010c6a00162789553011e0692001c013002a000403d8409060e525c9c58040800300041ea8009000601e40004003800a011c00080030f660024b49803507a2077cb1a80250b0207741fe8011189a))) (q (ReplayFast.packedGroup 2 0x1a402e400b94fe102400280130006000404987850082008c047849b1e890026009804f0056526c3f687ab105e05b489f84011c42458a002c013000600040b380050012003400c9693008e00c403882df0691002608a8a7f000e0b6c04840058026000c0b38001007600140048ef100c25a4c3d98191008e) (q (ReplayFast.packedGroup 1 0x57c2004c001000e00347788003000a10241b091691fe6002486b40078026000c0b38001022a29fca748a7f000e0454009800302ce0014027800b0122) (ReplayFast.packedGroup 0 0x7001a00040098003000a0024b4987b3032232f43a4929d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35191 : (runProg 6 (evenMask 217) (s35191,get4 s35191 0) p35191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h42 h76 h82 h84 h86 h88 h94 h102 h104 h106
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R Z6998 u70 70),(R u1 Z3 1)⟩,⟨Z941,Z4825,Z941,Z941⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5573,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2870,Z6282,Z2870,Z2870⟩⟩,⟨⟨Z194,Z3756,(R Z7161 u118 118),Z194⟩,⟨(R u30 Z1289 30),Z5105,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2247,Z5728,Z2247,Z2247⟩,⟨(R u127 Z3050 127),Z6536,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4020,Z7574,(R Z484 u42 42)⟩,⟨Z1492,(R Z5218 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5851 u42 42) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,Z6699,Z3175,Z3175⟩⟩,⟨⟨Z686,Z4539,Z7747,Z686⟩,⟨Z1799,Z5431,Z1799,Z1799⟩,⟨Z2647,(R Z6078 u70 70),Z2647,Z2647⟩,⟨Z3317,Z6844,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7032 u70 70) u118 118),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),(R (R Z4852 u42 42) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5607,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6320 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3795,Z7333,(R u15 Z302 15)⟩,⟨Z1324,Z5128,Z1324,Z1324⟩,⟨(R u76 Z2287 76),Z5749,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4163 u42 42) u106 106),Z7611,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u49 Z2510 49),(R Z5954 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3226 u94 94),(R Z6727 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4665 u42 42) u106 106),(R Z7789 u118 118),(R u15 Z730 15)⟩,⟨Z1832,(R (R Z5481 u42 42) u106 106),Z1832,Z1832⟩,⟨Z2681,(R Z6100 u70 70),Z2681,Z2681⟩,⟨Z3357,(R Z6876 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3656,(R Z7081 u85 85),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1181 u85 85),(R (R Z4888 u42 42) u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2102,Z5653,Z2102,Z2102⟩,⟨Z2969,Z6410,Z2969,Z2969⟩⟩,⟨⟨(R Z375 u40 40),Z3841,Z7389,(R Z375 u40 40)⟩,⟨Z1381,(R (R Z5150 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2331,Z5778,Z2331,Z2331⟩,⟨Z3108,Z6612,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z605 76),(R Z4251 u84 84),(R Z7650 u118 118),(R u76 Z605 76)⟩,⟨(R Z1631 u24 24),(R Z5262 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z5996,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),Z6769,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4756,Z7843,(R u79 Z753 79)⟩,⟨Z1853,Z5509,Z1853,Z1853⟩,⟨(R u49 Z2718 49),Z6140,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3415,(R (R Z6899 u70 70) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7128,(R u65 Z130 65)⟩,⟨Z1256,(R Z5069 u84 84),Z1256,Z1256⟩,⟨Z2198,(R (R Z5692 u42 42) u106 106),Z2198,Z2198⟩,⟨Z3009,Z6456,Z3009,Z3009⟩⟩,⟨⟨Z429,Z3871,(R Z7449 u85 85),Z429⟩,⟨Z1412,(R (R Z5176 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u102 Z2376 102),Z5828,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3125 63),Z6674,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4396 u42 42) u106 106),Z7681,(R u15 Z630 15)⟩,⟨(R Z1735 u38 38),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,(R Z6032 u70 70),Z2594,Z2594⟩,⟨(R u63 Z3269 63),Z6815,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4778 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1887,Z5539,Z1887,Z1887⟩,⟨(R u63 Z2814 63),Z6168,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3512,(R Z6967 u70 70),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R Z7006 u70 70),(R u1 Z7 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4831 u42 42) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1990,Z5588,Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),Z6291,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z7166,(R u65 Z233 65)⟩,⟨(R u30 Z1295 30),Z5112,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R Z2263 u42 42),(R (R Z5732 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,Z4036,Z7589,Z491⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5224 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2470,Z5864,Z2470,Z2470⟩,⟨(R u30 Z3186 30),(R Z6704 u118 118),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u30 Z690 30),Z4576,Z7758,(R u30 Z690 30)⟩,⟨Z1812,(R (R Z5447 u42 42) u106 106),Z1812,Z1812⟩,⟨Z2658,(R Z6083 u70 70),Z2658,Z2658⟩,⟨Z3321,Z6850,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7036 u70 70) u118 118),Z35⟩,⟨(R Z1046 u22 22),Z4856,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5615,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6334 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3814,Z7342,(R u15 Z320 15)⟩,⟨(R Z1337 u94 94),Z5136,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2300,(R (R Z5761 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),(R Z4196 u84 84),Z7626,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z5959,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),(R Z6733 u85 85),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4684,Z7795,(R u15 Z741 15)⟩,⟨(R Z1840 u40 40),(R (R Z5488 u42 42) u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2694,(R Z6110 u85 85),Z2694,Z2694⟩,⟨Z3376,Z6880,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,Z7099,(R u1 Z91 1)⟩,⟨(R u88 Z1218 88),Z4900,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z5659,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),Z6428,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3847,Z7396,(R (R Z379 u24 24) u40 40)⟩,⟨Z1392,Z5154,Z1392,Z1392⟩,⟨Z2342,Z5784,Z2342,Z2342⟩,⟨Z3112,(R Z6623 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z609 76),Z4340,Z7657,(R u76 Z609 76)⟩,⟨Z1659,(R Z5266 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z6008,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z6776,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4762,Z7847,(R u15 Z760 15)⟩,⟨(R u104 Z1857 104),(R (R Z5514 u42 42) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6152,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3460,(R Z6923 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3724,Z7134,Z160⟩,⟨Z1262,Z5090,Z1262,Z1262⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨(R Z3015 u106 106),Z6474,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7458 u85 85),(R u65 Z441 65)⟩,⟨Z1424,Z5185,Z1424,Z1424⟩,⟨(R u102 Z2383 102),(R (R Z5839 u42 42) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3137 63),(R Z6681 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R Z7685 u118 118),(R u79 Z647 79)⟩,⟨(R u102 Z1751 102),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2598 49),(R (R Z6042 u70 70) u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),Z6820,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z5545,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6244,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3521,(R Z6972 u70 70),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R Z7022 u70 70),(R u1 Z12 1)⟩,⟨(R Z969 u81 81),Z4838,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2004 104),Z5596,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),(R Z6302 u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z258,Z3765,(R Z7170 u118 118),Z258⟩,⟨Z1304,Z5117,Z1304,Z1304⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z5736 u42 42) u106 106),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3071,Z6558,Z3071,Z3071⟩⟩,⟨⟨Z502,(R Z4124 u84 84),Z7594,Z502⟩,⟨(R u30 Z1506 30),(R Z5229 u84 84),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2478 u40 40),Z5870,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u30 Z3195 30),(R Z6711 u118 118),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4636,Z7762,(R (R Z718 u70 70) u94 94)⟩,⟨Z1817,Z5454,Z1817,Z1817⟩,⟨Z2665,(R Z6090 u70 70),Z2665,Z2665⟩,⟨Z3325,(R Z6854 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7067,(R u1 Z40 1)⟩,⟨Z1142,Z4866,Z1142,Z1142⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5635 u42 42) u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6340 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,(R Z7360 u118 118),(R u79 Z341 79)⟩,⟨Z1363,(R (R Z5141 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2313,Z5767,Z2313,Z2313⟩,⟨Z3096,Z6592,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z594 76),(R Z4224 u84 84),Z7631,(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5250 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R Z5970 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),Z6739,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4713,(R Z7810 u118 118),(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),(R (R Z5492 u42 42) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2698 u84 84),Z6122,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3394,(R (R Z6886 u70 70) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R Z7105 u118 118),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),(R Z5059 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2130 u106 106),Z5664,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2990 u42 42),Z6436,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z406,Z3858,(R Z7426 u85 85),Z406⟩,⟨Z1396,Z5166,Z1396,Z1396⟩,⟨Z2348,Z5788,Z2348,Z2348⟩,⟨Z3117,Z6654,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z613 76),Z4356,Z7664,(R u76 Z613 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5273 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6022 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R Z6783 u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4767,(R Z7851 u118 118),(R u15 Z767 15)⟩,⟨(R u104 Z1861 104),Z5522,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2775 u22 22),Z6159,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3467,(R (R Z6934 u70 70) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3732,Z7140,(R Z165 u12 12)⟩,⟨Z1268,Z5096,Z1268,Z1268⟩,⟨Z2229,Z5709,Z2229,Z2229⟩,⟨(R u63 Z3019 63),Z6482,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R (R Z7481 u85 85) u118 118),(R u65 Z450 65)⟩,⟨(R u76 Z1432 76),Z5190,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2397 u106 106),(R (R Z5843 u42 42) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3152 127),Z6686,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4476,Z7736,(R u79 Z658 79)⟩,⟨Z1783,(R Z5303 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R Z6054 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),Z6825,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z917,(R (R Z4806 u42 42) u106 106),Z917,Z917⟩,⟨(R u102 Z1905 102),(R (R Z5559 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3536,(R Z6978 u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7028 u70 70),(R u65 Z20 65)⟩,⟨Z990,Z4847,Z990,Z990⟩,⟨Z2029,(R (R Z5601 u42 42) u106 106),Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R Z6312 u85 85),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3773,(R Z7304 u85 85),(R (R Z271 u22 22) u38 38)⟩,⟨Z1317,Z5124,Z1317,Z1317⟩,⟨(R u76 Z2277 76),Z5744,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3081,(R Z6563 u118 118),Z3081,Z3081⟩⟩,⟨⟨(R u15 Z525 15),Z4144,Z7602,(R u15 Z525 15)⟩,⟨(R u30 Z1513 30),(R Z5235 u84 84),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u104 Z2497 104),Z5890,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3209,(R Z6718 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4652 u42 42) u106 106),Z7767,(R (R Z722 u70 70) u94 94)⟩,⟨Z1822,Z5463,Z1822,Z1822⟩,⟨Z2670,(R (R Z6095 u70 70) u118 118),Z2670,Z2670⟩,⟨Z3351,Z6869,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3647,(R Z7074 u85 85),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1154 u24 24),(R (R Z4884 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,Z5648,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6347 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z3831,Z7369,Z349⟩,⟨Z1370,Z5145,Z1370,Z1370⟩,⟨Z2326,(R (R Z5771 u42 42) u106 106),Z2326,Z2326⟩,⟨Z3101,Z6600,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z601 76),(R Z4240 u84 84),Z7646,(R u76 Z601 76)⟩,⟨Z1606,(R Z5257 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z5982,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),Z6747,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4751 u84 84),(R Z7835 u118 118),(R u79 Z749 79)⟩,⟨(R u104 Z1849 104),Z5504,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2707 49),Z6132,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3403,(R Z6893 u70 70),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,Z7114,(R u65 Z126 65)⟩,⟨Z1238,(R Z5063 u84 84),Z1238,Z1238⟩,⟨Z2135,Z5671,Z2135,Z2135⟩,⟨Z2998,(R Z6444 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z421 1),Z3863,(R Z7433 u85 85),(R u1 Z421 1)⟩,⟨Z1403,(R (R Z5172 u42 42) u106 106),Z1403,Z1403⟩,⟨Z2364,(R (R Z5820 u42 42) u106 106),Z2364,Z2364⟩,⟨Z3121,Z6664,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z617 76),Z4383,Z7677,(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6027,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3265 63),(R (R Z6791 u85 85) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4772 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1868,Z5531,Z1868,Z1868⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6163 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3505,(R Z6959 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3742,Z7147,(R u76 Z178 76)⟩,⟨(R Z1285 u81 81),Z5101,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2238,Z5714,Z2238,Z2238⟩,⟨(R u63 Z3031 63),Z6491,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z480 u12 12),Z3992,(R Z7487 u85 85),(R Z480 u12 12)⟩,⟨(R Z1442 u84 84),(R Z5210 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5847 u42 42) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6691,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R (R Z4525 u42 42) u106 106),Z7740,Z671⟩,⟨Z1789,(R Z5310 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R Z6064 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),Z6839,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z926,Z4815,Z926,Z926⟩,⟨Z1923,(R (R Z5568 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3543,(R Z6992 u70 70),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R (R Z6999 u70 70) u118 118),(R u1 Z4 1)⟩,⟨Z960,Z4826,Z960,Z960⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5574,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R Z2880 u40 40),(R Z6286 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,Z7163,(R u1 Z200 1)⟩,⟨Z1291,Z5107,Z1291,Z1291⟩,⟨Z2248,Z5729,Z2248,Z2248⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4024 u42 42) u106 106),Z7575,(R (R Z485 u12 12) u42 42)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5221 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5852 u42 42) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,Z6700,Z3177,Z3177⟩⟩,⟨⟨(R u30 Z687 30),Z4560,Z7754,(R u30 Z687 30)⟩,⟨Z1800,(R (R Z5436 u42 42) u106 106),Z1800,Z1800⟩,⟨Z2652,(R Z6079 u70 70),Z2652,Z2652⟩,⟨Z3318,Z6845,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7033 u70 70),(R u65 Z27 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4853,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z2063 104),(R (R Z5610 u42 42) u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2930 49),(R Z6328 u85 85),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,Z7338,(R u15 Z305 15)⟩,⟨(R u82 Z1328 82),(R (R Z5131 u42 42) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u76 Z2288 76),Z5750,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3087,Z6571,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4164 u42 42) u106 106),Z7618,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5242 u84 84),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u49 Z2511 49),(R Z5955 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6728 u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4668 u42 42) u106 106),Z7791,(R u15 Z732 15)⟩,⟨Z1833,Z5484,Z1833,Z1833⟩,⟨Z2684,Z6106,Z2684,Z2684⟩,⟨Z3359,Z6877,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7095,Z88⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4893,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2104 u42 42),Z5655,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2976,Z6412,Z2976,Z2976⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3842,(R Z7390 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1388,Z5151,Z1388,Z1388⟩,⟨Z2338,Z5779,Z2338,Z2338⟩,⟨Z3109,Z6615,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z606 76),Z4320,Z7651,(R u76 Z606 76)⟩,⟨(R u88 Z1649 88),(R Z5263 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2537 113),Z5999,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z6770,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R Z7844 u118 118),(R u79 Z754 79)⟩,⟨Z1854,Z5510,Z1854,Z1854⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,(R Z6900 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z7129,Z139⟩,⟨Z1257,(R Z5070 u84 84),Z1257,Z1257⟩,⟨Z2204,Z5696,Z2204,Z2204⟩,⟨(R Z3012 u106 106),Z6460,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R Z7450 u85 85),(R u65 Z434 65)⟩,⟨(R Z1420 u12 12),(R (R Z5177 u42 42) u106 106),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2377,Z5833,Z2377,Z2377⟩,⟨(R u63 Z3126 63),Z6675,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4408,Z7682,(R u15 Z634 15)⟩,⟨(R Z1736 u42 42),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2595 49),(R Z6038 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),(R Z6816 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4779 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z5541,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6234 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3514,(R Z6968 u70 70),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R Z7008 u70 70),(R u1 Z8 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z4834,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1999 u40 40),Z5590,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6292,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,Z7167,(R u65 Z238 65)⟩,⟨Z1298,Z5114,Z1298,Z1298⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5733 u42 42) u106 106),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3062 127),Z6552,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4040,Z7591,(R u76 Z496 76)⟩,⟨(R u30 Z1501 30),(R Z5225 u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2475 u40 40),Z5866,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u30 Z3190 30),Z6706,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u30 Z691 30),Z4580,Z7759,(R u30 Z691 30)⟩,⟨Z1813,Z5450,Z1813,Z1813⟩,⟨Z2660,(R Z6084 u70 70),Z2660,Z2660⟩,⟨Z3322,Z6851,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7055,(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),Z4857,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5625 u42 42) u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6335 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3816,Z7353,(R u79 Z328 79)⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨Z2303,Z5763,Z2303,Z2303⟩,⟨Z3093,Z6587,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4204 u84 84),(R Z7628 u118 118),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5246 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z5960,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),Z6735,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R Z7796 u118 118),(R u79 Z742 79)⟩,⟨(R Z1841 u40 40),(R (R Z5489 u42 42) u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2695 u84 84),(R Z6112 u85 85),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3378,(R Z6881 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,Z7102,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4901,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2121,Z5660,Z2121,Z2121⟩,⟨Z2987,Z6430,Z2987,Z2987⟩⟩,⟨⟨(R u104 Z386 104),Z3848,(R Z7397 u118 118),(R u104 Z386 104)⟩,⟨Z1393,Z5155,Z1393,Z1393⟩,⟨Z2344,Z5785,Z2344,Z2344⟩,⟨Z3113,(R Z6624 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4341 u42 42) u106 106),(R Z7658 u118 118),(R u76 Z610 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5267 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6015,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),(R Z6777 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4764,(R Z7848 u118 118),(R u15 Z761 15)⟩,⟨Z1858,Z5518,Z1858,Z1858⟩,⟨Z2755,Z6155,Z2755,Z2755⟩,⟨Z3462,(R Z6928 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3725,(R Z7135 u118 118),(R Z162 u12 12)⟩,⟨Z1264,Z5091,Z1264,Z1264⟩,⟨Z2217,Z5705,Z2217,Z2217⟩,⟨(R Z3016 u106 106),Z6476,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R Z7465 u85 85),(R u65 Z446 65)⟩,⟨(R u76 Z1426 76),Z5187,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2388 102),(R (R Z5840 u42 42) u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3140 63),(R Z6682 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4444 u42 42) u106 106),Z7686,(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),(R Z5299 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),(R (R Z6044 u70 70) u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),Z6821,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4800,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u102 Z1899 102),Z5547,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6246,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3522,(R Z6973 u70 70),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R (R Z7025 u70 70) u118 118),(R u1 Z15 1)⟩,⟨Z978,Z4839,Z978,Z978⟩,⟨(R u104 Z2007 104),Z5597,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6304 u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z268 u22 22),Z3767,Z7171,(R Z268 u22 22)⟩,⟨(R u30 Z1307 30),Z5119,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2274,(R (R Z5737 u42 42) u106 106),Z2274,Z2274⟩,⟨Z3073,Z6559,Z3073,Z3073⟩⟩,⟨⟨(R Z510 u106 106),Z4132,(R Z7595 u118 118),(R Z510 u106 106)⟩,⟨(R u30 Z1507 30),(R Z5231 u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2479 u40 40),Z5871,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u30 Z3196 30),(R Z6712 u118 118),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R Z719 u70 70),Z4640,Z7763,(R Z719 u70 70)⟩,⟨Z1818,(R (R Z5457 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2666,(R Z6091 u70 70),Z2666,Z2666⟩,⟨Z3326,Z6855,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7069 u85 85),(R u1 Z42 1)⟩,⟨(R Z1150 u24 24),Z4867,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2073 104),(R (R Z5636 u42 42) u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,Z7361,(R u79 Z343 79)⟩,⟨Z1364,Z5142,Z1364,Z1364⟩,⟨Z2316,(R (R Z5768 u42 42) u106 106),Z2316,Z2316⟩,⟨Z3097,(R Z6595 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z7632 u118 118),(R u76 Z595 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z5978,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z6744,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4715,Z7811,(R u79 Z746 79)⟩,⟨Z1846,(R (R Z5493 u42 42) u106 106),Z1846,Z1846⟩,⟨(R Z2699 u84 84),Z6124,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3395,(R Z6888 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z7106,(R u65 Z116 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5060 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2131 u106 106),Z5668,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2991 u42 42),Z6438,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7429 u85 85),(R u1 Z414 1)⟩,⟨Z1398,Z5168,Z1398,Z1398⟩,⟨Z2351,(R (R Z5817 u42 42) u106 106),Z2351,Z2351⟩,⟨Z3118,Z6656,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z614 76),Z4360,Z7666,(R u76 Z614 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5274 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6023 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3261 127),(R Z6784 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4769 u84 84),(R Z7852 u118 118),(R u15 Z768 15)⟩,⟨(R u104 Z1862 104),(R (R Z5525 u42 42) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6160,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3498,(R (R Z6943 u70 70) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3733,Z7142,(R Z167 u12 12)⟩,⟨Z1273,Z5098,Z1273,Z1273⟩,⟨Z2235,(R (R Z5710 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R Z6486 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3946 u42 42) u106 106),(R Z7482 u85 85),(R u65 Z452 65)⟩,⟨Z1433,Z5191,Z1433,Z1433⟩,⟨Z2401,(R (R Z5844 u42 42) u106 106),Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z6687,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4488 u42 42) u106 106),Z7737,(R u79 Z659 79)⟩,⟨Z1786,(R Z5307 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2624 113),(R Z6056 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),Z6826,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z922,Z4809,Z922,Z922⟩,⟨(R u102 Z1906 102),Z5565,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),Z6256,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3539,(R Z6979 u70 70),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z7029 u70 70) u118 118),(R u65 Z21 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z4848,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5604,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6314 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3774,Z7320,(R (R Z272 u22 22) u38 38)⟩,⟨Z1318,Z5125,Z1318,Z1318⟩,⟨(R u76 Z2278 76),Z5746,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3082,(R Z6564 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),Z4152,Z7604,(R u15 Z531 15)⟩,⟨(R u30 Z1516 30),(R Z5236 u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u104 Z2498 104),Z5915,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3215,(R Z6719 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4656 u42 42) u106 106),(R Z7768 u118 118),(R (R Z723 u70 70) u94 94)⟩,⟨Z1826,(R (R Z5466 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2671,(R (R Z6096 u70 70) u118 118),Z2671,Z2671⟩,⟨Z3352,Z6871,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z7078 u85 85),(R u65 Z65 65)⟩,⟨(R u88 Z1161 88),(R (R Z4885 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,Z5649,Z2095,Z2095⟩,⟨Z2961,(R Z6348 u85 85),Z2961,Z2961⟩⟩,⟨⟨Z353,Z3832,Z7372,Z353⟩,⟨Z1371,Z5146,Z1371,Z1371⟩,⟨Z2327,(R (R Z5772 u42 42) u106 106),Z2327,Z2327⟩,⟨Z3105,Z6607,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z602 76),(R Z4244 u84 84),Z7647,(R u76 Z602 76)⟩,⟨(R u30 Z1618 30),(R Z5258 u84 84),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u113 Z2530 113),Z5990,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z6764 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4753,Z7836,(R u79 Z750 79)⟩,⟨(R u104 Z1850 104),Z5505,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2712 49),Z6135,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3408,(R Z6896 u70 70),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z7115,(R u65 Z127 65)⟩,⟨Z1248,(R Z5065 u84 84),Z1248,Z1248⟩,⟨Z2189,(R (R Z5689 u42 42) u106 106),Z2189,Z2189⟩,⟨Z3002,Z6446,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),Z3864,(R Z7444 u85 85),(R u1 Z423 1)⟩,⟨Z1405,(R (R Z5173 u42 42) u106 106),Z1405,Z1405⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5821 u42 42) u106 106),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3122,(R Z6667 u118 118),Z3122,Z3122⟩⟩,⟨⟨Z618,Z4392,Z7678,Z618⟩,⟨Z1712,(R Z5286 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6028,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),Z6806,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4773 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨Z2806,(R Z6164 u118 118),Z2806,Z2806⟩,⟨Z3506,(R Z6961 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3745,Z7149,(R u76 Z182 76)⟩,⟨(R Z1286 u81 81),Z5102,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2240,Z5715,Z2240,Z2240⟩,⟨(R u63 Z3037 63),Z6492,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4000,(R (R Z7488 u85 85) u118 118),(R (R Z481 u12 12) u42 42)⟩,⟨Z1447,(R Z5211 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5848 u42 42) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6692,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4527 u42 42) u106 106),Z7742,(R u30 Z679 30)⟩,⟨Z1791,(R Z5312 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R Z6067 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3299 127),Z6840,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z934,Z4816,Z934,Z934⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5569 u42 42) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2855,Z6276,Z2855,Z2855⟩,⟨Z3553,(R Z6993 u70 70),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7000 u70 70),(R u1 Z5 1)⟩,⟨Z961,Z4827,Z961,Z961⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6288 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,Z7164,(R u1 Z201 1)⟩,⟨Z1292,(R (R Z5108 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2250,Z5730,Z2250,Z2250⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4028,Z7577,(R u76 Z486 76)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5222 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2454,Z5855,Z2454,Z2454⟩,⟨(R u30 Z3184 30),(R Z6702 u118 118),(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4564 u42 42) u106 106),Z7756,(R u30 Z688 30)⟩,⟨Z1808,Z5443,Z1808,Z1808⟩,⟨Z2654,(R Z6080 u70 70),Z2654,Z2654⟩,⟨Z3319,(R Z6846 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z7034 u70 70) u118 118),(R u65 Z28 65)⟩,⟨Z1038,Z4854,Z1038,Z1038⟩,⟨(R u104 Z2066 104),Z5613,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2932 49),(R Z6330 u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,Z7340,(R u15 Z308 15)⟩,⟨(R u82 Z1329 82),Z5134,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2289 u106 106),Z5751,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3088,Z6572,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z550 79),Z4168,Z7624,(R u79 Z550 79)⟩,⟨(R u30 (R Z1526 u22 22) 30),(R Z5243 u84 84),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u49 Z2513 49),(R Z5956 u70 70),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z6729 u70 70) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4672 u42 42) u106 106),(R Z7792 u118 118),(R u15 Z735 15)⟩,⟨Z1834,Z5486,Z1834,Z1834⟩,⟨Z2685,Z6107,Z2685,Z2685⟩,⟨Z3372,Z6878,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,Z7097,(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4898,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2105 u42 42),(R (R Z5656 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2978,Z6414,Z2978,Z2978⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3843,Z7392,(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,Z5152,Z1389,Z1389⟩,⟨Z2339,Z5781,Z2339,Z2339⟩,⟨Z3110,Z6616,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z607 76),Z4324,Z7655,(R u76 Z607 76)⟩,⟨(R u88 Z1650 88),(R Z5264 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6000,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3254 127),Z6774,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4758,Z7845,(R u79 Z755 79)⟩,⟨(R u104 Z1855 104),Z5511,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2738 113),Z6150,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3418,(R Z6920 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z7132,Z141⟩,⟨Z1259,(R Z5071 u84 84),Z1259,Z1259⟩,⟨Z2210,Z5701,Z2210,Z2210⟩,⟨Z3013,Z6464,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R (R Z7451 u85 85) u118 118),(R u65 Z437 65)⟩,⟨Z1421,Z5181,Z1421,Z1421⟩,⟨Z2378,Z5834,Z2378,Z2378⟩,⟨(R u63 Z3127 63),Z6676,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4412,(R Z7683 u118 118),(R u79 Z645 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5295 u42 42) u84 84) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2596 49),(R Z6039 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),Z6817,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4780 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z5543,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6236 u85 85),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3515,(R (R Z6969 u70 70) u118 118),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3587,(R Z7013 u70 70),(R u1 Z9 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z4836,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2001 u40 40),Z5594,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),(R Z6298 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3763,(R Z7168 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨(R u30 Z1300 30),Z5115,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z5734 u42 42) u106 106),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u127 Z3063 127),Z6555,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4121 u84 84),Z7592,(R u76 Z497 76)⟩,⟨(R u30 Z1503 30),(R Z5227 u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2476 u40 40),Z5868,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3191,Z6707,Z3191,Z3191⟩⟩,⟨⟨Z704,(R (R Z4624 u42 42) u106 106),Z7760,Z704⟩,⟨Z1814,Z5452,Z1814,Z1814⟩,⟨Z2663,(R Z6087 u70 70),Z2663,Z2663⟩,⟨Z3323,Z6852,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7064,(R u1 Z37 1)⟩,⟨Z1129,Z4858,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5630,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6336 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,Z7357,(R u79 Z331 79)⟩,⟨Z1343,Z5138,Z1343,Z1343⟩,⟨Z2304,Z5764,Z2304,Z2304⟩,⟨Z3094,Z6588,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),(R Z4212 u84 84),Z7629,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5247 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2520 49),Z5966,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3234 63),Z6736,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4696,Z7803,(R u79 Z743 79)⟩,⟨(R Z1843 u40 40),(R (R Z5490 u42 42) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2696 u84 84),Z6118,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3380,Z6882,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,Z7103,(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4903,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2122,Z5661,Z2122,Z2122⟩,⟨(R Z2988 u42 42),Z6432,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3849,(R Z7422 u85 85),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1394,Z5156,Z1394,Z1394⟩,⟨Z2345,Z5786,Z2345,Z2345⟩,⟨Z3114,Z6627,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4343 u42 42) u106 106),Z7659,(R u76 Z611 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5269 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6016,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),Z6778,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4765,(R Z7849 u118 118),(R u15 Z762 15)⟩,⟨Z1859,Z5520,Z1859,Z1859⟩,⟨Z2764,Z6156,Z2764,Z2764⟩,⟨Z3463,(R Z6929 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3726,Z7136,(R Z163 u12 12)⟩,⟨Z1265,Z5094,Z1265,Z1265⟩,⟨Z2218,Z5706,Z2218,Z2218⟩,⟨(R Z3017 u106 106),Z6479,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R Z7467 u85 85),(R u65 Z447 65)⟩,⟨Z1427,Z5188,Z1427,Z1427⟩,⟨(R u102 Z2389 102),(R (R Z5841 u42 42) u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3149,(R Z6683 u118 118),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z656 79),Z4456,(R Z7687 u118 118),(R u79 Z656 79)⟩,⟨Z1765,(R Z5301 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R Z6050 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),Z6823,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z4802,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u102 Z1900 102),Z5548,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2837 127),Z6248,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3524,(R Z6976 u70 70),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3603,(R Z7026 u70 70),(R u1 Z18 1)⟩,⟨Z979,(R (R Z4842 u42 42) u106 106),Z979,Z979⟩,⟨(R u104 Z2009 104),Z5598,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6310 u85 85),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z269 u38 38),Z3769,(R Z7172 u118 118),(R Z269 u38 38)⟩,⟨(R Z1312 u18 18),(R (R Z5120 u42 42) u106 106),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u76 Z2275 76),Z5740,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3074,Z6560,Z3074,Z3074⟩⟩,⟨⟨Z512,Z4135,Z7596,Z512⟩,⟨(R u30 Z1510 30),(R Z5232 u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u104 Z2491 104),Z5872,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u30 Z3197 30),(R Z6713 u70 70),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R Z720 u94 94),Z4648,(R Z7764 u118 118),(R Z720 u94 94)⟩,⟨Z1820,Z5461,Z1820,Z1820⟩,⟨Z2667,(R Z6092 u70 70),Z2667,Z2667⟩,⟨Z3327,Z6860,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7070 u85 85),(R u1 Z44 1)⟩,⟨(R Z1151 u24 24),Z4880,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2076 104),(R (R Z5637 u42 42) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2955 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7365,(R u79 Z344 79)⟩,⟨Z1366,Z5143,Z1366,Z1366⟩,⟨Z2318,(R (R Z5769 u42 42) u106 106),Z2318,Z2318⟩,⟨Z3099,(R Z6596 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z599 76),(R Z4232 u84 84),Z7643,(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5254 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z5980,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z6745,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R Z7813 u118 118),(R u79 Z747 79)⟩,⟨Z1847,Z5501,Z1847,Z1847⟩,⟨Z2700,Z6130,Z2700,Z2700⟩,⟨Z3397,(R Z6889 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,Z7108,(R u65 Z117 65)⟩,⟨Z1235,(R Z5061 u84 84),Z1235,Z1235⟩,⟨(R Z2133 u106 106),Z5669,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6440,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R Z7430 u85 85),(R u1 Z415 1)⟩,⟨Z1399,Z5170,Z1399,Z1399⟩,⟨Z2352,(R (R Z5818 u42 42) u106 106),Z2352,Z2352⟩,⟨Z3119,Z6659,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z615 76),Z4364,Z7673,(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5275 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6024 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),(R Z6785 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4770 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z1863 104),Z5528,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6161 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3500,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3735,(R Z7143 u118 118),(R u76 Z172 76)⟩,⟨(R Z1282 u81 81),Z5099,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2236,Z5711,Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R Z6488 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z3980,(R Z7485 u85 85),Z455⟩,⟨(R u76 Z1436 76),Z5192,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5845 u42 42) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),Z6688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4500,Z7738,(R u79 Z660 79)⟩,⟨Z1787,(R Z5308 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2632 113),(R Z6062 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R Z6827 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z923,Z4811,Z923,Z923⟩,⟨(R u102 Z1907 102),(R (R Z5566 u42 42) u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2849 127),Z6260,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3540,(R (R Z6980 u70 70) u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7030 u70 70),(R u65 Z23 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z4849,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5605,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6316 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3793,Z7329,(R (R Z273 u22 22) u38 38)⟩,⟨(R u82 Z1322 82),Z5126,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2285,Z5747,Z2285,Z2285⟩,⟨Z3083,Z6566,Z3083,Z3083⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4160,Z7607,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u30 Z1519 30),(R Z5237 u84 84),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2503,Z5918,Z2503,Z2503⟩,⟨(R Z3224 u118 118),(R Z6721 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4660 u42 42) u106 106),Z7787,(R u15 Z727 15)⟩,⟨Z1827,Z5471,Z1827,Z1827⟩,⟨Z2678,(R Z6098 u70 70),Z2678,Z2678⟩,⟨Z3353,Z6874,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3651,(R Z7079 u85 85),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 Z1162 88),(R (R Z4886 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,Z5650,Z2096,Z2096⟩,⟨Z2965,Z6402,Z2965,Z2965⟩⟩,⟨⟨Z354,Z3837,Z7376,Z354⟩,⟨Z1375,Z5147,Z1375,Z1375⟩,⟨Z2328,(R (R Z5773 u42 42) u106 106),Z2328,Z2328⟩,⟨Z3106,Z6608,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z603 76),(R Z4248 u84 84),Z7648,(R u76 Z603 76)⟩,⟨(R u30 Z1619 30),(R Z5260 u84 84),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u113 Z2531 113),Z5992,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z6766,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4754,Z7841,(R u79 Z751 79)⟩,⟨(R u104 Z1851 104),Z5506,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2713 49),Z6136,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3412,(R Z6897 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R Z7116 u118 118),(R u65 Z128 65)⟩,⟨Z1251,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1251,Z1251⟩,⟨Z2191,(R (R Z5690 u42 42) u106 106),Z2191,Z2191⟩,⟨Z3004,Z6448,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R Z7445 u85 85),(R u1 Z424 1)⟩,⟨Z1407,(R (R Z5174 u42 42) u106 106),Z1407,Z1407⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5822 u42 42) u106 106),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3123,(R Z6668 u118 118),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4393 u42 42) u106 106),Z7679,(R u15 Z621 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5288 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6030 u70 70),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3267 63),Z6808,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4774 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1885,(R (R Z5535 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z6165,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3508,(R Z6963 u70 70),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3746,(R Z7150 u118 118),(R u76 Z185 76)⟩,⟨(R Z1287 u81 81),Z5103,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z5716,Z2241,Z2241⟩,⟨(R u127 Z3045 127),Z6534,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4004,Z7568,(R (R Z482 u12 12) u42 42)⟩,⟨(R u30 Z1452 30),(R Z5214 u84 84),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5849 u42 42) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),(R Z6695 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4528 u42 42) u106 106),Z7743,(R u30 Z683 30)⟩,⟨Z1796,Z5421,Z1796,Z1796⟩,⟨(R u113 Z2636 113),(R Z6068 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3300 127),Z6842,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z936,(R (R Z4819 u42 42) u106 106),Z936,Z936⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5570 u42 42) u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2859,Z6279,Z2859,Z2859⟩,⟨Z3557,(R Z6996 u70 70),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7004 u70 70),(R u1 Z6 1)⟩,⟨Z963,Z4828,Z963,Z963⟩,⟨Z1989,Z5587,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),Z6290,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R Z7165 u118 118),(R u1 Z213 1)⟩,⟨(R u30 Z1294 30),Z5111,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2259,Z5731,Z2259,Z2259⟩,⟨(R u127 Z3057 127),Z6546,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4032,Z7588,(R u76 Z488 76)⟩,⟨(R Z1496 u94 94),(R Z5223 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2467,Z5859,Z2467,Z2467⟩,⟨Z3185,(R Z6703 u118 118),Z3185,Z3185⟩⟩,⟨⟨Z689,Z4568,(R Z7757 u118 118),Z689⟩,⟨Z1809,Z5444,Z1809,Z1809⟩,⟨Z2656,(R Z6082 u70 70),Z2656,Z2656⟩,⟨Z3320,Z6847,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3632,(R Z7035 u70 70),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1044 u22 22),Z4855,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5614,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2935,(R Z6332 u85 85),Z2935,Z2935⟩⟩,⟨⟨(R u15 Z309 15),Z3813,(R Z7341 u118 118),(R u15 Z309 15)⟩,⟨(R u82 Z1334 82),Z5135,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2295,Z5752,Z2295,Z2295⟩,⟨Z3091,Z6580,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R Z7625 u118 118),(R u79 Z551 79)⟩,⟨Z1553,(R Z5244 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z5958,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6730 u70 70),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z739 15),Z4680,(R Z7794 u118 118),(R u15 Z739 15)⟩,⟨Z1838,Z5487,Z1838,Z1838⟩,⟨Z2687,Z6108,Z2687,Z2687⟩,⟨Z3375,(R Z6879 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,Z7098,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4899,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2107 u42 42),Z5657,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2980,Z6416,Z2980,Z2980⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3845,(R Z7395 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,Z5153,Z1390,Z1390⟩,⟨Z2340,Z5783,Z2340,Z2340⟩,⟨Z3111,Z6620,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z608 76),Z4332,Z7656,(R u76 Z608 76)⟩,⟨(R Z1655 u94 94),(R Z5265 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2541,Z6006,Z2541,Z2541⟩,⟨(R u127 Z3255 127),Z6775,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4761 u42 42) u106 106),(R Z7846 u118 118),(R u79 Z757 79)⟩,⟨(R u104 Z1856 104),Z5513,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2743 113),Z6151,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3420,(R Z6922 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z147,Z3722,Z7133,Z147⟩,⟨Z1260,(R Z5072 u84 84),Z1260,Z1260⟩,⟨Z2212,Z5703,Z2212,Z2212⟩,⟨(R Z3014 u106 106),Z6472,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7452 u85 85),(R u65 Z440 65)⟩,⟨(R u76 Z1423 76),Z5182,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u102 Z2382 102),(R (R Z5838 u42 42) u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3128 63),Z6680,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4432,Z7684,(R u79 Z646 79)⟩,⟨(R u102 Z1750 102),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2597 49),(R Z6040 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),Z6819,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4782 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5544 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2823 63),Z6242,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3517,(R Z6970 u70 70),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3598,(R Z7015 u70 70),(R u1 Z10 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4837,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2002 u40 40),Z5595,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6300 u85 85),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z249,Z3764,Z7169,Z249⟩,⟨(R u30 Z1301 30),Z5116,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5735 u42 42) u106 106),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3068,Z6556,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z499 76),(R Z4123 u84 84),Z7593,(R u76 Z499 76)⟩,⟨(R u30 Z1504 30),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2477,Z5869,Z2477,Z2477⟩,⟨Z3194,Z6708,Z3194,Z3194⟩⟩,⟨⟨Z710,Z4628,(R Z7761 u118 118),Z710⟩,⟨Z1815,Z5453,Z1815,Z1815⟩,⟨Z2664,(R Z6088 u70 70),Z2664,Z2664⟩,⟨Z3324,Z6853,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7066 u118 118),(R u1 Z39 1)⟩,⟨Z1141,(R (R Z4861 u42 42) u106 106),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5634 u42 42) u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6338 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7359,(R u79 Z340 79)⟩,⟨Z1349,Z5140,Z1349,Z1349⟩,⟨Z2312,Z5766,Z2312,Z2312⟩,⟨Z3095,Z6590,Z3095,Z3095⟩⟩,⟨⟨(R u76 Z593 76),(R Z4216 u84 84),(R Z7630 u118 118),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5248 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),Z5968,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3235 63),Z6738,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4712,Z7809,(R u79 Z744 79)⟩,⟨(R Z1844 u40 40),(R (R Z5491 u42 42) u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2697 u84 84),Z6120,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3392,(R Z6883 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,Z7104,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5058 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2125,Z5662,Z2125,Z2125⟩,⟨(R Z2989 u42 42),Z6434,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3854,(R Z7424 u85 85),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1395,(R (R Z5165 u42 42) u106 106),Z1395,Z1395⟩,⟨Z2347,Z5787,Z2347,Z2347⟩,⟨Z3116,Z6628,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4344 u42 42) u106 106),Z7662,(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6018,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R Z6781 u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4766,Z7850,(R u15 Z766 15)⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨(R Z2774 u38 38),Z6158,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3465,(R Z6931 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z164,Z3729,Z7137,Z164⟩,⟨Z1267,(R (R Z5095 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2223,Z5707,Z2223,Z2223⟩,⟨Z3018,Z6480,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R Z7480 u85 85),(R u65 Z449 65)⟩,⟨(R u76 Z1430 76),Z5189,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2394 102),(R (R Z5842 u42 42) u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3151 127),(R Z6684 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4460,Z7733,(R u79 Z657 79)⟩,⟨Z1770,(R Z5302 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2622 113),(R Z6052 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),Z6824,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4803,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u102 Z1901 102),Z5550,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),Z6254,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3525,(R Z6977 u70 70),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3604,(R Z7027 u70 70),(R u65 Z19 65)⟩,⟨Z980,Z4845,Z980,Z980⟩,⟨(R u104 Z2010 104),Z5600,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,(R Z6311 u85 85),Z2912,Z2912⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3771,(R Z7295 u85 85),(R (R Z270 u22 22) u38 38)⟩,⟨(R u82 Z1316 82),Z5123,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2276,Z5742,Z2276,Z2276⟩,⟨Z3079,(R Z6562 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z524 15),Z4140,Z7597,(R u15 Z524 15)⟩,⟨(R u30 Z1512 30),(R Z5234 u84 84),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u104 Z2495 104),Z5882,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3198,(R Z6715 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4651 u42 42) u106 106),(R Z7766 u118 118),(R (R Z721 u70 70) u94 94)⟩,⟨Z1821,Z5462,Z1821,Z1821⟩,⟨Z2668,(R (R Z6094 u70 70) u118 118),Z2668,Z2668⟩,⟨Z3328,Z6862,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R Z7073 u85 85),(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),(R (R Z4883 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2081 104),Z5647,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2956 113),(R Z6346 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,Z7367,(R u79 Z346 79)⟩,⟨Z1369,Z5144,Z1369,Z1369⟩,⟨Z2319,(R (R Z5770 u42 42) u106 106),Z2319,Z2319⟩,⟨Z3100,Z6599,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z600 76),(R Z4236 u84 84),Z7644,(R u76 Z600 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5256 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z5981,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),(R Z6746 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4724,(R Z7817 u118 118),(R u79 Z748 79)⟩,⟨Z1848,Z5503,Z1848,Z1848⟩,⟨(R u49 Z2706 49),Z6131,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,(R Z6891 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z7109,(R u65 Z118 65)⟩,⟨Z1236,(R Z5062 u84 84),Z1236,Z1236⟩,⟨(R Z2134 u106 106),Z5670,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2995,(R Z6442 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z420 1),Z3862,(R Z7431 u85 85),(R u1 Z420 1)⟩,⟨Z1401,Z5171,Z1401,Z1401⟩,⟨Z2358,(R (R Z5819 u42 42) u106 106),Z2358,Z2358⟩,⟨Z3120,Z6660,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z616 76),Z4381,Z7675,(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6026,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3264,(R Z6790 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),(R Z4771 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1864,Z5529,Z1864,Z1864⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6162 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3501,(R (R Z6945 u70 70) u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3739,Z7144,(R u76 Z176 76)⟩,⟨(R Z1283 u81 81),Z5100,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2237,Z5713,Z2237,Z2237⟩,⟨(R u63 Z3030 63),Z6490,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z459,(R Z3984 u84 84),(R (R Z7486 u85 85) u118 118),Z459⟩,⟨(R u76 Z1439 76),(R Z5208 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5846 u42 42) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6690,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4504,(R Z7739 u118 118),Z669⟩,⟨Z1788,(R Z5309 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2633 113),(R Z6063 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),Z6828,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z925,Z4812,Z925,Z925⟩,⟨Z1913,(R (R Z5567 u42 42) u106 106),Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6264,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3542,(R Z6981 u70 70),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7031 u70 70),(R u65 Z24 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z4851,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5606,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6318 u85 85),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z3794,Z7331,Z300⟩,⟨(R u82 Z1323 82),Z5127,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u76 Z2286 76),Z5748,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3085,Z6567,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4161 u42 42) u106 106),Z7609,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5239 u84 84),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2509 49),Z5930,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6722 u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4664 u42 42) u106 106),Z7788,(R u15 Z728 15)⟩,⟨Z1828,Z5472,Z1828,Z1828⟩,⟨Z2679,(R Z6099 u70 70),Z2679,Z2679⟩,⟨Z3355,Z6875,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R (R Z7080 u85 85) u118 118),(R u65 Z70 65)⟩,⟨(R u88 Z1165 88),(R (R Z4887 u42 42) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2099,Z5652,Z2099,Z2099⟩,⟨Z2966,Z6404,Z2966,Z2966⟩⟩,⟨⟨Z364,Z3840,Z7387,Z364⟩,⟨Z1376,Z5149,Z1376,Z1376⟩,⟨Z2330,Z5774,Z2330,Z2330⟩,⟨Z3107,Z6611,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z604 76),(R Z4249 u84 84),Z7649,(R u76 Z604 76)⟩,⟨(R u30 Z1622 30),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u113 Z2532 113),Z5994,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),Z6767,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4755,(R Z7842 u118 118),(R u79 Z752 79)⟩,⟨Z1852,Z5508,Z1852,Z1852⟩,⟨(R u49 Z2717 49),Z6139,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3413,(R Z6898 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,Z7117,(R u65 Z129 65)⟩,⟨Z1254,(R Z5067 u84 84),Z1254,Z1254⟩,⟨Z2197,(R (R Z5691 u42 42) u106 106),Z2197,Z2197⟩,⟨Z3006,Z6454,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R Z7448 u85 85),(R u1 Z426 1)⟩,⟨Z1409,(R (R Z5175 u42 42) u106 106),Z1409,Z1409⟩,⟨(R Z2372 u38 38),Z5824,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3124,Z6672,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4395 u42 42) u106 106),(R Z7680 u118 118),(R u15 Z622 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5291 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6031 u70 70),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3268 63),Z6809,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1886,Z5538,Z1886,Z1886⟩,⟨(R u63 Z2811 63),Z6167,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3510,(R Z6966 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3749,Z7151,(R Z190 u84 84)⟩,⟨Z1288,Z5104,Z1288,Z1288⟩,⟨Z2242,(R (R Z5725 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3049 127),Z6535,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4012,Z7573,(R (R Z483 u12 12) u42 42)⟩,⟨(R u30 Z1455 30),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5850 u42 42) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6696 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u30 Z685 30),Z4537,(R Z7746 u118 118),(R u30 Z685 30)⟩,⟨Z1798,(R (R Z5424 u42 42) u106 106),Z1798,Z1798⟩,⟨Z2645,(R Z6071 u70 70),Z2645,Z2645⟩,⟨Z3316,Z6843,Z3316,Z3316⟩⟩,⟨⟨Z940,Z4820,Z940,Z940⟩,⟨(R u102 Z1955 102),(R (R Z5571 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2860,Z6280,Z2860,Z2860⟩,⟨Z3559,(R Z6997 u70 70),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35191 ok35191)
