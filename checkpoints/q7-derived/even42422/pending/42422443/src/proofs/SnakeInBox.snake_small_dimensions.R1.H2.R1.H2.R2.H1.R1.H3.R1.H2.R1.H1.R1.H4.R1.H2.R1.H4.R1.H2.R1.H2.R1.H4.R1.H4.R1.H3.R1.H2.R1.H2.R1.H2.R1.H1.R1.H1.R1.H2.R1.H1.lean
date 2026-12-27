import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 108862791794726) (lf 57349)) (node (lf 221207) (lf 954870334661230632) (lf 221207) (lf 221207)) (node (lf 565315) (lf 8855220867485170778140) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 138553498501216) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098951421956) (lf 3260715) (lf 111063291478076) (lf 9740061028098951421956)) (node (lf 1035923583082487942) (lf 1008919579315667022) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644899552838074382) (lf 8264961092519480180776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792429613) (lf 81370236551188) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892968591) (lf 3342673) (lf 1098976173398655026) (lf 13892968591)) (node (lf 855780147877691534) (lf 819734305072136208) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 138550008840236) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 127550328922204) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 3506553) (lf 9002956971651933814852) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 11677319192) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868826) (lf 116560715481146) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599003) (lf 76971988418572) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597579) (lf 3260675) (lf 11408965674) (lf 1597579)) (node (lf 1564823) (lf 107213927415852) (lf 1564823) (lf 1564823)) (node (lf 15369543813) (lf 837755300651417628) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 1008922872817385556) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3309875) (lf 13288210502) (lf 5033517067)) (node (lf 58827026571307) (lf 119859854639194) (lf 58827026571307) (lf 58827026571307)) (node (lf 1513271053890756624) (lf 119858042454056) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980484325) (lf 13154115652) (lf 16980484325) (lf 16980484325))) (node (node (lf 79724123619464) (lf 3359067) (lf 111056043720760) (lf 79724123619464)) (node (lf 133603213631667) (lf 9664659472) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 117659421818926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250566740) (lf 91268592222216) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 84628054252200188107210760) (lf 116561319460899) (lf 1098993765584617552) (lf 84628054252200188107210760)) (node (lf 33539064438813) (lf 1008908577555300376) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 113262583201856) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 9932570644) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 1044928579018096682) (lf 13221601413)) (node (lf 15100813469) (lf 981891933365026870) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 10469965852) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 1135030259722158176) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887652997286160605194) (lf 3350935) (lf 15838576720) (lf 9887652997286160605194)) (node (lf 1053944578930204810) (lf 1008885487810838544) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605092909203) (lf 1134999473396580392) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943823) (lf 15570821224) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3228003) (lf 1062977062656868408) (lf 12013756563)) (node (lf 31339772796967) (lf 774704900767711256) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 837769594302578742) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 134149546344456) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 1135014318145765392) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 16912449560) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471083827036192) (lf 9298113881832055013440) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1153060609204256956) (lf 81369229623316) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 127555295051826) (lf 11208417415)) (node (lf 56628540203047) (lf 107215269593152) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463885) (lf 1080949680529866780) (lf 15906463885) (lf 15906463885)) (node (lf 7181262891) (lf 9396019212) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3227975) (lf 134156257230956) (lf 1171471)) (node (lf 130303739125901) (lf 7600815242275805528080) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158293) (lf 837764096744439852) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419347177) (lf 909835982755938374) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117108525670547) (lf 3285391) (lf 1098981670956695612) (lf 117108525670547)) (node (lf 31339772715033) (lf 92367030124568) (lf 31339772715033) (lf 31339772715033)) (node (lf 15034163412) (lf 927841586850152502) (lf 15034163412) (lf 15034163412)) (node (lf 113643749955258445950943320) (lf 97865930522636) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736230924) (lf 878296495806578716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 6715371533333206204444) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 119860995244116) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 9002902902068126203924) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 548869) (lf 17249050865) (lf 127554489745446) (lf 548869)) (node (lf 778263) (lf 819749694678155308) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 7822239228152575868956) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8265096221399022469198) (lf 15906676933) (lf 15906676933))) (node (node (lf 79174032212100) (lf 3440941) (lf 12617220156) (lf 79174032212100)) (node (lf 31338833174537) (lf 963886881576763476) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 7084387486198430908456) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314407980) (lf 12819152934) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 44531361898505) (lf 3277139) (lf 103359462211640) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 7600923328666862616592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 954857687056285740) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 1062977062656868447) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759301653) (lf 3375485) (lf 1098986069003305028) (lf 31337759301653)) (node (lf 103916399583387) (lf 837769590141796376) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 12483231802) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 846753701934104588) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 3326211) (lf 11409162282) (lf 872488965)) (node (lf 2214830105) (lf 927848737299611694) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 7822284264148849655836) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 8265123247394833252438) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3506487) (lf 129755660517446) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 1135030264486920288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 138549740404776) (lf 50033618214931) (lf 50033618214931)) (node (lf 1957999) (lf 13556768842) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3244381) (lf 6174670904) (lf 1204243)) (node (lf 1548467) (lf 927820696129224720) (lf 1548467) (lf 1548467)) (node (lf 119311441748119) (lf 138550143057966) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 97865662087176) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959660571) (lf 107212047581200) (lf 127550328897616) (lf 3959660571)) (node (lf 68723839311917) (lf 927847081589604376) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 123158187999296) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 111060607123476) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1105927) (lf 3178773) (lf 9002920928561263624234) (lf 1105927)) (node (lf 1008911880453062800) (lf 1135014320695902262) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519691862294538) (lf 8265096193911231774748) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033582820) (lf 630578720997998600) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731940491) (lf 3473729) (lf 127557442535506) (lf 9731940491)) (node (lf 59927477723179) (lf 6198808649475800924176) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206032956583854226) (lf 100067101294636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040714415) (lf 15838576735) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3178857) (lf 7748515319844572790844) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 864776894657298456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332377) (lf 7822284278442500816950) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 846751502910849032) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025429) (lf 107214597963800) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557073053) (lf 1080980466318344216) (lf 106115557073053) (lf 106115557073053)) (node (lf 140752589668512) (lf 8855446067257749012544) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007735) (lf 1062930883168108564) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3440927) (lf 13153894456) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 14631329882) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15839346828) (lf 6862963506918730334248) (lf 15839346828) (lf 15839346828)) (node (lf 15906726059) (lf 945832893937762316) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3162443) (lf 1062947375842525234) (lf 5301739535)) (node (lf 130304812884109) (lf 756683910288834576) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327403610181) (lf 7822284272944942678060) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541484) (lf 1062958370959122502) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14295474325) (lf 3506545) (lf 9002956967253887303740) (lf 14295474325)) (node (lf 66524816023593) (lf 837764092583575576) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626072694859) (lf 1008906380142968886) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445145505848) (lf 9395896332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914654638221) (lf 13087506460) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 8264898035527627112476) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 138552693194836) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 7969939277134040809492) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1106053) (lf 17248952513) (lf 972868784883171366) (lf 1106053)) (node (lf 1319063) (lf 11543273516) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 819740902141902876) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 963883578008715342) (lf 1876165) (lf 1876165))) (node (node (lf 92368641532036) (lf 3408175) (lf 108864805060676) (lf 92368641532036)) (node (lf 11342766217) (lf 116561319755860) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092016033906830) (lf 105564391079976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 945860936517435434) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389073414974177288) (lf 3408215) (lf 1044938474622779448) (lf 10035389073414974177288)) (node (lf 11289920813158002606098) (lf 864770301345923088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9002984002601856041108) (lf 9298140892434703007788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867123) (lf 630578718380752904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18143619751945) (lf 3506557) (lf 9002956972751445442630) (lf 18143619751945)) (node (lf 9224227824150620029098) (lf 981884780365135896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 8043744288718243676218) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 76971988615180) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 129753781469226) (lf 4630618117)) (node (lf 2214797329) (lf 1008913530592428078) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 864776898415689756) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 9298167937122211463254) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3277113) (lf 13556744266) (lf 13624500363)) (node (lf 102815948431499) (lf 756683904919994384) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 8265096200508301541416) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449927759) (lf 14094426194) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570256915) (lf 3408225) (lf 115454895603768) (lf 5570256915)) (node (lf 2007219) (lf 9298113855443775946768) (lf 2007219) (lf 2007219)) (node (lf 9076798002144061571270) (lf 8265105211006091182126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 108860778528776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85232590957988797898440714) (lf 878304191582781456) (lf 8560262143176444936274) (lf 85232590957988797898440714)) (node (lf 106115557187757) (lf 1135012667535654936) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827023) (lf 7896134310629814681664) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 9932865556) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 1098971775352143914) (lf 4764803079)) (node (lf 1417385) (lf 981891933633462330) (lf 1417385) (lf 1417385)) (node (lf 13893197963) (lf 8265105201110486532124) (lf 13893197963) (lf 13893197963)) (node (lf 131957033582760) (lf 9127583752) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731940485) (lf 3178821) (lf 127557845188696) (lf 9731940485)) (node (lf 1351139265865949226) (lf 85771570872336) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 48933972369477) (lf 9297978762848117375020) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084186217) (lf 127556167467064) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46731190509573) (lf 3309929) (lf 909830484996472892) (lf 46731190509573)) (node (lf 855784546461073558) (lf 85769960259608) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565912) (lf 9298023804341949300790) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 66528440393833) (lf 8707908112678497615880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237020685) (lf 113262784528408) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091053) (lf 1008926169741606936) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 116562057658446) (lf 827427) (lf 827427)) (node (lf 974943) (lf 7748479269057321205780) (lf 974943) (lf 974943)))) (node (node (node (lf 22541129293829) (lf 3162407) (lf 14093533240) (lf 22541129293829)) (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 774711502937882664) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 860280997248581652) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3293515) (lf 846774592655032370) (lf 9731956875)) (node (lf 61026049777679) (lf 94567664025616) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995510293) (lf 9298023798844391161900) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255348851) (lf 972892974609006674) (lf 8255348851) (lf 8255348851))) (node (node (lf 1677910035) (lf 3228021) (lf 1098981670956793916) (lf 1677910035)) (node (lf 11511308765289750265880) (lf 954857684640038936) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961242) (lf 105565599039546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 127552744914956) (lf 8389615723) (lf 8389615723))) (node (node (lf 846764701413228692) (lf 981891931620196380) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241696) (lf 7600833263271384809500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 14362280022) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 8707836061681529323540) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 972868785151868966) (lf 1138823)) (node (lf 1269903) (lf 981891932693938220) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 7600896313666168111132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1080977168320561230) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3162419) (lf 13154091076) (lf 5033271307)) (node (lf 127554691580040) (lf 117660831383638) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192721) (lf 9298023796645367906344) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 1564728) (lf 16175177957) (lf 16175177957))) (node (node (lf 79724190736521) (lf 3211609) (lf 972885277557686328) (lf 79724190736521)) (node (lf 16308953267) (lf 117657408552976) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 1135001672419835948) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681444) (lf 666607515399782408) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 48932092846089) (lf 3408255) (lf 1098987168514932806) (lf 48932092846089)) (node (lf 1548349) (lf 1135007169977434136) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 1008908579166224442) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 6936741465019331723284) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1122437) (lf 3178765) (lf 846770192461004842) (lf 1122437)) (node (lf 6509830161) (lf 878307492667850806) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 117658213859356) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 9298239996915272777818) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559941) (lf 3440955) (lf 14093533264) (lf 15944059559941)) (node (lf 129205167022219) (lf 837748699420622864) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410819158163) (lf 8855446054063609479208) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 14496292952) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3514795) (lf 1062968266563715128) (lf 12013707411)) (node (lf 16443220117) (lf 1008885489422041104) (lf 16443220117) (lf 16443220117)) (node (lf 9076798001593970114710) (lf 7084387493895012302902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 118756383326216) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 981891930814890000) (lf 8707908156658962727000) (lf 14698127515)) (node (lf 12685107357) (lf 14630469656) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095537232) (lf 8043735284817523802176) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513900345131196) (lf 7748434233061047418900) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 108863597101106) (lf 11208302727)) (node (lf 1876141) (lf 1135014320964337722) (lf 1876141) (lf 1876141)) (node (lf 129207314800843) (lf 9298140883638609985564) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255283307) (lf 1044940126038065160) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246853) (lf 3293509) (lf 15838576732) (lf 10537246853)) (node (lf 11611234445) (lf 702640714760290320) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045651) (lf 7822257251347178405932) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577380161132323242064) (lf 107758515617860) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10182981044251920580612) (lf 3260781) (lf 972880879511273532) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 819747494782369816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 123157516910646) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528306077753) (lf 7969660049559096819724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127537679366701088780) (lf 123158389325848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 1135030259721961496) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 131955220676686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9739988966106397196292) (lf 3309863) (lf 15838576696) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 783718702192640040) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 882786897200971796) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3211601) (lf 97862709542962) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 95667175669776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771155) (lf 119858310889516) (lf 134704738771155) (lf 134704738771155)) (node (lf 7718199347) (lf 1098993765584617535) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 3252619) (lf 9002920942854914785348) (lf 3691175955)) (node (lf 32439015923739) (lf 1135001672419213336) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 8855301948771138011194) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266875) (lf 846753699786588172) (lf 8255266875) (lf 8255266875))) (node (node (lf 270363) (lf 1135014318951071772) (lf 270363) (lf 270363)) (node (lf 140750441922748) (lf 8855211860285916020764) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 14630715482) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 97867675353126) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90117) (lf 8657969249) (lf 11140726822) (lf 90117)) (node (lf 221199) (lf 981891932425502760) (lf 221199) (lf 221199)) (node (lf 581699) (lf 783712105122873372) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 16107110512) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454791) (lf 3309867) (lf 12617121852) (lf 92918464454791)) (node (lf 1035927981128999046) (lf 1080977173353726030) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532717255) (lf 8855256902879259574312) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 1044940126843371540) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3162451) (lf 882808885621522488) (lf 1187857)) (node (lf 1071961176664260774) (lf 102264245534736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 7822347323339725979692) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 129749620613212) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 3539321) (lf 8560262135479863541828) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 954858784151683096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 119859250413626) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980598971) (lf 1044912086343680012) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3285391) (lf 103365502009386) (lf 1597587)) (node (lf 1564815) (lf 878301994572759086) (lf 1564815) (lf 1564815)) (node (lf 1026937276495052932) (lf 9297996768450533867548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 9298167936022699835476) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3326259) (lf 118760544075846) (lf 9597722763)) (node (lf 32438747488267) (lf 1135026965952036954) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 123156577386536) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 13289119814) (lf 15906676909) (lf 15906676909))) (node (node (lf 87970662170764) (lf 3391835) (lf 972888576092618808) (lf 87970662170764)) (node (lf 133602945163411) (lf 138548129792016) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 123156980039726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576213) (lf 8707610875103090622472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107194376) (lf 117660831105059) (lf 118753430536272) (lf 84628054252200188107194376)) (node (lf 68723570860077) (lf 102262634922008) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 116561118134336) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 103364025614356) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1220741) (lf 3457297) (lf 1098971775351849002) (lf 1220741)) (node (lf 12953329809) (lf 1008913531129298998) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 138548935098396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860028456) (lf 1135039055815180400) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9887652997285959254020) (lf 3375425) (lf 16375513168) (lf 9887652997285959254020)) (node (lf 1053944579064422538) (lf 1080943082922508304) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361344659) (lf 95669054717996) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040943791) (lf 15570108511) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3260771) (lf 1099005860212703288) (lf 14161240211)) (node (lf 31339772796951) (lf 783712100156669976) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348761) (lf 9297996782744185028662) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 846751500763332616) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 107212852920344) (lf 14698373275) (lf 14698373275)) (node (lf 12953559213) (lf 963883575726948376) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 8043744292016778559552) (lf 141302345441441) (lf 141302345441441)) (node (lf 1056887) (lf 972858889278521364) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 129754318340146) (lf 13355901063)) (node (lf 56628540137479) (lf 13826023502) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906414733) (lf 9298239962830412316700) (lf 15906414733) (lf 15906414733)) (node (lf 16040960235) (lf 846753702135431180) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973579) (lf 3260743) (lf 846774590507515954) (lf 1140973579)) (node (lf 12684992653) (lf 7822176171160722800656) (lf 12684992653) (lf 12684992653)) (node (lf 51133264076869) (lf 9297996777246626889772) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837160) (lf 108864469598278) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408787) (lf 3375473) (lf 7969939299124273365052) (lf 14295408787)) (node (lf 66524279136297) (lf 1134999473395925016) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 954863184614424630) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 9395699724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86322065875085) (lf 878297595318222876) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 6862945485923151052828) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 123159530176596) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 909808494763917332) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 129753513033766) (lf 155655)) (node (lf 516111) (lf 878301994438541356) (lf 516111) (lf 516111)) (node (lf 1630403) (lf 8043600157037493141532) (lf 1630403) (lf 1630403)) (node (lf 1941733) (lf 8855392031758801862734) (lf 1941733) (lf 1941733))) (node (node (lf 756683911430455428) (lf 3457325) (lf 127555966140476) (lf 756683911430455428)) (node (lf 57728185999399) (lf 981901280086278228) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 102265856147496) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788191944845590572) (lf 12819185706) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44531361882121) (lf 3293523) (lf 945859281344233528) (lf 44531361882121)) (node (lf 1466419) (lf 8043645186436697161744) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 9298113870836938735660) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16309182643) (lf 1099005865245966440) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945346069) (lf 3391869) (lf 8707908145663846449220) (lf 48929945346069)) (node (lf 138001394393259) (lf 864791188308672536) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 138550948364346) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 8560136003903971360780) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 118758665027626) (lf 1409359877)) (node (lf 2214830097) (lf 954870335063883822) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 8043645193033766928412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 981902374564741206) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3522871) (lf 134153707094086) (lf 11476787339)) (node (lf 102816082665643) (lf 131954482544752) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222141603906) (lf 8265069178910537269288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211023) (lf 655423) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 3277149) (lf 127550328799288) (lf 1543675923)) (node (lf 12685041813) (lf 8265096187314162008080) (lf 12685041813) (lf 12685041813)) (node (lf 135804250415303) (lf 927837188803641390) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 9127264264) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107144219) (lf 878287698908119056) (lf 129749620588624) (lf 6107144219)) (node (lf 68723839311901) (lf 981890277923356696) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 131954281152576) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 9932767252) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1006706695) (lf 3195157) (lf 93464663031850) (lf 1006706695)) (node (lf 319523) (lf 13087752250) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 8855392004271011168284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 666607518017028104) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537246859) (lf 3506497) (lf 129756465823826) (lf 10537246859)) (node (lf 59926403964941) (lf 6420169578360718196752) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 7896026213243641315372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8855513644349823500462) (lf 16376127604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944596496403) (lf 3211625) (lf 882808887232200764) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 10469212184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865689) (lf 8043645207327418089526) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781943) (lf 8707709954294892953608) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237069837) (lf 107214866432024) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 116556286296088) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564909216) (lf 1008911877701107776) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007727) (lf 7305757411287486660628) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271623) (lf 3473695) (lf 13288128568) (lf 13745036271623)) (node (lf 100617059377319) (lf 15033983072) (lf 100617059377319) (lf 100617059377319)) (node (lf 129755929673868) (lf 7084324435803647606824) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943819) (lf 972854491702034444) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3195211) (lf 7453331380370105925682) (lf 5301723147)) (node (lf 1062952877763674252) (lf 9297915697060171284496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 8265006130714777223212) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 945866978798223434) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14295408773) (lf 3539313) (lf 8560262131081817030716) (lf 14295408773)) (node (lf 66524816023577) (lf 864785690750451736) (lf 66524816023577) (lf 66524816023577)) (node (lf 50033349713947) (lf 9298167919530025418806) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955257345633878072) (lf 115458116829196) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386137229) (lf 927848736091652124) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222010401) (lf 756690507358601244) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925315) (lf 119861129461846) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 945837291782946836) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 7969840207837843128358) (lf 1138821)) (node (lf 1319055) (lf 13087637548) (lf 1319055) (lf 1319055)) (node (lf 1459221260487139394) (lf 9297978754052024352796) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 9298122896727891165262) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3457327) (lf 13153992772) (lf 1138699)) (node (lf 15637749927) (lf 981902379597906006) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192783) (lf 8265006128515753967656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 93464864456746) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035389081661512728588) (lf 3424599) (lf 1062952873400696888) (lf 10035389081661512728588)) (node (lf 11289920815357025861650) (lf 9298023783451228373008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 1008900882584829996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867109) (lf 7969624018563054534664) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759285257) (lf 3539325) (lf 972886377337913414) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 1008906378532012056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 8265105217603160948794) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084845) (lf 91269397528596) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630683653) (lf 3260681) (lf 134151828045866) (lf 4630683653)) (node (lf 4362346521) (lf 1080971124630487086) (lf 4362346521) (lf 4362346521)) (node (lf 127007486173319) (lf 9298023790048298139676) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642343) (lf 8855446081551400173658) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 127556905664586) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 774698303697911824) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092925651) (lf 954855488033030184) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449927727) (lf 14093639762) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570453523) (lf 3440993) (lf 1062964968028782648) (lf 5570453523)) (node (lf 16443138197) (lf 8265105194513416765456) (lf 16443138197) (lf 16443138197)) (node (lf 8191327264458147414166) (lf 963865985822670894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 111059801817096) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 13087408144) (lf 8707836095766389784658) (lf 10537361555)) (node (lf 106115557187741) (lf 13825064984) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 8265069192104676802624) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 127553281785876) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 11945836594) (lf 4765048839)) (node (lf 1384581) (lf 1008913531397734458) (lf 1384581) (lf 1384581)) (node (lf 15772377291) (lf 8265123215508996046876) (lf 15772377291) (lf 15772377291)) (node (lf 131957033566376) (lf 909801897895477256) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 95118293082253) (lf 3195205) (lf 129756868477016) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 7822122127965194256400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327403610195) (lf 7084387488397454164012) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722695761) (lf 1044940129527726140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182728842672787832836) (lf 3178861) (lf 8560199080687033729084) (lf 10182728842672787832836)) (node (lf 1107989974220161190) (lf 1134992876326060056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691900403601495457816) (lf 113261912113206) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 66528440295513) (lf 81373255860236) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 51131384569877) (lf 116561319460888) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 1135026961187029016) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 117661569302606) (lf 876647) (lf 876647)) (node (lf 909375) (lf 7969840197942238478356) (lf 909375) (lf 909375)))) (node (node (node (lf 22541666164741) (lf 3211559) (lf 14496235576) (lf 22541666164741)) (node (lf 127005875314855) (lf 1597560) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806795) (lf 9297933724652820332584) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 9932627988) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3359055) (lf 9002893911361545863218) (lf 9731956871)) (node (lf 11142328850567594852390) (lf 7822194185559232315408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045589) (lf 113261241024556) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 115455097012306) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677910023) (lf 3277173) (lf 8707908141265799938108) (lf 1677910023)) (node (lf 11511308769138242289688) (lf 1008900880973791256) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 104576584825608357357895706) (lf 7600923351756606799930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 129751768203276) (lf 8389615707) (lf 8389615707))) (node (node (lf 846764701413228684) (lf 1008913529384468508) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601568) (lf 7822194192156302082076) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 138552827412566) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 9002983966861419020308) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 8560262118987189125158) (lf 1204359)) (node (lf 1564827) (lf 1008913530458210348) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 7822257242551085383708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 8265123246295321624660) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3195187) (lf 127556503011396) (lf 2885804043)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756686) (lf 113260972589096) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980517101) (lf 12616982588) (lf 16980517101) (lf 16980517101))) (node (node (lf 88520417976457) (lf 3227993) (lf 1044942872669356088) (lf 88520417976457)) (node (lf 12550824083) (lf 119856431841296) (lf 12550824083) (lf 12550824083)) (node (lf 65426781003847) (lf 105564793733166) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250681428) (lf 6936642379230459625480) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 84626873552489231146975240) (lf 3506559) (lf 9002956974950468698186) (lf 84626873552489231146975240)) (node (lf 35738222026797) (lf 864793387331960856) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861204) (lf 9298167921729048674362) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 765693306687799316) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 882798990016839722) (lf 13221568645)) (node (lf 6510092321) (lf 13087719478) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 119857237147676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 1135026961187274842) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957921293) (lf 3473723) (lf 14496235600) (lf 24740957921293)) (node (lf 837765199746654346) (lf 864770297587499024) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133604958691475) (lf 1008898683561574440) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194343) (lf 14967046232) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3539297) (lf 1098997064119550008) (lf 14161191059)) (node (lf 2007189) (lf 1080943083460100112) (lf 2007189) (lf 2007189)) (node (lf 1777753) (lf 102266795671606) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 9127559176) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 1008913528579162128) (lf 9003056061838852423768) (lf 12550627475)) (node (lf 16980091067) (lf 15033171992) (lf 16980091067) (lf 16980091067)) (node (lf 106389051217826615441096736) (lf 8265096213702441074752) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153060609606975676) (lf 801722103706828820) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13355786375) (lf 3244315) (lf 11946033202) (lf 13355786375)) (node (lf 125355869667460) (lf 13087801408) (lf 125355869667460) (lf 125355869667460)) (node (lf 8634058124478159274122) (lf 8855446047466539712540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 666609717040283660) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988677) (lf 3342661) (lf 16375513180) (lf 11610988677)) (node (lf 15906218155) (lf 6715371526736136437776) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 8043618180232095678508) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323209296) (lf 1044942878508122180) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182981046450943836164) (lf 3309933) (lf 103360267681852) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 11274616856) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687700) (lf 131953610063926) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528305946681) (lf 747674507715854348) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280084) (lf 131954482479128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 131949449314328) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 13825409102) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 7969876226739257507860) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740061023700435124228) (lf 3326247) (lf 16375513144) (lf 9740061023700435124228)) (node (lf 127005875298439) (lf 954876383787122766) (lf 127005875298439) (lf 127005875298439)) (node (lf 43435743043599) (lf 6863008542915004121128) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 909808494965243924) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892706443) (lf 3244369) (lf 9002956961756329164850) (lf 13892706443)) (node (lf 96218744414351) (lf 8264925050528321617936) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 123156845821996) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 118753631895640) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 3375481) (lf 1098986069003206724) (lf 5838921751)) (node (lf 67623924949035) (lf 819750793317302296) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 864793391090106426) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 882782497342423052) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 878304193193394216) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 774704905868115996) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693637) (lf 138553095848026) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 11140530214) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 155653) (lf 8657969217) (lf 118758396592166) (lf 155653)) (node (lf 778267) (lf 878297596391964716) (lf 778267) (lf 778267)) (node (lf 614467) (lf 6863008536317934354460) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 138554572243056) (lf 1908965) (lf 1908965))) (node (node (lf 92918464454789) (lf 3375405) (lf 115461338054716) (lf 92918464454789)) (node (lf 1035927981531652230) (lf 113262784872526) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813078204559) (lf 819747499211669544) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630956) (lf 1044916484390510612) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9346855575561) (lf 3195219) (lf 891816085010481208) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 9297996761853464100880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 8265096202707324796972) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 134148203970623) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 3187075) (lf 8707836088069808390212) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 1008901980485435416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 123157785346106) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1098955282677432332) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 873778601320824964) (lf 3293443) (lf 107763548586026) (lf 873778601320824964)) (node (lf 8191210140627507527822) (lf 878304193596047406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 105563585773596) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1080980466855444564) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3359031) (lf 13288308806) (lf 10403029131)) (node (lf 58827831894059) (lf 1080987068958376032) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 131952670539816) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484269) (lf 13288333382) (lf 16980484269) (lf 16980484269))) (node (node (lf 87970662170760) (lf 3490139) (lf 115454224498744) (lf 87970662170760)) (node (lf 133603213598867) (lf 7822347307946563190800) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 131953073193006) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549875) (lf 93467615510536) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269787) (lf 119859854393379) (lf 1044953867785797712) (lf 1269787)) (node (lf 68723570860061) (lf 1135009369000722456) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 117660629778496) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 107762072190996) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 9002893906963499352106) (lf 13221666949)) (node (lf 15100813457) (lf 1080971125167358006) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 7822347314543632957468) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789404841) (lf 1564767) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887652997286160605188) (lf 3408193) (lf 118761349382226) (lf 9887652997286160605188)) (node (lf 1417261) (lf 79172890460176) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 6863008545114027376684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911055) (lf 15838576703) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3309923) (lf 1099008059235991608) (lf 14161436819)) (node (lf 30239992635415) (lf 819740897712504856) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 105565330604086) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880279) (lf 74772159856648) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 107213926793240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 113257751363608) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668568) (lf 8265123235300205346880) (lf 140752589668568) (lf 140752589668568)) (node (lf 1056879) (lf 81370034929684) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 134152364916786) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 14228676692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15839346884) (lf 1134992876326813724) (lf 15839346884) (lf 15839346884)) (node (lf 16846266603) (lf 891789698409218060) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973575) (lf 3293511) (lf 945853783786061874) (lf 1140973575)) (node (lf 15906349229) (lf 8264898028930557345808) (lf 15906349229) (lf 15906349229)) (node (lf 64327672078421) (lf 105564659515436) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731837160) (lf 108858027245638) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312389) (lf 3457393) (lf 945859282015502396) (lf 10537312389)) (node (lf 66524279136281) (lf 783720896249823256) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 8265123229802647207990) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 103363488743436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386186381) (lf 878301993364799516) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 7084306414808068325404) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 131955623329876) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 972858889278717972) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 155659) (lf 17249050817) (lf 134151559610406) (lf 155659)) (node (lf 86441664369572614215221262) (lf 878304193461829676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 8264961085922410414108) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 8043744299713359953998) (lf 16443547845) (lf 16443547845))) (node (node (lf 92368171745412) (lf 3506477) (lf 129754989428796) (lf 92368171745412)) (node (lf 57727112241161) (lf 1008922877850550356) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 8264979106917989695528) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314358828) (lf 105014769418282) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 44532435656717) (lf 3342675) (lf 972880879511109688) (lf 44532435656717)) (node (lf 63225878470707) (lf 8265006115321614434320) (lf 63225878470707) (lf 63225878470707)) (node (lf 972894631594852500) (lf 8265123224305089069100) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9224480056519836713138) (lf 5460866824533992112136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 3416479) (lf 9003056050843736145988) (lf 31337759301641)) (node (lf 138001260109995) (lf 12214255640) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 8043735281518988918842) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 9002857861673805905932) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 11409260586) (lf 4630585349)) (node (lf 4362346525) (lf 963877534318641198) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 8265006121918684200988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9298140915524447191126) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3178809) (lf 13556645962) (lf 11476885643)) (node (lf 96218878664843) (lf 138551552344184) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 8855364989270316662824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210991) (lf 1564752) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3318163) (lf 129749620490296) (lf 3422724115)) (node (lf 16443220147) (lf 8855391997673941401616) (lf 16443220147) (lf 16443220147)) (node (lf 119311441649815) (lf 954858786567913518) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549845) (lf 103363220307976) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959644179) (lf 878297594512916496) (lf 134148203970640) (lf 3959644179)) (node (lf 68723570745373) (lf 1008911876090232856) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 12885884992) (lf 1827035) (lf 1827035)) (node (lf 139105067180221) (lf 115458653700116) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1543577607) (lf 3227925) (lf 9002956957358282653738) (lf 1543577607)) (node (lf 352291) (lf 927848738104918074) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 9298113862040845713436) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 860280996443275272) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988683) (lf 3522881) (lf 134154512400466) (lf 11610988683)) (node (lf 59927477723149) (lf 6862891436130552741904) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 8264961094718503436332) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 16375513183) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496389) (lf 3228009) (lf 7969885255928744820796) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 981870486713761816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769369) (lf 8265006136212335362102) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 8707745983091911983112) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477269) (lf 107215269134360) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472861) (lf 1135023662652096536) (lf 139101174472861) (lf 139101174472861)) (node (lf 876645) (lf 1080969471739166784) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 7453331363877431509012) (lf 1007711) (lf 1007711)))) (node (node (node (lf 22541666164743) (lf 3490079) (lf 13556596792) (lf 22541666164743)) (node (lf 96218610196615) (lf 16107044899) (lf 96218610196615) (lf 96218610196615)) (node (lf 15839297676) (lf 94569274638376) (lf 15839297676) (lf 15839297676)) (node (lf 16040943787) (lf 76972190040076) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3244363) (lf 7748479285549995622450) (lf 5301723143)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 8855301941074556616748) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525096) (lf 972888576562495562) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 954848892909928580) (lf 3178869) (lf 9002983988851651575868) (lf 954848892909928580)) (node (lf 66524279021593) (lf 11543085080) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626072694811) (lf 1080963974181027894) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056315) (lf 118756651761676) (lf 2056315) (lf 2056315))) (node (node (lf 6936696433977169445004) (lf 954870333855924252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 9297915703657241051164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 123159664394326) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 8707809040083765051412) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204357) (lf 1157563658807279808) (lf 846767995585265702) (lf 1204357)) (node (lf 1564833) (lf 954870334929666092) (lf 1564833) (lf 1564833)) (node (lf 1459212463387459588) (lf 7084387479601361141788) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449944167) (lf 8265123242996786741326) (lf 7449944167) (lf 7449944167))) (node (node (lf 1812045835) (lf 3506479) (lf 115461874925636) (lf 1812045835)) (node (lf 128104447402121) (lf 1008923977362178134) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 8855301938875533361192) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726061) (lf 1044940128319766570) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389081661512728584) (lf 3490135) (lf 1098981670956531768) (lf 10035389081661512728584)) (node (lf 12550856883) (lf 113259361976336) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070629994644) (lf 9298167914032467279916) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727597867093) (lf 6272559592575707807752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 48929945329673) (lf 3359103) (lf 8560262136579375169606) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 1080963973643681816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 8855419042361449857082) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 7969741118750436147220) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 801734195918815274) (lf 9463472261)) (node (lf 6509830169) (lf 107214061633582) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044231) (lf 113260167282716) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642341) (lf 1008926171352268890) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3359035) (lf 129755928952906) (lf 1155085)) (node (lf 102816082649227) (lf 783705503086870544) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 9298113868637915480104) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449731119) (lf 14496235583) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3473761) (lf 118753430536248) (lf 10134659219)) (node (lf 1548437) (lf 963849493148254224) (lf 1548437) (lf 1548437)) (node (lf 9076798002144061571222) (lf 8855446057362144362542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147507) (lf 9127460872) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361547) (lf 954870333050617872) (lf 9002984000946279481426) (lf 10537361547)) (node (lf 139101174472891) (lf 14227767320) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800657) (lf 8855365002464456196160) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664527037) (lf 129752305074196) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 103366038880306) (lf 9597689991)) (node (lf 1876137) (lf 1080971125435793466) (lf 1876137) (lf 1876137)) (node (lf 14698504331) (lf 8855419025868775440412) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 972852292678778888) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3227973) (lf 134154915053656) (lf 10537279629)) (node (lf 1351139265865949196) (lf 8043483056850111528976) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 48933972369429) (lf 102266124582956) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323242088) (lf 107764957970500) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 9002920938456868274236) (lf 83418980732527781374738436)) (node (lf 1107989974220161174) (lf 774711497837576216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900407449987481624) (lf 116560447045686) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 66528440295481) (lf 666609714423037964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51131384569869) (lf 117660831105048) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 1080987063388209176) (lf 139100905906333) (lf 139100905906333)) (node (lf 942183) (lf 119860592590926) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 846758099980615700) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 753720) (lf 22541666230281)) (node (lf 127004935774343) (lf 16912449571) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806791) (lf 6715398561528040243240) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 12819005460) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3490127) (lf 8560181060790966075442) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 8264916043329066860560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 116559775957036) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 1044950569250971730) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 3309941) (lf 9003056046445689634876) (lf 3691192343)) (node (lf 1531963) (lf 1080958476085461016) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 7822284280641524072506) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615675) (lf 134149814779916) (lf 8389615675) (lf 8389615675))) (node (node (lf 846763051944411276) (lf 1080971123422527516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705568800) (lf 8043555121041219354652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 123159932829786) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 1098959680724238356) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 8707908129171172032550) (lf 1597575)) (node (lf 1826971) (lf 94566053412899) (lf 1826971) (lf 1826971)) (node (lf 15369674949) (lf 8264979100320919928860) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 9298140914424935563348) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3227955) (lf 129755526299716) (lf 5033287691)) (node (lf 32438747504683) (lf 1008926176385433690) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513262256791076880) (lf 116559507521576) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104396091565) (lf 12819333180) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 720655664502898824) (lf 3277145) (lf 1062957271447273528) (lf 720655664502898824)) (node (lf 16308986035) (lf 123154966773776) (lf 16308986035) (lf 16308986035)) (node (lf 47834326425623) (lf 8855301942174068244526) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724918087124272316500) (lf 666607517010395144) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 84628054144109948558278664) (lf 3539327) (lf 972888576361168970) (lf 84628054144109948558278664)) (node (lf 35738222026781) (lf 12482723864) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839366271999406669852) (lf 9298239979323086733370) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 9002776801278559600660) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000375941) (lf 3260685) (lf 93463857528874) (lf 10000375941)) (node (lf 10805813393) (lf 927848737836482614) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 123155772080156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 1080987063925211232) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887580933094851559428) (lf 3506491) (lf 753744) (lf 9887580933094851559428)) (node (lf 1053944579064430763) (lf 9663873040) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361377491) (lf 9298167911833444024360) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194319) (lf 1564764) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3162467) (lf 127550328897592) (lf 12013723795)) (node (lf 134153036513428) (lf 1134986279257047056) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526426882133) (lf 8043618185729653817398) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986896983) (lf 127552476479496) (lf 7986896983) (lf 7986896983))) (node (node (lf 14698111123) (lf 1080971122617221136) (lf 9003074076237361938520) (lf 14698111123)) (node (lf 103916399599773) (lf 16107044888) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095537184) (lf 8855392024062220468288) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606910140) (lf 9002812830075578630164) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 118759201898546) (lf 11208351879)) (node (lf 1368103) (lf 1080969471201902627) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 1008892086491807772) (lf 15906463941) (lf 15906463941)) (node (lf 7315742763) (lf 765688908842614796) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611119757) (lf 3162439) (lf 129757942218856) (lf 11611119757)) (node (lf 103915460059277) (lf 7084306408210998558736) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135158341) (lf 8264979109117012951084) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132188991568) (lf 1044942872669577284) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182981046451145187332) (lf 3342701) (lf 1044938474622943292) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 1008898681950502936) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564376788) (lf 12214796342) (lf 14564376788) (lf 14564376788)) (node (lf 70926621024313) (lf 7969741114352389636108) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 85837127663781805736280076) (lf 13087211544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 138546787581976) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 138552290541646) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 882786896999645204) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9740061028098481635332) (lf 3162411) (lf 107764756545596) (lf 9740061028098481635332)) (node (lf 819750800968704134) (lf 963883583041880142) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100949364644900102929465358) (lf 7084369471799921393704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 945837291984273428) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3260753) (lf 8560262125584258891826) (lf 11745222791)) (node (lf 131403384971431) (lf 7084369458605781860368) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 131952938975276) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846332147) (lf 1044953867785855064) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 3424633) (lf 7969939303522319876164) (lf 12282159251)) (node (lf 67623924883483) (lf 837765192095219736) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967331868874) (lf 9298023806540972556346) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599027) (lf 76971183112204) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 11274616867) (lf 270351) (lf 270351)) (node (lf 140750441922720) (lf 9297933718055750565916) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564549) (lf 131956428636256) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 103365233573926) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 286725) (lf 8657838145) (lf 11140825126) (lf 286725)) (node (lf 188431) (lf 819749693805658147) (lf 188431) (lf 188431)) (node (lf 680003) (lf 7084369465202851627036) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 16912449656) (lf 16443613413) (lf 16443613413))) (node (node (lf 756683911430455428) (lf 3391789) (lf 118759872987196) (lf 756683911430455428)) (node (lf 1384489) (lf 1135020368882270286) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 9297978760649094119464) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144620) (lf 1062930883168428052) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361898509) (lf 3227987) (lf 909830483788398648) (lf 44531361898509)) (node (lf 1071961176664227982) (lf 105562780467216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 8855392013067104190508) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315731) (lf 1062977068226936936) (lf 16846315731) (lf 16846315731))) (node (node (lf 13745439023113) (lf 3219847) (lf 9002983993249698086980) (lf 13745439023113)) (node (lf 103916399648939) (lf 95665565057048) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 131953878499386) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 846753701128798220) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3318163) (lf 111062083518506) (lf 1089541)) (node (lf 1318945) (lf 13087653934) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 7600923335263932383260) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 1135023662652391508) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3424567) (lf 127556637229126) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 123158389522528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 11275272232) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298240007368016167084) (lf 13557555274) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87970662154376) (lf 3178845) (lf 118753162035256) (lf 87970662154376)) (node (lf 1089973376620322962) (lf 8265069165716397735952) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804250415315) (lf 11677925422) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662549) (lf 765686707202113544) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946378259) (lf 13087211555) (lf 1098997064119550032) (lf 1946378259)) (node (lf 35738221912093) (lf 12885426200) (lf 35738221912093) (lf 35738221912093)) (node (lf 778327) (lf 119859653066816) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 108861583835156) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1613957) (lf 3522833) (lf 7969885246033140170794) (lf 1613957)) (node (lf 15101075617) (lf 107214598504502) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 8043735265026314502172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789388457) (lf 12818571356) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720907) (lf 3440961) (lf 14093615186) (lf 86321394720907)) (node (lf 33538124898317) (lf 1134986279256260624) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929188018558074372242) (lf 7084369473998944649260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 15839256684) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7453367414664683094076) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 837755296490422296) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769429) (lf 7600923349557583544374) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880247) (lf 1062924286098341896) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 107214061027352) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 1008922871206674456) (lf 16980123837) (lf 16980123837)) (node (lf 123709958062240) (lf 8855419045659984740416) (lf 123709958062240) (lf 123709958062240)) (node (lf 1056863) (lf 1044916484390191124) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 12616958008) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 14362894422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13557596300) (lf 6715389554328785485864) (lf 13557596300) (lf 13557596300)) (node (lf 15906726091) (lf 909804096918732812) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 3342663) (lf 97862709346354) (lf 3154255887)) (node (lf 15906218125) (lf 8855193839290336739344) (lf 15906218125) (lf 15906218125)) (node (lf 51133264076821) (lf 7600923344060025405484) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507124990184) (lf 1044943978019749958) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108525670533) (lf 3482023) (lf 8560235109484052758588) (lf 117108525670533)) (node (lf 35737953443865) (lf 819749693805658136) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398212635) (lf 9298140897932261146678) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643491687329514818043960) (lf 107761535320076) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521223348365) (lf 878304192388087836) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 92369446043676) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 14228062292) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 81370035126292) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 846767993437749286) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 11543085091) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 8855256896282189807644) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 8855401038958056620110) (lf 2007269) (lf 2007269))) (node (node (lf 92368641532038) (lf 3359023) (lf 134153036005436) (lf 92368641532038)) (node (lf 57728185999369) (lf 1080980471888609364) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 9297996775047603634216) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091627) (lf 860290894329774122) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035172900632860393480) (lf 3359063) (lf 103360267518008) (lf 10035172900632860393480)) (node (lf 11289668611578869858322) (lf 8855301925681393827856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1098997070630109332) (lf 981879284820557868) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 76974940848136) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346057) (lf 3441021) (lf 9003074065242245660740) (lf 48929945346057)) (node (lf 7010609527555859234970) (lf 927841584031383576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 9298113878533520130106) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 972854491232206860) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 127554758180906) (lf 1409392645)) (node (lf 6509830173) (lf 981891932828155950) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 8855301932278463594524) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 8855446079352376918102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3211577) (lf 118760812511306) (lf 13624369291)) (node (lf 129204361732267) (lf 702640708586242064) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 927833890268758056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449960527) (lf 778320) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570207763) (lf 3375457) (lf 134148203872312) (lf 5570207763)) (node (lf 1466517) (lf 954842293893496848) (lf 1466517) (lf 1466517)) (node (lf 135804116066455) (lf 9298113871936450363438) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547861) (lf 107761266884616) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107389979) (lf 878301992559493136) (lf 1099005860212703312) (lf 6107389979)) (node (lf 12953559227) (lf 105561169854488) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 138551351017536) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 118757188632596) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 972870984175124522) (lf 2617319431)) (node (lf 417827) (lf 963877535123947578) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 8043744272225569259548) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542568) (lf 12818907144) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 86321394720901) (lf 3547567) (lf 14496268376) (lf 86321394720901)) (node (lf 1351112876580225036) (lf 7084252365015470014480) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51133264076883) (lf 819749698234925100) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856946281) (lf 1044940128856637490) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 3260777) (lf 8560181066288524214332) (lf 46731190542357)) (node (lf 135801968418983) (lf 1008892084880637976) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 8855301946572114755638) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1112522164304265398) (lf 8707836055084459556872) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 33537050976269) (lf 1597464) (lf 33537050976269) (lf 33537050976269)) (node (lf 12684992669) (lf 981902372551442456) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1135012667536113728) (lf 942181) (lf 942181)) (node (lf 974959) (lf 846758099175309332) (lf 974959) (lf 974959)))) (node (node (node (lf 13745036271621) (lf 3522847) (lf 655416) (lf 13745036271621)) (node (lf 127005338443943) (lf 16107044931) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 8264916056523206393896) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 1044912086343999500) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3260747) (lf 7969840214434912895026) (lf 5301985295)) (node (lf 25841409253391) (lf 7084324422609508073488) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 864785694508711980) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 111057050501194) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 3195253) (lf 1044938474623041596) (lf 1237015)) (node (lf 11511056563710617518104) (lf 927836086473162776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 67626072629275) (lf 1135007169977974838) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615731) (lf 9395994636) (lf 8389615731) (lf 8389615731))) (node (node (lf 720662262378037388) (lf 963877533110681628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 94568469331996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1089999768121016514) (lf 131955757547606) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958079) (lf 8560262109091584475156) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 8707709970787567370278) (lf 1597573)) (node (lf 1269911) (lf 963877534184423468) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 102265050841116) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 1008919574282502222) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3522863) (lf 118760409858116) (lf 2885787659)) (node (lf 15637749897) (lf 1080981571400237142) (lf 15637749897) (lf 15637749897)) (node (lf 62127843434513) (lf 864783495485456424) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 12819251250) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389081661512712200) (lf 3178841) (lf 107757508788280) (lf 10035389081661512712200)) (node (lf 12282388627) (lf 116557896908816) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1080958476622889004) (lf 1761367) (lf 1761367)) (node (lf 66528306045013) (lf 81372987424776) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 48932092846101) (lf 3383707) (lf 8707836089169320017990) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 100063611633688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 8855446063959214129210) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 93468420816916) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 801734197529428010) (lf 10000343173)) (node (lf 4362346513) (lf 1135014320159031342) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 116558702215196) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454227497) (lf 9298167939321234718810) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 15944059559947) (lf 3391803) (lf 134153975529546) (lf 15944059559947)) (node (lf 129205167055019) (lf 819734300642705424) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361361107) (lf 8265123222106065813544) (lf 133605361361107) (lf 133605361361107)) (node (lf 110620845065368920025317422) (lf 14497079384) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 3490145) (lf 1044953867785797688) (lf 10403094675)) (node (lf 2007229) (lf 981863891657768976) (lf 2007229) (lf 2007229)) (node (lf 9076798002144061472918) (lf 1008901982096457774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 115457848393736) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550643867) (lf 963877532305375248) (lf 1098993765584699474) (lf 12550643867)) (node (lf 12685107373) (lf 14362001432) (lf 12685107373) (lf 12685107373)) (node (lf 53332555735073) (lf 927847084408291392) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606975724) (lf 134150351650836) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 107764085456946) (lf 10134560903)) (node (lf 1417349) (lf 107214866939962) (lf 1417349) (lf 1417349)) (node (lf 15772246155) (lf 981870488727535644) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 74773166784520) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611021453) (lf 3260741) (lf 15570108508) (lf 11611021453)) (node (lf 12684992683) (lf 8264843985735028801552) (lf 12684992683) (lf 12684992683)) (node (lf 51132995625029) (lf 7600896322462261133356) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577312605488510992464) (lf 972885278027612228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182981046451145187346) (lf 3244397) (lf 945859281344397372) (lf 10182981046451145187346)) (node (lf 1107989974220062870) (lf 783718697226534936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 119858981978166) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528306077785) (lf 666609716033650700) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85835946946058649289785356) (lf 119859854393368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9298023808194401632412) (lf 123153356161048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 942187) (lf 123159127523406) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 7305793440084505690132) (lf 2105595) (lf 2105595)))) (node (node (node (lf 79790579942186610048679940) (lf 3260711) (lf 15570108472) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 16912449603) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523106831) (lf 95668786282536) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 846758098034458644) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3178833) (lf 8560199075189475590194) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 774698308798349328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311307530437) (lf 117659287601196) (lf 119311307530437) (lf 119311307530437)) (node (lf 8255332403) (lf 1062964968028889170) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838675991) (lf 3342709) (lf 9002902928456405270596) (lf 5838675991)) (node (lf 33539064487979) (lf 94566053412888) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 8265006138411358617658) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 801717703244398604) (lf 8255332411) (lf 8255332411))) (node (node (lf 846764701413179532) (lf 107212853674012) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115624304800) (lf 8264916049926136627228) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258181) (lf 131956025983066) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 9003074038853966594068) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 97867943788586) (lf 1204363)) (node (lf 1237135) (lf 94566053601324) (lf 1237135) (lf 1237135)) (node (lf 14295801989) (lf 8855274910680699322396) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 8855446078252865290324) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885902347) (lf 3277107) (lf 134153572876356) (lf 2885902347)) (node (lf 25841543503883) (lf 1080983770423492698) (lf 25841543503883) (lf 25841543503883)) (node (lf 1513271052884099088) (lf 117659019165736) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175177901) (lf 13154902084) (lf 16175177901) (lf 16175177901))) (node (node (lf 720655664502898824) (lf 3342681) (lf 972886377069330488) (lf 720655664502898824)) (node (lf 16308920467) (lf 131951059927056) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 116559910174766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936101522781798484) (lf 8707529810309797806088) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84628054252200188107210772) (lf 107214061027363) (lf 1098989367538188362) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 981886979388424216) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 1135009369001230394) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419804) (lf 97866467393556) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1155205) (lf 3326221) (lf 972870983906426922) (lf 1155205)) (node (lf 12953329821) (lf 954870335600754742) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 131951865233436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 9298240000213807661152) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 15570108496) (lf 9887652990688889487364)) (node (lf 1053937981860438154) (lf 963849490866044944) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410953375891) (lf 1080956277599633448) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194287) (lf 778332) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3195235) (lf 134148203970616) (lf 14161207443)) (node (lf 1499191) (lf 756690501989793816) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 8264979114614571089974) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986896951) (lf 129751499767816) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627467) (lf 107212048367632) (lf 9003074085033454960744) (lf 12550627467)) (node (lf 139100906021037) (lf 983064) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095471648) (lf 954868682172563520) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1139548161054703804) (lf 846758097833099284) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 11946131506) (lf 13355835527)) (node (lf 30239724216359) (lf 1080969471201927232) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624713357) (lf 9298167905236374257692) (lf 13624713357) (lf 13624713357)) (node (lf 8255266859) (lf 12818939916) (lf 8255266859) (lf 8255266859))) (node (node (lf 6346382602072256233604) (lf 3211591) (lf 134155988795496) (lf 6346382602072256233604)) (node (lf 130304812884139) (lf 92368640737296) (lf 130304812884139) (lf 130304812884139)) (node (lf 46734814781461) (lf 8855274919476792344620) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 1062957271447494724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312403) (lf 3211631) (lf 1062952873400860732) (lf 10537312403)) (node (lf 66524816023607) (lf 1080956277062172696) (lf 66524816023607) (lf 66524816023607)) (node (lf 15034163414) (lf 138550679928886) (lf 15034163414) (lf 15034163414)) (node (lf 66527500640313) (lf 93467883945996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663780156267462668) (lf 138551552344088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 6346436651858344083484) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 117661971955796) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 8707745989688981749780) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740061028098951421958) (lf 3244331) (lf 108864268189756) (lf 9740061028098951421958)) (node (lf 1035927981531660455) (lf 981897981551394894) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 100949364644900102929432590) (lf 100066832859176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 972858889748545556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706439) (lf 3293521) (lf 8707836078174203740210) (lf 13892706439)) (node (lf 131403384971407) (lf 100065222246416) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 11543707692) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 1062968266563772504) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 3449251) (lf 8707809066472044118084) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 864786790262095896) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 999919527894007962) (lf 113262180548666) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599019) (lf 972854491232010252) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 11274838056) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 95667980976156) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 15033368672) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 107763280150566) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p39021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131e20784c6a6070f9c07a920ea59f00e496793018bb6096a97fc62325024bf60088282a5f708b41ce92f98352076a488c7ff0b4e4bc425289211246265c4c6892f1222210c0fd8520a5ef17fc32752f58ffe151c2ca92eb25e708bc49d81db10cb233c43252dd84764b72978c1af0ef612942b850138f060e422e0c5a30b81108e01d84229f2b188c3274f5d9f2a404c0e78f5ca5df1aec35c85eea5db24cc4bec97f12f94bae2d1822f0b2a16f2974c6230c954a7e308929e9feb3fd48c484df236d4b9e3ec87e10f6d4b96200803302b24a8420c44c78e16131a971c40f08121442970d2cb186230841cd8bfa9967202434e87b89797427c7db84df2199131e0a284c6965f32cc5e58075165d4b7e5df807516412ebe5d78ba307362dda96ec5a3100e16f492d83f2a5b7103433985eea5974b2c677839d19c14b6601f82e704b54b5e2f3801d05050e4e1f18392a5ab00e402c8086a5a704ec26452d1802e007404352cf80b20a0a966c62b0c4e1fc2188c24f06214b2e1d083a71af54b26207813b098d4b1e3c18392a4a3202492852c5881e131a961cb8d06b62e9a960c61700a2190403e92bf92a220d64968834a2f70d5c0c0808ca2f3102c310843aa2ef45dc8bc847122f54816311827e911f481444752bd81ce0bda1cac3e307294aee1f1878307294ae60db81f2a56f19cc05882c0860f0f9c18352b587c208fc1fb4f5f9ebe3d941648f72a56717dc32052b186064abe36386c30bdd105620084149eff15142a18dfe9eb33d640cc81951ea93d667bf81931eb10ff640983fc967b17dc20c4b3786aa0a1256ccb3715b2164459e52ad9e56042c7b152ab9f423cac0ca9072a5531fdc3d151f5880a19848fa92a7849a0284154441b8bf6106a46cc92d11b121464968850a54b0db438e52a388020744912924d2543236c429c8c110a54a7e023825aa3b309043f2c7e50fae172243fc5e30bca1e3a43ac62d23b1210e2a385bc891b16ac07b848c8e7f204c2e44179893208e440185a30d5a0f7c0738375125e24d44cb896710ce223c4ca884312ca4a6c17b8113022a1b6436d829b0c32013c04b80290cba17cc154888310fe24b44bc8825128221d400785d904d205e439f820d0faa06943b68394a53b204c12383faa5371ab41ef80e705e94a6607a8122879b0f3494bc80d07f54a56356867f0db14a4e3fd83f0a523168c40184990b7d4a3e12183faa51b10042fd8416a483025c92051fd8bf247f2945c6f509da04b40ac83112513049c4245267848a499a2e5c8130b9522660ca84ed02b1049e4c288988243049c10981208b9716ac12385caa50f03dc08f5285828a132a1a5c3dd069501e6016841700f24a0e41788d2a503181412d525987b2496293fc02d082d40de126824f206d0c8e01291dd06460d5293ec60524f70b6493cc03f04b549de2d791df004a06cc1125275918649ce4cb888ea4e30854111811ea4df24c4936c98d10bd49ae3bf877d0bdd49a6121926781ea0492932c3e107f9498e3c087bca4c306ac2b9525f8d5a1b6a905c5b10202482a92ec785096e160292dc8cb126f24e449b525984760fd292bc03d026a009292ac77b035e0e0a929c3e30f16494635c87f0a49f091c1fe41f781ea090c08e41f583ea083c0fb523d8bb248f4345524d89ea04b40ad524b8c36014c216482f930e20ba924c6bf0dd1491e3c187f0a48b20243db5243921e265c42a52418052042c05f523f9032234291ec953130a24f291dc79709e61c7a91cc103011148de32d8686909f197416586869047235c411884f02b548d606f81e303ce0892919c41724631a2c917c8d512af25e44ab522d83d2046c06f522b8f321c7a914c82312e61c7a913c74d030a0d52474c8e9130a2342912c5fd006613d420d52238dc21b7c3f8522189c204bc0ad521f8e9a061429a521d845e08342de8867132e24ba90dc4070de604bc257521992c2213a90bc8e9130a20e290ac85912722602909c6bd0dd148461098211060e1fa41ab520f8d7e0c1a376c7810b01024605380de811f0244008808e8d1b16ac2e546898d1a173434446e78dce1f6c376520d8cb61a2a904c78b0721001e0038005241104d609b81350449480644c898512d921c6900887097ff30d45ff920b8d9212328fbc3e706091f062d886c909211efe3df87d70f810026004800323ed482637a831090f716c4246482b905621ea903c87911cb24b44725205932e258a46ec98511d1206640c88dca4072374900c985129121f64c2887ca3ff237c47551fd8f321a2a484c823121147ee004800123f3185c215494b8c82207640e894a913f208c44f48df903a237a8fbc65b088d47d62238827110547ce474898512a523c63fb86da90e7261c439430187ce0c02413c82711e147c63fe8764a3df14148f451ed930a21c28f5c871130a22b28f4c4090845479e44e897910fd479630c8640a3c724d48f0c9671085477e0bf8183004947760c0817d00490fee1f083faa3b71ba42ff86eaa3b3019414151d78b5a1134246420b8416080c3ba83850f4a22d44cb898887e70f641f951d58106021401251d38fba1f6c205840d09214746109821903e5473e3ef87d7036e0e4a8e6d08d0da6422a8e5d0630da641828e4c05d00c208928e3c4d109c63faa8e2c40109d610528e1c2cd05923d7a8e0c23b07e1) (ReplayFast.packedGroup 6 0x1fa429b538181ae048a36ec385053647da36bc6dd0f8a1b5a9bfc22d26fb20141f9537b908a232a9bcc0f523ed4dde1f982d5111623229bac80707e54dce35087290f6d4dc6948936fa4de07729b6c0f5269d4dae40383f324b616fa9b4c0e908f94d9e300864ea6cb258436d5363a6261c829b0c0d708d94d7e40181dd24de16fa4b5c8cd12d54d7612285c8a6b741cc2749068a6b34d442e0485990b2232a9abc20307094d560d58773094a15c29a9c5bf26a324dc4b4534f8d7e47da9a6c6c923ed4d2e35a82f6a693180c310864ea68f134c5e54847822a211c36d53459212235a993c903264d4d0e2de93418f4a4cfe4af8930a67b478c08a533b92be1e9299cc3e107f94cde06a81eea66b2504497531580aa015c11252f1904a21aa95ec5ff0c954ac61068942a547044c36c8847908e25aa94ac6bd091d021e01a80df0032021a949c5fd26294a2e4a385d8a4ff17fc97452618d7a1b8a4bcc77312f149460748114a49f1fe4926c5970b79490626e8fa4a4773c3c79f82cb1e4948d645f893aa4673cfc2fd8f2ea45b1e8c2fc87a490bf08bc42f417987c605e290ec03d24690c8e1f28322a423168c90e51f9880248ca488c739122145ee1f2917aa3eb0f9c95851c5849e4a2a03cc40100f12266015889890871ffc42151c18fee4a5259ec5f9247526762d292f0933700b459e49998efe49424cbc0a123e926561ef92bc8e7f16ac39f498d87b24a4a20dc4010835262e200927e930f00cc9514985859649024bfc8110dd125e62d2926092e708549084967901e493a4b2c40323f124e601a922c925b00cc926430f849e0c3a1fac3d907e90bd61ef82f48553093415442a7849a0a9a225c405089516fe2d185be8853100c214442d880610b21a6c3dd069909a6125826884cb092c13242678496099a17bc3df05ed111e202844686930f741a4438187b60e0217cc3df05f10bce1ef82f28627093c189492587b247021f8c3d907e10fbe1ec83ee87db0f641f644178802105a467c0332389104e2008412895b101c256442b880610aa255c407095515ce2d2857288fb16a423e4867919e219a466c8cf119922fe46788be9157233c4554897919e225a423c8cf108d083649c820c90c724e443148f5927223d2460c9391249211649c884490b324e442c400f9182003a41fc8c1107d20de4608836914723044514825925a209247fc92d11fd242e496890a92c3259c4b2489392ce224a445c9671115244e4bf891292bf26344c54923931a248a45bc98d116d221e4c688869283265c4a04829932e20a2490c9971241243e4cb890e91e7265c47948b5932e22d2452c9971149251e4b0897292572584495491d92c22472458c961116106c64bc81b0925325e449448fb92f223ea476c97911d920ee4bc883a8d6f261c35b4919930e246247cc98711f122be4c388ae90df26144374817930a205a481c98512051f564ce87d4928b26643ea494393361f524a0c9950fa91ade4af86b68bb3250c2ec493f9282176249ec93f0bb121be49e85d890db251c2ec486b928a1762106c86d041921a6435820c90cf21bc106485b90d20832414c867041906c642d81b0801f20a40074825904a003a410c821001d207e40f800e9037206c0074817902e003a1bfc3db06fd0e0e1ed8382870b0f6c1c245758b4a15d22b8c5a50ae114862d385208a3f169c28f45238b4e148a240c5a9090111fe2d4847e888b10142224449880a1122221c405088512be20384ae8b7b168c2de45b98b4616e22ddc5a30b75471e27591c69fd308ec7f452cf85224b3a97fc29325fd404e1f190128847102421146ed8b5a1bb296ac29125a90ff612383fca58f0f8c96352d3881e4b4a948c239252149664039258a54f1984953529984864a62942c70b250948962009224a6670904346525587b64952925c403249549762d6925ca41f0f9c90753318c0647ba904c3e324110c0e1f3830286130f9c18444918b6212422bec5ad0af9116e206845a891716c424544898b621222247c5b1091d0d4e1f2835286af0f941ab435987ca0d62262c40f09890e5e1f1839687230f8c1c8438f87c60e3a265c40f099510f6205843c8a7316bc29c45378b5e14da29ac5af0a690d461f2835086ab0f941aa443f881610fa21dc40b087510de20584368873102c21c44c9881e1322298c5af0a6114ce2d7853287f30f841fc43f787c20fda997c6bd23ad16162d685848b0316b42c0457f8b5a15fa2c1c5ad0b05171e2d585c68b8b16ac2e245c98b561722985c40b26154b6630592d8879b08fc1e6521f8b5e487a913c3e5244d4cb635f86eaa65704b4188928902b54ca6092805d0501217e2d185bd1262263442f83db035248740ee80e1016a0472993c96d0e394c960cf93239266215e4bf8856860b09f4141862706094c860198418a63f056c98ed2a10831245649c8914914f25fc453531ba0f21e6483d531980ea3caa98bc0751e594c5638e8419262723644ba5311825a4b92987c85112e94c3634786970bdd4c2e032862d087d4c263c1877d064d4c1607e80f9004910662008418a2fb005c2f0825a9fd3168c40385bc9fb73ec484481cf1edd134e7ed84d309da13a47ec4fdb9fd2138426e8fda9fd33fa427a917ca5874c149618b5b06ba31fa961c36725854c1e3c087baa60b2e9c6a283611921)) (q (ReplayFast.packedGroup 6 0x36566ca94f719f22fbc66a877303560e126cacd871b2a538461f54f78cfe52ec3d287751b054d0633f9340a9eb1f6c183805929a2538c046801307ee0ebc1e192b7058219a423554f3830a14e2a78c58916a553be3b99340a9db08d40d054eba9d637c42a68bb6a9d715042a18bbea9d31ce43b24ccb82ea05dc66554e782ea4f32a72c3c52569050e0d981ec827f050c09f8224a9c700ec04654e183520e12a6fc4b10a6153760b481eca9b707cc95c81b5058153662a48de6a9af151c5da54d584864992a69c013003202329e6c7ff046a15349e64d958eea1dcc6ca54d1a3ee1f6c93254cf848653364089264a9970f1ca0c54c9836e0ee40f654c78ee6163495454c587c606dc11254c3836e0e52a60cb211c06125c6ed54bf8372114c2c151db8fae1e1c3c591db0bdd52f69e59491004952ee401867f0ee616243d2543584d60c2270cc2bf0d8250d270bc4931bb52cee06a812096532ca471e8b3b092a3862594cb290932125c70b4b299672124c59454b98d92040424754b5964252d4701538f836a03ec9c754b787360a749d254b5893237faa59c385295e0fca9bac29d07361dec0d7937529630e14a57c8b7118952b605394aaa893512420b54ab8cd20afaa09c3c1282552a611d93748f8b0a741cd82d3110a222c93988c905ea1f141f954a79bfe2c8424a8ddaa94b08dc94d880524e6230c1fa546b88aa070c9d483948ca706a43bd858b070a51ac0ee46518ca2176c32954a381d208ac24a94a1a7de50568f1811284ef03f413b830690835054089418b8472168c08a884123c220a449a818b0b81527e01a80de90b712c429a419b90b6215c0cd549d809e09a2a3fc6c928fd526e33882c0a9331dcc3d25497a8d6076aa4ac0370111524e0be8350877b03741de92b8a92306cc0b081eea917164c11a948aa91f061429b548d92be2242a45c549291316f499f87a29a5703a40738d2aa90f132c289548584da4f1a105c29d04154d063fc9340a9074c141835481881e10342bf547f82020c1aa3ec1b703e151ee90592b72699115622a81c10b0551d62269474a8f302ec9515477837a0892a3ac7d70fb651ce2c19471843221eaa37d2650fb21f6ca2d546da74e0772a35c863117951a645b8890a8cf215c42d5465807a037aa31c2ad23ed51861ed88b510520e0c0b7830b06a9517e10c8582a8bb207449e545984d60c0c18087e928b1209e23f847d0c2e209c224545b84d60c1ca2cc21f06ad515e258921ea8ab18b4032843ca8a712c421e53ad87624eb2a28c2ab269b04049a6544f907e236aa26c2a9009e512e4128882a8931904a23c81d11a55116034825d0c620a62a21c5491fd1510606e92b8a50f035494342b38f160acc1ca540787c6501aa1fc037262a0092a1ed33f0b7950ee10c8124a8730e9ca15543790ae231c1fa54358ce621eaa19c62908794e463c09390a8631a7437441a3845e15240a781a325d550be28491e8a6d708ec9b553a9857e0aec33993a88a3f150c0bb85c10a3e244c499542da56e1192a15c3f303ba50a643188caa84f03a4089542590164e6a9f6c6e9014e1ae415f53ada75a0aac1fd820f04264fb2a11c811251d50860d981b523a949de0679276a83f05cc0b88311113e20829f4c1a927d150760d981b500494fa61d293e8a83705d40d0541984864a5aa0bc1b903e550568f08868a82706dc95d53238b82068e99181a2a8031ab4073892f126a49cc8f089612536500408954118fb21f843de540f8d16503641f895ca817202c3c187bca8131d143f854078f0e0e4c382c7050fe1501611f881107f5500e35a82f4a8030b2c36c53ff8fb60c1a9fec8cb27f724dc2e04827904e21aa9fcc03101854fde02d8088a7eb1e2c1ca53f3896216043f08534a7e30eac3fd83f28d670e9435953ef8b2e1fe42df53ad85561f5c3ed839504324eb292fc93512c24784497927301ce1ab492f8995051a04529f6d3ad0fc60e529f5c1a927d31dd41c253e7901e17229f2c66905794f8e30691e8a7c3203c9cd53df90221baa9eec3f30f4a4f6e4af88c4a7b30a741c253d7a65e113407f80fb0afe4f5625c80248dbb038410186dca7a71e049e8c1b927214d669ac86d8a79f19dc23553cd8b824c8c0d053cb81b2059c0f753c581764f129e4c80b26b94f1e18083070d860b029e2c0e7053a044c94d93c3a4e621029e0c3f110b206829dfd1dd06ad4ef6077847ea6e3165c9b853bb8f1a16129dcc14f033d4dc6117849901764a449b889350406478408942e985d204820bdc17b0a451d0634f86e68d671dd40d483db0b2e1fe411785a3125e24c445a926d12be0e141c181db03ba1e943d1922d012e197437a812d0d0e254c43e812710de0a9c18887410d6625029dbc80f26b94da63559368a76b039c9d9c3f326f6044a9d7c787275d4ec60798124a75f06ec1928396a7571ab49d553ad855647da9d5d37f12d61b629d4c1c30b054e9e4328992a74b06bc3bd8384a74701641405341a68216fa9d0c62305014e7e9bd83f2a73b05dc0d0539b848217229ccc62109114e5e0dc8582a72b086408f5393835616442b9c7730ae54e462268582a6e308bc9b8538f88a202ca9c6c44d24154e2e3ba91c10d5a0a749abc96324e622d49ab82f4a7130354091420b8eea1e94105898924e60bd29c3c44d270b070c3c68582a707) (q (ReplayFast.packedGroup 6 0x55f401f8ec11d463a7c727861108be0144abf8ead1d4e252423895629dc7396420895851dc63b047638e892afa0a1cac68951106a563c74f8e4f1d32011c308805100fa064c0cc8e7523de3adaac7ce892ac23a8aac6ce89050e558474f80470c223a8cabfc6170be6190474c875f0eb23adcabf8ecaab13185c31f556b80b25252771ce59082256147608e9f08ba3a24abe82871dc6397c74495611c9e55ac03d882d10323a8c7568ea708e22592771ce892afa088c10a811d0fde56143ef8e890dd655f472780511d12558477182230fde123c3ef82150b925422ac3d1ff088d39661f283e125863a62208ce892afa393cac595892b0e562c74484112b0a39644c588d3103a55847518e752a4a3a643ac833b1d95562eac28ec0ab0f5614ac38e4f1d8256261478e98ab0f393c74484112b0a3964ab0898b11b620dcac380511d45561e03e81931d31561674483e507ce0a4c90255838dfe4b12ac0c6012aff140c8f4555d9a8a0d946d65301805a1064941807aa567239443548e3a452238a785c28f005a236c4698837103a01f41b292b29e0f1bd4a2e4ee786ca0dac6634ed387ca0f9c13e80111da53b6eabe8e4e9da70f941f3930104fd3b46008825a9d9f0f8c1f283e7057a557415d4e59aafe3b6c2fd8f071cb23a54741c2db2a693966abf8edb0bfa3c2cab08ee72afa396401685cf1da239641f183e507c20cc419b833b1d9e3b4c7418377032604b45cd8b8906260d6c45088352ae555fe2fb8e9eaafb0a44a8a557b82ee53a4abcd215033d55de1ad8d62aaeb251c38e531189ea4c42ab9c05100f955c6028819300f955be04b80beaadb19cc05882c2a7f7198422348a9a7f622a2ab5c10b1d59553e096954f261e2262aa7c5f52a9d2ce648488e2966715142a68b32966b2cd45628543167155a62fa87572581559e2d480ef0419237e46f881aaacb2adc1af8abaaa9f1bd4aa7556390322592ab0c3e507ce557e3168065050955762f180190509556ea1481daaab3066403e55578c2e10a2aaac5252aa7016c21e555181421984224554f8eae13b438e554d91b2105aaa5c7b507ad552623181eeaa8f1bfc398554587c60f94aa1c1450e160c9a998c045266155064ab868aaa7f37341b28d4eaa7b225c3ea4b7f87c60f9c1f08b9b16fe0a745b5553b87c60f9ca94553983264b02a9bc0470c2247a2667ccef06ba333aa9ac3e307ce4f92a99c6f5025a54c418888a1024e21444b6815906d61c72a98c35f06ba54ba952c6f5025a54c418888a1024e21444b692a502b154c61b083632a5f0564987871caa5b025c061542f808a50baa95c60323d154a605382baaa4f185c216c0510859549630b92b2a593149496455238a4a188421e55218df204cc256551f8c1a140c211542f8c1a50baa8ec04523d1546e37a871caa33180c21155178dfe4b4aa8ac3e507ce544e02c827c9f9315147e4551187b61dd44a0550f914a230aa86c805276708dc9d9550b919a1f52a84d5092a16375c24b8b1caa1712642498b14aa132c7c6ec84951bf9541e2f2843b0e13130429c47058e121c12a82c7750f49518e012930528c50abe8fb8307055e09bc2f755038fb214daa80c245101e1a32a7fc21310f553f640b94fb90920562a7cc9090bb1539e3ec87e90dc9538606a823d03e55346027802d00fa4a0c20a54bb83861e342c054898ff252229f5c0f101e600929eac80b0b914dee9bd83f4870706a43ba8382877f202c35283bf0f794dbe11c8495284d49ee1d6829d27d50ff612180f507fa534292bc59703b93f260bb87390a41388612183f696df124c5b74d678c722efa1fec2432532029c1fe83f7075e0f0c16085dd24f522ae455893a9a7b4774012831706a9343e27c853887fb0ff49344ba3814e495a5cfcf47032a3f223eec5910b1e388a1fed299014e090c1fb83c3075e0b042f580f524ca1f6c183826d04de0f141cc88110fba1f5c3ec87f307c20ff414d80b5299600d48ea947b027e10eca708b9f19f62e8c6b38d3d17dd2e8e6708bfb0ca6343a5cfc24324ca1f5c07a87db060e09b494c803507ee0f0c1d783e10fba029c16085eb23aa04fca70826f28f610eca3783c5073220443ec87f307fa02d4a6582ed173e2e8c70bcdff17ff385c7014b9f80d24adc14d8b9f1b0a38043ba8c3d03524fac45e88b510c6262471087a503ba19fc1148bd4973f2e7c6b38d3d17fe36562498c3e9acf14ec2a685410a622eda69ec22f181e37ec2cb85bd125e24c445a895f1b29303e11781ab0b16302e9b785bc973f2e7c11a854d268217044978931116a49b44af8c0b181e359c3298d42981f165c9f581dd035634f2605cc13181652ec6074b9fa7aa2d2c117859727de24bc49888b524da4fac0ee81ab173d4f565e98b53174a194e1178652a6830d94a734e218b2237d495b8085010653842c1840f027e02b48ea4ba3810a020c14d8ba31b3238f47208c5d154e1dd49f5867f116a26243d285910b3238d471094e108aa4f525d1d4f917462d445ed8bdd0eea08bc2cb9340a9f30a6c7038c41046a4fbc49788b527d63622a7bc36502ea1cec1a654f5a9ea45043ad91bea9eb1d5c3af91449eff2eec7bf8deca9af535c5df4d1183a22f9a0fbc1f729aa03d412194f497eb2fd4688858b17f92fd62c4859717e9538695b8585015a06f416085eb0049) (ReplayFast.packedGroup 6 0x4fbe11793ee933710044cd473f84861cfa4b3c3e112cd24964038924aceb00e4b3a54ad85c252b2a8bc5012a2d4a5607b9294ad1f083c10c8122ad1b17dc4c5568b812e1974153568989d61062b43c5fd08315a169e382baa887161ca21568388a203ec245548f8e9a523ab40c61d0c3e1fc2421c547108559fe39d834aacfb181414c567b814e028c8fb5679896259cab3bcdf5163612546ea5675852e4a02b39c1b90b0159c612085c6acdf1fa43f1870d25dd59b60318438acd7085c10881eeaa0f006c0bf95068cd719ac22d56698cc617fc2f756678c4a10eab32c05f0449598e1388356acc342ecb2fcf3902163db293ad2751329597611e80f30449596e30c82668b6316c407b8224acb308cc0cf5657881618b493556558b1616f24eac9d50bdd2abe116823704662abaa74c54129d1594e4948906aca31b042f7564f889a5936a3a85c9041e084c2c1964b8fc621eaa0ac0e7093250549485439845e201ca1c56498cfe1fdc36c447f81d2125c355847eac8f1c043985645814e0b02a3bc7db0fc61eda2d6c5ad28ed590e1228122ac831e0c18a83bb0726085c1a8563f81ee4e061219380a50f08f4943563d845e076ab1dc22f03b958e61af835d17ad53a63ff94e8ac6f24ec4669258aa7317d43ac92a52a7158d637a8310aa6304bca9855c78a325482623cc471891382e3ff8c0e965b382c70f849516593b8e2b295c71dc558ce23885651ba955c60159570ac6300448f4562f89c21c72b16c1d30f3657dab15c03308322344093812d062253dc9725629905e212ab13c8d52c4b255c34156238ebe2efab10c0d70115587e8f6882cac3b029c15f55d3906e239a31ec71d2ba618f271cc8192495318e71c8c62ac3704cc37c95909b1b15946c6561983aa030aab7c8db107e55ba71cce390b1638fab0bc611084558560998312ac2711c4afc5601ac02234ab08c619009e0a34133560f8cd20b02b06c23b100e0fd492d8fe8ac1731042c58dfeac0712a42138816a8cf519c0ce4821880a580c0998820ac130114b03c60923d1581633486a6a79f02d49e756038aca567ab00c81d0c75208e4118414abff16ac2d7855eabfb37dc2498dd4abf7124c6f755f980a6186c21555f78de6578c910482192122082aa0c65d2a8225c2afac6f50e3d57ce0bb82350a861fe499285bcabe3196c483890911da235c2248003083557be2b287971bf557b691488d6907b030c41e921902b957ae27b8422abd317a426555ad816219cc22d451da432235c20a451b806656b4912447b8a3a146c23d8479256103b600c80de81d703ac0768816abcf4f6c3d055e582b2578e987871e97a70d541ab831917a309cc2f74b4d969a578c5e8859717a5578e2c5859117b1578646795adab5a236aa01c0ef2805577e34d86e482ab4a840aa55dd9232234a978c12f0de64bc2aedc8050d5608dc24b9365a6ca0fd2aecc80309324a44aebd3510db54d969b288c8abab016404655d3928e253aaa6d54d12a14a162079284aba3016c21c47a78ff21e9a623cc4d0b12311aae7c78d03860e52ae6c3ab074a2e6a9eec7fb0ee64f72abfc5fb2afd1bde37b87750625210e2d185930e2a210c9768764a9e30eec9634d959b2a30d25a6cb4d29e22d3aae5c4fd0845491e4049246ab93511c31f53958ebe0a2c3204b35841e4e52599cb331669571e2eb84aeab8b1f8c2be55c3ab3e242e48588a0ab831d5c2a755bf839e4882adec7810af902562038131012a205aaddc1b90b0956de04c95b6ab73185c028842aab6f196c22344118c2e1042adad22b039e25d44289220ab671864a4e55b18c2e1902ad7c90d2b5b214c0ac55ab8e561ee2a79c74d29e556a615881bf071d569e1d2871eab4b0fc4ad1d5950ec9568641488c2a85708b4a15559f82661be4257559daace250aacdc19500f956660068312ab2f19743455595919a260aac9c94712b15646189886d914621b2ac7c23307e956364008765130623341fa558b90020fd2671c3ab19c555862f48730aa6315942575289825a00cc0ac928906214b2e0c98b589d2b17541884e91aac2256c3454e4dab160ca4726832f2b1a551474f8e751d623a74915956112e93a3e0c992e49c9b0cc47658e9f1c9a3b1a746c2d92a753936ac68e4d1cbd39c63ac92e09c9b3a0caa283e307c24b64173832f065254c47388e911d1a3a3c01984f5025e563c91081590326393414b8e950eb24b2aac7d21911ae4892a98ce991d3a0b9c96c840107c60f8473a8eb1006613d4379812f2a620a5c760875925961c74987815aaa6339d4004824b07ca0f9c727804f032605645bf88492a62205c5b3829f16f55636ac585fd1d3d562e1988ecaab0b1974343557f883248bc343557d906a01f2ab1c4df1d61558646c922480ef013c0c98076a4571384379922aa3ff1d6438e51fb89be1062771c0990aca1122208c05108213b6e30b8ed58da618fa751c07b1d134afc31f441188e210aa004ce892afa1044ab18411001200b476d8e88801355fc77186772b0a3a24ab087ef04461f7c10a958b0012117c2e48ed5091e1b8c092950880133a24ab08ea71d463b8c2088ead08e200248ff91faaaff55f47444ee388223b8c744957d2ac7393c0148e5e9dc73a24abf802d1db510462088ee32ac655fe74f84631d8d558e7718e59050e1044ac28e892ac2)))) (q (q (ReplayFast.packedGroup 6 0x353abd6c329142d587e01f8090a90b17b418f831d290a0092454c2352e9624cc4be854d0ffe05d4454961f26815eae3929776ad730ee4b5c5325a64a0804a2256b9863a5ae2bd4c7250e1951160a792f494730d94a2249cd939a0d9451c57a791ea232abd2c4630dcd5e8e11c84950b815e862f285e90d955e7e1e2929caf3b08442e45701829e08cc1d58599131a231c465885710c65c02bcdc1750e765d3abccd27904b600e4090579786aa0d4c0c08280af2b128c4898fc8af270e44b4ed69d07255e460df82beaf1f1f8c3ed8b70af1b087c092578b8b2e2fbaa48c0d50242048cb47949103de00dc9f55789843e048abacd7590a6d511611a974b25da15343ff94449a1312cc29a4b718d361eda3b5c76b16ee3424689476b8ed62dc4682578782ea4c92bc2c5eb0d95586e127961aaf071f8c3ed87bca71303dc9c45781896e11342be577f80f620d4450577d8cc61a9abbdc1b707720c541c957798cda5872bbbc7e30fb61eeab80d701033d4d56a888775074a26243d149238b4e4d543b9892312895dd630e864aaee7187432457718fb65352b28c6c52ca115be2b7847caedf0c741c94fed8fea1c543b24fdf9fda13447ef576d99fe2db42a58cf4aed706dca78576984d65da250bc7e30fd212cc393870c9417103c2058a1729e6282abb4c31906a55d9e29a8531030610ea773c40f081614c2667cee7199d587eb0f80c4a8df103c38585ee92e751bc1358972aecb33ec2498cf2a88b5c7c9a0944501895d8e1e383f896e31dac6848b70938b27142f75761944217ba50dca1b0bdd5d7e18c8354aebb0d7c062575b806a0232992c549046a053c99292eaaeb312cc2b047c3a3be14da3b5c54b0a8e2dca3b3c76b0f861d9ababc7150f4558ee34c86e68b7758ec2dd575581560afa921d24329d95d1e11a81752e8d4e9e3b981ab0f464e9c0ed53c182ee4f021c0c77507015d4e1d4836b13194ff61b593fca747157c9d18560aea313dc29c53a3896253ca994d3a32651077e0a781deae9f55e43b2574d870e0af2ba5c54d2e931ffc2e05747a64a16eaba2c315244d5d0e29d948eae830f14a02543d84521fd42cb854d0f4f50f43d3573f80ea4d02666cd1306ca3332b0fd61f2da14bce97985beae7b49bc2de563ba4de58eab9dc0512a4e574c03d573980b6122ab9bc23d27115cd61078580ae67380c2a58de4ae630dac1ae8d6cae5f08f42d8572d8b2e0eacb66572b8292144ab94c1f517dd5c9e0ba967e903701ec417881aae4b160c2be81bd25895c8e3ff971eae431ce4291571f846a22a2b8ec8030b815c6e0ba819ea5174a2c38f48a5914a2152454d4f70a9a22a2b65c0512d965622b8cc0d123b95c5e2a68dacae2b1cec1b287689a1315242a68d08ae27050411256e981ee029405485b12dd2122ab88c79312815c3e2b084b10abd5c3627d8538a42b068490a8764ae1706141ab570980360222452c8a506995c1e116970587562632b81c923118907860d5946d2931077e0ef81f903c15c0610081da91cb10ec07e830084cf186c02988e504cd5bfe6d58d5b06ba2ef2573c1bb23a92b865738ae12dfb124c57256fb80c20a0a9e0c23327815b7e05296deadf300ec0444e2580ae14e25e4cbc917b638942a48e3cadef070c1cb56f580ca0a02b79cbbd2de3380c2a68dfcada703e4b6956db900208ccb6d56ef9b6a12546e456ed87e25baeaca8768adaf013cb5e4bc9adae2f542a38bc8adaf15342a58e1e90871cec421481f84325b5c18041b18362207ab74c0630a5a10f2a6bd4d929ad587e015961eadcf20b403d56e58a9a382ab71c73b02ea4ac2b70c7ff046a15342e040ed802203b2b6fc1e501bd4e762a2939cad67004cb5956dd99fe0dac67256dba9ee543c1f856d986be2d9a472c87911ca492ab6bc389015a4f1ab6ac38905814ff611993fcada7029c18056d1a64a17029fec54d27f95b3e10f811cad9b3fa492d8924a7fb201c9fe8924ad974afc03d56c980a25af2b63c75923795b163bd9334ad87007c06f56c184d60d5a062c73b0ed103060ea80c500060302b5ec02d2d795afe02d9178ad7b01ecb5dd28313155ae60db8392ad6f03d418042fd85fa1b2a634cc6b18e60e7c63456b5847a0492b59c0190111587e02796112c3e01eab58c23d03d95abe37a9292ad5b016c21d56ab8dea04b418956a980625a9eae48416ad4b32641d68be4ad4708f408e56a1825a58d24bdc97b0ec95a7e00c82bead3b02b415f55ab8fc61f6cad5561b880e586a410c24f104157de27095f6a89317dca244e8f8bee3a3aabdc5452af50abe95782aea64708d499151db8fc6476a191c5ed064547e62fd91f8a3ff17d48ff562d89b658b28fdc03323f501de14480769dab17cc76a569b8062105a421c7f5108556d62fc95b4a9df1624a775257845e495aa45c7f9291551ae3c6946aa75720149d5538b87464e2a9dac237276924462a08910ad3313a4b4356698c3a59a2b2ac22f2ca9505611c9414aa63136ca9853218bee4c82923c3e3248d56fe01795bead2f00c420c4edb8be63b6ab4ac5fb2419559e1ef95668fbb162c3ee54d98a9a53629b8c3ad26e14d562c79354ad170b2cb4556638302598ab49c3a726fd56ce14695b2ab971834ae547098e8a1c221c1c3a507054b2627d92c8877f1e0c1df53f1845a4fc2b48c241282d) (q (ReplayFast.packedGroup 6 0x1fb43f192cd04a6208435086a52792535433b87e902425c04c0c80c50a6e3dfc7b690732176401470b8dbd0f6a1cb4198833b210e433c211905d1f5e075484b834109e23022062c12100d25c04bc293c90d521fa429d85610abe1cb4bbb853907320eecc2884b127d6048c1138c611b5a36a45d380c51a3a0be2630cc61296e617470b4a5f90421a84352869b27921f6ca6a86630fd203dc362980b02425c04b4785ef14be59d4c0c8725057a5364afe8f7f0a6e14d424180b31a1d57f63528f6d20e636f49708dad210e613419a90cf03a23ebaa6cc7250ac2157cbd69776a96f31841f68e171196200449b94b71b2a5954afe54b787da230c45a94b69a1f17bc26091d490431a8434d93c90fde1fb43f494ad08c6118406480d130165364041811b052204648ea9713026a04fcbc396512cce611c68790a3212e42bc80290cf1f5e40ac82e90c500a6028401984f110415e1e3f187e92f51536634d86632f8a1b2cbed87e90cc61a6cc0586a12f1a2f4c23093c901ee122cc0182989a1f15846878512a9af535ca6c8bbaaa7f20141fa54458a6e3dfa9accf710eb23dd24e6d81d06d627329a8c8050db149066ad84931aa539c684190c3217e39c48374dcda4823eb26e3d3510dad36f683990d10eb243526dac13902d9353e14e82f29a3b124c6d040c5818a373252fd65107760c74bc840c58ffe1f8c3ed953f018a603c6de4a5d90064d6217cc7ff26b25eba062c7ff046a168c1dd87910fc61aa468e8d4f14be29746768c2f1b7a35e41ef873b02ea51140d4829d05f203146e398671b6936f66a78c2f2f0e36f2ba5c54d1b513186bc297a1169e5d2c5a786a90fd23184c2f88cb1192201c49b89610b821b64c2c574b8d522004c37985d11962324ba5986cb0e308ec40385c124b652a2ba5c93712c25d2c36c8bbcb0df20041fa83f306d6615c5a5586daf0a5e84354985f10020fd446489610db237f2c35c9610da9616ec2d8c1d07362fdac34c8050da9619ebc09650b0cb1134245586392d64df2c30c3a7073a337ac2dc3a7073a3372c01d80330b65152c2fcd1318ba0e9c69b8e3d18ba4eacb288e16ae330324b8c4bd1830a5c2cbaf8bd0b0bb0dac1af8b8caf23404cbc892c6b0b7189cbe586cb00ca5f9a630cb4f18c2616cbe092e129524df471e585bb09a6124a5483a7199e2ddac2cd6f117b531861f683f5100a3182a5bccfb1b0a37d4a5b8d22b0af0e9c1ce8b68b0ab30f42a68b4a9a2f33ec2a68b6c98c331841d38d16b0a72db40a78cf4ae1b1584c28970d0a252d3ebff8233045a2d3ac28c561096a157a687c5610abe05fc687584f8ee606ac2c88570b09b30441ae8b50b097035cb215235a7de48d49f45849ac7235a2c23c53b3075298653089dcb08b1c542a385932911610e24a8da0b08356543b3583f80a609a2c1ec16903e949363fa854d249960ee3e18f7ea34f0e7c1d58acca25f08cc1148acea25744ac3ab912ea34b449c8d38759234960e61db8394b06f08ec2e05835887614e2ad5c95f0f3d32ce3f18cb30d3a56ac9775833828a1322c18c3c307f15efe18a97bf072556ae1e895aaaacb00d40444afdb06255941b5836515f960c65888ac506ba2c02c17c20f0b9160b636f97daa9b3535ca6c854b1bc534ce2a18d329a6315342a28d30b05704ec2855829a4ca609e1088356b04b0c64386582389fe1c32b0ac6f52c2960865a4835f1689607e5cd835f171160764e6835f13912986530835d148d5ec6bd88bbab0370edc18a95a8ae271fbc3f6813d2e252b9e0df8ae6b0330a441ab58178ac241cac0ac14123a9604e40083f0b017102cc055811827605b2c07c72d0f750d260ba8348b01b0e7c60b580b881a5e14c04c0f70915601e1af8b7a9b931ffc4008dc8addb2004b76580581e6019a3bcc7e30fd212ec3bc57318bf65b5aa9fd7312a7d5b262fd96c8b0070184be558019b56380c1b58bbcafff08ec117823516915ff6b318d3caff7152c2a28ddeaff32ed45db853d177d5fde2c585951bc137162c78dc4afeb091434657f3a91e3dfabf8c6012ee55fbe301977281a708f4069811cafdb189421b56cf84225b3abf5c0652ccd5fa60c181852f955f9e3f485392eb2103cb2854eb97760dac6ff4f7fa9d63dfa659c3d10e4a32ca3e1cee70f855e36108978cafb32004bec57e5975a08a461657e3a9ae3dfabf0c5f72d795f7e40088051c0534862a08d20afbb035c09057db8bfe5dcabecc7fb1c815f5e2fd96bcafab1f8c3f485ed0e1a12ec01257858bce5e12be5c7ef0fc61fb43ed97caafa702940518224afa3017c21d57cf8cda0afabe6c0ad04495f2e9668284af931edc19b87bcaf8f0ca41cb57c58c3a189c14c57c386164952a1dc20f28755f0618a94f12f7f085c1aa544587320eeca2281a91af15c36b86855e9a1f343c2af54d9a9b237fabdec01f02d95ece2388da0af130d94bd9570184225e22a45c7750746522ab62c36b0a965c02945c3c725391de6391870c8eef06ac10642f98b465b14b2a40c58e760f7c0779567112a26044a182f9018a1d943bb877904c217d494557bb8b1606ac90857b980d20682b9ec40f29762a8a92bc21106a925de2cb973d24ad20ae4158976af6f245446557b5803203f49e35579aaf21da2bd9c7f50452152c0a787152f355ec62498bb2aeb35d6429c57afa682) (ReplayFast.packedGroup 6 0x1a9c23258d9b18a1222c6bc6ff0989635684990bd09e23eaac69c6230c9162762f28648b0b31ab44a05839b072167ac26d89d30b26132c68c5e52fa16246c48909921b613d47d858cf89e24252c66c77502b9632e2ed85e30d4d022e045805500b6123ac64c4972a19631e2c687151fe9631621e805f10f55baeb7583f4b187426486384df1f6163061ea86a50f7d62fe33286a6b17b1f8c3eb86e4b1771cb43df58b981ba07d2c5bd1cd210552ce1e887be91231f8c3eb86e883f3052497d415d87360a7440286ad02ba0bd40fe8203296505764489273116e230c1c281f926f9055e322864724d500160ae800502ad62d6310864cb1670e7c5f14e3383a207547d14c8997ca32641d28c88985716542c38c2a98b738cc71f859118b562ae2ca858718a95ea67008da9075630f2b44c02b2d115e162fb969a80ef00ac03b55b58bf65a6a915c5f924554dd601795b4a6c708ec9ba49118b0e2442158c2b126c50bf633682fcacd31e0cb34512f846244ba684c7451a1137263fe8dc8aed31e042c15763901a5d8abafc7472ebd5d463a39768ae4f0d94b9353bd8d6a4ef2a83c7452a0d5a660169698ad731e1cb5c570b8f024e5ab7ac74d2e15580e31696f48e1305fc38454bf8f1252fa23dc5a908f556462019602a83f093cac8540f82ea507a9ebd48127ad031606283d10fc61f6ca0787bc9c4b016c712540f8d4a0316062940f0c3a62dcc59540faf52532cba880c50fd2534ca07803b011a016402d917b25864f24c239072a81f0314ba894d331725ea4c5594cb0f22040c3f493c92f0a535c8699073212e3db48c192c30062503cbe098b5205562e6ba88035018a62cc395825aaf534f24bd458b78e56193ac5ac66d058135de6bb971cb1671f8c3ed98ab0f6d5ea6c5597a8b16337f46fb858b187d62be02d8057315b14e42af58ab818a628cba858a9a45e104aab7c0312ade105ac53cdbd0eb61d7c86f58a5802a006c04658a38072624ac50c05b0119627e30e86030c996276c2684e909d63edac4dca97153e1294547589980b6599a6ddc3a118b936e66dd8c290b1636e2c4bd2b708cd62560d0885907d9612610b8580b07324a446a4e399c7223429b1c1bf307137362fe803309ea4d8a5e5d8491b9a2f2ac49c60b04b56246c488fb709de3e92c48c4f309e2427a65bc5950b1e32dac47d0771e563fec14697e0b11b0da45eb5881b1020d6c1b48d688c4f189c13f496b92d654fa9a9c80326a61b6263dcc7b073a2f82c43cc91310e329ac45c31520250bf631382fcb1133cac83b828d1ff5621e1b58b5aaecb5d9467e4f5198d62d541b58c709e4740747a8828b1e4540761478289203961a628a94d6b0b7326c6518493194933aec2d8cea92d725acc34588581ea047ac41cc9118da0e9c5f35875b0ea4df2c40cdcb06c63532c3fcc9319020d7c65d4c95997e32541b58b5eb0fb13bc20c57b1af622ef2c3dcdab06d2380ac3cc72d0ac161de3ab96aeb0eb25ac9a853fb81424feac39cbf919d92fce6748bf3073a3362ba8d75102412d66144834116b14d8e9b18416b0df04bc26f92e4b0db00b4b575867a1c213d47da40798bfa01e2c30c02d2525617e27d9810b0bb1b4c79f5859a1aa13d47d7584da13e425c2768fa4b0932f2c27084f5212961064a398338de61c7ac10d2dd14b560766f28dd10926378abfccbbb16da2e9c5ce8b8126ea2ee2ba8d7f92ea1603e31c8dfeb01718e4a425803a58641cabfcc0c525b116ee11785baafd75e34a1d81250b625f42bf2c72b0e4a4bbab86c39d2e195f866538ca30a9a2d6abedcca7193a151c65157c98da65bfa5c7c35f171d460e2f985fb230503160629750af5f3ce486990052e62425abd6d0012fad5eae01984f525254006028804f20015ea6bc28560af0f1c2cc19540f8cba0b2c04b940f017d33ae6758c2caf0b1f8c3ed97598e5a1edab89d713184a33941d08d70a96f408c165908ca3870b1c8e19030969f2d3ca5b57518fc61f6cbe44ccf999e2daa6bbc8032bad33ae6bb83a119d55c4eb8983a7073a3352b89cbef0736305ab86c1a928555b7612980249a8f0d946a356d9999e5b645bb566987760e52b1ec5612c735d442af4d83835606a46c155fd86ca5e6a9c4d3893099536645d8893280552debff97e4a90b2004c2083f4a78f08cc1b587392dd92fe6c308bf90736307a9c4c36b3041347614e94028a7f5fe4bfd8de70a7e37c2687c23b04662eea630d63930920dac5c94a61adba2db252fc233045a2d2a410c9cd14c11fb60d5858b2c790be61dd87ba818b031417c86a52ce91b2e6d48d1d1b550316365840d0812119c9e480c50d920be436587e9010a1b1cb568021308e102420780d50fda1cb4bbb83350a251fb6011840902da15847d79097219e13c453246cb85f21a9406286c90d8e5ab4350869b27921fa495787250d965c04bac8f7f0abe42ec6de8e168d97021407a87ef0fc61fb43f480c902364754a42813f0e190be606280f50d421a9434d93c902060484bc6846308c2032406897db0d921fa417c840f081614e4c23855f2176428c857847114c50be636482870fd24abc39297ab07764f1c13697eb004a611cb8690d12146425c79c80512fc10316062869b047a0f4c06a94e1271206d40d98b352f0a4752062c69b14be5e14bd096690cc61b2c31287db0fde))) (q (ReplayFast.packedGroup 6 0x1b4c2fa995732ee577447b88f91032234caab922508264a344c584ef09ba009c0188e491dde104c26e84ef32c23bcc054840d082613bc4c592251d02395c09d805b0049000e766844500063b7c22584ef1e05112e2fa8edf2bba3bfc20988d11032240caab84ab1dd265d477b4003888a241c47580031d41110e01f80de8007118475485a90b463b342fa80030826234c47c849b0d9a235c49588d111ba153c2d28e650886112c32a99810d4e3a4c3c8859a800717d427784f509ba3bbc7408ef31cca000caab8ee5259217942f495553302395c749898b11d2112a001c5a90b4a000a483c44508ce23ac2228ecd0bea241c494841311a22064aab8ea51d9a39842fa9969021639442fa841311a2240c2558eb31c8a245a494c4451d41245e02d85a50b42169c2d185252aaa57442f2844d090a38a4265813f002a6592483cea10bea16a42d184ef09ea39b47408031082e2344469881911f2555c483849d1dca00dc02d923891df13bc77d48eb9d72111476685f52bba3a82222c54f1d9a16942d189171d92118c22e84451cd63bec776995b11de23ac484892b11f224a472a8423099a167425581d11de213fc73f44458a9e3b3422284cd1c1a23dc46e8e1532b639b42798dde9c2b133477784f32a3a39ea706c54f088a13342118ecd120e13cc6ef89291c19377ea8e8e5a920f39b44948e56888b153c76684450846377c2558905120e23e44768e611252656c7294ddf9cc2108c2d38e1532b63bac729892911ee2064a938ddf1dc1385621188ef11d624ac47c89291cae108c2d285a30b3a0744706d51d1c9524a62d485a332f111162d285a30a0a13dc2228907095639a47798eeb1cfa656c0e888ef12561672222c5a90b4a169c2d188ed125265647368e671cb61674222844b03a6024c72e8e6305be52acb07920b270a38542ab8e0cb2b324a447685a50b46656c77799591cf5377e2928ddeb30316a42d296452c3a4e149058dd4923701048f449179d923b342d285a308c61174cc084cd1d86245c48d88dd120624a42558e6132b63bbc775859d09fe074473d59818a9e3b342d485a3330213947368eef32b623ac47c849d0216108c72b59818a9e3b342d485a31d86245c48d88dd11f61274730995b0216108c7294e118b52169c708597f8cce17bacbec8fb11c165e6085849c9ccb0b9c732596f91f2126a732c5f51cc200c4cad88e9082d3926734996f1cca39242f29978889716a42d280a10cc2112acbdc80b0b8965e6aaa8e6ab2bb196ccae91f30d0565de2d485a332ba126ccb5c8f911d5570600d816c9d87169c2d195c08a9f18447508ecd0be23b0c305854f006665ac27795dd08262344cbb8903095565ae2ef85f11e063a04cab95dd11ee23e477d881911a6555c2098ee509ba4b24779454f8c1617c4cb5854f082e65de46888d3103223e4aab99571dee3ba477f99758a4a65cc232844d32e1655e2d485a332ad153e2d385a309d21d5c2a78418b2e716942d38deab2e316a42d38dd28007238440c88ed11a211140018416abbb169c2d184e90eae104c2a7d5dd0a9d656e2d485a532b565be7348e5b1cca4b247354ec38c0a3b0acb6c5a51bc1658e2d285a332c565ae26e8419268a12ae2d285a70de612aacb4c5a90b461274c938412aca716942d386f309b265a4b2984aab2d316942d1879709b2166acb3c0a9004965961228088b2c71e5c2cd596189de3b92cafc0a3015221eacaec5a90b4a196c221490180f620dc48055578b52169caab595b81321112cacc1d10b39655e369849ab2ab2064a9359538b4616a46eb5951842214caca7c80f0b8949864079260b29b649c24e41ad90fa027c15481ad102d652e37c8310b29320341fc594785b652aaca2c65b0891650e014807a9e17186402788d11e1647b4a4e5941900616fa342c7990bf21a12b9fc4992e7d64de0329936b27f53fc2e3593d87a61efac9dc7db091d64e640786bd0b92084c24751c9a3920a12c9bc62d087564d63a48536b267103c25a9304a9370e2ca4d592db25a0c0ac98c5e30bba193aa4bcbe700ea2d2a383c1a9292e4fa2381c7070e061fc2c97c7450fe21c1c29c592d81f20b02c95d1790c425f44032920eb2531284c93c8fb11a9649637e86fb0fe1648e11583ad01760772bc0c7852f01648637a81332c6a242c256591f8ee616343cf591d846e646e1d483f2a8f308aca3c591982be05949825917846e0e6c1f9534b81de4d2ac8ac3ab0fd9480e46388cb122624dcb9097a32b12480c4b259138bfe192242cc36710b11b6635584970db1644616d9458b21708dcc85590f8e7215143b4590d843e123ac85d37b0229642635e9907901e1baa42cc07529da216492c590582ee1ce440083f5118e215c489897d2cb23f242708764ae4305dc2a29720b2072164a9f58ff900663fac80c7cf0db563fe11c84990b8102061b5925880ff0204000807eb1fb17f449686f52bc563ee020952ab1f3059406c81f4b1ef435486d84e3213d63d6333845ab1e718a43f858f1ad021922c77c4692c0e119ac76d07531d741e43cb907ab1d3515418386c92fd9639e012930500b20c1ac72c40d081211aac71c23707e5223e35686d9111e0bdac70c58d094a46daa9ec5a907be1ad4a9e82f6b1bf4dec089539f846e4e7c08755618c0e558435358dd881a10242f585e131b7) (q (ReplayFast.packedGroup 6 0x59c461a44d188b265ec2e5820500061c3c3e685a903fe1f1c2d38db11c262f0c1d585c51c22203c1b584d11c1d23be2c087d70b8907060e088ee920b00d4cb348eb829e152cba74813866e0cc41c94459b2a6081622c9475040913462c295e73025116610288eb08b224142d2881317720dac6d344598b4a168c6fa85a50b4e37ac102880f0b4a37dc1028813120a000c38787d10b4a1f1c22c853b0eca260c4668da703fe1f1c1fa4459840a204c4828459000616946d389550c1a181c2c284d10e5e37822c2c0030e1e1f440ff87c70da616124aac2050fb23b9c22c87db327e171c22782130b3617ba494c2450b8d24162d28df888b316944828df912522554001870f040a1c04482880b102614ec22c85a5189e489c5c8cbab06d60d7c5c84bab97560d946a54c4f840a24a40018955120a204c29d85a51b4e1f443e3870f0eca260c46681ff07e911663e885a503fe1f1c2d38e2d1b8638ac62784592b492556482895532e5313e2d285a707320eac1cf8c4f239e36425e7c7a327b6604a4aac2051252000c37f87d91ca524a6475890580061bfc10287db0fae11342448e5710f5121e494848e840b168c1028487120908165e78487040a168c22689550962378a628c44d28e52f3e2438e448b43084ca664487890e17142ab82050b4a593c6f04487ac9e65ca22cc5a50b4e370c1b58bce840b121c22c84cd000616942d385a31c5239541028c510a9e1cc43068607089a11922a7c6fd0dfe59ca102c5a70b4638c426685a10b32391c10286bd324a153c39842058b4e168c2d28e290f9a08140ff8e2f1c621c3c226938712aa364c37f83a50e62397430680b508cd3976a3692a89cab116400185a50b46169c7148781099a1134b9286ff12a939460e1878d0725355e46683f2890f593ccb984598b4a121c6fc84870b4a168c22c8df48a9f181c30086e288b31164109868d0a76121c2a7458587ea56543b14487890e116410c9391044616840019925099a183c39844878fd2116410f84870a7214dcb27970e88b316148eb858508b26194292848312a9161622c85a511d637e429d854f800616945dc854f0b09190e30087308a9f153c1b58da7048e0cb41fd45858b4a37e4001870f0fa207fc10487c70b09166e362842f091d1616ba7814f273630ea2a7c365244e355a22cc4590b8a23aa268c4cd1dbe3bfc27584d11d0e4b4c77b44ab881a181ccbf4459a3ae12ac00184590dfe1fa477396508957183c00144598fd2395429a84830b09000e25584590b8a000c255864308b2398c3ec8e511cc23b342d4859b1ba1000e255864308b2398c3ec8e511cc2000c2a78ecd0b5247a400880450b8e084429b91791cba3742728ce5110b5398e2d485a71ba6398622c964f0c85397677e84ed1d0923be0de80248b3723bc274859a91df23bc76b44598b52168c22c8dd69cb7114c2be44598c8612ac2a78e5b081e391425e96511cba10bc3c285ef08b251ca72ed6510912123c22c821f326a17ba72dc643089a25543214585842e087cb2585849caf086424285849cab14cc298821f1c971fa4247464391d6169c2d28deb1c9612ac3218e538a6a394610885c69c9712ac3ec85c491d350a41f8464391d612ac2a78e4b11d217142e387d90fb6084420785a90b4a169c6f58dd5096614dc43d842f0c8523a647584ab1d9a16942e2880b11d1392e25582130b8d190e22785ee8957190c2d285a3095637d2724c48909161fa4494c21f0a7112ae49484ab1bbe190c72485a70b4614946f64e49925212ac4aa4e458b4e168c6f64ddf8912122c3f1945e92ab15f42bf87e328e124a62d485a30c86375a47fc1c32775190e321997309565934cb886439d9a377c2a780030956155c321892911fe39142d489549c8b21ec2448213085e1724407864892533b342a780030956155c6ef88ff2ee660b43668ea91d9217e4cae87971d7d190e2d093d511fe084c4948e450c8621ea722c5a91c2b16946ea495592aa376a3c2c7850f1217ba6efc0030a76155c99c8dde9c1b1af443d4ddf9bce1f440ff87c7176a368c1b596ea922f554ca1d44ab8b4e16a448b844d1ba6245c22685a91bb6245c22680030a9e3b342d48ddf1e0212ac47f8dd08957000c26684b109563bd26efc917089a377cca94b7190122dc26efc917089a16a42ab8dd10b42153c4948ecd0b52255638a8ddc92534f544058781042a2dc4c7849178a761694cb988eb0aae245c5dc933900063b342d288e91bf2369ca12836b1876053c3e881ff04121f1cabc49178aae65b2255c0031d9a594c2558f091212117423088d71dba39bc2fe9696920f03dc24749058b4a37d247fcf0109de13cc76e951d1d0923f6bb986490c42123a475c5a50b4637d2474cde11bf61c546fc46438d7a5dca31dc0132f79111630f87450bdd000e31d844500061b4c76685a90b4623a432184cd09ee3bcc255996f1209190e222854f0c8523a600186d31d9a153c2d485a3093623f44959963099a190e02391e8888b3b3400184451db23b3400184450f2e1b4c2fa854f0b52168c24d88fd11f223fc495895512a2658c344868309e60b142e98e790c7e010c143825a8c773b3400184450da617d42d485a31d721d5c24d88fd11f223fc48e895512a218ec32185d3050e1a1c162929f1d86166e2728ed88897011427f91e8888b) (ReplayFast.packedGroup 6 0x6404010801701be652c99c89e9016a102420688611506649c3528464b24f649c5544a8394b66404010801701be4ce4b6c8a8321792186b6c8a83275a6264430594bb2960b74ca94861845621847668a5329462932430c22b10c249b48f0893127de509c5404a8388121034232869f15062a9424b8a809507125424c8a82b2af2794a7989eeb2a7103420794810afa08643f191f6b297103420794810afa64fe10787d707f5649e2c58aa2b20310342048466b1eb1aac52e46b38d664fbac64d7630d4d4e9e54e8a53074a4e9ac4cd8990b22165c54e589993e616244f857f5afea16642cb8a8cafeb27b42c989f2af9b20b403e57bd82d2144abb7d3e10042102400b840d08ca119c34f80deae931cb42855725874a5412b74c40d081e56f2b6cc6c9081610340808490ad8f085c10881f0accf03540fa56538816103435e8490ac9b1af4244564ba7c227a2b22c1b9290158d6205840d0d521aac2488a7aa7874dbc9e19402ac334f84af0c0dd31b957762a68a90abaf102c207817502ee28fa3e0c1010f8128fe51f94f3151106ce0d9815f03e1572611f83c503e122ae11a924d11565c9aadcc3c31ccd2f7e7a88bdeab4b21d4a3f5599ae2e2e9aacac36d06d22ec2abcc39f30895566a3f9667060d555e3f885772a5d5556c93849eaa5f1c0c26454fd8dd21bac31092f6a9db0d5c314874d2aa552c62498c9a815f02bc22d548d8d7a6262a39c33705d551c633186650fe151b62a6817506ca53b2a2fd72d15912b5624c8ad4a89f1a8c34a85eea86f4abc2f7866923ed47ce28a91f30a1950a61e781f4a8371f5c3865409a83a08f41128123018e477265cc6630cd24de25efcb5518de31ac5ef8c7118e61534b964cad995a125465c540184261f6c8fb53db8dfe13229e2c3c9256946e6b6391b8a777113c43d53958fae0e527fbd3951fe213a47fb539589d613d48de537f857e0aec3388392a63b0b6415f514388261864ae44fc7a28644dc2758fc6a2870cec8a140ab8cd202aa989c033082d450e89b84e922854c2e148825aa5931bd41895243806248e62fb86192d4d480e40486eaa3e71bfc25551cf95ba0d7c56d51c385b258727e9cfd31fe60cd48b64fd386760cdc7e951bf85224b628ddc033025a13ac0cb95e0a30b0cd48b5517f8fb21fa437542a986ee566415440abac1e0af40558306a1f719a417086a69fbf580c43a934d244e4c2a7dec03309e24c7a7dcc54106da05dc92197209e13430c85d84e921253c0e07a83069e0300e40444eff81ee38320bdc4410e8605ec29084250ad2124435489409dfb1a6c3744efb8cd20b84b224ef784725d22188c6f506213bd698e80049de70e648e18f5e9de331b4578807516d93bbe8708f75059640ca776c331244d3bae30c93949dd30664ab94ee5809e0a24aac4ee18c1e096a76fc5e50bbe192276ec283240a01748fb4ed9903256e276bc26b060d1dde074822d07b216a4a9f95db11961ddc4648961119623d44228805046e1b6435580e90be611f4089865b017602dc34591f332893b360d483a503b907862c881e09d931af4218848e9d870d74a0d4ebf81325862131c12704961bd4096886f102e098cb1a4eb98b5e5022759c5e50bbe193a754c0f52e6d3a9625894ba9d431c141934e93901e1a7c3744e87892e61d2742c0f530950dfe0d4837e9d031bcc097952e837b06f425c857e891b4084829837720cd045e12280a9091a1f6c3f786c52dd25fd2088c11103fa045a73fc7fd118e23244be896132021da273ec3dd02ea219a73dc7130cfa1e7a73cc217072539be3fd81ab0b2250aa736c0e9319139ae1ce937f035252c2734c289051a1da2733c81107f139963c3976e87970f2cca44e6387860fda730d8cb2579397635482f49caf189c90286ea9b8f12646e392909cab19fc3ba829d0f42523494d4e53857602acbe64e478d5a391640198ff0932575a719c80331fe1264a004e3184564f12717c233286d38b6099994a9c5700c420b944f017938a623398f508d9333e6c88cce9c2b17ec2fb85fd237d384e2fb85fd237538462f185dd0c91383ea4796032de937ae1f3880f0d7e1fc26eac31706a1370e3f183929b63092c027819329f9364e01781cf018536461f496d889ab13547f8918509be46ca26acfdf09d613548bf48598a9a231c4be891310ae0dac11d854f0ffe5c840bb990f29d22164a7685f500a2480a6a5ce331ea6074c7b24c4f88264c4c8ff43118c320d041458641129247b4093826900160c42605c04325012f0e16d98929757093404b8816933b0564b14807c92ab1464a9347a78ff21e9a477c6f3095d1f463e88fbd09ba3ee23e8c4f509be43ea3e6c1bd028d0a9e43e82a68f8f204437245858b2e08bca44454fb1fe496ca9f44d1848207c222cc58d1339081697786ea83ff08bc60540038b52000c1028e14800716a410284592672368422c84d1040a000c2d481ff27c250942a787310c0e376c5d98dd906d6161476441ff89a208142d487c70f9a07fc61a47cd840a16a46e847c7840a16a45d941ff8006081438787d10b5207fc10487c70f9a376a268c4d108b208142d485a70aae374a475c621086d1f361b588ea89a308142d485a51baa11642e582050b5265ec3e68955041e23bc26884b11ba237746d08ddb2d8a2eca4aac5c708b11f3610285a908b2))))) (q (q (q (ReplayFast.packedGroup 6 0x272c7f485bd14b608e411a83c52cce26a24e5d6450ff224c449d895f119a272c11a8a9914b60f14ae481b7203619fc7f787a30746501452a4a9987525d4c26a8aa0939759144eb87730f460e8c1d489cb14b626de0db95c88b9b0524510447b88f605a42e689b715060cdc7ea4a83ac8a162450c8a2181ba50a24dbd6450ff21c3c01085eb058a26dc2c48aa113ae08d4510836b10c2296c51783c52b9206dc528829d057e3e62510c3390816103cabd979b138b2a4ca798a40936f0ce47ea83c530411736b2287f90e1e0ce401085eb0b9a0b141d183a910c2296c15f95c9036e29444e587730b1208d47cd85bd05921bdead589308b9b0cc41cc81f52c8a17b42f080210bd6179c206840f0dee27145108a190b123fac7f18fbb1f8a1be42e6836b1f36218498e46f7873262e223dc70f0b66133420784cf0a0e11ec1cc832d136e649c7f58fbb0266289c3b995c30ded289e19c8585291208d44e149b78ff20ce4205840d081e52042be82170fc21db429c83550b0a27bc4f289c313ee05dc39c8365046a5d3a23dc7f90b66102c206840f136e3f347e58e771fa23f542cb9899138652042be8235034a085c10c87e10eda1f8c29c849113de11ec4f549b78b6626dcc938fb0936f103420788ff290215f410787d7144e0e7c4db4a2793ce0eac4dbc3fb14b514361d683a313cd133e13283398812103c29d8339099e3f644db44cf944e0ce629d840b081e133c29982111dce1f64346840913b22a9c2a58d930a160ce43968aa88673103c204853b099e102c29982111dce1f6434689d9154e152c6c9850b0a1a0ccc0a4870f081a1f842be82170f221fd4541992713e60ce41148393274d27563558e86899f14ec2f685e10bd6179c87e89d5099e2a0c54c854b1511133e29d8409081e133c7ecc50b06761432267d0fd13de17ac2f385e10bda27540118409002e103c544816d029e471c7ee84cf1fb143f64e7854514e543be205840d0926602453150478df21732513c549144d406e3cf8fef8eea1dcc5284fd387b20f7c4308a309ebb2a7447f8a529d7f201436d4eb58d561ab4709ca812db228c26c9d5dd15192a4607489b4944f151c4ee49d3a53a296a4dbd5dd13a5226e53196d9144d21ceaad98e28e0f2a5ca1189b689ab1dcc3fd87a289a752bc1c142a1817650aa10ec21d0fe1099683984d304ca0a8426a870684cb134c8399987307e02fc162967510e6384c8be82910816103c8d891952036186c13244d3b07e02fc162967510e636f482e832f09a521ce83980bf058a45f4143983f2cea102c150998b0e0e0d0426a8e2d232a226c4398ff28e0f60fc05f82c522fa0a4480244d5b30e17dc30c826586820992150c40f2189099612580bf058a45f414380210bd60ffc20586f91c5a226c44f88730bb23fcc13282a105da0afc82344d389a64b8c54840bf817e661a213c02f2a6502fead384d5307e02fcb3a82971d6902fe7ae842709aa5884207969b11ae251c05f870702920cd48c28fd322c6443437984dd23fd1c1e26992e3142a0944172869f32ce45aa05fd621013200c42138f5d2d36236c41f80bf018608ac46b894711a2364c75f840b081e428c86890c521aa3ebc26e86f30e0e0cbc62790529ebb0cdc38784272c42026401880b5307e0ffc205840f06620cec7f78fd322c64534877812f09be47ec12788d111b6049c40b88531c5a014c0ad833f1eba0a4496b4fef8676109cb10809921fa20fc46d8fef2d2d43f6b108d931f5d3fbe19d998c884f60fc2fb8427052e43422e6c13306ee0c4c8f392a6884f58840188099084e135475a917c884f17dc2e885cd07fe102c2078e132362465419d83311fde43f426f84269d6b17842f3869f0c991356b10809900620ffc204840b081e3ad42e685d10bfa17ec8de919723660cec19884d5084e43fa75ad0d30cb6588404c8031307e105c8fc88d111b6235440c88dd107e255c2239945017e030c91b87730356040c11587f725a260fc205840f0522428c8628eb5200a11ec9255621b3120074c1f8f6d22fa005cb105841b0822562cc7c1b7071d66362078faf330e137c862598b86624172cc4c2511425569e20690aeab231fe4bdd417982f2497e24c925e884f04cc20a88d111ba240c40b8447084e5482383c6f30e3e240c46e8127049e04ccacf83132a425644ad393fb0e0d661e2049096b30b1fe44bb598390c2289acc0c5912aa139e618a835306a21f8473c5955b2aa2342c1fcf39307e435419d8faf20e6064c4e7583f881e431420490970e1e13742858a64ad77103420787d7101a15f455151b5ad7601f28c3c5652aa13fce30d983e89a7102420784d3230e3fcc26f91b4b2ff0cdccbcc33b03e91ee63f087b8b2ef53cc54c5975949253cc54d5973892a65a4531594b8b2e1624ca55971b2d22044a6a976313821254543596f87ba0f7c511596dadd2008420480d51c5165a6205840d2c99082e1d1820ab24f6264c9389f8b2cf2804547863915216596062937890c321841fe8a5a908f1ff407484970d5618e44235963a9ca2792cb0d4e514b565762d489d0949710342078a4b11fe29a2521ca4329e62a52cadc67f2a0965664a1873b0e7226be4d794f3136d654e10783fa90c321844d9594b935659144dc486194b65394430536fa3c64dba541c409081e05a4286486194b6) (q (ReplayFast.packedGroup 6 0x49b4204840d081e5cb41b58aa111fe295c0fc8512801f0ce42cb87f9045e16f449d88cd001e4fc452d400f801e0e642cb87f9067208bc2de893112be1dcc3d28677035625dc05a98e4801f0fa443081ab0ee60ce42cb87f9045e16f4498895f004217ac00782c5075a0afc4bb87a50596408a007c3e910c206740a4814d0296165c3b983390ff208bc2de892f124206ac2b889791266244c2d184cd07fe076423a84af0ec265bc2e680e1040e027407380e901ca267c5118a29001e22ac0bd890d2a411d861f488610672165c3fc822f0b7a24bc45a95b9067a0c2c18a8251070629544fd925f1449173611783390b2e1fe42de893b0b4639f451d450d8816103c51e94f314f912a6205840f135d11d671089b283b30fa443085ed0bc217ac2f38a352ec20f7c0ec80ef01ce2a14b1f89be83b30ce411785bd1276168c205840f242239f40bb9977148d067619c85970ff208bc2de893124da17b42f085eb07fe179cc8a87ed10c2296c1cc83ad074a06744d38a352ec2295c71089bf02f256e4555419d8672165c3fc822f0b7a24cc42b819d147605d41b2819e833b1fe42cb81ab067208bc2de893124da645443087ed075a1dcc52d839908ea12bc0ec80b9125e24844bc8099074a15c44af89331226215c1ff840b081e0cfca7995b90a1a05dcb9084a709520674085806b020a48441ef87d3133e28ccaec9353104a39ec30b865b10d514361ff89a3149e2a5c0bc8a0c895f0ce411785bd1276168c50283df01ce484473e8177141511d623a8e211cce26f223ac3390ff216f449b85a30816103c71089ad07be1ab4cac426588f6102420782652f7a270a132c47b0812103c13297bd13ed099611a8a790ff211ec2d985a306721024205840d081e099442a8857121e24ccb7085bd0a2605a454f989911fe52042be8ddf13ce085c3f089eb2a2214e423a972113dd099623d84af0816103ca7985b30672157c13244af895e0d94cb18820895f08d4204840f0a260ce40a48169033e05d44f2447b86721024206870f08f6277c55687ff095e143423380dd01aa63744e099692f462a1a286c93312fa14341b59960895f11ec55689df0e1e27e43ff82350b460ce4205840f095e218452d8a3707be17344c0850d06ca2924a798a9b02ee1d84497879f2f76038407380ef13822a1c8e994d48f3f0f7c55196bb290253540d289c101ce20a23b0c7ff06725954b7096bb32e260c4c6e45cd8ffe08d419c840b081a103c49b9655154652042be8ddf034a085c3f08a872ace14e40bb8a9a8a1b1ffc19c840b081e1432257c7ff046a0ce4205840f06d612bc286c76529d21ceccba44af867226044c18937119a59541f8973d073a296223dc70f099a0ce4204840d0ff211ec2e6850d095e5b6443087610f3e270c4f08a9f13d60dac3b28981126e5e8c4d580d708cd1e7e19c840d081e0eacb968597144e0dac3b687730afa275a3b0c40d081e27dc1d58597144e1db43b9857d154112be23d85cd0ff21c3c2d98339081a103c3b0857d324e12bc52d97ff1fd224cc498893b12fa257c466879f13ee2a841d584d48f3f0ce43cf89c3153e0dac3b2479f87565c1426a836b13ad12be207840d0afa133428687f90e1e168c19c84af07321f1c3ec88110f3e27744eb89c3138e276c3b99655074a0f7c356892f12821ce439d8a2d13911e7e4088399081e10342be84090ff2168c19c85ed0bc217ac2f382350b7a24bc498895f13e20e940e781c913ea2a84bb08a3515561dcca0a879f137e19dc06b846a93eb0ce411a85bd126625f43ec89f529d21d9439d8a3b145b102c20794f32f7e293a506c40b081e288ca798a2c93eb1f641b2818913ea2894bdf8a2293eb1f6419c83df2422038407791d3149a5efc51e49f193ee278c4f889f5153e0f7c3b998588f8f14343e3983113c11f1e286870f095e0e6401085eb074a60c41fd82bf141a083c1ca47618e1e16cc3b687d715065204c938a2707321d844e189c70756073c52d928f1352528ca0a89d132d2276a3b0c70f0eda289c1cc87d70ff2168c19c82350b7a24cc497893112fa257c3cf86770ec20eac1fc8a5a8ec31f8c3b6833913ee278c1ef8a9f0eca25043b0836b0d5a18c452d87c713e92a7e205840f0e721ceccab4a838fc61db43f087f90b46102c206840f034a085c10c853909222a0c2cb89c313ee278c4f789eb046a0f7c0bb873914252a0e20587e1081e085c29c820f0fae1db43878339144e272c52d8fe9075624cc4e189f713de25f41b594e893970e641fd450d8e1e00842f582c51506272c4308a5b066e0cc415f84af0a1a2a661c7993f07212a0e3fc85b30b460ce4205840d081e165cc4c89c313ee23fca40857d046a279c0d2821704321f843b687e307b6124429c89eb13de05dc39c8a1313c62184ba9836b2b45284e35a959c895f1024206840f144e1db43ba87730ede15f45288aa113e2275c1d7943d0296452c8a891652be212ba4e5c339081a103c11d83a91fd25224498893b0eda1dcc4af88cd0afa2a644eb45cd88f61c3c0a487f90672102420696450b9a16245418aa113ae08d44e583a92ea60dac46388c512fa257c23287650cee1f243d049cb950659142c487f910c2296c51783c52b9207d410c81b7016a0354528994b07460a7472a93c3153e594c53f45cd82921fe419c85cd1426) (ReplayFast.packedGroup 6 0x1fb45468a8b151206bc1048a7b03f622f446589430d6a28ac430839f124a0da41c28a01053651620fdc937122a23042de85b90ae607ec238852284130ce4b6c82a332d228ac4da8a8f31fe1ab499a41dd8816103ca79856b14e6076c3fa87750bda1784007890f0e620f6c206871503ba2a540bd8a9d08b21294460919b2322250c23c8eb5150265a455241dd83b629cc38a840b081e53cc19f87f50eea077454981af04120e8cc2287a30476262443088b527b22832104c00f0672156405f41dd94e624440ed8a730e2a003c19c855b13ae522c05f401d84ca00720edc90f14f104ae4878a79001e04ac2cc8a6482572154007812b045e08b41158a8d14b61cfc4da412b83b604accae8855001e29ec3f68a730fea0824515886103ba1aac35786b104c6003c42a8a8f10c226841d28a730fea1dd40d4833907fe24ec4c985bd0f4648b4b928a8d0e2224fc9db8957136a0a843434263874a355a0eec3a50fea1dd40d483db0faa4d5443288cd117e1c4c0ee819d2e0e109c1c14209874a1dd40d483db0812103435a87d5128a21944af81dd279e5c92095c1db10aa1fb41d28a730fea1dd40d483db001e0ffcb6c82a332d228ac4da8a8f0456039c35689a504121f549aa8865112e22fc38981dd033a4a6c17b8383012e00bc09582a504c653ea0edc8550fda0e9453987f50eea06a41ed800f0452575c4cf81db1456268c53d89a50546039c4da49a58672102c206840f24222a34b278e49091215ac35492b0934716a450941db801e575c1148a7306725b644308a7b06d65b340ed85a9151a232c1068e851521267e42a87ed074a29cc3fa877503520dd41ed800f004217ac1608a15133e28acb6c886114f6076c15085a9118626d44a080f52c6a4db4547499fabae08a40d4927b117a218cab3992314f60a8c4da4855838e17b42f0800f121e1cc40118409002e103c0b68bca803b003c19c801d002e157442a497986d625de119953e921f11d443547ed94e6003c205840f0fd911d6204840d08ce11d423248f38fd214e2454c00f14c921ae0078561099d1fb639c873b147d1f1e205840f0e721cec4e2456f88e215ba3d2c7f907523fa499f94988adf10242058fe109ba3f5a23ac021002e50949e486a501bd07660628f02801f29cc0ec87c7001d0766205840f10d653cc3f68a6b03b2003cb74840d1c9211d43d281030ffe5ba419c856f2dc216e44eb858b32da270a2b7c92f11e624cc4be87ff0672273c51d8a6302ea0d9439d971f2e2a4d0444d8e69005622a4b9d93bc88eb1ffc2d19509121e26cc4978239139e29c453484751476298c47981750e761aac07488290ade2502490c3c70f75243e19c96e11dee26a2471d637306d226e11a96d090d71fb40078409081e157cba447ed83b2003c4058a670816103c2ab99510d191e968778a7083b307644e745e7920625b4c1941d9801e0764b748a6883b321ac3f6800f0bce215c46381d911c6226c400958e83b31e940ec880106d60fd20ecc1770b4e07622f3c86b001e05dc3f685a71242243c0ecc86114b60f1c94e83c7101a1e942f685e1004217ac2f389f31fa626ec51881ab03b221a44499831252e399c15f8a1b041e2a94b34929b053a294a487c72d06721024207836b121d248619c800f0e5a05dc204840f11c6226c487d72b2cb1226e44d800e90d7003c39685170b66157c43548e386d6226ea658a5a90d71024207850a90ab0224c1f48218bea238c4b247ed801e1024207872d2f791f1e204840d0d3611923d2c229046226aa3cfc2391c651d86206840f128254443b98f5c8b9b05dcb2c45718176382a23ec239267911ee3fc991d24b65e8a0bdc40b081e1ce439d8a42801f003c535826502f627a419c801d002e0224c1f855702f629e4b25847d02d211ec4e78233095f4ce452d447d8fee1fd4555447bac8a11ec205840d0b9a086423e86a90922298a23ed64508f611f44d980e7113511f6b2284af0ae215ac23e8a730e72299a2e6c2410bc217ac204840d03e20f3cc6d45a5877251f22b8c3d907b60f7c4308a5b136e28922b5c5a70b4a2a4a257c77314d111f6b22847b0482102c2068941118611f40d282192562122c4e8817714f911f6ae481f114b60e641f9447b8b52273c5398a7114ce26cc53481770fea1ce4355849701d208c43b9847512864ac448a88f51f9215ac23e447587b20f7ccc1417b82f629e2132d3b704c905ee007817b14d50a8e205840d30110996204840d08ce035cc6e41db86d65c1a0ecc0e901ce384a0bdc409081a05ec23380b501ae5dbc0e384090816103499c846514b619dc52f8a7113661fec1d581e11cda29a46ef8a6282f7071c01080173202037c9db98dc813b203c374400f939e29e4132847b001e02744308a5b0672165c3fc822f0b7a24bc45a81c70b460ffc0bd8aa1134a28bc1ef81d9029205340ed8fef14a20e941c193e9035249ec51386f505462864a0783c31052388407389b883b70ebc0ed8a41115607e6185833c83b70ebc18a833c83b30ce42cb87f9045e16f4498926d1266215c205840f033a29440ec819f2be605d44e241d9875e00842f5836d140609441fb83f9057e083c9ca419d874a4be20bdc3390b2e1fe411785bd126249b4204840d081e144ca40857d0292069410787d71396076a04ec3390b2e1fe411785bd1262))) (q (ReplayFast.packedGroup 6 0x113406c8466801f003ca1b49e1801e50224efc00f289d27760079482920b003c4824785801e1e12222c00f0889070600781c0840b003c10249db801e639a4ecc00f24ed275e007941c82af003c0ab49d5801e64624e9c00f277d274600797e4939f003cb8c49cd801e2f4a4e5c00f17a1272600796dc938f003c65949c5801e2b9a4e1c00f2841270600797fc937f003cb2849bd801e52424ddc00f2cdd26e60079462936f003c9f542af801e0aba4dac00f1a7926ce00794bc9363003c5d149af801e4aba4d6c00f23b526ae007943e9353003c98649a7801e4bba4d2c00f23e9268e007926a9343003c8ee499f801e477a4c9c00f23a9009600780248bdf003c2f74991ad1e02ca4c7c7970d11250e233857d09ee63ba49ec12d0dea507a492c2333129248e3f186ea843b086c10e4911845e661226ac7fb09a912be1d584ae89530e8c254490f8d5a3afa47fc0310829238e1d58e6e917f0a2478548a98f021eda2a7c23b0a9d225e07f8ec890d71afc76b486590224922430c2372a7d21562d58dea82fb05f46ea47ed8776622a011c0a700451f460018eae8f8f003c982477187ba5b8a3b0c22f25e51c1e127940e8d630fa49c4463f8ffe4c92191c747064517b6114924c8bd70d74b6d45e190025d722e6d08509ae41f22dcc0f710f5163e40592628ae723b49fd456f84220fea2b5c23f282d0dee1099264868f416c1bb9028868b0dec1a28347256115a63fd991c8a4703a4c85450d846e275226ac39f31c5133e355849326a112be2c884d489531fdccad44a5801e03dc1f281850e9a0d542d89815014a048a23cc24103dd11d614e86ad26ae1b52239c7e10fb20ebcca9839288b31494a2a4427806617f4952440f87260e3c338961c84c71aac131440d8a861732205c5d32c4d014e2fb80532a9a18fc2498965247e105a204ce01187a16446fa43ff89e2137c89841558066055420c43f18b1e16642ca8e3687db352c7ed43399f0e456c0e88fce85bb08bc116822b16190a960c981971e710a8e55783ec84c720149b242098466640cb2c417b900e238a011c2dd2935008646e93fa803b1fe42de4017805a46d2007c86b08ea29e400788a90b1a0a8a007c263054a17b42f0800f0e6222a4539871500423c141048017004611e43fa85a90816103c3d1898912821cec00e94f31475008e2059198804322a453987150fea008c00b85a900420ce4206840f14a63f4c0bd88ff153a1dcc3d1898f131225f43b08fed0d6a28c4430836b13b1098e0118a6b0732274c13188a914e61c542f685e1001e1cc41f489cd227d098e4548a730e2a102c20794f3115217b42f0800f0e6200842078263236d0a963b982a38042292a132c7710ede24f2011c00f099e16cc2b0401790d622a4539840b081a103c00b8e4907fe4f841208408802f22a400b85ed0bc2003c398802114e6103c53c82630e2a468200bc00f14ca17b42f0800f0e62008453982a504ca0fc41518459002e11c4213401789be003c0118017081605b47f0445994e629e43fa840b054617b42f0800f0e62103c8c882a508e23be41f88021081a0ffc5258a6313d2299c24487390d52248a1f8c265054a17b42f0800f0e62102c206840f08e60fc412093e10b921f6c244840908e2464426b9198881300842528a4c87e311642399645054a17b42f0800f0e6229cc204840b081a103c2548fd3153a119c232858d318e63840f58677236e2a541f88e4914c512a622c84732c8a0a942f685e1001e1cc4010840b081a103c2c99199236e11c453199693012122c724989b042612644d884a5877a637222cc409081a119c06a845888e700845398715095e29621f8c4730ad2129453c80030672102c20787f5323e26444c4893712821cec0bd849509263fa42548a5b28461c1ca798a4484cb099415285ed0bc2003c398840908161034207964507e212bc8c491772302159453f846732d25782257c1b714e6102420687150772119ca70845981ba58644e098dd32e62aa21f8c5ed0bc2003c398802114e6102452c8a510e2a16348c442658bda1784007873114e6102420783f104ca46021f8c4090bda1784007873107e210342059177004229cc213c26307ff102c206840f0a2e39242868a8713d65e244e843f1854a17b42f0800f0e6200845398023002e102c206840f0e2a138452c88ff1546129454d8e49150e05b42b742a58bda17840078731081a42dc151ca7304cb1c5453c426394ce12945254209881a467a0eec73b06be1d920edc7e10f7504ae1b4980a817f03143744021801e29944878021017e0994205840f003a53ccb228a7303b612bc3ba83e9073e27340958237046626a2095c7150fea0ce41f88bcf118e16344be87c71fd902fe09589e8804307740958a7303b627cc00789ed03f6218401083750bd60b0c38a85ed0bc2243c39880230812005c20780bf209a411426f816d1f3902fe0958a7303b627cc00789ed03f621844f187152fea1dd42f685e1121e1cc41ba83390046102400b840b081e0a7405f816d0ab6289ca798377064e1f4487941dd94d6003c532964514e6076c2f685e1001e243c3988375004600842f58409081a103c38a859303f63fd40ee8861064e0b0c880905106ee45c40f5846683f71dd411d957883bb29cc0ed87f50eea0f6c00783390816103ca79856b03ba) (q (ReplayFast.packedGroup 6 0x3444143819b14d259d20cdcfcf033654643378f6320f241ec01785f91afe13dc83a8fbb149a41c26bfcd11050e41bcb3a819b029241cc51090751f7635fc7e8c5b5187919be33784689f9f5afc0cd845d1f9e59d416d906b1ec600bc837906d1ec63eec81084712a5a485c9fd4fcf858a59d27e6c5571d013f2e24a8cfa9f7741d40e88f629a233eec22f819b029259d414b8a2120ea34447b14fbbad7e0a5c8378c9b20d611c4836466f88be0a5c14a94e300aa3f2cb3a951909fa19bc328429580b20a54a714ef58192264a58ac47116293a164cf853283370a5c0cd4e7386ca31861af8ba6950341ac7fd90790496186c83d8ef520e9291e6308da891db368424b8daa8337023c0cd96748d73428c802861b11d9150e06283d683971ae4540419b8a86035ca71805530964e04a8c89bd2d7e015c7428fcd00b201a40cd85050a12291c7bf8f6d21aa433c8399005066a0cbc843835120ba1e6c0ea83411825066e7d38f531ce62d3c001855f1f5e3eec5dd8ded187a375c6d4817708ee0d9c0cd81cb1f613eee2da8fb08a87538c02a984b2a325afc02b8e850a863eec2af8fae8a8726f42828a4719462f9c64f8ca90a86165c8674e85aa32180c742864f09ee187c29c4fcd811e3f347d54a47818a291c3284fcdaa32141485d95190a0a24a4a7196bf00ae3a147bf4fcba41e627c1834fbb993e328c2a1c54316b535fe494808e8cdf1a7ca3984692ada52ecad6457b8cde116a10ec57b04392c0e5818d7f092a36127cecadf092a326a7cdcaff092a354a7ccd843160d3d765918ddd092a380241ec09903a200bc41e4f0b805e3c161a091c49df31e142c1498f8bf21e5cc20898e801b00241258ec71d4e3af4765800d1d613bd6836800d20e13b9e09781d1005e29e4424815a927f1bcca984909805e57da476d0d3218a42bc80290cf21aa092c006c5f90cb610142b286f3127e1764476890900193b8e1f0881115cd3b5e091968f028e26da764c65d2c353afe2cb858918753aee0df8eb583760092757c0d72e013a863018e870076022a743c6bd2ee93a16c9a8e548a5f14bca194e818b8e171410895029a9f1ab46a74e7badc2496c040408b920e022a73bcca515be328c48394b09cdf11143e14e6987ba05d4a334473862a0ebc2394e5b8962396a72ac6030c9d394e3e3830880c3018402e8224945f1bcc5174e4989e24c82709c051051e384a71bc02f03a24882719c5032a6d387e2fa91e49c27064c015807c862317d4188492d89ea24b49509686951f0f9c1f28a8f001138266ac8365177537ae3c183b50f75375635e887b24165d526c9c54b277116163ba83a50b09355e34f9360947b627439845ab8b5628f250ac5ab142927962d589e4941b16ac5064d4b8b5651c269ec5ab2aad34b62d5952e93c316ac4f04cb38b56394a655c5ab1d412f4e2d5992e97a316acc784bcf8b565f4a381c5ab0e052e8e2d59924970716ac8e44b398b565972573c5ab2d012afe2d592468e0b16ac3824aad8b5653124d8c5ab136104fe2d5813e935716ac4d54aab8b56501a554c5ab26292a9e2d5921c933316ac4cc4aa58b564b32551c5ab24452a862d59252826b16ac09a47f18b561fc2112c5ab044926f611e89bc953f1fd4bab48e9845a0e7447492fa920311c40288901093d2a762d58a1508752a6e2d587a90f5e1a4c96685ee952f280c9c24a958ba6111a549c75b25251cf60189292894f129c39e8520952312646554a8f9ab2097c6914a8d8c3621ba545c5df0c952a2637a83412d4248048ff499d825e2672543ce650bdd2a160968822950717f49884a818d221ba253fcb07234e2c8a477c60711dd29f694189e694f72b0455f85411589179e2f3953094f323744818ee294d748944688127025a29aa539c36506c655ca538c1930a3529ae37a96a10bfa489428d88d706ca55d228ec51d02b116aeaff85aa94d3035c0474a5b832e4b922d7c51914b62ce4a9045ab8b5616bc7bf8eba94cf57a422d4a65ac1637e2531c0331de9208e019882294b7146492548ef8cd21ed416f86a6801b651400688ee94b3175c8fe4a45948a310a52bc00510a6257252ac3692aed271e4e38e08917f22fcb464a5381d21aac33f92a294a30f640748569046e5682527c1692b9129363cb95f6949705242874a498a8e4baa523c80928612916c068c24948757345a3839f1691278e135975104a609540be89af13b915be0dc93d7083e278a239c4732f7e0d543eb856e94831a4434c85ee938f125424b8e1e8d3b202434e89c70dd128fe51f8b830a9a34b251fc5470a922e1a51ec3e110221c0a51dc61d0c065fb421d8d092c6128de0198414946b1bd42fc87990cba1c7c4b6887d024e0aa2519c1931d0128c69939520945f04bc26f84ac945b17f427787972bda106a515c76d072d28a605d94a0944f20e4a964a258a8a4f02089c2390225288e936992294370a74a6c927a940306e45004a198bfe1a9a50ac0632cc9284e05d93b2924320343968920941b26ac0f74a0b847a0354502c9d703dd280e0588673057d280611e933693f703fc01249f9840e06824fbc3a726d527d606285b893e7580c905993693e3125cb7e40018002002c0ac49efa56610aa4f6c6230c42019c01249eb8aae1a34108885a93d31bfc27e92c493cf00acacd49e58c4a63ca4f1c1b927ae) (ReplayFast.packedGroup 6 0xee4442888b169e49cc46497011fe21bac92387e91a9a0fcca5497d89fe32d3c3f983f31a36500c6d04fd7975a5d2c6e54d4da5f214dc7bf90a3215e5ecc85d48a3858a21aeb3a8120813b1b9c04e9303058a03d443592fe813b533c04e488da0be436c89990c69113430c82d913321710276373833501390e2608d931c813b027405fc809017d0276162967502420ca419b8293058a59d43188a031dfe0e2c14d8399016a5de4a948389059e02741ba83b911122234442888b169e1ba4bc6897d126e49cc46487f306a20fcc7f8853b0abe158497d851725de13342928d4d1fae41ec4518fa09a9b2eb46e597151a993fc65a78ff12702160c5a692ab054a5c5c7d74ff1975a3fc495553818b7a346cb8b940317514d961dd960ea37300fc8dc53618cce21ea56dc36d06ca2b6a9abd767043e21ea9aacb3306a9494e5838b210bd62bfa786cf0d24a54d4ebe383d6a6a3280c2335347a672158423186df0dc229a42d5c3e10b562e8c2895341815a5b5299fd70f0a71476e27b95368cd712f433542b7856e0e1c2f791db028d146e27a851a9eb32e8c7ac533d8cea17ba99bc01122f14cd605682c0a64f12d42994b85970a34c469b53258c0a49e23b4c7fd0ed138fe3ff87f51c7d4c7608c813513254c5630087ab17a11e2e1cb87870f154c46288934717694c36054849098c717fcc8998cb0f661eb45e849b381e226ca62acc630b2e162462a53058e9a2702977c5612e1e3a9437683d6a4c71884c9a4aa187c61fc45509262a5931fac1108536a403058c0125133ac2a44c64859520a1cf0354a568a690d363f8c872c787072d24363f092ee9147439409786f3095a243448188a312da4b248748b3d21cd439689990e5226204b437a8b3d24024b2297dc2932cea0324bc6943b300a0ca419a89c9256761440a351f9a3f232ca892c80925661fc2890cfc1224a3df48908ee722514be62b0963908cd4bce0bf814693b3352c35340c7818e27621c5c67107154bbe33a8b32a5d703244cf52e5aa86144a971c78d2ded1b9640486e4a5af0ca41cb81bf03762722968c6a10d262cca966c0a707720aea959c9e5087a1d144d452b1a44e51521c5c38b05794abe38192c4a54f114443d52a58dce0484a1d94ad0d36248cbe38fe292471f5c49152a3942a10f2950c23d03dd3b3e76782132eaa178c5c1528f96661fc2181c3e7060647dc02e828293b700644ed51ef808a47ba941c35d190d49de29d97f285072a94141526b8cca498e3c385ee93b700444ed525f9d721d242f747a58b121e928edd507097615628dccefb077202427f8cd4d23b6372a2adc4bb0982156a705cc372fc6379c6f18e0b1bc13d6638185129e9f5dc49bc478b8f1617ba595d2b708d52c96592849316553c7e7f88f1f032e3d3a789d4f523713c367ac8f0d032e3c4a908c5f52421496e0159538a4a73d64788524da97256b21c4c38903ca0f5a923c9e508752cce3a587470bdd29ee5998a7aa46f1e140e08582a44717a41934a318dea28c2910c0ab0605487633485eea42f185c86252118dea313a8fdc389015a583a8fcc389044947d638185eea3cf1eb43d987f0a3cb470c2ee9278a3bf489c2af51dd82ae1ef28edc365175947561d68bb0a33f0c7c19e46c38d8626bcb5c82c08a5f0314bbe406380c614ba8bad8790ac261440b18512a2db5bd42af4d79985e0e846bc516ba33e45b48ba875b22d545b63ac875f22d9474eaf1815aa39327141ca46c184aa557ca2a993700ca489c3a689cb0d82657c18b89c8a38f00b42fb96ca929b58944a651bd9c062ef41b28d5aa36f6144c5651b59bc65fdc61b51b3865e608a8d8c0bb1849469e1fb83f904264ffa8d0c15f136d467e88a91110eae4432188c7590621466e3dd87e1233318bc4d15197872a1e2c5435195814e103c15d40a5814a037a8c8cd5106ca2ec26bdcd7b0746373a7c6c60b2c093e2e7c68f8a9fe306640c98ff0869f09740048705069e352c2f75189856e2a1e12a8a8693b7006c4ed51818432084c0f850f3a30243cc612518187520e9c6214c4da3020ea41d38c4ca30b084c0d951819b820eb4614415589d60654b44815511b6002c41b89e68ce7029c33992b72976116a8becc3f074e36aa8bbc05b326e55628b1d6a5074e0ea45f65151b2fa127a8a6d5552d1944062ff98d2a1ff1ebc5d150fd8c2e43ba879c3ad1b5d43be2fb96a6a18b17dcb544aab8dbe52ac33480ab015a2aaa828c24302453a8e02786191d45413636f8aaa9f1b1d647c650459a362e041b58d26804300b403d8021105926b64d68394955719142ff86e1155617ba80dc13900493fd6bcc86052c753fbe3cb879d211d3fae32e8fe98bf662a43434fe3a99e0f5a7f0c0552e713f764d187b69fb75acc06f4fd987c60c6c5e780249faf2e4460786b097232e446fc4aef95de2bb41af8af69fab02c42344fd383821602739ce731c2d395610a8223024529a63228a408337066cb3a4a4da99e194214aca4d15e1066e0cd8297011d066e14b803b03360a54a718e5529a6015430f89d314d13f3e3c2857c9e17065c8018f6921863c2c82d4fcb8fb21fa43744fbb80365592782c1971e091ac63588c249b6f601c5c34d619b6e0d746b04e739ce635141b58b8c9aff0f0c7104d1186ae187c3244a69a7024b0a526cfcb19e519be3f385828337)))) (q (q (ReplayFast.packedGroup 6 0x1b9c4218ff504e629044e7978d2ebd273e373870910863fd41398a4104e2021419180c92e025d7a421c9230dce1c2412e94cf0042210c090943b295a2db46728d0119fe33242f58399073e0e5466a48438e123fd404197cb320e501c01094cf199e210c67247098dce45fc5aa8299139e533c0108ce50072182c384880f0042533c66794071087319c11994cf0042340467f8cc919f64f0442189bd19e9319e0108b6c8e130084a678ccf280e01a43758205291a41cc97c870919ca4f5c4db973728112d56a67942b004231ac5aa8c7318e2503c9ff8021299e50ac635836b046645fc36681031ff60fd483b88c710ae25f4a1f8357248e319aa1fc16f2f725e32923c36b046605d40ee81a1033e1c4c923525fa4be1fc2a1bc45f0a254ffea1593fea83b50745b55433a80e4f021acc3e50dc21a445208b330e0a0d62768c27f1da209f2a18ccfb02f633929e0cd0119f65e2c9e04b4196822daa4e7c357139e5c0205fc69b017d50ae1438ff4a8470d9c1ad8b66a8430e94669541f862a5e425fdcbfb07563462671c39d19c5364e1148d92a83b2de41cf8b68a82f057c0b28024a81f20043fd8d1896832de41d58b40a81334041d58beea80f008429d95011a2d0fbe40083eea7ff008429d854d2a0231ba9f5c55f0e9a58f29ecd3d919de0d9c5bb53d986d20db45b553d799ca33244928b6ca267275c8994d179a2e33fa9e7c037314a05b29e1cc6b16aa0d746334aa580122a929e0cce52c1a33ea010c2c500423fd260acc15174e0da45df4ea38bea3a8a6bacd75074230a29dfc40921114ef6844858308113afe8798831047a5ac45568165234110262048ebf1886162c6fd53b99952328c2cb8be6823f091408f41c1838215fa337c21b0cdd3b9e26d8ee6a767085c05989a0a74f0c542075395862a0e3a9c4c0ef2a794d0e2cb8c369daf5c0476b4d5199320d846a852718ff24d0a4d9c0d5047a49c4b678b35023e2ce44d9538181aa2cd4950492582ea24929b6c8012e194c9e0c2975f0bdd4c765e999350bdd4bee01d98a0a5f34d742af52ef8e9218ba3a2c99f0f8664d43a28a40a5af05fc99350af8ac2157c2598538a147428c85d90052056198485752a5a04241bc7fd906d0cc241aa94acbeb17c20d7c5f24c598b0e3162923c02b1d450e5e1eb8315072d4726c94969aa37f43cc0db88309d470a34751517ba9a6611a8a8d5d522f544ce75d83d6a24b5a7470550e78bb617943984a33805628ca80bc4e930d9127e238849f32d64fea7f1c36d06ce30c2619d61308e2454260ac36d06ce36b2330c661014211c4ac3961290e33f8c0cd409d90e2027460a83a318653fc67bf92630c9d3f8e9a48ea0975b62345d64f5f992261c46514f4b992205ec6514ed18bb63b4277fd0171e960a348b94ef386524b8a705c2bd05761774009825a9847408483c82c920cd2e46194835495573d8c83c82cd20cd23ee77994b71ebd033e2af9086813b0e6c1d48c22804323ec067869b01aa0274a1190f3004126b65218b52819f26b4a1d978d11f60274a118021112202fc41880cf072526b647d809d2846008414b82910dce248c98194ad1c16472441848fb813a508c01082c502420a5c14886e712464c0c705869111f64724baa973721e523ee09082971c160274a118831004121c61d383ad074235f2418c8311b5e0e8c6b8483187520e6c6c546c19ee20b3486e4021813a21c479681212876008483e846308be1b9c44880bf01aa4edc844858320ce2d340c981991f464cc4843402190e250ec090809d1e5a008408186cd050e0b140168831211617dc7518ffd0d8264dc316936d231251ea418c09d10e23cb40169083024202d4a1d80211d3a508c08186cd050e0b1432282932fd6419c9818ffd047a411402797d700f6423441688311556118446e88fb204626b4840829d2aa212846c48b9d2dca305a438c021013a3a74a1186cd050e0b140418085052259d4a4690670dce248c37591250cee1f64407887108c654dc22e968f2e0260f42c194ed172121c68458ffd0c3241f463090c52dea274c7b2995f2ba1008604e81030d9a0a1c94a907f10e23cb4090943b0042422c37391c708c641f2010c09d210601440818287058a0a4c9818eff08c2118c555908120fa00848114effa1060144081908d112202fcbeb907d08be03549db8583211242042048ebf08e23772438c09d28461b3414382c5052259d48338ffd0dce248c33b860b1c1621c4231953708ba5a3cb808691307a4edc2c18b9116666062438d08b20fa31842fb833f2b1221c47f9402188e20082067d0f3063608f406789b7155931868338a0b9d122efc6308b8c813b3bfc04e936d058a282c7f88eff141602749b682c5065250ec06a90e7112202fc1cb8fe29fe303549524eff8242282e1629675066a0214041809d12464b5c7058a0b1fc5382e40480c50dd52e465c88e0b1d1355741ae836b1ab9382e5a78b4d174e4f745e04d4da04a3d9c165909c91473a2403f48858bee17cc84e42b7a04241e41658f62813b0b14442809d295a4c0c9db91bf08c63bec136826f014e02d433491fb07320cd419b803f0c1600942f783b93122118477f93852f1a541c15b85151c152216090888505224c0a442c0831146533c04e8669058a54d433b829b07324f941c58a032eaa3bfcb2182d10776) (q (ReplayFast.packedGroup 6 0x4c4ea8f808b08c65d6c02b805b006a57542b093eb099a13dc9618a809c73022c01a808f00421944081911f1c7216cc96c825b0be241dc8348fa120de41e498986d3325138e6047802101165d6c02d8651223e00d4aea8ea10abe158428b84cd20ee41a47fd906b1f4238e49904c338da630ca750c08f0116046c2e3808f0042022c328911f25b23a84839549b8d4a62eaa4cc7850b01524e36990d8a9231b4c7da548da106430c82d9029146a43020f2c1e903ca089298fc3e5027a524a486c7e9121935e619a8c22828300cc98f413d827a05025fccbf91af261caa41c6d320f152061b08d6e815f119424780aea8fb290435d862ea8e70f240fa547198da33fc31c8cfca8df181c6a587a90d4d51667d284d71f59508e8399069278713ac7d05383af422e8a624cc4b15a612646245369879215aa161c2c3006600c47a9531d84f253ca97dd5d12aa61b142dc42839aae49dc3ec87e105054a3e9c1931c99ef33dc5b6854519fd493e3af819716c13f9e1f2928e9f23456c7c881cf1fcd45ee1b3835b17313956ad294b8811745ec0454427a8de426c86f8fb3084e41826b1c36d06c2358a68dcd1b1aa12ce673a8e970f9b13d453547c1a69a4adc3e040c186520cd43e6408da8464f0a045d8a5011e022c060968f2e023954a2c92fb0076547c04689b71672590c2b0963d27d613dc3f092c320ea4b9c2c084088117022c8bdd459011e38841e1929e9d4341e483790770da65bca045d45900764bec75080c1253e022c83990d12586538c02b80592a6e454480283510fb21f84145832f06520c54bac942917da421a64ad87b1929022e047945900764bec750924f2e0262944db964326d245ec7bf92c30fd214cc837808b2b962a4470b546f8516519e7fc8fff1f26109c80645859952322c651858517cd518e19488faa8b30304236544f8da641daa11d423198e0d845b554458b2a164c621543fa70a0f5aa19cfab09e6430aa15c4b30bdd41464db9050a81f123ca04c7e90fc61c344df5407a11e3e8c27a907ca47f48fcafc5125a24a23ea9ffd087059a3db2545c5e5151512de25b8fce991b0e7c64653d7a0f63e8427a9068884718242114d959b2a30f29adc3ab1ae10ffe83483ff1f411396c7b84e5212e13bc8675127a6b641ea272c4e909ca4262891d0032142416c2d790b8995b08540f64bc38bbe1a9a570d40919c90306060808f1c420f0cc514a91b14e36f483b875720f512ae39384ab08cd27c65708cad15c227c454848e7937e123a182c9af060d0b0e7b3802f1f490306047803931460304c5289b730950306c5186a5058a0b9401c8bc3011e040c182853b0abe158404695d50a2e60f402d96f52d6e4b0c7b1906720d63fecbd4924b0586239cb06883f018115de2bb8466a23f3054c43503f8c7241da808c40921b53226849905b218624b47d54a2590022892182d24f0ca2493c04793d70c124bec01d93ff258611744948bc3253e0c143528695102a3224330d11f224e448c8088661207d32264c89701007632246ab53ff811e4f5cb80803b0c125d7c22e8bc3253e26444ef86950e964edc02c89b4a7af023c08180391786628c16293d725864f62644c7e919114f668348f6320ee40842fb956e860b545402c951301ea0c129ebc60b314600e434a8b3322a14f068388f6320da41d47738fa0a76f2ccc4e953b186d22ca2610c63918414da697d9276a67b4b44981c0c523cd493e010808ea3f717dcb008418a373341457984951a05315610881ec953716cc62a4a518d422a6a2d4c5a914a1284e1d38a12946713845194a2586d628924c8c0f1132114f6119853c9d9f0b7c8dc42fb85f63b3a297c0210a5d24b6019892c83bb20040ee4a3789e228da213c4f5084d31c627a98fc93971d344e5487190e23a623c3c78718e1479616c961e9c7f1ff471f519d845e493a8c9c2d923c9396e3c48e5a9d433a840cd4f8d85b63e326f5c80d1bd529263ff8a48a09f125c9b4501985be47ea552c25d154921ce11588728eef125c3bb4db1805636c2627c5fd189d06b612681ac8a7b14f4c8242a1874e0a827a8c4f92a8d36fe82791932032468c330919c96230db45884279a44e09e4a374cef97f633ba192c325072535269ec8f508a3b00cc28e4a5594aa35241b18dbe9217567c4858e2ca5f326841aa4bad975a4be26e5c29b0ce92f961b58be4975b2eb41b3836d1b954be66498cbb06d62d72435cb3306ad1c267038bc106d636ba010c86b00420a5c38452838e0614d26abc53b288905060a0822490e300241448e4e804321ac38488711aae0082923cbe719520eac6484ff598620d8c6034eb9a9a66294046855f15523894b8781c499133dfcc2387eb26392fb66448bec9aa335445d84d1ba5062d8a644cc8907560e746474bed97da62cc5f24c7386360e3a638c31d0721285e50b89a6931b1fecaf3898c951f2a3c6514c678e063f3a5efc99f0a692d56258857e939f0e746c549a9934e4cf237bc0851326267c09f85388587324468d825f1a8902b605682c28b7f1fe437b85be90d75f7401047098e82008234bc8090f7902fe34b88091352268c75c4021817e533ca1580210e124edc9818ea910d609ac5ef486b80421c249db8ea9299e333ca194709a76e533c0108a61280e1c24a678021278203544354843a2f25afc9d847098e12) (ReplayFast.packedGroup 6 0xfb4002451d866e3fda1c6cabd16962eec5d994a317810c0e0b4851480f33dfc1c692810022302c9928605253e01cc03c8ed30c464bfc9d094a9244e0c0ca3140798c0a5bd428e8bc70dc201e4961926504223fc203ccffb1e5641a4955907b0e42013c03c4bc7974223ec7778dbb06521d6c6b48b608a3b0cdc28e8e672586508a1c6c073071a3dfa390d2ad20dd0e363028f952502004c60593250c0a4a7cb7a8bc71d32508c955851d17421c8436f86e10cd2583c1c6925e978f5bd428892c31c160ebc7334ba19ec64aac83c8721059a0ca4833451d866e0cc473392c320d2414c955851d1f412e7e3118edc8b4302a42bd43038d7e1b8418191f48a235bd490785a125850c0e35f86e10cca19a46a5874d060501ce03994d685070ea41cd8ba480e7144477685110ca25f84141833700e61cb46b18ba11ada1c6c5cf8f8d178e3d326e3c36317192e7e7918199032e2e7c78682cd1e350a0ebf08ba100e614446b692c30e5a358c4388875066e3b8438d8f2700223dfc7c2827d050652a42588f1f07fa085c10881ed1792371a6b1c33b0a231444a6b4bc79ac64b645e345118a2215226b1c199032e2e7c78a82c91e35152694f85148a23144419794ce8a233ddc328807317425f849618d6d1f8e4a7c80b833d203a14442a49311176a3c7caa197872b9e3e346b14511867a4a7c96185112a8640d4a728efea06b182c7c698bf072a083c1fb501d867a14542a493111bd6550a80bc6512fc23f1c5d080731ada3ddc02198930f7e3bfc0b485491e473c7c7914eff9ada405c2a68361182235bc33f83ad1dfd405e78f94f51dfe2d441d68bdc9f8f5f845d080730ca235b49618f852ec63c9c78f8fc69fef0cd419484269f8f53d45df4f858a9a0d846ae4f4d971a0d8c5df4d63a03a3fdc7a645498a92358a7bbc65100e63d1e19a8a911b762efa793d8cb25fa624a6e3cb9f169a371a78fc67f27d60d8c5ee4d6d9e3e15341b08d6c9e3f2f6c1b18b949b8f2e7c6e38ac506c62ada78ccb3306a538f630292e89b7706640cb8f169ad348ec144946697b35e5c9024bc78332065c78f8f0c80e736ec039871b8c1e49e2039ce3d0ca22f1c38d8073253e2f6478c94231ad13c662fb85fb228138f696c8dbb0ca22f1c03997e129ae2f243969111295e3e0a6ddc71b253e61a26bcc02d00663c626b4cfa120ce3d8c6b3c1cf14c51476096851c97b33dec88182cd22392f1e38d8073178d2f266b38bbc978f4a7c19b83290e433e84834907b1506414a325c6010c951c6e0398ba118164a7c19d8335065e010cc49871b17b21c848718d690f7e010c12d85dd178e535a390c4cd0a8e1c845e4867f0f7e2f726b4c043312635e25eccf831f0a3c447bd8f770eae405a38dc71b0e420b3488a84e922051c6e87182cd0e352f565de867f178101ce955929f174215242a697e106760cd419780432502096cc4990e30bba1c6c16482cd1e4e01cc3df8bc7179219fc7134bc782d240d2039cf111f0a3dec7bb80732d5d2e86bf08651207e2f1c5d68f471ad22f545eb863906c62e4c2398ba12ec653145ec94f507460cdc8b94d6986da06640cb8361173e38f46b4867f08e639046cc83c7079a36ec78d4f4786760cd41978f4717ae53d43df94c49e8f0db41b094cf1ad12f1e81f86512fc24a7c81d8bd517ae18e48a0911b298a3f1c7a38bc70e5a145281dd2ab0ca24a7c81f97e106760cbc021825b0bba3d1c81d94bd0e421c6a81dc32f066a0cec26681690e36438c1648f27059a40d47888f831ef63e148a28f76a06b470c8f283fd21e53c9e79390412076410c81a914580e661da871d103222a3d0c8b5986d21c53d1e19a833b207e1efa38dd4f51e8e447438d9144a97b2f2433f94bca07f1944bf0903f29b22f5c1b18b9315223bb67768f7ea9b30db46ff54cfa44e3dfaa57cf8d058e410281fc6512fc252bc5ea903f17ad52bea579892908f01d41188846a98b2f5433f8bd8a97b388c2a58e40a1d35bec29b4f1f9e2a0b1c78d4b9f9e3e2e7a390d14509d2447238dd8610dea43a22e7c7210b9e1c6aa5bd62900094806021825a82d705ac900543d8cfe08d43ff85970bda0eb4a1e9271126a1d643e5986a86f70dec43d54b1a5be01d42a68b1ca95f010c95554a9a43e21d429885330c565bea13fce0f04fa580c13f8183326952863568a5ca937180cc5a53eb972a19fc5cc53cf81ea5d527ebd5991fad4c8609c850ea62726fc244439387220e4c15a8eb498b30fc42c98c58a333606c75a838e978717a45e151519b5a18e46d54eb9995232441cf8c8a9d43368c6f483ab186d263638a898c9cef0f44a4d4e69a8ee466262ac49331e930ce3d787a91fcd07863fa81e088ef085c62a40499cb20122045c0d726490126034808f0042022cbad804900b6046c55481a5186605240f18057006a4f3c26692d9066a0cec19783f72baa0d443e88651258641ac837907b20ee41e483390530da61e6437a8dab177a380c6ad882114be1d5c23b8e689c73520c83b4c339866023c01086510116046cbad805700b6046408180352baa534c710933924ca07943ec87db308e38e41d78eb89c7341cc85d900521a20a2c73b4c33811e022c06b808f00421944045811b2eb6016c08180352baa3a8471c846308be4c4c2e487d922a24b0c83b8ffb20d641bc83c8c3320d9))) (q (ReplayFast.packedGroup 6 0x1a5e236869706520cd419b906920f2414c83d8d790dea28b483a4697a64a19147a688910d2e3ddc7bd87db02aa41cc2b084cd0abe224401086cd1f063e1414a91171e8a44b4788903c9f0b157c2b0803f0042657c44b8443133e00944eb816930a24acc2328331286d3e0e8f2967908ca280ca3f95ac9ef70084909829520dd3dde6119067106246fc232918914053d367a686e69eb741a47fd924320ed3c460168f109e9b2044932823f02aa008490990730abe145cadc90691e563fec83c802d251a234440c924b20d645e4076846c9e8f53ac6d44f27960e3c8e590836b15793c7e05d86b09e2b379c5da836b1b452ec65d88f829e231974abf4ed39f3236a202fd6f51da610f4caf801100be4eda6e3c2871e2201d46e392de9e232c8456d8abc9e1b48bc20b4e619666609a71ac35306a22ccc10f86672765382e10f93b297c32fac1b28be09b7b0a1c96c4bb19e223dec0168f5b0c322ec2635c70517460cf25d8cf8321de3dea5cdc33d027a2722203c407025e36c253ed1111e86440c807802d24711ca6635987118dd102e20b840b21dd0e362c88e3482ab05547bf96f514fa1ca412882990c8a1b842ff86df1efe14ec0108d1717360f8473394cd2e8202fc19a82110426215468d936107192e6e6de8fd68e5314ec3948e0a94fb29f414c988e94fb055434f8bb1050e535c266853b1a2e41a47958ffb14fa0cd442a94d094fb3dfc0aa86df1762191474c80bf050e535c2668e6720ce3f5c1d48a7d17352ec60aa853b0d3e382a5cdcbc107523d0c88194d1201d055629d869d02aa2e6a53ece070a9a38020aac53b0d3a2ec47eb8f7f2dea535c266828704a605546de8a7c82ab3f5ca6b853b0d3a0a1c0108dbd058a41a4795907920ce308c55585fb074e02440aa81691f412ec629d869d173614ecba08e67066a215440880212ec6484c1c6cb4b071a02ec55e4b9b84a2345a53ec33520d23cac83c8ffb1f4217ec6bc8419009e29f2141c28317620e8c5cd4dbd9d122e341af8bbe85630ac41c8831b072a009410b821900cd359e88f90728d3b1a7437347299efe5bd4adc92c28e471c8c39485ee9aa3329c5ad8545193d1a76ca7869c9a37498c2f784452505131638184c49623346c1b38b109a372aec1b48ac4989b41e48348feb20411a7603995b9223e41ccc9894d71efe18143278ff1088a1884a6f85311efe01cc12b899f29ae1a7462684ff144234462049074989b01cc066846c9743523c87449b9803e26e2521c6bf13b923ae58b8de3092a374202fc43d11d6017c9dd49adb18a23aa4c7c4d9131d0c0e52189ad17620e745d2427f8086624a039cc4d174201cc99c83031a923444636830300e64ce46a48dbd19ee6224933827e949b29346364c4d8ca22e86039802126720c0c7788d491e552a2e6a8917b1a3521569558dbb05491bee56f8c911936143465243038df60c0c96c8073267216cc94f8121223e41dc7958f6320d241bc08585f715be2c8431c91c88df70c0c03986fb0ca10c0e42a807326720c0c88f8ba090ab4a7c42a80732672447c545485580e64ce41819325253e1c6c548832910a92e8683c90770dce41bc3698e03165f0cdc5484a8b8606302c19b8ba08e63329433f8ca88a9732745ad854b194d1bf61229884860701cc94e8303165e1cc454580730dfa1cc6039929d223e0c0c597929f0e362a443988bbf065e4aaa597c0210ca11526c9b8ed2860701cc94e854906063134545807306061bf694e86fc860701cc94e911f00e615246268f2b253e1c6c1818a91224e2cba626d3e10ca12a2e88f929f3126010c62646fda23e2aaa2a4c07332f601cc94e854915164a7c30592011ace613428a86fc9acf01cc94e929f0e36447c626d06720ee3e849558f6320d2508c2fb8d66951715240398e610df71b842e2454980e64a7437d8549253e0cec1978a9110ab447c398d12720f6414c834986d1e55152637d8073253a2154398929f0a92613437e4855a2c6422c7d19087249e419a398c073253a1c6c60a8aaa8df7302c039929d1e1a1bec37e929f30991bf662690871e5a419c847875b165d1bee30096470e6217a454586fb0dfa4c9442a91249e1b19442a4860100e6203c39389a70dd13bfe9ff90d29ddb3e746514edd887a63a4b4f464da39e2ba2039c07318da382c770864d00e62934688d471226d29365b6836d19fd19367058ee11dba293499286052d9e19343118d1130053b7670580731db93b86705807300423b767788f38854b41cc1528fae96df2dcc5b78b749c1701cc68b4dbd9de23caa6b4cae70bdd01ce94f80731e7241cc7058d691dba49fc868828f1b7a41cc84392d91eda0b1cc49860b2056004c02196052c1e3ebcbb18783054a073c961977b167d3b7679c90731dba1944868828f1b7b0cdc19a8dbd1f5e0a945b04edda1a63ce4839908705920b348158f6d24fa1c6c8688dbd051e329a6b4cd6900e6401484b8f3920e622fc8684ed3adea10dcb36862906ad382e0398f3920e635a4868828f194e447c6b6ca91066e399a6b4c0731e7241cc60586051f5e0a947ca900505122d6a6b1cb33154101e603c8b5a978f2ac4574836b15b901e663f8365194d01ce039802100f25f845e38c151cce0cdc7a34bc7a9ae1334bf0929f1e5641dc83494b125be266c54888db066e1c6c19d88531f42) (q (ReplayFast.packedGroup 6 0x43a64fd848e961f1cec0ba9214961300944fd92a692572c24587459f9256167a312c6252aa542564fd890509153f5e472955e9a67142c84a84ca91cb4d3447240fdb1d203f408084389a6326949d78e4091cb3f5cc9b85db11c934862ab9486970b084c2e44b0d970a2c346908b86961b2e146988d3296132c245864f5783a607547ab50e38f521ebc5e85095b0561452821d4b700f93ee603a8fb8a08313d48494e418f8e0c021c6c38d1c8140fe7eb9602a07b1ffc3b2503ba4a62af21dec241077902b60f992b9015940d629f9086a03b425484f84d92131405e1ce8f2ca00b630c7fbc4db319d3fd63ab87189fe3515490f955e9fd71a944e74fd7a69a64dc4d298d106013f1e4e793bc9f3b1f1c8fb4a4599522c8c5e08ddd108e38124e7ca45139e4d6c1ba83a514893e666d58e05075630fa584c49309322c227c2ce051c02124c6ee4f8395be329424c8ca29b67125c6d94a7d871e085c53e4e3f9c7e1fe44018e4293f703ec4fd4f7b937e312a7bbc7570b9d3d6e3ed862e83b71f640ed4d418e765632625c42f25dd30466088d6f074a3502622c0b3133d30a64d187ba95a7312c6148ad30a1a3112262c525098939fe73f89769ea70e441c787d7305d3d365918e05092e37727a2cde9186e16446f04f27af6e5c824e7c9cf1b5d3c361818bed14ff01d453f4cbd976a327403a8b1699271f647864c8d997a32346494f1b8c721b5a62fc1b90afd314e62f858d18a53c4600895c09e1b1f843f4925e9dc3481c7f94ecf8fc21fa43f5925e9b8f0da45a846879e1a1a1a6dfc3a1075a362a6bccd79252936f661e84951869358e19d8d629af33fd41b4835b182128a611c8a289ac70cd43df4d3d806600b478d4d2f9eca420c0858f2c99ab24b48294c4d9012477253ed5a9071e08644f64a6b8b2a583234bc0152d8505560aa8697169105561d391d480bf055414c805e94671d642fa8a32949b10f466a92a280bf29ac53e805f0d3229346264cd5803207125e3cd2f053a363a5d8c54925852bae4188ce519aa0e7c6804a7d94fa05545754a7d94d61a7c0aa829914f92b868798ae094fb017c535933908c21a6c9f081551b7a02d43668c91248e2f9c65488e314fa50fc6504a6b8dce05560aa8a6b178e191402f93390bfe1a445208a0b06323c620aacbc70c8a017c53586df101e16cc3668a4102aa3a645d18bb082ab2f1c3228a6b0d3e017c9f086df004211840aa91e525492f1e5e3805f14d64ce42ff8c4da586203c3488b332f3a0d5a5e3ca6b178e017c97b85b300421b349f0869b0d3e31345d8c72117613136039872121ce141c7b18fa120ea07445684bc794d6017c40786df29fa203c23085c90426483ca5692a4976341a4837907b1ec617f48e44b1196222f1a55fc15724892a8e2938d3c9427039c5094a6b80be11b423280a927c200845358251088529ae02f880f1d661ba430289a6949b4ce402f4a2fa3622c1a43fc87b262603fc21e469d9b5e2f041ae8d5e8d2f0ea45a9457197de0e9466a446b940611aa28ed08f211a14463cb908885873ff41448f2c803b08e400e405f80be1a5c16184ab84a2447a20ac0db13690b0eadc805e854b028c9864155888603b4caf843a81573eac82d8a6b2185017e34b805f05323b8488f855f1cce5bd428e807880bf1a5c0aa80210a221b7c2ff86e110fe19141528a0b1e4e5bd4055855f2cc2017c23090a2854b21fc288869702aa008452682a515e22db467f966106ca157cb7a8cc8854b0554288887f149a53341088e67066a5d041f086450dc21b7c34b8021054a157cb7a82c317a629a2161c0210abe145c2b084cd05860e642ff85250a562a8c3c284ab0ae21a7420a88d112062afc5d88f371e8228bc78b4bb183262bfe7a9810b1f552afe590836515fd0a96b3082a515792936a6682130bfe399c19a97410c8a1b7c010803f08c23b3c0769347246e5d8c43d8409087636fa43fc5110dc21b7c34b8ee1223e4bdca7e855f1cce4994bb183af0c3e3b8c43f8211267d02ae3348d630155285e50b8fb48ae32af45df8bbb177215c45a54a179f2e0b2c7a9469d9e5e064c7d245118d3a1444b3e82870d2e055450b96612f5d219619a833710aa613428a8bb48d3b1444b3e803f050e1a5c0aa8fcb0d3a285c4328a6116da33fc40883653052332250bc5610abe5bd45058e6710220ca450b86e890cb434c84b902b1e7240142fd82c9005a013c4c5908711b60cd441b885500f91a767e580a710ca274c50545118d2e008434e911f149a64c42af8e67075e5bd42888079057a371c992923a90cb204443293ec8d2f1a5cc44829900421b348348f2b1ff641dc56f8b5b00de48e234bc697157e1c8437086df02aa41cc8348f2b1ff63d8c2b0855f005a013c2668517082a234446d8819106e492cca1906b050e53f255fc6970d3e1a5c0aa907320d23cac2b0855f005a133455f902120d2118420a906d254a41d4468852511ba461c8384abfa0de3a6437085ff0dbe008433494ad1df6111492f947f241e2afc0118295043e399c8338c4d31f243ca57bcf6320420b1c8334aebb1121b347ad8bb08d2f1a5c3734add95ba2b94a2f8aea8d2f11b40aa90730d2e1b342b084cd15ed3136a3f920f325664cc29c4af7858a0b646264af595ba2b241d58aea8cd719ac4d34aed95662bdc57a8a3915d9) (ReplayFast.packedGroup 6 0xd746ac54b1863e1c32a57cd0923b952a61b59072999b33345b954a3852e012251ec6011479286601093c9113b384450c4683810a26dc4c980a72c8517662fc889d113e049c4ab85d912da1a0c3198718a27744d489d879b22195236047807293d712c44f5868d0fc25cd2a43c293052e017aa3ccb2101763102a39ccfd15e2126467d546f9ba2125c58b54678a4a4bba821c02b2085518e10c93069a8b0f741ec8d44a8bf30fc5688c350a1a30928fdc5d523f550ce6f28da31ba2143458b54239de251c479e4c2990161a84614411dad9e047407a8cb2a843615462052bfb0ce42726ebcdd72806348a03dc07b257e56c2a0dc7d928352fe65fc8ceb18aa2fc290acae1242a5c4a338c671057d507e31090a2a803091407b8124a3eb118c3df4e1988c61eda6e7c0a71c3130b606a8c2c9863632cb0291f4985b08f46164bfb97f6373c1d68c30985b2cd40f64c2b985630b25ffc02117fe1534bd853ff988236b46fc88e31c0d35ce6d58c3f1bee238c7024c39803e0c6cb074c278aae5e1a54bca9725c517ae67f8cc919ca17ac5b64c19988230e42a28b4a8aff15fc5964bf197e235cc60c839b184d35ce1d083a71ae54fb6bb498cb1df13a8e0158ea296df00845b753eb8f363fbc87053bda1b21e6486d4cf1a84233c29ddc02b2581206e201805110354ece014802f1e2d4e3e2fc85f321bd39a63db92e71cd14bb64f2843ca4f3176c93c4769a5da1da29bdce050c72381a9adcdf90c7237da59cce9916723b2a9a3c28f20d1486e5f38c410c7230fa66bcae120cd2ff666b8c5297ef2fdc2ca859317f925362f986d3129a3b6a6aacda31aaa0d7c6f3518fab5e486a878d10f21e240548b8831122dd4636230977710f5339e032802497ef34542cc8bf699af16546bc4bf199ce2fc41ce8cd69b8b0cb43c54c2d9b8a30b28c5cecf0a7143e687c8f3e9c2b38548c7918d0bf2462a8c7c5f30bea463a98ad20926293a462fc8e90a67f5c4c9638ae0a6531cc4636530f920a4bea6dfc9cf20cd305e68196048ae315c46df8c430746305a2b8c5711a014b96972833ca4470d441aa862b265139ae9878ca29ad717f4af64d6580ce44ca632c7e10fae51ba606cd6b181a16446b24bfb97f60ea41d38c64870f0e1c911974c9beb30f46fe8df51b5236143bd8e6a8f1352ec95b82c10f1215f298ac7870bdd2cb65fa8b2ca6231024867530fb01e37f2986c6cf2e214c1e10f814713f546b684490db21b2417c51a902ca35743048419029059252322e0c7f90b8143e67928f2d1e8228d4794504ba2b646b48d590f9146a412a97ec01f096a2f7a97bc26b28fd36ce8009300925724acb7784991b654b3685b90db0aca433226bc4ef09ae4332955c3ad24e12ea65578b48971f2e3c5d451879ed242b47d5918721794a9e5528284a48741d483985b520dd16be7fe85af20fd3d6e3ec8f5a84f709ec4da500fa222440c7bc9243201d043e11b937b021d3ad61c795a91d694a5689b90bca08f411c8475283a18e137486d4a7f94fe0c0a6b0c7e30b05351e6a38d6094a71fdc5294e1f8516387a940c0dd28e546ce16c92cca32f202c3dd4a35859228d229ec36b0a794626065938e98971b146254e3f8b6638fa336c7fb32350bee10c82fa85ff19b417f434587b60d120bcc80302f13afe1cc8ebe8c7b17d431e49ef880627ba029c61b00a527861f289e09a1b1ec498a45ab902216aa62ec50923651b0e36197ce98b346248cb4a5b89d6296a529c49714a509e613c96f498af0eeca0f4c53b10261fa492c35d1249311e6238c5918a50e4e18e8392965b3454686859117ed2c96989848b063e27ea4e3cb2d138e2c921c6c38d18ba31942c48c56a4ff382c435526381764d626a3c36b1a8d494e1fc940107ed493e8418f6903aa42f2917d22f210548de1fc83f7183b1f6ca7f4acd959a307c24c8c1c97c32f8459f522f9ed20b1c8144c45842e087c6224c1b8736306a7dfd7772ef93d5665d81d503a63d5256ad8ab0b2a161c56a4f91860e488410c92c69f170fb435849c78932271a553c3e713aa2a9a71dd8cb1786003a683ca4715fa1264b7f48239f6e41940968fb71046427a444c3471111162e7c58f7882cf5b0410f943482c3059c0b08024871b0e342cb858b1c750ce619c8f90815741bc055909299773efc88781d11ef132064fd887a96bb32ec640836516b9340e334979127c933a63fe947895e72bcc6818ce91a0e2fcc2864f1d832e066478e5215a02619a4bc8520f90164c1a17fc2ff2ea9481e13596f49c3f1d6470f52058bca1d1cbcb52018f8e46be4d791f6868f0d1c8414ed99db22342767c7d91d9d469698785cea2574694895875b0ebe46ba8fad26b072944fe59989cca27b44fc89a875722793e26244848b0fb62e12633cf8902163d223f7c2230fde21ea337c5e50cde319a8eec87b09161b1421e51d58e1605148bd51cfa05a265c85851c99fc20222773cf651f4642048448ee7210946c6a1990bca3331e1c8cc827b0bdd461e77390b8a2f727ec8b9c9bf10f5458e5688c3f092e30d28a2d0c30f3642f28a0c19520850ce67ab8338a26f3cec0858f6ea25b431c7d884e121b5448e89190baa24f64dc9058ff0a24b41fc7fe90850b5e415288ed0c3217a136485c5047a0ca43348199047216d446e4d283010432439288bc0152e11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc1b180dd06c20cec17387910a2128d65f28bea86c748248cc8e7886c3325c1fb85e304224d5209bc32f00920cec33082d905ce0b8c05a813729ca4a74bb18a9924a628d45828ab106c20db41b18b45172a2adc5c98adb16f50d861b08b87158a2f6c5a88bd715b7165ca0a436186c22c04608931695632f845ae859715622b6c65f8ae9282a31e2558cb5716be50545584adb86ca2b6c63a941519052c165828b63190e0d946604b05960a52045ee4b0586da0d8c5cc4a35a0ce41ec83c848d0f322e946ce8c8f160a350c6cd973f1b3d04de06e832f04b20cec33082d905ce0b8ca598049007a31f454590671e5641ec810907920a628d4266816d026e31cc7864c7d809200f405a85111d6a4c5400d8a7d25864c6c3ef4511858a00f465784cd3022135c22f904718fa1e642884caf809243e48d68fef1e1a423264bc3f924a60cbc3ec97968fcf12343f34c7da196136486c47e7a0a641ec810907920e217e476447df9e5a419c845908f051e1d6465f8c9715d2473440293b51cda31e49a68cae8cc3094412c82e3065e0b641738e67019a19847ca86e68cc3012401e805f08be3f2c37387df26624d2496187c3329e3dfc33047df921a4be2110cebd016a0884726833b0fce1f7c19a87bb1d323a3400483e307ca3b2c74b8e8b1d3a0d041bb879b1a85088611087df042a1722110c2210ac2535c75b422184421f7c10a87eb0a0a13fc29a868d1efe3ada63dc00907c60f941f08e971d3a0d0463d8c7c9f7b4b8474e4f9da6364454887879722253d9e28295369e17074c7de43018c0e0c048714ceb8a0663ea4c4d7f10c021bfc4d34963901e4cb2271c4e309e213ac86744e39f5e138c7d842ff89120bfc24547a7a0ce490c6754755845208b45b541b38cba06ca36acebb257511d69c5800308e9150611785970a821e9a23ac67f0ffa1ab41d187750daa1d5423a420b8d5a19fc10546d58eea1ff4a88896313121b543ac87a098ab08d462a4ead863248126b4c6f32c5d346e40083692dd5324e40283d906be1ceca858860951f0974b7a41e19b5e369c0f08c248e071a7cca78ead1ad2191454786e10dbe17fca4396752a6e118c34d8a690d2211743818ba30a1e0cd478589ad1926346a785ce670042593471d8f7f2cc242ec57e913b1eb93ab66b48a8f0dc21b7c2ff8a690d221c141498f189c77324c2984d698d3e0084a464d098b2e4aaa547cd091d5a1b8410a868d1d6e2a3c2da8ebc9a131b8410a868d14d2521c1108eb72a6e34247bf4d1b8c4226b49ab8d1a9a631834281891a99731884656c6010c91322627381d3000924563288f9500bd148601b911721d1025648a820d012a1482343c5fb0d0d30e632e865b2091303606a94c496530264b4a940d27f12bce12880488f731f643dc4ad3843632b21eac3d501ba65e4c604aaf80423e54047805e954f535cc0b49c384a24b0a4d2c72d0ab9135e80e84d72505261e2a494f290b333cc6728af10a1a33f2363d52d281a565a347c859010107161d781c48cc72d341c6854d0adb0d94606455b93860122261c0330bfa57da180c8090c021ea434786df21fe35a20d9c6d30d0d03e60d992210c1615b44d787250fc61f6c3dd860b036648842b689af0d7e5ed4a3f80ab09860c0407c855b0cc6261c94f4663866a182c19483c7135e1c94363860b0cc63c649618987b05a0a62363d0751f423d8c8349053130e41ea2adc7e90fc61c94194870d0c160f4c1e3833507321bbc3ed86772cea00e4bea855b31222b4c5798b1701763dc47ba8f63189e3d9a261c1b324421afc36386630582004cc4996b30985156eaf585c515222ca48378fab1e1642ea261d91305310e4e42a8bb48367182c0d98039008e0e4c19483bb00be3e3488d43938366094c023803900be469c055804307da07d473c92c30ca2486c83b41b38c1606cc3ed87e3135e15b439282f88367182c69882b5312651fc05589dd060e06ec61c821f29e23e341c98335028e06cc52084c3097654dc71441b393ba182c6988c390376624ca788f8d0c8a06ca1c9c60b1a6219a44ee81bb29e23e3482681b3a22e0a62055c60b25b200fc0d980ab1df619a40538783077609b40ec84430d862692136c26d04de0e4c2f741b3807e4b64305856d2cf606cc010844329ca4f844d2826d04de09ac4eb80251482057c18f96b91df647dc10f81470ab613047bf8a0b20e5269691089dd060e0ee48c241b38c1615b4b3d803f25b202d433b86a71c762f0cb0284630cce32e49058213043e1f1c4d2844303662a9c12e826b038e53941cc833706522abc64495090b921fcc2f5903b046e4dda557cce5174e2c1c6d78da11b5608c4529456d8d7e5df2055d96508c61a6c96c9763269a02d430586770ada26bcba887252eee0e6419a832907a6624422180ab2da6097455788ed91da2c1a557caaf0bd653042d3c80126ed15b601f967b23ee3e74221821307a606ca1bec02b0bea06c637a812d23a5068611985450e720dacac64131809201ca04fc36b0ffa1ce42a286ad01ce08c41ef81770b4e25e4a5288c71196230c42b8913041a25040d08fc9013e15b4098837d00d601bc0d84e7f86d639faa6ccdfd2c1a36aaa67c083009153160248120a97b012409254b787c20f9496144d389a64fc2487d863121d490601097b10d960d7492080212f62) (ReplayFast.packedGroup 6 0x4cc48cf802483c354dca434157817e158438140bf817e1174a4340bfa7c21b842e482110426085438181570aba1a7c32286df004221ec05f80ed14d210ec5e940bf8dbe1b842e4821310f617fc10786451df2084410a870302ae157405f81e10bfe1994935878f17a64cdcc7741e18d22497a0abc6b914d2055c32282870d3e42f438185570dc2172410a82130dbe008436681e1135a21ec1a784670f724cc40cd90b11f623dbc8528f3b005e24023dcc467033644da35cc7030dc2172410a86b882af1b842e4821502ae1c0c35cc6df14d21ee463541578c8a1a7c0ab81e18e06155c37085c9042a084c107933927c217fc36f86670bde4974382869b07ae439450195ad1dba52e20abc69f0732055c3f087330dc2172410a820f0bfe1b7c01085830d721a6c3488a69166607841a7c463007a3d620f0c6df0dc21724109887b044e4ce49f087030a7618c433b802108ce4cc40cd81e1199e4ab41a741e183c2282cb7687dfa8f24ffa0f0ca2f03c236b235cc6e10b921f841078583044e4ce49f087030a7617fc318869b07321ccc010869116662bf456c96ed159e2c4c2c88b0a82af1b842e4821526724f8432285ff0dbe352c55087f10bde055c3ef86b90dc2172410a86df18d51f7e38187b9a662521a35cc69f07ad0d3e32286df0bfe1b84381802108c642f435c834f0f722bb42b084f70fbe445c01d93f721d2066a3efc7211a5e333466792652e820f1c107949917e91ee64b393e1199e2fbc3d3cf7d03a23f021a7c7030c8a1b7c2ff86e1069e157c2e482110d2244fa1a7d227069e5bd235cc3991eae5ca2288c2e505b6494a285c8dd103201442388a950855079e9be8da11b5a2c1c35580e9092e33a209bc99f2315028e54d8c5a810f5d14a2a8352807b04dc0f39465015203b401e808730be1a5c0b681c10a0a028c05291e5065e0cd419d850b0aae4a748ee84390a2218146059487052638442d3cf1914164a92288d29d0aae133405491e5071e03b405a971308ca19dc30587b9087214442d387a70d72452488590ed242245a235cc5650d711e9e88390eb228e48448aa46b9a29645c488786f3189d169e61d8cf91b4e2ee46fc82290b4d14468b7915d229e454cb1991668a1704dc0f39465007a021cc2f869702da141419783350676142c266855f0a2e144405487b90c161192288d1e50a2119863ac8a648a235424444450b8a1604dc0f39465015203b401e808730be1a5c0b681c10a0a028c8f2832f066a0cec2af92270a22017c9a78e67050a184c50587e68a231a6c7338a0b1a21142e09b81e7007a3f6a043c13703ce0cd419d832f010e0954a3280a9007a142ccbd994f0b96029405a86610a222a449f6851d1c0d198604380a523ca0e3c1498e111e3215c4630451195224ffa285c13703ce0cd419d832f010e1ae4a3280a9007a02948f2838f0a16399ca4385110f7e62f47e34511816a1a6c49189cf0b061442285c13703ce0cd419d808704aa03b434b803d0cc23efc58480ab0a15198635c813703ce519405484648a1704dc0f3833506760cbc330808704aa1ae4a3280a9007a02948f2838f01da1a5c232850b27da54243ef86930f4e0a4cca48e708f4f3c64ca48a0b0f4d1f7e5e198cb0996192491384090ae20a148784087810e01ca3dcd40932bd1ae601e813706760cd419781e728ca028c054866108c64a7c30884ff23ea4794b5987b90d72133414c89b111fa1f7a4d8c6110c8a3f2c4488c5d13511f7ea8491aa8d73133405291e5071e03b434b85cb0b8e171410887d90fb614d458484390d72273c89247b9826e118c0f391e506760cbca3280a9253e198427f80ed007a070419a91f5099a02941c78293224e1b9cb4187b90b962a44a608e708f735424895838d2095198609b81e709cb18eca3241e783c604dc19783350fbe103c8ca86610676079cc9e81692a6e4ad4272851d1b1e3704685839b1589079e09b80ab136200f496c815f03ce078c1108a7f053201843dc49b1866a078c09b832f232a00f423092d90c16118c330815f02d2079c19d822105261c0c27289b11786032c9f6967125a645ec01289c7142a448a4d8c703284a535ca0f86488cc305a40f1832f066a04dc19d8ab718160a4c99894870cc226c444e89d5a84a15824d8d93d15b519860af81e703c6088401e89d50cc226c47204adba56a46542078adb0a3b14749f593bc95b72b6c83e908f21122b142778d0a95b720c46804ac5a04641f4847908909de2f1a55bd4e5065e00f40af80cb004a08840f181e700c2060409b8a7f066a1f7c207919506760a6496c92c3327a2adc833418183020d4255bc299311241e481082c918d12ac66cc83651a7d2a662ed8255050129fe0f1815f03ce088406589aa85070a0ca0e47df826e079c11081e302be0cbc19a803d0cc21ee606580248cc30184bda8dc313b914468b593fe826f094409b4363a112417c1bb902c86c317ec00b41378a2200f417182d904b20cbc09b836301ba0d8402490671e561ee47864511807a0b8c16c8259065e04dc1b180dd06c2012419d866105ce14443ef87b906062fb453f83671e523c941bb8d7c8f730b8c173833b065e04dc01e87b9019a4be23efc0dd058a2a64024803d016a05b40be92e90fbd2a66847908d0bf2415437a9023099a550438f4511807a0b8c16c8259065e)) (q (ReplayFast.packedGroup 6 0x2b4b8082df057a5c4c8bb8d5722b10b7e30597010cd2264416d81352c0a02140418fbf03b60764267913f2d1e4f3cb9b9419258e0cbc16f906e864b1e0c042866904da3c0a0ecc669279e46342dc8b092d1e280c19292b6826b04d43508f8c826b26c433482db015a01cc9e78125042244fc11e820f026a5814a0c852f13220764137921d1cca4adc2dc99372e26076c6ab8a0b221904d616d860b2c0a0eec77d8120815b271407a80ad3096150c0568245138a03d41f389912c0a1824b219267297a1a0c77d80d1037604fc09a82250a2624042ae4543a79202b215ac52b01f902b64e28f8d0d4a02ac4e28f8d0d4a02b429d867725320484a628b4f0d720ad4a3d84cf17f2420c2a1829124411ae64e28f8d0d42531409089930d4a583cb80968f01ea19a4069832522ee46da192c78307ce1b2435c91e7064a003a502cefb312d27167c686a527ca0eec4d886a10cd20afca69899127ca280ca5680ad1a065ddc9e4855f1bd6272c18e85ef05221584266855f2946519c62584cf08ce3d9c7c59120936352b409042dfa4820ce435841439eaa32ec7c081cf1f89034e767855e815b19a405680d305be4d0407a80d52542590c0b4856081a702b411e866901a60354a6d40d381ea0f9c11e82e101a60ab40248993026a050a056c0ad05be0ee49f240ada95a08f433480ac93233e34303866913221c942f749918d4a181c2f287af0f522a9446f88ef0662305a4b3c29900e5237e07a83048ca70a741d08652911326fc2dc47efa1e61fae36a971284171fdc10545ad8d42268c92f44cf9112133c0c2874d30320122267c0211c2e1d2457994a300d2012414387eb0d96372492085ad259e133a2d6c02115e61fac36592411c2e372402480850106222446f87ef0b59237e01097b104660f641fa9073118e230c45388de899f0084bd882330a761584bb284cd137a36541fa907720d23fec1d388c90bee450c49289610da6133a3f5c0212946385c57997b11c42532cbb28f85066e1faca728a9106ca38246ca853b287a356a3f5caf300421d2483494a320ee17dca658f8529aa1f647108049010a1fac444890101060a1c70b92cf066e3fec548907b236e1c5421d91433196520a267c4cf1ab1237e93980211c2e5ec40018d1717fe5bc46918dd70d5a356414e829b0e765c9c6c2894106163aec5154749aa6e1d2401d88891202237c2a48af3294622243a480210076012448088df010610ecbd889bd1b2a385c4b382430fd63884a6584b525fa058c06083990652632c29d92b31dae069405a899106ca41dc83a90790da6028a4c8cd5f122235624b3c0211c2e2bcc44487490076240446f89bd1b2a133428b97b100d21b2c92089670a761494a8f9765074e41c483d892520ce6484194905292cf528c29a95cb1521240697597008fd73bd4828474991121d343ec874929aa49020e2c3c503891d26010888915e61d343a496ad137a365470b87eb0fd21f8420e94a31d9e396c4c889010a0a50bc204913c92034b3c781929f1202259a4c8c7e10fb21a4cbac4967ae025a3c01089671326115c4c88f8d08d1259e25a814706520fb2480d29f010600ec08d81190192117c23189c9133e19d496b813d23f2547c19e48dfac7a14da299c5350a6618a421d44cf899e354a444c6f711120084bd886cb06d6385a446c2870091222601094a31c42385c2af8b2e8def157c7bf90728b5b0084a5c80491d523654bd880f507ce021414394a3240e22344c9899f1112046c06b86f7027e16b411287d90fd23a144e294d51d1214ec365907720d64de414d93352c1e37d432a972d129a41e2444d4b90092145c90382ed050e4a64444488d8092145c90394b905da0214143801f01924144444d24120d6099c1488ffa909f57ec6e947ef81ea012404182912ab11f9e79e810b217d1ee65f78bf71a16165c682470597762af424c8bbc8dc31b843ff88011b511b866ff88071b591b7e78082988d7351fc31694b88cdf1814c69450b813200a4085850b2dcd15b6147875f03324b02222d40d109d0e36148804886b3014446f9526869f042cb6b4157aac639d205fc7030bfe1b7c3708021017e055c0098019003e1a6c5348b0922f2521c99884632c0e117427b834f0cde461c20487b921622c54852434f8032004c502966b042a2f4c2af4157817e1c0c2b094870bfe191422e80210e0613dc7e7841f0a06118c99884cd14d21a6c34881570d3e02fc29d86df0dc219dc2af86b90a2e111409b899f13962a849fb834f0582225c47296771eba0a543b993c106b20f841fc94cd0e0a0e64113837b071a4a544468ad715f6286c593438d871a15b45a6437b8ee616249384359969e291c68486b082af191453481570dbe1c0c05f8169290e11741bd84632cd6107c34885ff0abe12cc09b993706b25d043c7ca0b27811ae623191868b57086410981ee86f71b7c37087032c9a1fbc43d89ad0a4a10c45d1821904260584aa48512869f0d3c2319486869f02fc3818561069e19142ff85ef0dbe05841bd84b3231610eca43841f08ba53fc502437b817e157c381434f8c8a17fc2f780bf0e060d3c0ab837b0966157a1bdc0bf0e06157c32285ff0bde1b7c370844523162a8421d816b0b561a6c1eb845d06f516ae2d5954b0a250d3e32285ff0bde055c39386450bfe17bc3819487008e) (q (ReplayFast.packedGroup 6 0x547c75b875f032e2e5a061c00907c6085410d83e507c23a7c0618e9902ae393472f8e9704423a341a08e751d160bbc5858ecb066e3a741bb8d3904a233141d381f118090bbe02481571cbe088473a80091d32393474b8341018607b6145863104ba0f9414c92cb1c9d055e0ab8ecb0676002474c81571d960cc41b080b501860a2c10a821b066e07b418182ee82af3a7c0188e99018617dc00483111c3e3a5c4a89545065e23640ab841886c33a640618009058a0fac765836106220cbc74b43eb816a3a6400483e3042a086c1f283e106620cdc19d8e9703da3a7457d8341180e0e6c60243619cea02d474c80c31d3e00241f1821504360f84765875909ea2a2474b832903da3ef2177c0b5042a086c5ab42a98e7640f2061c2a916723a7c00483e307ca0f9c7608e9d1d1655b475380c327ca54ec15e82bb1d8e397c2f4801f064e3a5c17783411d310bbe16683e307ca0f846628cc7073a0e7c59440c387ce0f8cab68ea71d3a3a7c00482c505de088472f803101320d840e380c3107220fc09388dd12ba0cbc7418e971d323b1c1a0865b328a47f471685631d96545c758436185de3a64a518871065e0c0e1288c7a85df0bbca518e991cea393c43881930012393c0278e9d1d3e0f8c1f083030d4a0d8476342ef81ba2b4a154cb3907c6085410d83e105522d447608e9d1d8e0bbc17381ed1fd50bbe74e8e751d320f8c1f283e12cea393c0c98b7f30ae0fac5ae8ccf00120bbc74e83e3042a086c16387c503e22d1a5aec3e307ce2d941cd8b7c96a32ce4197800907c60f9474e8e9706ee3a641a08d3a85530a6c59c867716a2088447d833b065e3a7476582a91d2d2d5e0f68bef15f72bec73a4b51967239d474e8b511d2e551472683311d624dd47654b519d3a3a7c2fd812d1e163af259cc33506523a7c19b8b38961713d45444a8b83260d041bb8b8893071e6454548bd825a054a343c65d0d0d22660159140902f188c5ec47958a4a560a3c9c0f1132601223b8c759051e56c235bc46303e9195e4fd848a8c2b3dcc08590c083233b3c5ef409b89ea100437a802b025a093c4968a83244a5eac5858191032a23443fa812701365a84b5581a9130503ae2fc86f500562c2c91297ab0f2a1e4c46888db11a6214c07543858bf63c2a178c03309ea2c2a075c92d150608a409396ab03525a8437a812d049e13d40198401113203ac1c2865d10de026c4c186150ee1026e025809b102d03ae39d83dd02ea04b41278033080222e445e88b7114e25f410689452c565c5407586150d9e195c17886b6969b430c0858f74968b04bc8c74b418dea4caa599d05b2052430415490c2964f564c2e749839cfa260cb8a4b15845a562a589c5f914fd29f60dd8a7c961735acb434b05a92e2b4257dc1cf1d392bb62fb914295d3437c56dc6f520c101ee028807a92a72f8c6108c1e90fb4adc5018e5124990aa63cc85f90cba565c4a9887d024e1bd41544a8d88062a324f7c4710cb627ba56cc1b7081d0a36027828d2d792b5e01596ca959f2db45c08bb317822d2c50d8b9c958b4d6c6504abb99362d6cbf08c5519452ade78d91c118ed0bde35682f695473cac834906b20ee6554b464aa18ac2157499c92271415142e028850a953717bc4d18d4b0f792a561288bec94ff04b437a95e494d3064c0a9438984420e22517c01525f928ae3a39824896f179425b4a15817e3132338c671275122a640588a893d7203c90940ab85ce02aa2f9c03b27ed0de62ab89ea837706ec63940ad804202b2057c219015d0d161bc834482f308e40bc440b8be6102a43fc9bf10fd28168df8ebe938b00d484a49b195464aba4d6c54d2879031e11e80c693234b2494744b78bbe12da480c5f51fe919ae35e866a91df18844d6415582aa2d0242cd31d2de91ae63038c328d070084056920920261a9a2b7cee12bf1147e0dc93d327a21134b27856f1c0a1f8c62f81bd1bfa1ae43fc82f9094612c43418b1f1bde124411c84250a3e2ef235cc1b9137a54249e8844d0fc606f48eb868384264f2c4fd462f81ba4da217cc44d0b710b7e37580bf0dd10afeb278ca083b30be40ec95350cd21a84767880b0f521fc447782df0aae509494e872514a226bca5682bf27ca280c681946b2c8218ec15182fd9f164f0217cc1d9134a0b7a168c6971c510a8e613928484573c6450541e7845208ac1168aba83b3202c16f82fd0c5e4f54109822726721a84a12866903b21fa459987bb073202b414d867705f24adc43d8a0b10b2517c168888b1192079c1518daa83b3202c16f82fd0c5e1eec0ec8682864b19a4a5682bf14060c920ecd33910160b7c17e862f2a6a1fc43dd83bb0d4219a415e8efb256e2814905850509ee0762317c6a10cd21f843f1878313460af495b960f0a86482c00980190aae10e4317826f312507663f489af03b2609496193c08d070eec2a1cefb256e583c192c01331dd0bf64059535064a440417e85430fc648822a1c80b0d422f42192d53527ca0bf63c18ae732250b7ecbd8f8c83b30bf414c41358f060eec40987ba815b04d40568928826b04d416d860b2c0a076405695350cd20b7c7bf8ecf26050b7e9b280c5016216e426790ba83b304d402482db0c1658144c88fbf026a0764a5683251df5076609a899105b6182cb02808501063efc0ed81d9099e19a49e797372832) (ReplayFast.packedGroup 6 0xa1c1a8809b29965354a729339075e1fcc5f7825b011a2dbc6dd8ccd042a303c0d480f50f7207fa12dd06f04432fbc0108ccd045e08540d4822116ea2de42cb935e84432fbc78e8c0f0b7603d43dc421596d233141b28ce083670084bb240f597de12d425c8ccb165a217c66d409b843e0ca4171807b264a0a4c1a880c102320a4c1438103199e02367fd8f2b20f25cc4834407b86520cdc1718003007e26dc060811901ea087c10c8e1500f6026c14c919300e60854046906f1f423cac83c902120ee41a401581b2842b051c99c9850813701ec171803f136e046407a8103013501ee194833705c60e64001803f136e0304079811901ee03d4078821f0426040c19f817d244609cc4da9305050e1f6421f807b24ca088c1108a611e55000e19a80d7007e26dc060833b027203d4078821926fe000c59990828007084c06083f7007e26dc0af80f5043204e4207971300062fbc3aa81490232038401080b520ce3cb474d82150352075c42e926d105223140c68b7526fa2daa10ac21301820fdc01f89b702be03d410c8139081e5c4c10f802119be2da466991cd06ba4c9414983511989030607b80c1326e040c07a8119058a00fc4db80c1042a026c10f8213062e488c19a8287020603d408c82c5007e26dc0608215013608ac18b833f066e0e6403d822304423cf430b8f30844742fc30b90a08443040c11090df1f66429c830802b2d420144bbf42218042185c854906b21563e9c36981930eb22f6a03dc22b00f61954111824f0ba24164830905b04423ca2111c28d04463cfc79a8f311e823ca49c78edb08063c1a111c25b2182428483790c31f564e3c111428da1ba437c5748fb3214e41849c796a1080621b212dc25b271e17d4870425b844242a48358fa70da6064c4514221844241e48708fb50447064c3ac93ba84431b4c76a96cb129200ac0938fb7000e3e7a03dd61d025201ea04dc009066e0e6411581290426086476882fb1706557c1438613066a0ca403dc07b1e7e3cf479a8f311e823ca4792938f0cba100c76d824f1e0d01ee03d90bf21824284837905b218640dc814938f0cba100c783877080f71f441108e150136088c03d8fa51f6a5b247d34223a1c242acb64909e80f700ac03d84f5044629c4829407ba0d242443ac807a844713d40758a7120f1026e86f8fb3205e418404d909a8443117c11090b31f66429c81780a10056093440d422184421b4c8e5949320f243847da90a909e6496a110c22304424084835849f20d9088e8708fb5215217d456b4221a71e3b544518949032620647d484111f4d085616280c1045600fc4db80f3023203dc07a80f104260084081821507ee08848418f2d20ce473411196fe84570a4c9924223a1164734833828f007e2a6418b89b5244e24343a5843f08be41fc8e3907c8443084c16280c107ee03d401f89b7042a03cc06a87ee84373cfc86e90e1219628cc7da42158432465418b82fa81830b1407a80f104320854060833726fe308c01f80c102320cdc4db817d042a0cec10d8ffd1e5a3e8c82a819306822e3210dc213007e0b14060833707ee26dc0be80f504320854078937f071e0cec08c821b1e7e418c8058fb5151640c210dc0f701aa1ac401096ff058a0b245f8809d25c20e84814849327922ac4c0f41bb9e5641bc83c90531ff641ec835906d2002093c37a861b0bf227ba060c2c5007e26dc0be82150232040c06085f10c2209543028073037601e45508163084d06ee79590771ff60a3483440c1858a00fc08c802104b60a6432482c5007e086c10a89b701ee03d407885e32c3a088406081bb25c60ebc22d85a6844300fc4db811901ee087c10c80211236058c0a391db096a21544948f7f2f6242ea060c0f5058a178cb0e8119007e096c14c861f043608544db80f701e2087c10c82210446116c11580c10dda147426b8de8845704ecc4884bf176a157442a42238bc6087c952822b15424ce4c9a8f7f214508860b181470972116c952822b2996539499c8acf236e215210dc11901ee084c10d4215858a046407b8213042a086e42197d1053249e210ac213007e0cc419483f7136e05f40a2821508be184448d87bf099a147434e8a80842b03d4078821f042603cc01f83311fb20ca44db8145203604a45e585131a3e0b1415d8d81053a408c81290311f2e0e842fd814083db1d647db41e79c5e59620abcd47171e2f12061c403247900360f3912f1751002674c800903da39d2004c0c3001a3b04a518e4f02ae3b2c00483e526620cbc75b8e970eb606641a08b9683db030c0068ec12946393c0ab8ecb0012064ca5b825103da08543ad8eb723b654dc75884cd080d08560068ec1296e0f941f094a304a2393c0c9800907c62e5c5d783411d3a0ca474b41ed87ca0f84667800904ba0f8c11183e701265a147458b7f053e36da0abc00d1d82030c00483e307ca0f8402394a3066256047278e971d6e066472c834117162e2412883371b220e6c74e400d82ae3a5c19881571d2e0cbc73a95451d62002430c80c31d9617d43ac8d6909c225d442883291d3a56fc72f845f08c600320abc0c302ae50bc0ab822100120d0414580c307c6085410d83e507c23b2c3ac8c85066a54dc1288e9d29ba4b820abc0090682030c73a81ed02ae3b2c54482ef899a54da0f6ce7503da00220abc0c307ca)))) (q (q (ReplayFast.packedGroup 6 0x1fbca12928b060a15dc2e280472662581c27b82fc860b184432486210c46184c40584930f065dcc76f8e110fe21fbc94587910f7e0ca4182838b0187030c50582b68187333c06148398bf260ca3f8c80b0b9208443f887bf10374b9c5c847f19016172410886110fde1a4c89f929e8fdf1a94a5947ddaf1e480a126c80b2f1e3bf2061d07b20f2408483590530bf21bd4126865d01851f2e4ed80888f8b44b426d84f321991ee67db87591f6516b635e8c50801300242d6477180122a6a398c0092e5d0c0600483008e47002471d46ed80124bb208ec0090239190e004933c898b0024262462f801226c2315c009149917c60048b9a8ba30024957413d801204f22e0c00913b1031e00480c68b7f002463241e5801207922ddc009270516c600491e68b4f002498145a38012497a2c9c0091a19161600492a28aef00246314061801201822b5c0091539135e00489e48973002469644a9801232ca24fc0091955124e0048bd088d700245e7443f80122e8a213c0091705104e0048ae6827f002409f440f801226aa203c00915510fc60048b36879300243f84225801208921d9c44d0372119c234960903dd0ec600488090f022b9a181c85b096261220fdc009248a266439141f9836e204a0fbceb30c8505e662387dd07e238742cb8e1a80f339ac71f8ca9194a329c0fd807915be3e0c11c8303047e07dc64583b307626504499893502f2229c4b087312c921b6455b87cf0f96326c2df847302021c3c38a875918fe2ab464e816f02d207e41a543b1876606dc11f859303e205a464e41f7860639ac03c8adf04723e0c0fd8ca903ee02d41d897e10b810ec66528e6b1262257c9e2947109520f142c4856b19410dee0b49280860701e47c18adf03f6329c6528ca91cd638fc2d1921b27724dc49f7892f1262257c0bc8c8b07b61dd41d295050f461d44986417998da27fc4fe93ad076205e463b407983f6329c6528ca91cd638fc2d197e116b60dec90d919d126624bc42b897d07fa31dc35683c9075e11cc63f807911561cec8f8830307d70c2c387814906790f266548c8b0b0a1d44a88437b83f639ac1f58c8b06f631b41e48e2086f732a43ba8b5b046a5f846538ca50e620e8c55d984506f63274650808d14024f4406a84ff0aed0fae0fd83b31c4107ee6538ca91cd632441f597e1223e5cb490d81fb036e05ec004823d30b6035494398a529a628320fdcc911952322c0fd89bd19390fae6488ca71cd63e0c73d8b5a83ef329c6548e6b03ee32441cf93fd16b507de7358ca9081e486c65281f718ee4e2c63683c90c5e2b142c494151c422b7a0fbce6b1952103c90d83eb01aa07da1f5ce6b15be08e46528ca9080e0fac39883a314a653bc64d938d1941101e32893ad217e39ac2038ca90826322a203d3ad26f6101c209c40f243603747b4440f8b2e08bc9f7926f1d99101e6c486391b0d0fae3288c6d19f651c468083eb0d9204048eb8cf90b1246a21f5ccff19fa2bc4679884716d90f9ea94846a87cb06943768d8287c7140c9f143e199fa02ec61f4305b25a0c121dfc3ed11f62fba1c4c00914a1027604e838881f30a4407c438f84663b0a1c4cbef19c633c213dc62b04f50d8679f81931f690d768a88c90864b0e24024430384525c6a17fc36b30250bee40882de85771c9439585ee853f64dc14c40f180122b9c55282988137026c79f82fb0575026e04d869f19ea1a6c6f48021162e3cec0788c371e8a02ec2cb83ad1e1e378c7968461267250fa078cf3b00423cd49f08de311d616d42c486bd1e7237848eb844d272e317c6ef80ff2a46248a04dcf351bca026c0908b170932378c5da93391b46379c1b58f2a8137118c7978f3b05fe026c46e88d1146e0a7a04dc0f108c23ccc79d8de9013603540568c3733023c9204dc2e708c23ccc6f28f35162e51bc04d920b27f60c9479242ff81e20b9c79d8cf51bd23cb41d683a30f3630dc6c08f41036e181c61842fb81e237a479a8f3f05fe379433f82fb19ea378cbee80dd28de3cecb278f4485ff3cfc36686e731f63cbc9198413290e2354992927d12ae0b14ac28f2485f7126433f8b1701ae33d215dc6772a6e11b2123d48701eb181448a40f19e6a03c461b942501aa0aea078cf35016a0bec9e48b17048e03d40784247a7aa091c6d193c9162e03d46f2880505fe0efc1e890171b010bfe67a83a71e5a4e7c1dd80e728f6347a17dc009038e02d46f182bb0042035ca1d978d303a33d49c885b11bc246d412181ab2872368a15dcde3162e23ac24c8de50d362024909429f866a3c5a146c3312ed5096e446825a851712344a9425b84b6622414782892011096e7908f3d05166222110c2cd23f908566e283d683ff52e450182fe8367528c09040f5901e1a6c07a978f0dd103d640789d11df903c66e8809b892e3792046c2f9089a571203dce49268a54c2001c09b018200fc4db8003065201ec10c821f028e0b8c10980f50119026e06a800305c600fc4db8219043e0ca40a3807b0182026c85e833701e2117c0d992e725f2333c83741b384260f5c9c28b2d01eb476c2e3409b8432087c0a38399023203c410980b529965354a729339075e1fcc3ec87d708be4be42c18b2d011a0884894408d81ee06ca03dc03f136e000c10c821f0652051c17183990182046407b8213020602d403d93250526) (q (ReplayFast.packedGroup 6 0x4cc457f44b99f9e3eb47da95ef1f51078699881e109723eda0f0c1e1043a136428184db0c8a191c27b8fcf259a41ec0c98bb889b7117c5a644d9852e4cc425c84db09b23c5a26dc2971e81136605f829709b2117c323891b09ee3cfc26687970bf23cdc79986f30bcd136614b80bf1e7e12e414b8f0f09b2476c79b44d9a6623c5c99884d9025e00bc0e8815b10a225d47a08797107112e628181e0843b087432380bf2a6e0a4c28184b91f96147426d832906a6008457e98ea89b720441fc832913761ba225cc021017e54dc2818abf16450a369669676843b191c05f864509ee0a34c7d91e9157e004c00a87d309720874234866b0ab912e632380bf0c8a203c234855902f2114c25e85ee843b18bc2e884b91df2149c10e428d8c8e13dc8f480150c8a27a44c495470dfe149c404828d0ee1136626c84db1f6d1f4e9f085608fa3291c39045ad817e27ac2d684f70ac116b605f9331052e191c32287d30fa2484c404881113d622447e5802108d216b422785ef0e1a28ac128832911f607d45f78b2d02864a5457747d3817e27ac28185608fa302fc4488fcb0c8e19143e8920b25b61c3418e825128f51f4605f846904a2280a3d3cb6d19fe3324b918cfa879b0a5c1e6464d9c4a55921eac0352d665b7c49c84071f7600921e6c6012a3e2aba099d07520d241e482990711f42419c2fd81331e150d6e3268b0706b60da4580420793961572100c5fd30f9062e24c82390ffe01d42a6836d1aee4f3499187d3040e08040c542758f4e44a20fccdbd15a107ce8f198fe82cb07cc024816507aa5094c3c807283e705940f983cd284a09d43d487b5067607d4b6380ab0e4a1cb40fc833108c25c2c3e887af0f521ed434d8463295a12349ed801b254e211c9528d0731aa3552246c55b1aaa41d4246906d1b1a41c23e8c6070fa120a606589c08fa31a4c96889cc81d71f4407547d58fa2324a04ac7d101291ec63e8930c868b1f441a247ab8fa239f23bfc7d12a211dae3e888408dcb1f44a3046b78fa221a2106c7d1041919d63e888288a871f44433442d8fa21f521e9c7d112890f063e88940851b1ec43d583c884eb059439683c104ea1b941e98a1484eb0f4ca08854304ea598c4a783d507a65044be083c128b654a40b2872b2d8e27343bf8675015203644e0427582ca1adc1e683d5199e0a34a12876b085a150c1e9872b0e4a0cec19891810196253497f8275025261e48868fc3223244e489a91831e1509d6198833b038e272413a85ef297e3e84834907520a64f6c7fb8a84929b5a142468fa120d241d42788cd8851b0a340b246b7885a0f4ca088165079a1adc1e98165066250441ea816503e60f34a12976b129a341c1aa833b2d8d2536a168c228d6f0cec19896c731aa41bc1aa8d54885b150c0b2872b1235088e8378fab04463cd4850842d2ba655c22a1d97f02c9130e392872b137d0f061e9978282cb6304c9e816507820f4c35b43c187a605944a698910a860f040f994250f22071c0fa918125ca0cf4aa1869b231a271c7d590c32126130c85c43c1a8260f04a5681f4929b64f43058165129a0f4c0ed96c70d2627320b2d93d07a65ddc2a1899927ca05944a689b112a626c48c489aa9363123c244846123a126ae021815f282e339c4d1c05b053105960b28999865e5daa0b2c1f30a862664a1293e502d20f4c0b296072a120cbc01e9093218642f4917834709de33624ccc94d10122574bc795de92bb02fc55f400f8c16003a2a1c3d3327a5ddc1ea80ab23a207d4c1e91f7065e5dac2a1440b8da600b420549538d361884c89494d87aa25340b4804913aa01ca4a6c94d07a607d24a8c69b2a11026e65e809a929f032ca0b494da5b264f20f9c0d503e5156e8029459318507ce1e9823d23a207cc2ad96a29297048409180f7099d249e07c98a292431afc902862700bd23ae2af948c91b31e0449048ab9156380461e85991bc522aea2293431bd1228e27c958290e30ea476941e583ca0f5a3cac4f90f2921b69588fd690bf214c41b80018002279a280c50130212176128889c908f181c3d7869309ae17ba1bcc3790fb21f5c181483f8bee10623f8c5fd2d0e4a4c46985d512951676493859c8fbb59ac5c881f48f8b0a1c96c90c089270a1c249457b90c25e9c23f449f846e637a088c231017606a41d081110326075a249c0d729890bf6060812485df0fa45f983a71835093633f83a930e904d6011872d2a6d030e89687c51f5a13647db402385de008a048cccf1e3e2bf2011c80b0b8a09343ee87f10fde18449e4942525163d9c01196f90be64b54af580ed1cd211747f09187278253046678afd24c61ac2011d3c910164a2ca1286110fde093494f8287008e1fc43c880231c32118c22f809113460a643168a0b20f241ac83b906f271e0bf2011c80b0b92083c09a87ef253e09343f8861125161e4424987bf0f6e3f74194877f0046184c14c862d0185124e405928b0b8a3d9c3f8845d2a6e13dc3c742fd9db625344a785d7245230e2011c2c100463f52126c24d0c22202c3248edf0c420bf41c5cb8511cd0bf630886490c42188c40584930f023b7c3f887ef2792509494582fd0d2e118c48d845f1f9a132c182ca0b15010bf630886490c42184c40584930f021e0cbb987f10fde4a2c3c882fd08ba4adc2bd801f093e030a17ec80b0fe2) (ReplayFast.packedGroup 6 0x11de3108471995a024c9b34411882211c42b988e0823b54a408e42dfa53e245216ac287253e017a15cd3392a1106fe04e81bf1cca17bc15c93f4848f1a7c10e41eb83d6091c3a042c7846e08c45b541ebae82298401ac24709b600d40f594e7058e1a143ee42cd89ea426a0f5c247006a136c2e894e704a620a201ac2c708ee091c16f85d109b619944f1833f0042071c33b93e50cd60b3486f908f0eba13cc05a81eb0f7200d484782871e820ca40c9802b05aa4194445812d1192054c424884b024e22bc187836f053a645c55a44f3858e11dc166908f048e0b7c2e884db0cca278c9f298a7067e0a1c01081c726b2094c12a868506521ee471a9065005e4b540968f410326054c424884b024e20bc7169573219a116485542cd8ba2091c26d84770cca278c9f282c705be0cfc01081c70eb2422c166935904a6095434283290f72418471a802f025a5a8496a88a11e7a214453442cd848e0b1c16f8759211611dc26d833f038e07ac3dc90d709e600d479e832900562d04830403589b61744123917f00690b1e23b824705be174426d866513c60b3433582c726b2094c8bf8828873743843ac90dc859b4f94a9493590d820b343ac90e085bf1994ba0816505be0a0c1cd8d7a85bf174426d802104a61a143468329244e09c49f0855f01120b7a346c5d109b607d49f080cf04a6032c98240cf9efe033a342c4db02d20cbc19a92270aba40d2332c4db048e1994c5e977a8ccb06dc26d85d107725dec73c866504e62a1a335d02f0eb240ca23bc47709b5191e24a815688ef0cec23b4035806a20a223bc477048e539c3a5874714810e6e1d4839b06d6367a2d7d08520aa16bc84344778ba20cc4129833706aa4be406584768c8b1c9c39789a68ba35d0488f4247812601242e882468bcf024c2f3462fab2a2d8c1b58c988bcf18147ca45d18c0617440b4951c8ba328842d6c093253d09c613881808ad753241dc93a684bf0db439d946d02ea097c45245358c721b3414386510a6a15ac14386cd0ca219dc31c87fd00ea30545d3823712d654fc3e788c71a3625f429d87630e1e2a422b5c1030d9a15ac03a85ad050e194431c90be8b5b4ce4382456b850e14e636686510a7114fe3f38f708a7318e429ac0491e79149e85f828f1e69136604e8ee6895b233421644878f322c9c342443581264c920f0c4e31f4a139c84b405580aa12420c1c2550126060c37341cb812600844d186de8307121c0e594d71efe14ec04980210d223b3c0c184b3148210d431686de8307008451780930a6a060c36f99370c5a1af458481e1008647ca243d27703963dfc28b853b0126008412984872d661d14a7387c2890f2a8c505881107f20a7e19a8337090d072ea6b8f7f0a76024c0108611008e0874348845d1d9e28bc14f85e522f6072c3e196b30a62112c27e848795220b7e42a8bbe8397024c01081ca853f29042598486843b024c37341cb8be60a7a05fd9370dbd024e05f80930c8a072c10e9487008e54dc27f994f1efe3f2c243421d843a024c0e580bf290e54dc2848abf04a20cd477f851d1a0108760e58021007907ee247821f0a6d072e10e81fb095a535c29f8093101e1a3410886470c8a02fc4f581cb05be17bc4c88a3b08d912b610e8093329e3dfc0fd94872946011c14988552dea12b225cc33707f112b6049994f1efe191405f8fcb095a121ebb38bdf08a2121a256c093329e3dfc3238645004212cc2f781cb102212b45059242895b1f4456041fb843a191c3228093017e0084a4394a3008e54dc149845f329e21544488fcb03f63dfc5178487148613f425989a923ca46cc28e8bc0890f5d9c29a821f1c19087604980bf052641cc10e83371f96399c19883531415087604994a310aa02fc86990d5219e25743cb8bc083c3085c108821f1c1a15aa049c093290d0286243855e8127024c35e93310c8e0084050891b0082117ccaf84f71c1a086498382510ba2110a050c5ad012708740f09331052e191c25c8ceb123613dc79d82930c8e008422f891b099a3ec48589007218e436c83a802b080a196c125812f0de617e40c98db102b2024c0508849205a240c54682d923ca12b485286c30a2e23ba25cc29703c24a5405f8647004254dc8ed82930a0641d425c880f267217240e58e6115f912e67e5929520ea12e42af802129e614e457e8211299912e6010854915fa2044733832913760b7a10ec0bf21b2078632380bf0bce087414981e1101e4ce42e481cb042241e44358a0a83c302fc26c81e10972149c323891b09ee179c10e845f0e1e2afc31781c70cd6064c83c466b89e6001442490cb216a240c49f462f88be02fc448857d0811179e3238527123613dc22f80bf112215f40f0870f157e27ac20486470a4e246c27b80412662117c7068219260e17461949180843b07843cb86470a4e246c05f80b509721c3c55f821d0a7618c47038ddd0ba238043ff936f2f45174629d933927c2155c6d78c43178237cc0e993c68a4f078425c84f3017e1c3c55f84d9043a18543cb852709ee37a2293c1e1017e087426c861509721b34293812f0de617e43cb84f30056263c59e95f7017625d47b1885103260562293c4d9043a3dac08590b889b75d0450544b989b2087499884b909ee63ec57f44b9817e07843878abf2662191c32284db08be12e226dc4d9043a))) (q (ReplayFast.packedGroup 6 0x42ea160d06f052e42fc148900320b61a3485e834102920cdc128908303a60e440b2872d2ec62fbc6048e7905810e4619b908304a20a44801906f20b60d041c88e7906a21a14b63809c872341bc1c88d6f182653945cc836b23210e4619b908304a2183c85e906f0f3a430434e839117de0ea41d18c07180a0fdc733820f18610e4685e833721061e748608251307a07aca7280ab295a16fc6678391068e0ea469c469d981207acab0468d8292430c8d88a88898700e48ed83e3223a42e485e90c30de647fc4b6897512062144a988e37215a117c7b444138f6a05943d787a90d421a4c23781ff09861c942f7838911ce4c4c209821908ba118495d971320fa41fc7b2908b1ffa48fcbc244c38f6a1ebc1fd82130986123a21fc43f07111a267759447107d1a161fc83f70ccb1f6492b4655a8123202327c5ff016104f64c98119027916a601c930a8acf1cd43b787110fea0f044bd444989fa54da141d06703a641d20a0c277274102f685d8fab1442050405e90c302ca65fc19b833120de53940559083032e2b64141434380923cd20a0d0c1099a3eac0e383430a2a424c2fd8141025a111e198905a8687430451090bd21763eac0b281c70686035422390830f3a41bc0cb8bc0888f42ec26683d51e6a0654002885112ea0cdc86180c10f2e3ddc85f4343a182288485d967103ea11a47b483b9256e40a41658d16817b1c3c28a841d217a42ec2668fab02ca071c231845d03ea3da4856802f013241bc0f5875b032e1a9c002883d137a1954424884d10962144a4688dd107622bc4ba8329050e111c22480bd0b9e416c1b983710ace0d0c2d445e38bc617740584649882602c22d6c8010ff6390a2bfc4ed19121e6c8d2457386520efa298cfab20de42fc79a90c3146642e2177c00302490b0e00d92c485830bbc6ba413797f633ba058c64f01261922011c0c10c0604dc011809326923acc7ca82c10c9e269c30f95b91d261efc02382eb01623f544e99847058502c6234963d0abe02c44cf42c180461a7c09bc5ad00471944128804701265fbc30186490c4603042b98e110c42187ca51813713ba008c160933108d2112c501853111f633dcb308af08583008c04997ef0c06192431180c11c22188409b89dd21d247a4c1e82c1057a0efa160d1e9307a11a4a3595ad077d008e04997ef0c06192431180c10ae63844310813713ba43a48f4983d0d4e008cbb19509249e2fbca10922f21764f94998906f2c823e2a09bd1e9003e058c19e8145063604dc12882c10afe1a9c28780230abd15fe0b1983d077d15ce06081b289e72e7c31386bf2ee90c1e3c583d68587435484390731306434a158c45f0c064d242b941bb8a3a3d32060c46303761efc15894a30586117c28e80c1060e024c9a4964c860f06ec16194a30562118c3df851d0cca030623183071f0a3d34a1d978d048a0894bee80c11a010c1e0498ca883770ac4a5182c309e663ec266846308be0cd41718329253e08ac04986650376402c83190791f6a04b479f802b06c21a220ddc329294613340dd879731da3cec82f90070afe3ec20ddd29f01260ca4a5183070375199622f861d8c065fbc9cc86488377180c7c293390c9238443108f190d3a06ea183d29f01260ca4a518603078e04d4973947706a6192431084892a1249040dd42b1a94613ccc7d84cd08c60ac419a8329060d15fe0158341032604b43424307a17a3cd47d590c120de416c3cb8193059300ac58942b18562024c1498041294663ec23186032fde3b7c3248e110592058c01e89b701925e344f642c984a20c1c46f961d05910c1e12882c923860c1c8f242c98f7e3cd47d5851d2182420c814906f03260b245bc42b18082528c16184630c064a7c93e94b301ba0b8c7ca86512692399c44882b1152a420a161c4630c060a1c2bf929f24fa0b8ca598f9501ba0a1ca51846300820b0c32893491cce224415889ce85870b0c884457f850e19442bf84630c06193c30e897f08be4d242b98f9501ae0374a5994a3008249f41718e9311223d741588f9d139e0b0a2bfc287253d15ce743848889e7118c87084f31f6e15cc01598fb099a15fc337866505c60ca494f9065050e04b483d900d03261a261a0868582b21054424466b882a20b2332c57f008215cc27994a31f6e430c231860308be1efc2e886652702388483d908f03260552332c7bf067a19243108b2521b63fbc7a645d184a219422bfc57309e63edcc7d84cd0d9a024c94f82c505c6436c7f7907b211e1a240c981d314ad15cea518f4089e7117cc7d94a302d213fc99884630ae615fc19a803d065e45c4a1d80d709e515fe19a803d0f7e50ec49480d70afd15ce1628335007a0cbc847943b09e7388499f4415a3da049c74a949c855b44c4716427781260124039841501b61afc20a967b055a024c27988110fb209dc8394415855a024c02484f310220084b308b1120e50ab604984f31022203c3ec86bf00420ab49a484150ae6107ca6b4573809201cc2b98019137115ce02487c314f61c8413bd2c304ee26d220ac4f301260ab49a4880f0fb21afcb3d804130750ab6049804900e613cc40787d900be188c2b9887500ca174415684150e0611b22e8c09309e61f64407804900be188c472857397423dfa279c70324910c1e8c0830689b707d45558fa11ec6419c0e78af317dd) (q (ReplayFast.packedGroup 6 0x1fe1e6865080ab016c02a404d809642ec02690bf017a01fc837875f16c201348378527071a096a03fc0bd00fe3eac02590bb032a0d0a05ec0bd2a6e04a205ec04b2176049c79a807f1f56065407a90c3217a02f45a581d30aa5049e07a90c300fe3eac1988290809b0134a518f34809b01fc7d5813b20de01a4093804c827701fc7d5804b217641bc0cb80f5218604a4a5180731e6a00ac198905b025a04eca4d90a102a60564424884b120620bcae38ee92172124c27e809a82a701fc7d5804b039242ea09dc0f521860cc482d807f0096528c79a8fab217641bc0cb82770e063f2c40b900306a62d62094c0f52186111c8379093009601fc7d591bb2175049e36080f581ea04ec84940f580fe3eac0948f35005603d4801804b217641bc0cb8611024e420c194905b009a553c8e28073217e0cfc16b84f2824f01fc7d5804b217641bc0cb875b024d04ee03f8fab02523cd4015804b217641bc0cb875b09da17f4b4c8a8314c6373453888db20b6002c41b832900fa420c3cc81cf0f8a3da2094c6c301eb01fc7d5804b217641bc0cb875b09da03d479a94a3217e2a2482d83292106049e2bf90bc81eb01fc7d5804b217641bc0cb875b09da00ac02782891e0a416c194908301ea22cc4ba83730b9e0eac44c40f580fe3eac015804b217641bc0cb957c80ff012c85d83111e6a03d485f906f0a4e066419d90c30eb6001c86085f9066a0cbc841905b0f321bd4480897512de25c441a881d12ae01fc32081030ba600f41108f6881eb0cec07a83350182049c19d90c3000e43048418799009642ec1888f3520de0664c5d983d249e2d4a093d53701eb001c860833b218617e41888f35009642ec8498f092d32235c4a3906f0eb6546c346400781ea528c02590bb01ea41bc79a87030cde400c19d90c30d1a0a240cc875b06820dc445688b3024e20d40038ee481eb0cec025832f2176430c85f8757066a182c07a803d05ce02b434183471b1103d619d90c3065e416c37a804b217642fc3ab8f6901ea424c784873c81eb0cec025832f20b642ec86190bf0eae17d419a860b2a6e112c266983d249e42e451885171831012e10080f51f56012c14383911e6a424cc6a8685217e0a4c801906f0326534207ad0bd01ea073427d9537212611dc277869c81eb012c04990bd0cde0cec86190032662424c0258631050e0e4479a84ef0c25012e0e680f5099a012c094813b02a64cc48d84153839a03d4266804b025204ec27090c2827711c40fb93db07621942094c1cd01ea13340258015027654acc6a404b81ea13340e681290a4a131c82d84e71f5642fc1c88f3523b641bc22c8527009504a627390bf07223cd40a98129051e41ba0a9cfab01ea430c10090408253139c1c88f35217e42847d5802b039a41bc11181931c26145c41988a3243204a40a9833709bd139e19d80f5218607348ed84e1a12613bc85e40f58722080434280f5217d137e84181d3217908068ed81cd8722073426682012186140c3078685217e24541c88f35039a080486185071f5641bc0c984cd0a061a1485f9093050e0a4c26f4201a1721c3c0e684cd07223cd427090930d0a00b485f84e71f561bcc38783350402420a270d0b90de6073426683911e6a14147d590bd005604bc8378193168a05642b28851215a25d422e8b3d2181137ea689002839b073486184df1f560e44a9b90b92126137434290bf20de3cd401686f306de4284b43986111a2236c093883714e638b43464201a186424c2fe90bd228a57b410044df839a137ca9b84e689bf073486190b909c20e4485f95370d09073685c81cd0676137c7d541cd839a42e41c88f3520de149c144833b0986400c7d5909303260cc4143860f25d20cec7d5906f20b61be49448337067e399c52a41cd839a0cec7d5447787221a1485f41cda17204bc1c88f35005641bc0c98159109620bc0e690bf1d1e14c20e6c39108ee073479a44c388e2439c09a856087230e4483783111f56528c26190be8d870e34801439186223eac1c8829100910e461c886c18662430a1c8d09306223eaca5190bf006613d444683908623528c19d90c3217e0e34801906f06221a32309c6130d3b0cec8614613a17e41bc302802d2d0e23448f6861306821a32309d0bf293a184c058468d865e416a342d0931e6a18c4016906f0a4e0e422a9c3372105012e025834120050e4684985531f5641bc2df90c30662416c0968e8f1e6a01241c68391200516fe3ac87f08aa7424c2fb841911ae251c197833b20b6430c37a91ff20dd137e26f8531aa6e424a273d4a32186424c85c84df025e3cd4538906e86df1814187c62101610736ab990a0809b0e448018293009a42fc79a81930056416c09681492a6e13340ac884b105e384c85081cd2176140c22c8530839b0e44801802b20b604b40c984cd02b2212c4178e13214224643af85530a2e51520e4c4e72179013685f8f3520b604b40a4909331aa3a3a025d05b025a424c74781931506430c19b908309e200ac755804b02a6486446b968c8097064c015812d039a07240e7804b105a20cc09388b1061e0dc49b6836e809701f403f804b009a1daa1c8d05b025a0a1c1a083911e6a00ac0c9804f082a5f321c8c29704ba0a4414c42c18d6e224c17a4291a0b60a448018297217e41bc0a490bd0d1a0b04c6a84e72a3e) (ReplayFast.packedGroup 6 0x4452048ca2b063a0ca4048809d2229104635e80211da63d74208829506520ea484744118042091c34f83291dda3b4c7ae8f9d06d2529a146c4f7081a02d41f8804700421b9c491990708ba250cb26828c881f4ce4adc929f05f61fa494f94cd03060844b1e90d4881b0fc4bd28f7487e303047ba8093253e528cadc80211e82042c55e8b0715be0d9c83d4319a9ea3c4c839407780ee04b41a0866a81bf04b41a08414814b44247a1910720724444208910480f701ec21a803f00421b9c9ef89230dd602ac4078809295a0c6406f80a526a60e5422a809d277d0c6621a86e701564b64143917f026600fc010803d0d9a032c4e081eb1f4241a483b803321de48e430b8ffb2abe41aa0afd09b1f4a427c7ff8a8920ad04ce21a97a480f710d4bd286bf2ef21af43f18435004200f41f8807b280a0594a6181330dce013430589a7067a4f8438583193122144c0af91b920ce41ec81090750f362f1a099c07b07e2501435f97790fc61fa401f8021007a183c38d8331134e191437f840d03d604ca206d4c308c256ec06589c1091901ee1f886bb0fb610d401f8021007a037c054840d0c1e269c4e883f90dde1bfc0df908521023e8c845907d00f64222206c3f100425ddc3f186bf2ef200fc05283950fb610d401e86cd07f202747d1908b211e41f4a0390670eb200cc8fd8c4e87e31afcbbc86bb0fc61f6c3f48435007e0084b6f840d25b21a6c194840f01da4d4c932821107e21b7a207c329004200f419b9891038e208c0f58fa119aa41a2206c4350dcd0b7e30282de83171ebc21f40a78c72062a01ac2c50069004e00980a6880720142d643e58a06130a17fc23305fd0de62ab8378879b16ec2f743b18092508a1d3c39924290e46690851480131a4c004435988060d621b9c4e915250d1e16586c686871b443d84087862a021a19cc05b261d078e2ed8f7a82bf2bf43238a46806f0cd401b8af3068500de0248251292a0cec0248255007a00dc1a3805b1f7e0dcc19d8049052e0954ab5919b10160ce201bd56b0092399c049815f068e00dc143825104aa00f41978e350d361b345058ae1201d057ea4a81690ac2057c024801902ca0d1c120840f03c609449f0825506e71a9c3338466868f14142114343ad66249ca5543398fb2158427d98af29290c9e18a835086230b941fb4303a6b23d8a0dec44d28ea5e0435e8ddf037a176c310820483af54242268ddf01b6176c20e846508ce1a8c0de87e327a215f40769452837b11348eb98d904322d5206dc44d037a5e044df917b18a2107c3c2846508ce036cc6540d381a6075c22682f9011a377c3f186c50962245c2c141d7804216cc2678f850b2e26cc6ca40d38f021cb45b885b3064e031417c97b1099e23643658e770b6e16d4188976513660dac6ca9259074e231c46588571226218c06987d903ae0c0c4278fc9081a128c52541d78f02157cb878ea50b0256f41f28b35016a117cb9581d681a70314bac83c926e61a4c0699072864f1e04a8494752f0231449b989be8623031417c8e16840728a49f78203144624c217ec3cf30790b4e17e812085235f0c19e4277874e02ec16942238ee612b2110c3a926ed029e00f80a71ca508069e1907283ef17dc34441cd84a600e403941c9b196581498a41c18cd25e4c15e419baa1201320a0c14100bd04e648384ce82533804b068dae823737cc6f68dd308f62c6207ac019002224e4a6796df080d033e40087fd19d902f64cf802513f610c447984908147580c313848e80971b9ca844007817a033ca8f80a30336001c373804b2116419c8478759298102f6a9b80cf2a3e141407a8119299e046c05e804881eb04e405180cf2a6e04a427b85052a3e066c003935d0fae03d401091cd2d1e1604ad688fb05d633f209cc00708d104a6a9b80cf09ee1414a8f80a3000e133c07acfa322c23e1c19c915f22ae456c3cb85f91211033e026838d0146066c003803b0dce62dc02c933912521714b5987d913a65bfc83340a3aa6e033c05181290382107401d845f137e3f8407a850f097612cc4fd91dc81eb117c7f087e9007613fca0480f5027218944e241c1819e117c7f0803b014654dc27b8129083a502402480890323046c064813c8253033c01d845f1fc216e404440f597be032432640a3ab96033c306845f007654dc7f081c12a3e0724a17800729461b9cc5b908931761c9c05189bf230221ea067c6110076001c07a846908a2113cae5951f0322072406740f58076001ca5186110dce0e34a9b81290a0a11a40fa84db08a2113c22693b701ea4ce4c5b96fe81eb54dc27b80070f7e528c373838d0092528c0039537099a0a1cc5b80a322de45c480a91650eb203d2094c00729461b9c09441c99252065e2e385c50be6054e109993a8253528c8b58007316e380a003caf3000e54dc27b850508ba118c773412792525be2003d4a3000d01662679508800f049c22e86092a6e133401d800732f624a42e385c50d4e58145e198cb0be6445c044808f041e1f649fa8ef91f9a0164b3184cb064e16ba003c12708c61824a9b8129285e13fc8b58fbf02a6001c70b85f30a41054e22e8463298a5c042dc80830a661d247bf91588253421c094804c827752bc444412983ea0fb47e89088824f0084ca78703210e45fc01d85f32d66611a07ac6f30c3218f205ec0c90be1))))) (q (q (q (ReplayFast.packedGroup 6 0x60144e491b7028e4f247a844e78a0e275487344e38d5a1ff436d44e1861e3a0226fc857122625f4132c17b273a0144132442d8e760d9481e43b5876a4a5a0dec1bd0d6509963fd83d9321e5c840d087390bea562430b87111292207440c886f04ca2594357842c89b7614c5f74161881a613c2b293dc81ff03fc2d580fb02c1132e22e934d0cd23752161c4f70a4a0b0a264d08b1e5a41f483f8ed92d19130e5d384d3173912feb38939b272e59ac2d5855d0fb2132443d983483c7179413981e2896f339468093dd19f112b66128c4327ba30ea249cf9b1ab10c3e301830e8923125c92843b399362b7c24b8ca4871f3954051c27d00ba028a188cef307ad0ba676f848d262500ee01d91c883075d8c174838f0622015435e82fa80ab0c440c182e9071e0944305977d0d4e199c02a85b91e010c460988e6307860fe43ed821305d20e3c34a86a30d3e4af42e5848f04f2096c2484279ac0621d4a2a8279243d0ba61d982e902621a7c2f285db0b961944248825b0622084c47385112c05124632897e100f243421d9c2513196204438185db0bca0812174c5cb02621a7c1748130871f0e3c098838f0b961a7c174c2e903350e3e2e581830c9e013402c84cf1ada529a0c1c2510306124c408880d0fb2182c1d98491071d0ece0c18493101a204430586a70cce0eca248c337066a14521c7d8cb0c9e259cb02838f1c423d3c12181250432087c5c88426871f1a9c333838f007a119a1c7d5610921060e1288463024211742e58183071e060c2e584ad097d060e22e860b0b961c0c34d974110220814a9b8183096e4c4225fc60b319112b623181210d2219a42f18967065221b4203819a892721941fc4491b09a0e4a1fecbbf157a2d6c29a8bbc8767172c710838fa46e066a1bec04d152252d20f0c4e303c242621b8c853006622f41be837120bd0df61988853000a0dc427a90da86e313c4002434181260c0442e4269868209a48f58370855b2d246e38b3e813b0274003425fadea1572101c5990176077a00ec589003906f62cb82028347037417e417b84663c9cac54129b0ba3cf208ed1172d6602244e089fb00b6392a08ac09312c504466d683ab18810206700854d01022c8c2488d7f0486340483983651abe0ff42398e211a52362c14e902b023a528c59740819c0215340888daf06d6153c702817b010204a462181bd07650446700854d046a0444702849931fe029c49a893b195241cc8f088cd06ca357c249847312e6310c6c58d2907b606a40738543031a0452088ce010a9a068c12f96e1126224d493691e1055a5d048398c4308e656e46c581111a010ab67008a391abd097e24a82fb0d7a37720d1ce010a9a32a403a8103011e3ce2040c021164638042a687ff092a377435e81a31bf6595449d88cd010236bc17d8ca906da41ca0d1ce0100422c8c24a8ddd0d7a1ffc9c6844d265e34a42448219043e10941568daf05f632a41b680751f72097c0d18df31abe515c6f442ad9c0215341f4836b2c1a1a3c1d993f31be506f624881c71b5e380404088c3116a232c46088c712fa229c42b8e7b0a9a0dac26687ff037a357c1c7817503ba1784b93837d03cd06f64de833f02d22884680855f0a2e13346d78e011646153c24a8e051bba06f435e88971bf612b425f83b91b1606bc3bd936324aa34a4156920b088215d225fc18502d24604c7c848f1612275c2928317028d12b62af8185073246fc41898f9062a4acc58444919c021534a548dae876737a445584cd07662c8c7038e01178236bc04084cd0a9a231c4658913126e1244a218dfa892725e424943b39bd238047038bc1076624ec4668081092753946d743b3847a008470082350ffe151c26696e10b7a3e142c380d5076637ea248c7ff31fe5e8c7028ddd265e113410980ff01f6377c62f83b3084a0364b908025097e37ca203c5dd0bd2199c98943c7878e4a74c3c4387825e159453c859c82af2bf4b7f849702ad07162f9963c82ff2bccb3a817f21c2437cb3a8a91009a1b4c701417f80724ce40bf8e2107f2652495a80890abe1f64712970f202105fe99c838d007205fc121823f01125acc1ea819b066a3dd4a3f8fb7038a3bbc2038bee838b280cbe7805482ff0e34806824b2cea437c30c90e1271e4ce401c92650ac2157c3ed84cd0a2e5bd424881c51406124c85b817f0a52101432d8387219a419437c94f92a4107161c693390092157c28b8561099a49943ed900d20f643840e284ad1dde013402c995f0232264c09e813f20ca43341a082ac895b59d486f8cfd09531b4c026440783a2436a0e2d2650fb61f6499c803901125acc88b819b080e015471285790389124e1d784a889233c0c3e543198632329a174ce2100920ba221cc60b317e4d4a21bd39501390b0e21b84390bca0b0a246c6210c9d11ee30f864e88ef380c1b58daa88ab1ab4c3a444ba5a25d62223c0212de510fe30386b90d4d10d61b581750bc207741c794f71d465962211c365161d105639691968823177c7df420b95862b1c5598ab904162ad2207cca31aa20de4650440da7e25c0c9c942f5932a513417a42cda1be0b347d943f1a4924e82146c1690ab90246a9b809107e20084ca786e708ba593454894a68123103c2068611004213dc14687e30d7e269cbc789bb08224f8404882471d5a0c7419492c3139e) (q (ReplayFast.packedGroup 6 0x54dc99c80a523de13dc2ab80b30b921f6420f96050f1e382c5c88ee681675814c658bc3317e083c2e185c10e9e0e5c21b8ee6814b00eca9b93390b66107c304960531965df400a846308ba52342e385c5041e084c3ec80b310f62704a608a0b15c22a44266850909fa08547d081432216443c7bc8387220d00eea9b841f00761174231801501b64ce4a608251011e19441d9825b1f1a0b94c9b80a5162214d464a40a58e422c1c0528f4d0756458a01dc0db0c124ce400a846308ba3e2401d82e905ca3e3434a80ff04a227ca07fd27f0532096c50590670e422bd206dc60908ba0054a9b841f1f1a0b9407f9509246e036c124816b003610cc218917b0f0e18aa0b5c45d2a120b9491b8015049254dc10b84631f1a107c0b591dd188a089475d89cf211105ae304845d002a54dc20f8f8d05ca03fca849237042e03ec4fd830502d6277c316907502fa1b7c961416b86464ebc4e789c3221d03fea848657003605aa00ac01501fe582451040ff802a118c17e401588c61174304977d002a107c07f9509057259c49cd824123de13dc3ec81ef036a4f0450589c1223d03fe07f887a802b632c5e18609317e5df4231845d2c1247a42d58011002a21ec25f9508860b1874a8442a783d61bda0fad0f70a1643d2029d06b1f4241dc8348ffb0066014a0b9cad1160e2c8c2068b1a81a305c40b9882480ab090cbc6812528764ce4a658e21004203444db8329066a000c9598054838b06a410641bfafc6156483941bb8e2a531a0cbc3b925710646796908b051e419a0c0c7c713ae08920abc65d054d04ee30180b0826738cc011412787de231c4be81dc81eb025ca25968a81b324ac9d889f080b32bcc025c6112946011c2d4804d024e012c22f803d02660164a8f83370662001ca9b84fd0e4e1cb404e85f3057254242e296711eb606fca4f409da8c645ca02cc04b08c6049c025845f0076012c0998127009a5424b7c813501ea06ea025c1270c2201342d494a30276016404e80d923de117402581350dce4ce4b7c8191065206040ab98ed1e99064600381f515c1036604e80590276049c02694a31522117437394c0813b016422e833106760cdc02c81272c2e17ccc1e887d077d0166308804723d204ec0938611009a16a4a5185f300b206440269339329e530406c8a9102ae50bc27e93c080b3184494f819700ae528c093813b009a16a4af591ef2782016499c81351416598c0c083270fb20ca49cd809c80b301648bf81c4832f049cb7c4191a94e01640258a9122fe1c9ca3e413b824e1844023813b1fc254dc2f9816b8912122c9898b2501f61c9cbea41538b8a054c2e3413b8c2216a4a3f8a03024e117409d81972672049c94f80472a3e047409a8a0b31da0adc680413ba946117437386110b5251fc5018127009a011c09d95eb2a3e47bca3988fb0652518c2f9940e8277528c3738127009a51cc47d833706f9049e308804d0b524a7ca5180470042020ca9b89bd081e0c14093805928fe0644b80813b08ba280c228844f004a05ac9db83bf066e143c25a8f7f20e64344be490d2827703dc09d419180421844026929f010654dc182812700b2117c0c8872711110c16308804d081e54dc26685a9008e57aca8f845b0aae4d743ec848308c6117c06492fb13a60c12241c45b048a184409a91ef2bd601342079537137a011cb218ed70f260ca418d809c88b718448f7951f2bd654dc4de929f0106008402685a9008e0164a3f81912e025a3c22d85b9161211745018573028d116e30887e90a5e58f42418468832354dc3088083008e117c06481910b725f54444440f80424ce4a6a824300b2252c3ed845f0b710f962e286650b8d0e2e0ca855110be247a196ce7b17790c26864875920e10af6207854a855f52b49a842238bc60af210bc1d70811081e2618bc083e3085c10c8d648367003430085e32a5613f439140d98b8a171c3ec9826819f06547d040a18462509a03fcbef0eaa5db45b68cff1992136c06795fc802702a4221400d89e20f9403f809319720d0430084710bc63b7cbb9862301420034a5c846d08ca004c22d80af055e19cc18440af8432084c3f28580801b11c431185e30c021444050807f012602bc51e85570c023b7c27d800d19720364b27838b0fe6381c5df8e031a4e37c45058d451aba36b46fc86ad0e86088c4bb40d980fe024c27d81b3001a18c46ed8e031642282caed8dac815f01fc049860101420d042c9940b284a003427d85e309e20f94396820704a24b8427f400d814201fc04986012ee6178c23884f107ca32e41a0846d08ca02a400684e704824e6c06c87d72ce602bc22d81f111fa0cb4a31400d80fe024c0d9804d0bc6141c27d84710c4614ec300870f0c6200344769485141614461988f188a0f01fc1a0809303660f94232844109f60284238861f1dbe178c65c853b0c021c3c318964f071623f4405821f139a00345058767290a26044608c251b5e4e4c6d344ffa112419c2e68d5489f74ce4050c04d08e2187c278807f012632e40d986012ee60284a8444f3843e462c2af44f189e2094403f44f189f218047a8807f0682024c0d984f109e64f6c2c9858f2e1d13ce0b2869689e301fc1a08e3308d901fe1f2807f0c022452274d46311cd06ce0108651004232e4a51860108e2187c31181b301920cec198978d2876) (ReplayFast.packedGroup 6 0x22d40108e030d5a1fec269927b0efe0c2c67f87331d5e0d5203fca0b223e278c82280211c06091406a8251032e2984c668d8880f700d4703807b073204441d4839f048233fca208d8880f7447c5df8103006a381c3fd823314160fcc46188b500f65304b278df90ee601fc9cd91d90fb21f6cbbd8d89274a06bc14d86e502ce039c822407f9bf2381c3fd823307e6230c1ec8c4127fe06ac2c8810710e6062433a407b916a49cc0818e07223e282c00c8093022a203c9f0824700f662f43719045188229846958e5d24f61f7c14d8d8903860e5c1ca407b8032024c9304035a23e00d49e48f22806b00c401a81031016282c09a93d532f6593c108807b054601fc34986a1227d01fe505846d08ca113c89f872b007a50dc5e58f1480f7489c1aa855d0fc2112a01ac10329820dac5de8497176500c600c821c80231cb40188011026a61e2008c0310d260c0435287a90f5e006403d8413006a004403f83cd154a006402686df04b60eca03fc55d0ac2168c2e489af04221bfc8c540358f5e1ed40b286a50d260c0403d803501da00643d4870f05761c944d283c7154a4bbc4d7825f055e01fc052ca0b15ed01ee9e49878806b1a4c04480190d4a104c3da87a902ca1ebc33b855d0b463b3c2b08035267217240ec82110daa462cb8986ff28663e8ca2f8771029e5f141fe401f803e0b4201ac5010c7600f47e98e28806365ec3da81650f5e006433b8035187e00c461e8c41186e30d46ca85470d56297411383fb2ffd00d63da86930f5200643d7997b0d4a0594018807b006a10fc2d18a0b037d01eecbd801928325424a6b91a322b207540e98f8f09ca3f9201ad97b003214bc0cd40318d4a104a00cc0a50062593423080190e0601348bf8031014a1af4c8481fb054e593434f86eb101211049ef80210cee11342048173021a3dba018c019329e0064381804d0d3e0294010867712a20a54a538f5d03062a4476980fd0e1e00c4a478f7f0dee00d47a3811b0a8207e2018c07b050e0084026869f00321c0ca538a910e1e25440c180fd1da63d743fa80a50d9a19dc249835f07de23144af87a10ee61dd4b3b8b03270a1174230803080f71a7c09880198d3e01ec06d80ff0d3214ec00c8049016605ac40893df1cce0814194892082d7017c052869b0d322b8449181b502d611bc35e94b9091e07fc05184c904320e5a0dac80f12c608147568e5682d70134010867703f20a547ae8ed305ba1fec9f888cb126e467458e80bb044102ce9f080ff0032012406d80a5004207ac551851711d5006606d80ff00320a1c05286cd03d600c67b19069006202ca00cc0db0d3205ac40793e7041e006449182050b02497425e855c803305ac9f3820f01fe119c2208115055e203c05299390d36036c99c8ae1004238a40b980192d66017c4918d2f072e4a9a0b5c16b0d3202940e589a7036a533410890ae83970bec0dac0ff050e036c052869b0a7606d49d180a50d9a072a0dac69b014a119c14386cd036a072e20481ca821b2b8408684ad017612da0e5d0991ede435c90b90a4836b1a6c0268ae1004219dc22681f909260a547ae8ed3294e0b749f8873b06be5634462972d0e1e221c58e827701760a6c188858a82d7036c8bf40ff8d36117434c846301fe269c8f791db1c6626ec9e08329063a07ac73384d881ff036c02680a50d361174b26869923de0164231802127be641c07e8f5d1da6529c94f82872a6e476c71984cd27820c0c0488ee70f724ecc3ac87132a660ca40fa8f3c81b7024c024929f01261a6448a40bf9c6a19a478c40a58d3e036c0529937017e017c30491ef08c61174161802105aa03fc02693c11dda4ce45d840ff81260a6207ec0ff1eb902fe052804900b60084b5f80be814b02941c680a50092024c010805b0dbd029607e809305321a7c07e860b28aa019431680930d7a05ac49182530d22290458489cb063e557c052947a82d703f430580db28aa14ac22c862d01261a445208923264e557c7eb832928f64064409870c81fb123435e869b01b614ec010990901fa580c02f825b0c12118c8f7845d22fe4f7c706821f0b560d5c505872115b903f606d82b501fa51fc296842f10ea0d543a0947b064229020b1c2531381036e34f802101b652320a1c7eb15c103fe438829481b7036ca2a81ca81b7036c2a4870303c6487c913870b0c1617bc333825323a9036e06d8e670d3e1c0c36681cb326e557c237810109963834230838d14160134795872120d2453483b40db8e061d0409880db0c160b942d481ca81b71c0c14f40b3a0d641dc87e9068814b09b4bc9403b81263e5200ac609002a04d44a8845d05d254dc00a81350d2611744a886090076029405985ef085e157a059c015026a254422e86a5083e00ec304850309ee02cc4fd865510f60ca420840b3802a1df42f2813512a21174349803b0c12140c27b80a5003610f476794b0814b13dc30484f3091500ee00a8135083e1a9422e89510c1200ec98984130912195c3bc84bb264100ee2f98609002a04d4349895108ba482c01d86a512cd00ee3168ff12856515200ac60900761a9c2f195370076107cc658bc30c125df400a846308ba0294a848217241645ecc6c84b500b2058c04e8329063602cc2b8910e816715c46338f491f46064c10540a580764ce400a8ae10076182422e8463002a))) (q (ReplayFast.packedGroup 6 0x1eb402680210d2614bc32185a31ce61bda02ac04b00a9046602680210c165df435386670b725ec46ca82292eca02b433b804b073210e43658b35016a4dda07bc4010206025c5d5814b1c55031e01080ad0c164aec6184085985636e2041c12100970124128804d01ee012c23680c72792012499c80870106021412294a3004202d408c80c901aa41dc83c802515c21b4c09f90671ae61e2418840f7818e4f2499c808701ee008405698cb2d5a048c230838d2549048e01080c72792012c2338667022f182c35340f7809203dc06382450246031c99c808701ee11bc12285b30096528c081811720d241dc19289930bee3e8409f803307fe653420c40c7818e0124a6582870272012ca518021071a01340b29077099e04f40af907903821b4c67e8e03177a37f461f917d0c7d057e23089f4827b012402684cf027211bca519077009641a42fb80c7010602140818f632d36234c47c849d248645d40628b088273031ca658086818f012402680c702721f6c26798090096528c143846f29aa021c83486f720d641dc2fb85170c2e10a440c88d112925a6c76d8f6308c241e2063c083010a013426780f7018e278409e8243037e1294a2a931f067104f60438ae10dee419cba283d6818f013406384cf01ee090ca5181bf010653543ed85b9120a04fccaf8325027a3884143804b00420e3419b846102fe2f2c0e0815f237a472c37a8c4f0f9a3eca0e0d06920ee3fec83c86d315d9031ea518083010a0a1c02684cf01ee012c034808720d21bdc83b81c10b360e347fd95590c32031cb4797011ec61cc450290c520ce1b4c12a832907ae41e4056878a818f03dc2cd8dcf018e2b848338255065244cc18341c18dc22db46728cff1a2e33ec6808cc9046a5834211879b124906fe1219339129506d661691a12d69065e5688499187d005600c80148313064c28d4173994632449dc924726d505ae7778a17065235343e6815da0c63d84165901e82370084018808e822b5f846b34111855a3f8c51a4001832a13b43ad85cf12ea214441a8000820f006437440ef80321a9a06dc0b5020a07bc0d2820c810f036c505911f182a411453081670d5a041c088870902ca021c08a80ef006a0dac52f890f173a2d2c3af8e3130e23c8c9e48f4681df0cfc5d38c25045235c414e81a901de0c2c1bf88b91176244c44982f3280609742b796f52e423692077c29d244e09c46d2817701de368408d80e7160e03144839455087a18a41a9411b87be0b02077c3df01de347444986b6810f0444384808701b6282c18a87ed07765f040e094108223059c06d8a61020e1ff482286ad07be021c505879108ea19fc0888d712e8a0c54bbd8da5184a2b8439c811b1b4e1dcc2c8933b07a5046e0e192e31406160a088c1670cfe036c083904508ea282c01a836b07524eac5ce977b1695041e82281670d5a36b45df80350466041c1268708820f2efc6d68233020e5f7c01a81671416059462081112d26232c49b93c91e8e5c744fb853b1efe535ca2b8a64810f036c50587e10eda1f8c8228a6102365d1418a8783010e0d541a98709043e09740b3867f02ba36b45df803504660ea422a4167820e60020aec7f50cfe057401a83a9111e07f422a415d9b4a1ce49c4848f1b41046e82283df14c21db40838a0b023604540ae847706d61ab43fe8d71053a11d438487811b4e4e9445d88b711260f4c6a7873904ba5bd46d2415d9b5a380c693815d1b11046e5d38bbd02ba2e7208ad71302ca20c2088cb211a4e284c620410d974e2af45de8bb317aa143207fc9c9065209c203dc07b208903f6a3f819a81670064373407fa6e621fa01ac0351416447c7a3807f062a03fc1b580b31e461c1424a8019012603f45d940b381fe282c03f974506d62edc39c911f062a09c406d9045006a343c0108251177a5ec453080f7016647745e0844f18ad03fe505911f00fe0c5413880352e8a3dfc06d8f4701fe00841288e031c2e298407b91dd140611343f68df91c0e19fc3d240ff862a52d4a538019012603f635e94e7010e64341aa407f81b6411401a8f47223e282c03f836b1b1203f401894b481fb008470b80fd1bf24d8c1288cfe81fb03dcc3282f90fd21f6c3f180c52cc61bb49e88e07244e310418584d280ff036c01a8d0f223e2efc5ce80fd004201fcbd88bc104a2031417c97f881fb00d488f80310e09036e88f807b93c6282a01ac3d9141600d488f807b06d620045e080db157a03fc5ce839f0eea135446188b5021a2e0490380fd176e0c2c39c820707021dfc5a5829b0d524e6c3ec8166821b49cc50580e7020e2ef435682f70782097439c96f5176d041e018911e81ff01ec1b5911f01fe00c45de40ff9416447c01a807b01b60dac55e9745062a03f48228bb70e722f0440083d9092e1ab45d9964f17721dcc1e088c327e215a45a583bd14c103f6135835106a608443ec85c881670bb41d486ad0165036e1b58bc1223e282c010824513c62ef482286ad00fe2e74ba2831504a22edc5308739075202cc52f977b036e1f5c2b5828d266502ce400836b07b20fcc46183c10ee62a5c5dc407f86d600845de8a0b223e278c82298cd04a2298203dc0351c0e01ec5908a0b223e278c82280211c061fec5df823300fe044462083f31196230c46080b31b120c541288a610cfe058454b8df88167) (q (ReplayFast.packedGroup 6 0x35e00e8c3f01c2361c0878e05074a035a087d76301a5038606993ad1a4a01542398d5b01c238141fb83df00fe37dc00e8c3f015e37f40698243163e2ef4073817501b65642070c72d1bd5035e02a807f015e0074c58908880ab0e6403f8df7003a30fc0578dfd177a015405a96e51c05015602a8b1f00fe007405798b101ae0f847b740d78786034a02ac04b0242034c02592691a4a02bc2238243073201fc6fb801d187e06ac6fe80b501ae015467e83b50ca6361a00ec01d02ca381200ec9bd01c233f40578dfd177a08d403f8df70b121dcc069823f163e05a41e285a52de2361c00e83a3125e522445a870f052103861bd80d381a602bc6fe8dab00fe37dc7028589023e03840878118823f02bc6fe807f1bee38142c48dab016a35cc06e8cfd07520466b7992dc821f0e64c1e40e1815e37f403f8df71c0a16246d5823b187e3e6420680e127b9034e0b2810f163e02bc6fe8dab100e01fc6fb8c3f316206ac15080d2821f36ac0578dfd00fe26f4c5880eb19fa45f422392dc81d7012cbee40dbade202be06d8e0510164d7458f85c51c0602bc61f93391b56036c0b38b15118e25f4489885711862ef4116807f1bee06acbef83d9099a14ec2ab8def02ee06840bd939d094e643c33a806b01d2208206dd3391b5602bc0758bbc815f02bc4de8b1e815f380c99c8dab177a059ca128e0514da29bc0578def0aae59c2057c2332b16231c4be891310ae23349ce807504c901fe06d807f1c0a04647cc80ae80ff043c03f87810829043e03f83791bde0e640878e05251604d45de81771b56380c0b397df0a8a068417f81e70e1e231c0a497950a25043e1cc80af815e046403f8379021e37ba08cd33900fd036e057807f06f237bca1281b91c0a036c1cc8a4f021f380c3fa8bbd046229b45378dab02ce638c51288c7119a01d426f40dba84a381470187f5177a593c6ec80e92d224a7405a80dd1b56059c06d810e80ff02bc081819b023238140578dfd00fe29b4537851f270e30fc0de8d868233046446c8daa823302bc6fe807f065a380a069ce7719f901fe081807f2a1102be58f81191b5602bc70293c901a5046699c804b2876532c4de8e05048601344a581191bb230fc02592691a4a035c0648cfd0ce2286c6c3878d075e0e5208cc44d1ac20be2057cb1f177a013402589b3015d034e0268dfd088e532c6d5803501a6536203fc1032f021134a3a81d71bbe56f43c084d7096201fa075c04d015f08cc3fd879107d23e641f988cb10c624dc61f80af023e379408c80ea823f16640ef4119987e02bc47183e90f2235cc11987fb1f320fcc46188b5118e25f4453891310ae23345368a6f099a0de46f78e0308ee28941328fc90a8a01d425184352976242c1c18d86815f08cc3fd879107d23e641f988cb118230fc05a80af1bee4e4c0b080e1888219dc23440af824602d411987fb0f220fa47cc83f3023237640578b1f0216380c61f879107d23e64b628a251bca0de46f740af8ac616cc4619273119623d446389130206012c08f86fd094203840578d251c0623dc25186b528064d2c40c88dd1f9255449258480824708cc3fd879107d23e641f988cb126e03ac61f41198232048a075c0eb1bf9048e11987fb0f220fa47cc83f31196218c61f8d732c9e37f42cb8ecd270e361a08cc46f04661fec3c883e91f320fcc46588c1187e04646fe849b2c9e23dc6fb88dd272656dc0b0411984661fec3c883e91f320fcc4658937187e03ae2f68e0281b701d467e82330cda232c43188c712fa244c42b88cd07521e441f48a6d14de036c61f8d73040637941bc8def1c0611dc13240db80ea33f402682330cda231c4be891310ae23341d483e914da29bcb388e0308ee14ec1328def0aae37947f687150f921cd439b8767131a19ec340945d1da903160a4818701b501de86e90df0f2e435a004d06920ee41e42058f2a800700240258121000650ecbc68225048a046417194cb066e05943c8804d00420e6419a832900ee03147d0905320ee41e483d8f2b2a9e1bd417886d320d2117cbb481be818b048c08c94cb25860e6400481230096048419b82e30232532c001943b2f1a089412283350652031403b83bb009a070c14c407780960484992822b01820a1c075813d00ee3ed483183611506427203bc13d009617e403b8fa51f2604fc78b40778096040c0af8f2f1ffe01dc82b415f827a17e4025815f027e05fa0e1c1c328f649020e1c04d0042557c4838e72837f62c4a6c412382320024025978d066e206a08cc04b0242046409182e3010d05fe3e68f2882bf3e4c3e68ff8827f040c0278139257e4c0209ec04b21c23d04806909f0273040cb98412380120e640918083066e0cd419480c101d5048e08c80090096048c041833705c6000c19a83291f425e3483c907b20a641dc0f2824f025a1bd41ba845f062641b4202865b31da1762091c32900120cdc1cc833501d73e8483c93d7009641ec8298f2b01d641a208cc0090096090c177808280ab37f461f89111c0900260258123001201540904009809a0b94010860b00125df435386670b723e1403181190ff61b2a091c06305ca008400480ad00961cfca1d843880c7012c59d4009a996182c17281232792532c3d987ad0c160b94194852f0b4e241c2dc806309ae199c004935514161bda091d3c90f66) (ReplayFast.packedGroup 6 0x4e4495d97132116419c8478661211104561d38c6080cb00640a180ad0336034c34986a102ca01e4a2a862d2cae3b3c2f78065079216c408a941b08b212cc260833d039a05b208ac6930d4202b40cd94551d9e01e40b28019028601942d88115009a059400c832f07da05ac61e4115b2be0352032c19b00ca51544e5811481a71a8403c80190f6a0e240c5870102861b242098c1710d902b600c8651015a0074026815f0c7241dc1b68168815b0064051c111009901e6056807922da01e400c860b04ae094416d80ad207e050c9a691df1d5a0c5c4fd88e680f3094416d80790032050c9a680a280f31a9400c82510ba2096c65280ad0a7603f463b8ca300f2391c03940ad84a202b400c86510092060c961980320ee3caca6b97e101ee18e406941158d925f2a056c6a3036a006434a8183015a054c08a99110371045613c825b022906e60cd82731fe21bfc4ef41b5830649dc2559072815b00642ff864f0bc6188c435821f009a23f4056419b800e0a620bfc17f1f65065eb70893312fa229c2a687ff06ca05d4b9382a907d6226a0c3c1ed1f4106161ef80e70a8506065e08ca900ea020a049c0931e220fc20bfd491009904ae6cc812b1b2d035e2ab85148007000c06b4061800601820b5c003032d0056001801482d3000c382401f8006007a07ec00301f9059e0018b10821b000c086415f800652d20aac00315a9004e001801281b3000c06c415380060df20a2c003076500de00180368287000c0cd413f8006529a09ec00307a9026e001809a8273000ca39413780063b4a093c003160900f6001803c824b000c1d8412380062b32090c003148904760018f4c8223000c7c1410f80061a5a081c00306b503e60018eec81ef000c96f40ed800603b2079c0030df503ae0018c4881ab000c22140c980064792063c0031de102f600196de815b000ca84408f80062b22046c0031595022e0018b168113000c583408380062c8a039c00315bd01b60018abc80c7000c578405b80062be202bc0031639014e0018ae28097000c598402780062b92010c0031641002656880038006388400480eb010d00260048027008e000c308805307c647bc8ed833d0106157c029804d0042118c22f80c923ea3e747c28889063e02f2013c009008e000c029804b20e6009c19d8fa1036a0a0ca1040278012000c029808308c647d47ce8080801300240018e2101d6012c090943b01aa419c06397128013009c004829320d2009c143804b1ff641e409c8f2a8013000c02b80eb004233f40138e21009a0a1c025800905a6419c1d683a9047a30ba02bce390099009e041808b009604840298027194601340298027004232946068be7016a03ac02580730a76200cc2d8057181e3284b87808c80af009c0758c6d181a2f9c1cc83ad31065064654402780c6009c02580570006422c1478f2c80af0e64013805b1c42015a02dc3992832447a02bc0eb00a600846a48137175a32540888155135a18ba013c0eb009601cc0298003253e015c96c9893015a09fc59a80270ac23e8406384cd00b65c4ca0c857080b7008400e804b1ef23cb48459039220623fc31b8bc911a201b407b4057809a41e4a2780210039014e02597dd00a654dc4de93c900064a740438cd680a7012c09080eb00a6015c010801d007e000c94e8245009a012cbc6812524ce41dc833846b01e61b4c83c994701aa050a02bc05301d609140258103264a08ac50c9401108641a47959079050e5eb2029c0eb00064a74043403987b60712003c0530096023c14b80390112016c026811b00ae445c00390e9023a1fa43ed853702a60df437b84b91a0d001e025808f04aa0944029829700b2013408d8287071a066ca6093391522021c19d8331066e41a41008007038259c4cbd81c9139d014e025808f0072022402d810f0236015c88b96b3071a094412a8053010e4ce40cd855f2fce43a2029c25504a2013402c8297050e012c83b90690da641e401b80f91f42014cca392a50cce11843538f630f220044bc290753122235c0e8859e823323ec19b8118823f0944043411982d60ada003c0071f463ff48459067210e41f4275803303ed043e018801c81c31b4c00e40db8662030206bd84d013502be00c88908103381c0408bc080ff0d9c98c4061957a151458c405588ca1684236404584622e9a00ece0300c236ac4008055187e00746f28bbd02ce5ccc0a7853d03ce3e846f781751ab65d149138d871b6a0cac199839d11d2011488184ef2229018699c806100aa30fc701801d1bca37f42ca822f149224c49368bbd029e0d946ad84731b0e06a40ce92f51c0a0e84406983119f9018699c8e03003a37946fe8547302d0156701801d1bca2ef40b28e050e2a01540b383651ab60f149e28473253a33f46c3948b1bf90156701801d1bca2ef4b9981651c0a1c54839855d0ac2018494e8dab0466563402a873b073e356cba28d8680c300745de973320e615842ae81651c0a380c1cc8055267236aa02ac2410a2e00746f28715177a0fbc11994852b1a049c46188c50c621f246ad927312be2a7c91381852dea163412e8df7297e06e4b2780611bb215244c3934b028a349442c818104d610840248aa2803b0154069994901b6035c67e801d187e38141d680af1bfa1fe402a807f01a637dc60783e11c422c7a06dc0db1779)))) (q (q (ReplayFast.packedGroup 6 0x12c034800d00c20b8c94e82e705b20b1405a80071a62022c048cda30122360403e8331331e3a82048c39f073a37a40b28c368117000c6f2800120463cb483e91cd2116022c6d1950d1336039c071815711a101a6030803d00d101f6198901280d3001c1c94061807a0184a9b81e080c3012c01e8d310ab6012c6988007001a0b8c94e860f05ce3d44bc1880b0b1e0944c6b84c50a2e447c551404b80060b9c17182d900c21efc6f280b50a3a2f340258069253a389c711854d01f6039c9298d1e80d3018417382e30f7e14740258bcd04a23704024807f19690186a9b803d3121015e1b191ce80874cc4014803d08d900a6014804180061742014c0030cde0cd4021803d001e4ce42ff800d037e0cbc0b297771f2202fc08a40018002001c79f400180020cec0148041073641e2014c00100520cbc831402980c2438402b804121ba4274b4688d3103a41e414795252152000401e8f73005251242ea88bf2016235c4a388852a360dcc26e90d308b2432a030c33b0001015e83c805721a606645df40579ece0002020c00300ae18c483c866f20160a24020836f2151015e000933121a643640349331009a18542da805709c201840104069800250bc06040018006001c79f907900020a1c147828921ba38f4805404f838e043c3ca40018002434c7da80071e7e41e40c9802b00d2427404888db106e55cc03e90a90016013c0c4900b21c2003486e888508b261bc865406980063ed40038f3f032600ac03490dd001a19bc8ed900b2196030c027899c80d318c4023800723b60f8c10d4001800e3cfc7da90790126402c144804f0a76064c00090dd05321d7c30c831904d20cc48314001800e3cfc7da90790056024c8058ee5106e236c0348001061e42a2049c0071f6a3cfc83c819300be588c86e405f800619ba000c003000e3cfc83c809321ba000404a805e8003000c04990dd000e3cfc83c8001012b0a2404a40018006024c86e80071e7e01447da89e7105a2064000924b012900060038f3f00a23ed44f38833123a20b404990dd20f2064c28b85192196026c87084ed0eb600042aa90430b2e436204dc00320f2001c79f8fb509fa131c83180df012b19bc80540939f6a001c79f9079032600ac2b6828f2ae655a4442882d21c220644aa84492195024684e8fb500664894870800d21ba221420b4069919e4272020c00321ba014484e802d1d8a01a402090e10bfa005cb5e84170462234440c91ed00be41e41b0818d007a3dcc0858105003a19bc36b900b12d2092c9258ff30e86025202fd09d005a010487085fd082e236c41b8ee920f10106016800d20f2434c774883711b6233c19d8fb480771e142298fe680630034098401984ae096413d85ee800701340038041000600c400c86cd0166060c0e1836f0c0a56e401d89150046024416b832906a64b0c79590791ec640842fc81ac808302cc238861f0c46188400680410062001c19b83310316017c733835303663dfcc0140418166203c00181c102761aec08340038236000c02f85e70165000e02080030062107402680b3015e178c01d80b10c920ac41878ee3101e04dc07c813f05aa0da406686f705c604cc7374003836a0504018805f101e02cc00c93e10126000c00698910135050655381eb0ac2000e02f80b30c4600c40a08f1108e2000a0dad8fb2f4906b62228984821b057c05182c5001e0434b388ae0821b0b1408684670cce182c077410d81460b140c3816d001e006405a84610b8e1714b38820f04261f5c3ed80ed0b0621ec21d8e81010e04349ff8d332ff641ca0d3c2c5001e4ce40439066830b33f4679849700c5054e0038f2a81a30b840a981b4812f01243288855038a41da03cc6ad01ce0f7c11c971d00f21e7ca508e4701f624bc49d806b00de49cc94d89950cba025c06881ad030a289a068c7ab0cea56cc0688878830b039c0d481a705e903d6722971d0f9e1da2072c597252224c44af926d125e22d449d84990ff20f6cb92838303523b343ba9235016e1e8c37a8707030a19d407280f4838b2f245ad409b8092026a0a9c01902a500d61f4803482f70dac0bd41c3800e0b7a0e0c01908d906fe00c889c837b30a400741b9803215da022c237008906d600c90fa8317095c0e6418780322f0a0c1c0191f9505b600c98ca82d70edc53e41258ca204920a9c1d9001d045e9f283e6822713d453140118f52004207dc49903e6044a008c6a10e4a211c00840d384ea2fba052c1d1030d028e99c800e80f3126423e98fe80cb0064ab0400f80ca01e400c889d00f20064052800f00ca632cbe88101090a084c10c85850146066c213874d0c16170440a9237043e2e42007c0a500f20194007819b326e182c00c86a72efa4d82007c07900ca00645e198cb001e028e00c80a52c06096c05140a58032050c03c8065080e045a032c079003201942bb982d091a050c247864f0c4603f4349975508f6087c1ab80fb3292059406a804d014a04e2056c211227d019600c814300ca52e4056819b0d261a8406987ad0f662a940a9848f1fce0864109842682a7034c056819b0f66019400c81430d42054c0c1926504225f9c2af415f802a01320a9c019028652e43508079010e054cbf486f682a7021cbf386f681a700640a18065297202b40cd80d30d261a840b280791f7e652424782192eaa) (q (ReplayFast.packedGroup 6 0x71c00a8d5f02ea59fc2f081dd041231c40259068802b059400b801d14ea29dc00a809d04660dac1fa88c324e6071c97b8d29013e039c17b8a8f1be500560b2809d002e090400e808300ae08cc1b583f5119225844619273119623d442288c7114e244c1ec81c714ee29d403b8ddd050e03a4928857b04c6413c36c849f00de01ac21286350c66196c1a380c50132500c00a82671be60d64a7b81711abe5d0c104401782ca2f0200ac36b0a8a05dc0d08fc925e20822005c00f2672057c00492d900160b1416d801502ce4f6200ac009009a4b64956802b001d002e007933925b2002c0b3803480174b640704009850e182c0058251001e4ce4026801508ce199c0778165010e41dc83a92ad1ec6005c0108009066a1ed40524035803a013483b92ad00e618e4010402ba672013401592d9006a021429f808880574ce408f4017809a4ab47b1907520ce0754004400b81ba0134002803d0016003c231860b01a24ce400b802b001e4ce430580d125b202ac01f8005017a013c0b680cd03d2032c9cd84270fb22702027c00f02ca1eb43d980ed01e217241428693015900ae00793390b66624401580871e5641dc8348fa120ea0a0c83d968d0f3660e2015d08b20ce41f469e85bf211d005e00284610c16003c19883371ea60044032818702da155c43f8aeb034e000a005c0db003a000401e8005009a38e4094817f0da600ac0c9909b251a17ec46d80170016014428d90a721be61bc1b8804f219103760268299016a037c94f80dd25b21c6c01e80011c7204a40bf86d30326426c80482cd29a1037614c80df253e02d402680e300021b4c84d85fb01b9038e14c80df00e603860079339009a021c95640df853202d4026800501be1b4c00080a300e6324401a92ac81bf3dc43f3807281bb3cf47b8834f2011036e69880328007000c0c240d980064ca200ec0030039033600184388187000c07e40bf8006051205ac003194902ce0018cfc815f000c0e240a98006072204ec0030805026e001861c812f000c09c4095800623f2049c003024902460018ede8117000c90d408580060d7203ec00328e101de001812080d3000c0884067800603ca030c0031a6901760018c0080b3171c60e85c480af000c08e404b802a00ee36980008067000c026803320ee00eca9b815f00024e3c0038f3d21be133428284f71f6601dc86b90c9032600ac53f962d20c20ca4845403b800e3cf483b90d103322a445df4033802a0384000402580061942002c0051cee012a002c2510009006e0018142800b000c01282e70002006c02582d9007a0b1401d800500b2036c01980571e8241ec86f828f0952329202bd38f099a1e6402b84f708be01744ac894724560c242e7405dab2e4834813405790aa2a445ee4033800213347cb8fb71f4219743dc817f090d001600d802500760b9c000804b099a0b6401e82c5000a3edc3cc8f970cba3e94019802d000e3c5a002c01b004a00ec173804b05b20b8c1628004806717ec02b4005800200142eb865d204a40cc81680331459001628e8001099a001484f85fb0066015e918841a800b001c00084cd0bf23a4484c8f2f03a61a2c4ad8851000a064c834403b85ce000416c82e3007a0b147d1908f2046197401d908b01b641f428e8e9080770b9c17180030c6262dc00e402580360b8c01e833c8037001c17182d900960334012803f0e4e0cc4307803d003648048d78219043e051c27c80608037000c171804b019a0094198803d00ba006c281809707ca282a00dc04b007e0b9c00082e305b2033401287270662183c01e803b2586006c03e403b80d241d200dc001244e4be413d80190fb21fa448682810076113c00d8a67223e015a02ec00305ce0b6402580cd007e1c9c198860f00ce017497c8019121a113c0a1405d80063f7c313827d00ba123c0a14067807a00fc025860f06621c9c04280cd00fa019a042c00308be13f404e814280fb26841a8406785ce0b8c16c804b01ba0334012803f0662183c2668067009901a68338fa120a641a4096838480cf000416292c320ce408483489cf0cba3fa498a816b1c710096001803f066200f494e804907ee0fe4107821104261f6497c804d00fa019c012814709f221540b4406780060444033825b00d2192a03ec003071e050a034c0030866050a030c003223e025a02bd0671f4241d48389069025e0e12025c2e3007e012c02b806900fa5d8c128833100c20b9c066906702ca504484492f917f901f602580692ec6094419882e305b201f40b2805700c20b9c000870f007e00f41628085009a022c054845f2822078497c800d012235e40818c5303a6054424c90990d0e40b2048c00320ee0a0c145408b85ce54dc2324085807a3e5c7cf8fa106ee01340018b4f01b2048c23789971f52117c22681e11f6214ec0428155025632da034c04b00ae00f4a9b860f2a8e156a02bc06105ce000402582e32a6e015c03480dd00060cc46f2803d009a607436980eb089a05e484c90d71f62417c2fd800d025a0a0c52d90ce80d301a402582d905c6022a02bc0dd000601a4030804b05b20b8c0a182c508de022c19888ab00ad022e1e5809080d354dc00182e700020b8c16c90230cba00f47d18061058a41f42fd80330836037446888d511ba255c3458791211205e42b1955121021134c0e804c80c3) (ReplayFast.packedGroup 6 0x3d0202fc01b03262db201cc01b00471d6c5bb401f80f6000ca5190731e563e840ca801f00362db200fc07b0006528c8398f2b1f42065403680050e41000e020801b23b6011c94f801f001a017c03d8603294601f40049339037e0c3c048802308d20ca401c81f109d2333c23c800301a501f600d8097009901eea1783350045010e84390cf0f3a000201ec0f7194d002e003803d003a002c026403d800e010c86b803d001e002419a802b21160cec3cd90de807b010c7b3909b007a00042fd803b11ae251c1979061000217ec86b83350676147486f84ef2be900eeada898b1e1d002e318800b0075004e00d911f004a004a03bc0771922022403a8ba680ef012404280251e7901560d487f70932165c02a406b817e2d6c64d80a100e501963a883c080ab01540a58760807f1ab444a8969132a00fc36d4057a52224c44af926d125e22d411c88030eea3b34b92819d246a0e0c1d2922d255202e4096968b061a220c4408851128e056438e805180a25c8a02ad291126249b411c80e5029a0672028c73b07ba4a44498895f126625f44538857125e200c2a683652e4e51b4ba3842d2e2a1bd4096806f0c6a584443c887710a2251c44f815b0e3e0c4c1a19724809f0014175401380fa41da008c01b0125002600886a5009a006c9ea8213002265ec00186a1012a024c00380088023004c9ea821332f604d4008880b0fde0f4473b87250e561ef4a08877100aa166c2ae4013826a1194236942500250046405801107a20134b27801b000500463c087bb00221ef2025c6ad0b2e576201cc32904aa05f407f84571e3100de00d80b2806b064c089402980923cb200fcd310051006e162801b006a001c00f810d037e002a01ac01f006a0cdc83383310c1e006c162800f01524ce44184035806a007a017cf17051e3eca00fc001003600ac33f801c8037006ca9b801f1ac6007c01782c502322cac00f976302ca0eec3c1941107da2aacbdf86b0805f007c16281650026119200dc01f005e001c00d4029818200ca00dd8bb07761cb4a3b84cd02ca1e4416283350652006c023929f00660a4c0608029006e277440f84b525e500de16282228053000450b815d00523bbc164923a80370b1406b85150a26006c29287c1022e00dc15280d4806f285c0ae8d4d056e1f34777402f807200bc025872d007a00dc28a404b8072157a017c0390abe1e4400f84cd0e5a62ec01780391efd00be00090d51eda433c19a83290bf23ebc82e802f03a206c201cc01f0e5a202c3db877d11520594162813508da043c01e8390806f117c019809b003500a615b8a170326001c91d401f8022003c40585c5006e17fc162802902be0594007880b0b9208441098039037a076c19e920f0f76188c1ab8095003e4c2201cc2c5037100de003800a805300dc014800a806b0b140079339010d00ae5e0801500961c2200ac0351c024ce401a8e01002a00746d7880500a2020c621802b00ae37743bb818f0a4500ae62180390056020c00e8daf10c2230c93983d9046200d4700964f1bf606ac0278d2901ce0bdc03b8674809f51446df40398056340403290f320cd00ae01a8e0100560054035402b810600746d78861118649cc465802b04620f3c1db8c431b16013c69480e705ee00e403bc25d02ea05dc6af96f51be5013e1db8d8b0732020c00e8861118622d446388a7119608c4027877700723774a3f86c925ee097436e8d5f0f920d32035cc430106340405d80510a763d8c09e833510a9019601a80151c0101460a98051009636ba028c051010601ac53b8a75003a201443088c7122625f4703806500ee37cc0d0817b02ee027c7e4990f0de61ddc410407780ca37a4703801d00a21ab40418861118649cc4ca825d118e25f4453880501ce0f7c0378231006a38041bc96f51bf6357c0ee81752e4e17840f386750bea06ac0d840659c0e007402886ad010621844619273132a0974463897d114e529440280e7046229dc29e8df32dea357c0ee81752e4e09843ea871703ce0d1432f893c80a306040418d29009636bc02880570212482c2268dfb0106007443088c3100a0f6411880351c02013c0f38675029206940d581af1886362c1dc84d080a3381c00e804b1b5e00d47008e7f00a200546214051803a18d4041804b1b5e21844628887118e25f445388571a5201ac0c08075009e364c3bb8ddd0d9204040288d5f0e7607741a594f72bea20acb2d4051838e020c12894351a022b8414d80bb059d013e0b7817502ee357c6f9874d2d81012e01a93391c0100d62d9804b009e00d2025ce071abe012c1b28bc08097357c703801d010612642d9804b1a52030c12e97231781012e70385b30096013e29d808080970074356873b07ba200c0418499047229dc53a8ef701ea1e7ca508933125e18cc31a897d07821d9432c86f1247900d6041801d0932381c77b893b119a24bc93982390096496407a8daf0c6218e465489731a52039c01a82f68097020c00e8e070096029c5e0404b8106007424c8e071dee24d44b0892f24e632a402580e705ee00fc271404b9a5225cc03d401582ca0054703403f8c6200d612e819a802b5e7c0b28daf002a013200bc23307ea231c42b89f9321500560b2808302ca005c1b58015005701240c08f2a802b059400b801d2ce214ec04e823306d60fd4463897d114e))) (q (ReplayFast.packedGroup 6 0x6ca728059001a001c839965f00a648d400940098036013c001801d003600041fc87db0fae1f641fb82110fee0014839803f0012014a000c00300360014a728059000e0ebc19a8337001a0004014804f0006006c00e94e500b2003483980530932006438a90d48003006c54888550c620002002c01d0006006cbb1853b000a00f400b803510061264011400d803600341d280308013000c00d801d29ca016412a800f08e644fc0b1801508ae372c02340058006006c29d805b0ac200242668029000a010412e805c800b000c00d805b29ca01641cc83af001a001400cc01b003a165c00f804500ae006200fc01b003a165c028804b0042007c021400980360022012c54d004728e401f80290075003600d801d005a00bc018800d00aa00ca004c05f00b60014012802b00f20022009c0150032065c02540038006004c01180770036013479583670011008e001804880030004011405f800202ca02ec0010f4d016e000809680b300045f7405380023332008c0010021013e0008d16809b0004063404b80023312022c00116cd00f60008d1480770004668403580023462019c00116ed00c60008ce0805f000450f402d80022872015c001142100960008a0e80430004504401f8002281a00cc00116d1005e0008b78802b000466e400d8002344a005c00100c500260008b6c800b000467d40038006005c0028255000241cc0038f2b0036178c68b8cf72eda0dbc0588b6d00120de4391816d002a007ca8b98ec8007005c002800100163e8400680030c62006c059828720f641a49eb800705260dbc79585fd1ff641ac8008db3244a186c16388d1103210ac24b826319c9005e000801b050e005c00290731a2e16ccbb68cf7099a145c00c800706763cac1c58fa0803300cc83b907b20d22a440038f2b005a1fc200bc001003614ec01080310032005c3878ce500c6332467f80451a81005e000800b00323e840128009004200c40cd825d0036340467285eb002e00cc83d9069075624b2012c0010a76006c04b943100330004010803100310086000819b04ba006c05986ad000a33940318b6d24ea25da002c087000300041288025004200bc8458007000a0cec79e8f711f6641dc0e7802b024d00be00e800104a200940038005067600ec0278639005e00d401e8f2a806b0944147802b006a3c3a01dc251000e00840128191002500d60e7808a805709449e2911e80430cdc000c251004a00d40058033152200045798ca70042426c86f90771e7a4344197807115b60dca000c035001600ac00e8251004a00cc5488af3194e00840c88637009a00140258001014601dc03f80ae80030b14000803b11ae23544a389570f32296438c404b809641ea01ac02b04a2009400380050066014c84d8fb32116437c83b8f711e7a17f40e7803480a70014015825128520fb4045404f84a2004a015c2e504a20f441e1802b00263054c76402f805e3e82026d09b268e3cba025c28f1e81008e17680228073494c01c4041a34e00e201bcc59007100c64f18038805325cc01c402784de00e200cc01b199d005e0598063199233945b68ccf10c2543c1a4401380264ce4034804c802701cc00b8013003209046538b5b00ee02d44bc88c912c223144af88cb11ea2114463885711860dac119880507b200dc4fe8ca9077a322c01380bf00d6326c355904f08fe1244018877f013201bc06287530e720d640b8819e804f004c1de8eb91952329c05a964f194206ec0d18c9c802f2f9c00b8ca716b601dc01396c51939009e01b802a802f00dc0158019194e2d6c03b80b512f2231c4be836b100a005caed990f1936327cb2785570082328200bc0b516b601dc1198019194e25e446588c1004e19f433c89ff13fa23d4422836b0b6620141ec86d30d9e00a465082bd2c9e005c2b3806b1936041405b8826805323144af88c307b21dcc03284ae804f01dc1d5806702c20afa00cc0370032328c05a8073093205ca00cc00f00ee006c01b80b500520e64027802718de323400c8861118649cc0254019836e0accb5c801918a5013e034807716b639ec6534019b036006473c402980d200a47a597db0346003c01b80d9000100a600d8b5b00521ca40988049001636ea014cb5b079e3d7c0cc80288097013c14d82ab253600e201bc16516b602d401b8ca70a9a014c04798ff127623344bc804a80a700dc02c976316b6329c2a680b500ee00442a78e7714d6014a02ccb5b194e0dac025d76300ed00de0048b5b17d2006c6378e771962053c01b9763175900de00497db006d00fe24c98ff126e00fa023d29b28d24fa2020c40d0882016201cc0410072094463b4043874a015201cc28700722e0463b807500b500e602080390786011c02080430072012402583cb00be017478b405f80720fdc10883f90fb2012479585b300163ce451f8b0d10b6383c3318f3a80bb3cb40e98f3a809731dc02e808d1686029c6014047a56a00e2021c043078600e2021c039253a018463b85391a6d010600d8cc28073016c03b8c771702012403f4037a0e6002c7d040318d5623c2011c06d006e2dcc5b2804b17dd007e0cc80ce8007010400f801b2a6e000c0238031066e0d04c5d830f036633dc0218d00803f010400d8003003e01eca5180391f6e21540118fae8073000c00f807b2946017c42a8f390072) (q (ReplayFast.packedGroup 1 0x6c0058011003600740019763000200f400b80351006126401240018006006c00294e500020fdc1078009005200e4020829b0192009c01b804f0006) (ReplayFast.packedGroup 0 0x499c80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39021 : (runProg 6 (evenMask 217) (s39021,get4 s39021 0) p39021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3271 63),(R (R Z7311 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4228,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5099,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3522,(R (R Z7514 u24 24) u88 88),(R Z167 u36 36)⟩,⟨(R Z966 u81 81),Z4636,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2003,Z5243,Z2003,Z2003⟩,⟨Z2771,(R Z6155 u110 110),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z346 79),Z3696,(R Z7629 u110 110),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),(R Z4836 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,(R (R Z5381 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u113 Z2947 113),(R Z6691 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3863,Z7758,(R u79 Z555 79)⟩,⟨Z1469,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1469,Z1469⟩,⟨(R Z2344 u110 110),(R (R Z5665 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3153 127),(R (R Z6978 u92 92) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u65 Z30 65)⟩,⟨(R u79 Z752 79),(R Z4308 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1757 102),(R Z5136 u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2623 113),(R Z5848 u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3560,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z213 1)⟩,⟨Z1027,(R Z4704 u124 124),Z1027,Z1027⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5272 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z6363 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3733,(R (R Z7660 u92 92) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1274,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1274,Z1274⟩,⟨Z2212,(R (R Z5467 u36 36) u100 100),Z2212,Z2212⟩,⟨(R Z2991 u26 26),(R (R Z6765 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z590,Z3946,(R Z7822 u104 104),Z590⟩,⟨Z1508,(R Z4998 u76 76),Z1508,Z1508⟩,⟨Z2401,(R (R Z5709 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3199,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R Z7431 u92 92),(R u65 Z68 65)⟩,⟨(R u79 Z788 79),Z4452,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1871,Z1871⟩,⟨(R Z2671 u36 36),(R Z5871 u124 124),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z271 u38 38),Z3613,(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z271 u38 38)⟩,⟨(R Z1074 u81 81),(R Z4747 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2125,(R Z5312 u124 124),Z2125,Z2125⟩,⟨(R u127 Z2846 127),(R (R Z6390 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3769,(R Z7685 u92 92),(R u65 Z449 65)⟩,⟨Z1343,(R Z4905 u76 76),Z1343,Z1343⟩,⟨Z2248,(R Z5596 u124 124),Z2248,Z2248⟩,⟨(R u63 Z3036 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4048,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1536,Z1536⟩,⟨Z2479,Z5737,Z2479,Z2479⟩,⟨(R Z3229 u110 110),(R (R Z7111 u92 92) u104 104),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,(R (R Z7498 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z935,(R Z4548 u124 124),Z935,Z935⟩,⟨(R u102 Z1960 102),(R Z5190 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2719 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3645,(R (R Z7566 u24 24) u88 88),Z300⟩,⟨Z1112,Z4776,Z1112,Z1112⟩,⟨Z2146,(R Z5361 u124 124),Z2146,Z2146⟩,⟨Z2896,Z6571,Z2896,Z2896⟩⟩,⟨⟨Z492,Z3823,(R Z7717 u104 104),Z492⟩,⟨Z1402,(R (R Z4935 u76 76) u124 124),Z1402,Z1402⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5630 u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3092,(R (R Z6946 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z697,Z4128,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5060,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R (R Z5769 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z7144,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3292 127),(R (R Z7317 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z737 15),Z4263,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z5819,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3530,(R (R (R Z7518 u24 24) u88 88) u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z978,Z4652,Z978,Z978⟩,⟨(R Z2024 u104 104),Z5247,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2777 u38 38),(R (R Z6238 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z360,Z3703,(R (R Z7636 u92 92) u104 104),Z360⟩,⟨Z1181,Z4851,Z1181,Z1181⟩,⟨Z2182,(R Z5401 u124 124),Z2182,Z2182⟩,⟨(R u113 Z2956 113),Z6703,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z568,Z3873,(R Z7765 u110 110),Z568⟩,⟨Z1481,(R Z4979 u76 76),Z1481,Z1481⟩,⟨Z2351,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z6988 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4340,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),Z5141,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z5853,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R (R Z7537 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1048,Z4720,Z1048,Z1048⟩,⟨Z2096,(R (R Z5276 u36 36) u100 100),Z2096,Z2096⟩,⟨Z2806,(R (R Z6371 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z406,Z3745,(R (R (R Z7669 u92 92) u104 104) u110 110),Z406⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4881 u124 124),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2219,(R (R Z5472 u36 36) u100 100),Z2219,Z2219⟩,⟨Z3008,(R (R Z6793 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z621 15),(R Z3976 u76 76),(R (R Z7827 u104 104) u110 110),(R u15 Z621 15)⟩,⟨Z1515,(R Z5004 u76 76),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5713 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,(R (R Z7087 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7467,Z88⟩,⟨(R Z810 u76 76),Z4468,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1896 u38 38),Z5174,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z5955,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),Z3617,(R (R Z7554 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1085,Z4751,Z1085,Z1085⟩,⟨Z2134,(R (R Z5342 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u127 Z2852 127),(R (R Z6395 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3793,Z7691,Z459⟩,⟨Z1362,(R Z4910 u76 76),Z1362,Z1362⟩,⟨Z2255,Z5601,Z2255,Z2255⟩,⟨(R u127 Z3061 127),(R Z6835 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z677,(R Z4072 u76 76),Z677,Z677⟩,⟨Z1540,(R Z5039 u76 76),Z1540,Z1540⟩,⟨(R (R Z2504 u104 104) u110 110),Z5747,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3237 63),(R Z7116 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z141,Z3463,(R (R (R Z7502 u24 24) u88 88) u92 92),Z141⟩,⟨Z941,(R (R Z4572 u36 36) u100 100),Z941,Z941⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5196,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u113 Z2733 113),Z6079,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3661,(R Z7576 u92 92),(R u15 Z309 15)⟩,⟨Z1122,(R Z4782 u124 124),Z1122,Z1122⟩,⟨Z2150,Z5366,Z2150,Z2150⟩,⟨(R (R Z2909 u88 88) u104 104),Z6595,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z504 90),Z3831,Z7722,(R u90 Z504 90)⟩,⟨Z1412,(R Z4940 u76 76),Z1412,Z1412⟩,⟨Z2312,(R Z5648 u124 124),Z2312,Z2312⟩,⟨Z3096,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z711,(R (R Z4152 u36 36) u100 100),Z711,Z711⟩,⟨Z1606,Z5069,Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R (R Z5773 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z7158,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3299 127),(R Z7338 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),(R (R Z4275 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5125 u124 124),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5826 u124 124),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3538,(R (R Z7522 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u82 Z999 82),(R Z4668 u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2029,(R (R Z5258 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2782 102),Z6326,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z376 u24 24),Z3718,(R Z7640 u92 92),(R Z376 u24 24)⟩,⟨(R Z1259 u26 26),(R Z4857 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2186,Z5411,Z2186,Z2186⟩,⟨Z2966,(R Z6719 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z576,Z3878,Z7786,Z576⟩,⟨Z1495,(R Z4986 u76 76),Z1495,Z1495⟩,⟨Z2358,Z5693,Z2358,Z2358⟩,⟨Z3177,(R (R Z7018 u104 104) u110 110),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R (R Z7409 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4356,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z5146 u124 124),Z1809,Z1809⟩,⟨Z2647,Z5859,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3585,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z239 65)⟩,⟨Z1057,(R Z4734 u76 76),Z1057,Z1057⟩,⟨Z2110,Z5294,Z2110,Z2110⟩,⟨(R u63 Z2823 63),(R (R Z6378 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3759,(R (R Z7674 u92 92) u110 110),(R u1 Z424 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z4888,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2236,Z5495,Z2236,Z2236⟩,⟨(R Z3012 u124 124),(R (R Z6797 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z643,Z4004,Z7834,Z643⟩,⟨Z1528,(R Z5011 u76 76),Z1528,Z1528⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5726,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z7485 u110 110),(R u1 Z92 1)⟩,⟨(R u90 (R u82 Z901 82) 90),Z4496,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u102 Z1901 102),Z5179,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z5975 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3632,(R (R Z7558 u24 24) u88 88),(R u102 Z286 102)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z4758 u36 36) u100 100),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2138,Z5351,Z2138,Z2138⟩,⟨Z2870,(R Z6482 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z477,Z3799,(R Z7708 u110 110),Z477⟩,⟨(R Z1388 u92 92),(R (R Z4919 u76 76) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2264 u36 36),Z5607,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3073,Z6881,Z3073,Z3073⟩⟩,⟨⟨Z689,(R Z4092 u76 76),Z689,Z689⟩,⟨(R u90 Z1544 90),(R Z5047 u76 76),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2513 49),(R (R Z5761 u36 36) u100 100),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3242 63),Z7122,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z153,Z3498,(R (R (R Z7506 u24 24) u88 88) u92 92),Z153⟩,⟨Z951,(R (R Z4580 u36 36) u100 100),Z951,Z951⟩,⟨Z1978,(R Z5206 u124 124),Z1978,Z1978⟩,⟨(R u113 Z2744 113),Z6110,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3668,(R Z7584 u110 110),(R u79 Z328 79)⟩,⟨Z1148,(R (R Z4789 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2154,Z5372,Z2154,Z2154⟩,⟨(R u49 Z2917 49),Z6655,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3845,(R Z7729 u110 110),(R u15 Z513 15)⟩,⟨(R Z1418 u26 26),(R Z4945 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2318,(R (R Z5653 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u63 Z3126 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4172,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1629,Z5080,Z1629,Z1629⟩,⟨Z2541,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z7165,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R Z7388 u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4296,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),Z5130,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),(R Z5835 u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3553,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u1 Z201 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4688 u124 124),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2050,Z5267,Z2050,Z2050⟩,⟨(R u102 Z2791 102),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z380,Z3726,(R Z7647 u92 92),Z380⟩,⟨(R u90 Z1265 90),(R (R Z4862 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2191,(R Z5417 u124 124),Z2191,Z2191⟩,⟨(R Z2987 u26 26),(R Z6736 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z585,Z3882,(R Z7793 u110 110),Z585⟩,⟨Z1500,(R Z4990 u76 76),Z1500,Z1500⟩,⟨Z2367,(R Z5703 u124 124),Z2367,Z2367⟩,⟨Z3195,Z7071,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3372,(R Z7423 u92 92),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z767 15),Z4428,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),(R (R Z5151 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z5867,Z2665,Z2665⟩⟩,⟨⟨Z258,Z3593,(R (R (R Z7546 u24 24) u88 88) u104 104),Z258⟩,⟨Z1069,(R Z4739 u76 76),Z1069,Z1069⟩,⟨Z2116,Z5307,Z2116,Z2116⟩,⟨(R u127 Z2834 127),(R (R Z6383 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R Z7680 u92 92),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),(R Z4899 u124 124),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2241,Z5587,Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4032,Z7846,(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2475,Z5733,Z2475,Z2475⟩,⟨Z3225,Z7101,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,(R (R Z7492 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4512,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1911,Z5186,Z1911,Z1911⟩,⟨(R u49 Z2705 49),Z6018,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3639,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u102 Z291 102)⟩,⟨(R u82 Z1108 82),(R Z4766 u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2142,Z5356,Z2142,Z2142⟩,⟨(R Z2883 u24 24),(R Z6555 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z483 u26 26),Z3814,(R Z7713 u104 104),(R Z483 u26 26)⟩,⟨Z1393,(R Z4924 u76 76),Z1393,Z1393⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5613 u36 36) u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3086,Z6896,Z3086,Z3086⟩⟩,⟨⟨Z693,(R Z4108 u76 76),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5053 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3505,(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z163 u36 36)⟩,⟨Z961,(R (R Z4588 u36 36) u100 100),Z961,Z961⟩,⟨Z1989,(R Z5220 u124 124),Z1989,Z1989⟩,⟨Z2755,Z6131,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3690,(R (R Z7614 u104 104) u110 110),(R u79 Z340 79)⟩,⟨Z1155,(R (R Z4803 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2165,(R (R Z5377 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u49 Z2932 49),Z6669,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3854,Z7747,(R u15 Z524 15)⟩,⟨Z1464,(R Z4951 u76 76),Z1464,Z1464⟩,⟨Z2339,Z5660,Z2339,Z2339⟩,⟨(R u63 Z3139 63),(R Z6971 u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4188,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5085,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2546 49),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3272 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4236,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5100 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z173,Z3524,(R (R (R Z7515 u24 24) u88 88) u104 104),Z173⟩,⟨(R Z967 u81 81),Z4640,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2015,Z5244,Z2015,Z2015⟩,⟨(R Z2774 u38 38),Z6158,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z353,Z3697,(R Z7633 u92 92),Z353⟩,⟨(R Z1177 u88 88),(R (R Z4839 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2176,Z5390,Z2176,Z2176⟩,⟨(R u113 Z2952 113),(R Z6695 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3864,Z7760,(R u79 Z556 79)⟩,⟨Z1470,(R Z4959 u76 76),Z1470,Z1470⟩,⟨(R Z2345 u110 110),(R (R Z5667 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3154 127),(R Z6979 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R (R Z7400 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4320,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1762 u100 100),Z5137,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),Z5849,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3561,(R (R Z7534 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1037,Z4708,Z1037,Z1037⟩,⟨Z2083,(R (R Z5273 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u102 Z2798 102),(R (R Z6366 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3735,(R Z7662 u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨Z1277,(R (R Z4867 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2214,(R (R Z5469 u36 36) u100 100),Z2214,Z2214⟩,⟨Z2997,Z6777,Z2997,Z2997⟩⟩,⟨⟨Z591,Z3950,(R (R Z7823 u104 104) u110 110),Z591⟩,⟨Z1509,(R (R Z5000 u76 76) u124 124),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5710 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R (R Z7084 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3395,(R Z7433 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z792 79),Z4456,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z5156 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2673 u36 36),(R Z5872 u124 124),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3614,(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z272 u38 38)⟩,⟨(R Z1075 u81 81),(R Z4748 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2128,(R (R Z5317 u36 36) u100 100),Z2128,Z2128⟩,⟨(R u127 Z2847 127),(R (R Z6391 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3771,(R Z7686 u92 92),(R u65 Z450 65)⟩,⟨Z1344,(R Z4906 u76 76),Z1344,Z1344⟩,⟨Z2249,Z5597,Z2249,Z2249⟩,⟨(R u63 Z3037 63),(R Z6818 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4052 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1537 90),(R Z5030 u76 76),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2499,Z5738,Z2499,Z2499⟩,⟨(R u63 Z3233 63),(R Z7113 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,(R (R Z7499 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z937,(R (R Z4560 u36 36) u100 100),Z937,Z937⟩,⟨(R u102 Z1969 102),Z5191,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2727 113),Z6059,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3647,(R Z7567 u92 92),(R u15 Z302 15)⟩,⟨(R u82 Z1119 82),Z4777,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2147,Z5362,Z2147,Z2147⟩,⟨(R Z2906 u104 104),(R Z6574 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u90 Z495 90),Z3826,Z7718,(R u90 Z495 90)⟩,⟨Z1403,(R Z4936 u76 76),Z1403,Z1403⟩,⟨Z2295,(R Z5636 u124 124),Z2295,Z2295⟩,⟨Z3093,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3093,Z3093⟩⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5061,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z5770 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z7148 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3293 127),(R (R Z7318 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z738 15),Z4264,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5122,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5820,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3531,(R (R Z7519 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z979,Z4656,Z979,Z979⟩,⟨(R Z2025 u104 104),(R (R Z5248 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2778 u38 38),(R (R Z6294 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z366,Z3704,(R Z7637 u92 92),Z366⟩,⟨Z1235,Z4854,Z1235,Z1235⟩,⟨(R Z2183 u110 110),Z5402,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2958 113),Z6706,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z569,Z3874,Z7766,Z569⟩,⟨Z1482,(R Z4980 u76 76),Z1482,Z1482⟩,⟨Z2352,(R (R Z5671 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6989,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,(R (R Z7406 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4344,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z5143,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R Z5855 u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,(R (R Z7538 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1051,(R Z4724 u124 124),Z1051,Z1051⟩,⟨Z2104,Z5288,Z2104,Z2104⟩,⟨(R u63 Z2814 63),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3746,(R (R Z7670 u92 92) u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1320 90),Z4885,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2223,(R Z5486 u124 124),Z2223,Z2223⟩,⟨(R u90 Z3009 90),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z622 15),Z3980,(R (R Z7828 u104 104) u110 110),(R u15 Z622 15)⟩,⟨Z1516,(R Z5007 u76 76),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5714 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,(R (R Z7470 u104 104) u110 110),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4476 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5175,Z1897,Z1897⟩,⟨(R Z2695 u124 124),Z5959,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u102 Z282 102),Z3618,(R (R Z7555 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1086,Z4753,Z1086,Z1086⟩,⟨Z2135,Z5346,Z2135,Z2135⟩,⟨Z2855,(R (R Z6398 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z460,Z3794,(R Z7693 u110 110),Z460⟩,⟨Z1364,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1364,Z1364⟩,⟨Z2258,Z5603,Z2258,Z2258⟩,⟨(R u127 Z3062 127),Z6837,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z680,(R Z4076 u76 76),Z680,Z680⟩,⟨Z1541,(R (R Z5040 u76 76) u124 124),Z1541,Z1541⟩,⟨(R Z2505 u104 104),(R Z5748 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3238 63),Z7119,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z146,Z3464,(R (R (R Z7503 u24 24) u88 88) u92 92),Z146⟩,⟨Z948,(R (R Z4576 u36 36) u100 100),Z948,Z948⟩,⟨(R (R u102 Z1975 102) u110 110),Z5197,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u113 Z2738 113),Z6083,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3663,Z7580,(R u15 Z315 15)⟩,⟨(R Z1126 u88 88),Z4783,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2151,Z5369,Z2151,Z2151⟩,⟨(R (R Z2910 u88 88) u104 104),Z6607,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z505 90),Z3832,Z7724,(R u90 Z505 90)⟩,⟨Z1413,(R Z4941 u76 76),Z1413,Z1413⟩,⟨Z2313,Z5649,Z2313,Z2313⟩,⟨Z3097,(R (R Z6953 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z714,Z4160,Z714,Z714⟩,⟨Z1618,(R Z5071 u124 124),Z1618,Z1618⟩,⟨(R u113 Z2535 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R Z7159 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3300 127),Z7348,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R (R Z4276 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5126,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,Z5827,Z2594,Z2594⟩⟩,⟨⟨Z194,Z3540,(R (R (R Z7524 u24 24) u88 88) u104 104),Z194⟩,⟨(R u82 Z1000 82),Z4676,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2038,Z5264,Z2038,Z2038⟩,⟨(R u102 Z2787 102),(R Z6335 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z377 u24 24),Z3719,(R Z7641 u92 92),(R Z377 u24 24)⟩,⟨(R Z1260 u26 26),Z4858,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2187 u110 110),(R Z5413 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2976,Z6726,Z2976,Z2976⟩⟩,⟨⟨Z579,Z3879,(R Z7787 u110 110),Z579⟩,⟨Z1496,(R Z4987 u76 76),Z1496,Z1496⟩,⟨Z2360,Z5694,Z2360,Z2360⟩,⟨Z3182,(R (R Z7054 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,(R (R Z7410 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),Z4360,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1810,Z5147,Z1810,Z1810⟩,⟨Z2652,Z5863,Z2652,Z2652⟩⟩,⟨⟨Z244,Z3586,(R (R Z7543 u24 24) u88 88),Z244⟩,⟨Z1058,(R Z4735 u76 76),Z1058,Z1058⟩,⟨Z2112,(R Z5296 u124 124),Z2112,Z2112⟩,⟨(R u63 Z2824 63),(R (R Z6379 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3760,(R Z7676 u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1324 90),Z4890,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2237,(R Z5497 u124 124),Z2237,Z2237⟩,⟨Z3018,(R (R Z6798 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4012 u36 36) u100 100),Z7835,(R u79 Z645 79)⟩,⟨Z1529,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1529,Z1529⟩,⟨Z2454,Z5728,Z2454,Z2454⟩,⟨Z3218,(R (R Z7092 u24 24) u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u1 Z104 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z4500,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u102 Z1905 102),Z5183,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z5999,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z287,Z3633,(R (R Z7559 u24 24) u88 88),Z287⟩,⟨(R Z1100 u24 24),Z4761,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2139,Z5352,Z2139,Z2139⟩,⟨Z2871,Z6522,Z2871,Z2871⟩⟩,⟨⟨(R Z480 u26 26),Z3810,Z7709,(R Z480 u26 26)⟩,⟨(R Z1389 u92 92),(R Z4920 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2266 u36 36),(R (R Z5609 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3079,(R (R Z6887 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z690,(R Z4096 u76 76),Z690,Z690⟩,⟨(R u90 Z1545 90),(R Z5050 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3245 63),Z7123,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨Z155,Z3500,(R (R (R Z7507 u24 24) u88 88) u92 92),Z155⟩,⟨Z952,(R (R (R Z4584 u36 36) u100 100) u124 124),Z952,Z952⟩,⟨Z1980,Z5207,Z1980,Z1980⟩,⟨(R u113 Z2745 113),(R (R Z6113 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3680,Z7596,(R u79 Z331 79)⟩,⟨(R Z1151 u24 24),Z4792,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2155,(R (R Z5374 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u49 Z2920 49),(R Z6659 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3847,Z7730,(R u15 Z517 15)⟩,⟨(R Z1420 u26 26),(R Z4948 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2319,Z5655,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z721 u110 110),Z4176,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1630 u24 24),Z5081,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z7166,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,Z7389,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4300,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),Z5131,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),Z5843,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3555,(R (R Z7528 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5269 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z6357 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z390,Z3727,(R Z7649 u92 92),Z390⟩,⟨(R u90 Z1267 90),(R (R Z4863 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2203,(R (R Z5454 u36 36) u100 100),Z2203,Z2203⟩,⟨(R Z2988 u26 26),Z6737,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z586,Z3885,Z7807,Z586⟩,⟨Z1502,(R Z4991 u76 76),Z1502,Z1502⟩,⟨(R Z2369 u38 38),Z5704,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,(R Z7078 u110 110),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R Z7424 u92 92),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),(R (R Z4432 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),(R (R Z5152 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2668 u36 36),(R Z5868 u124 124),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z261,Z3594,(R (R (R Z7547 u24 24) u88 88) u104 104),Z261⟩,⟨(R Z1070 u81 81),(R Z4740 u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2119,(R Z5308 u124 124),Z2119,Z2119⟩,⟨(R u127 Z2837 127),(R (R Z6384 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R Z7681 u92 92),(R u65 Z441 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z4901 u124 124),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2242,(R (R Z5588 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u63 Z3025 63),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4036,Z7847,(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2476,Z5734,Z2476,Z2476⟩,⟨(R Z3226 u110 110),(R Z7103 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3445,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z4516 u36 36) u100 100),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1923,Z5187,Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6031,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3641,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u102 Z292 102)⟩,⟨(R u82 Z1109 82),Z4771,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2143,Z5358,Z2143,Z2143⟩,⟨(R Z2884 u24 24),Z6558,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3816,(R (R Z7714 u104 104) u110 110),(R Z484 u26 26)⟩,⟨Z1399,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1399,Z1399⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5614 u36 36) u100 100),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3087,(R Z6920 u92 92),Z3087,Z3087⟩⟩,⟨⟨Z694,(R Z4112 u76 76),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5054 u76 76) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z7132,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3506,(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z164 u36 36)⟩,⟨Z963,Z4624,Z963,Z963⟩,⟨Z1990,Z5235,Z1990,Z1990⟩,⟨Z2762,Z6139,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z341 79),Z3691,Z7622,(R u79 Z341 79)⟩,⟨Z1167,Z4809,Z1167,Z1167⟩,⟨Z2166,(R (R Z5378 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u113 Z2940 113),(R Z6675 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3858,(R Z7753 u104 104),(R u15 Z531 15)⟩,⟨Z1465,(R Z4953 u76 76),Z1465,Z1465⟩,⟨Z2340,(R Z5661 u124 124),Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R Z6972 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4208,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1656 u88 88),(R Z5086 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2547 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3273 63),(R (R Z7315 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4256,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5115,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5787 u36 36) u100 100),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨Z179,Z3527,(R (R Z7516 u24 24) u88 88),Z179⟩,⟨(R Z969 u81 81),(R Z4644 u124 124),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2016,(R Z5245 u124 124),Z2016,Z2016⟩,⟨Z2775,Z6159,Z2775,Z2775⟩⟩,⟨⟨Z354,Z3699,(R Z7634 u92 92),Z354⟩,⟨(R Z1179 u88 88),Z4848,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2177,Z5399,Z2177,Z2177⟩,⟨(R u113 Z2953 113),(R Z6697 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3866,Z7761,(R u79 Z557 79)⟩,⟨Z1471,(R Z4962 u76 76),Z1471,Z1471⟩,⟨Z2347,(R (R Z5668 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z6981 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3325,(R (R Z7401 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z757 79),Z4324,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5138 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z5850 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3572,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u65 Z225 65)⟩,⟨Z1038,Z4712,Z1038,Z1038⟩,⟨Z2084,(R (R Z5274 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u102 Z2799 102),(R (R Z6367 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3739,(R (R Z7667 u92 92) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1280,Z4876,Z1280,Z1280⟩,⟨Z2217,(R (R Z5470 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u90 Z2998 90),(R (R Z6779 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z618,Z3954,(R Z7824 u104 104),Z618⟩,⟨Z1510,(R Z5001 u76 76),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5711 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,(R (R Z7085 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,Z7452,(R u65 Z70 65)⟩,⟨(R u79 Z793 79),Z4460,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z5165,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2680,(R (R Z5899 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z273 u38 38),Z3615,(R (R Z7552 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1076,(R (R Z4749 u76 76) u124 124),Z1076,Z1076⟩,⟨Z2130,Z5340,Z2130,Z2130⟩,⟨(R u127 Z2849 127),(R (R Z6393 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,(R Z7687 u92 92),(R u65 Z452 65)⟩,⟨Z1355,(R Z4908 u76 76),Z1355,Z1355⟩,⟨Z2252,(R (R Z5598 u36 36) u100 100),Z2252,Z2252⟩,⟨(R u127 Z3056 127),(R (R Z6822 u92 92) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4060 u76 76),Z669,Z669⟩,⟨(R u90 Z1538 90),(R (R Z5034 u76 76) u124 124),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2501 u104 104) u110 110),Z5743,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3234 63),(R (R Z7114 u92 92) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,(R (R Z7500 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z939,(R (R Z4564 u36 36) u100 100),Z939,Z939⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5192 u124 124),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u113 Z2731 113),Z6067,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3649,(R Z7572 u92 92),(R u15 Z305 15)⟩,⟨(R u82 Z1120 82),Z4780,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2148,(R (R Z5363 u36 36) u100 100),Z2148,Z2148⟩,⟨(R Z2907 u88 88),(R Z6587 u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z502 90),Z3829,(R Z7719 u110 110),(R u90 Z502 90)⟩,⟨Z1404,(R Z4937 u76 76),Z1404,Z1404⟩,⟨Z2300,Z5643,Z2300,Z2300⟩,⟨Z3094,(R (R Z6948 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z705,Z4140,Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5062,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z5771 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z7153 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3294 127),(R (R Z7319 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z4268,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5123,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z5823,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3533,(R (R Z7520 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z980,Z4660,Z980,Z980⟩,⟨(R Z2027 u104 104),Z5254,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2779 u38 38),(R Z6302 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z368,Z3706,(R Z7638 u92 92),Z368⟩,⟨Z1248,Z4855,Z1248,Z1248⟩,⟨(R Z2184 u110 110),Z5408,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2961,Z6713,Z2961,Z2961⟩⟩,⟨⟨Z573,Z3875,Z7767,Z573⟩,⟨Z1491,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1491,Z1491⟩,⟨Z2354,Z5688,Z2354,Z2354⟩,⟨(R u127 Z3166 127),Z6991,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u1 Z39 1)⟩,⟨(R u15 Z761 15),Z4348,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),Z5144,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z5856,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3581,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z237 65)⟩,⟨Z1052,(R Z4732 u124 124),Z1052,Z1052⟩,⟨Z2107,Z5289,Z2107,Z2107⟩,⟨(R u63 Z2815 63),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R (R Z7671 u92 92) u104 104),(R u1 Z414 1)⟩,⟨(R u90 Z1321 90),Z4886,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2224,(R Z5492 u124 124),Z2224,Z2224⟩,⟨(R u90 Z3010 90),(R (R Z6795 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z630 15),Z3992,(R (R Z7829 u104 104) u110 110),(R u15 Z630 15)⟩,⟨Z1520,(R Z5008 u76 76),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3212,(R (R Z7089 u24 24) u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3415,Z7478,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4484,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),Z5177,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),Z5970,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3619,(R (R Z7556 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1096,Z4756,Z1096,Z1096⟩,⟨Z2136,Z5348,Z2136,Z2136⟩,⟨Z2859,(R (R Z6399 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z470,Z3795,Z7700,Z470⟩,⟨Z1366,(R Z4916 u76 76),Z1366,Z1366⟩,⟨Z2261,Z5604,Z2261,Z2261⟩,⟨(R u127 Z3063 127),Z6846,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z683,(R Z4080 u76 76),Z683,Z683⟩,⟨Z1542,(R Z5041 u76 76),Z1542,Z1542⟩,⟨(R u49 Z2510 49),(R Z5750 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z7120,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z149,Z3465,(R (R (R Z7504 u24 24) u88 88) u92 92),Z149⟩,⟨Z949,(R (R Z4577 u36 36) u100 100),Z949,Z949⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z5198 u36 36) u100 100),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u113 Z2739 113),(R Z6087 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3665,Z7582,(R u15 Z318 15)⟩,⟨Z1129,Z4786,Z1129,Z1129⟩,⟨Z2152,Z5370,Z2152,Z2152⟩,⟨(R (R Z2911 u88 88) u104 104),Z6611,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z507 u76 76),Z3842,Z7726,(R Z507 u76 76)⟩,⟨Z1414,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1414,Z1414⟩,⟨Z2314,(R Z5650 u124 124),Z2314,Z2314⟩,⟨Z3124,(R (R Z6954 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z718,Z4164,Z718,Z718⟩,⟨(R Z1627 u24 24),Z5072,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),(R (R Z5775 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z7161,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3316 u124 124),(R Z7349 u110 110),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z4288,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5127,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),Z5828,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3542,(R (R Z7525 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1006,Z4680,Z1006,Z1006⟩,⟨Z2039,Z5265,Z2039,Z2039⟩,⟨(R u102 Z2789 102),Z6338,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z378 u24 24),Z3722,(R Z7642 u92 92),(R Z378 u24 24)⟩,⟨(R u90 Z1262 90),(R (R Z4860 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2188 u110 110),Z5414,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2977,Z6733,Z2977,Z2977⟩⟩,⟨⟨Z580,Z3880,Z7788,Z580⟩,⟨Z1497,(R Z4988 u76 76),Z1497,Z1497⟩,⟨Z2361,Z5699,Z2361,Z2361⟩,⟨Z3188,Z7063,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R Z7411 u92 92),(R u65 Z62 65)⟩,⟨(R u15 Z765 15),(R Z4364 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1811,(R (R Z5149 u36 36) u100 100),Z1811,Z1811⟩,⟨Z2658,(R Z5864 u124 124),Z2658,Z2658⟩⟩,⟨⟨Z247,Z3589,(R (R Z7544 u24 24) u88 88),Z247⟩,⟨Z1063,(R Z4736 u76 76),Z1063,Z1063⟩,⟨Z2113,Z5297,Z2113,Z2113⟩,⟨(R u63 Z2826 63),(R (R Z6381 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,(R (R Z7678 u92 92) u110 110),(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z4892 u124 124),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2238,Z5503,Z2238,Z2238⟩,⟨(R u63 Z3019 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4024,Z7836,(R u79 Z646 79)⟩,⟨Z1530,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1530,Z1530⟩,⟨Z2465,Z5729,Z2465,Z2465⟩,⟨Z3221,(R (R Z7093 u24 24) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R (R Z7490 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u90 (R u82 Z905 82) 90),Z4504,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u102 Z1906 102),Z5184,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,Z6011,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z3635,(R (R Z7560 u24 24) u88 88),(R u102 Z288 102)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4763,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2140,(R (R Z5353 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2881 u24 24),(R Z6542 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z481,Z3811,Z7711,Z481⟩,⟨(R Z1390 u92 92),(R Z4921 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2268 u36 36),(R (R Z5610 u36 36) u100 100),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3080,(R Z6889 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z691,(R Z4100 u76 76),Z691,Z691⟩,⟨Z1546,(R Z5051 u76 76),Z1546,Z1546⟩,⟨(R u49 Z2515 49),(R (R Z5763 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R Z7124 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z158,Z3501,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),Z158⟩,⟨Z953,(R (R Z4585 u36 36) u100 100),Z953,Z953⟩,⟨Z1983,Z5209,Z1983,Z1983⟩,⟨Z2750,(R (R Z6114 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3686,Z7602,(R u79 Z334 79)⟩,⟨(R Z1153 u24 24),Z4795,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,(R (R Z5375 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u49 Z2921 49),Z6663,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3848,Z7731,(R u15 Z518 15)⟩,⟨Z1447,(R Z4949 u76 76),Z1447,Z1447⟩,⟨Z2321,Z5656,Z2321,Z2321⟩,⟨(R u63 Z3128 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z722 u110 110),Z4180,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1631 u24 24),Z5083,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),(R Z7169 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7395,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R Z4305 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1755 102),Z5134,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2621 113),Z5846,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3557,(R (R Z7529 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z1025,Z4696,Z1025,Z1025⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5270 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2794,(R (R Z6358 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z400 u88 88),Z3729,(R Z7650 u92 92),(R Z400 u88 88)⟩,⟨(R u90 Z1268 90),(R (R Z4864 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2204,Z5461,Z2204,Z2204⟩,⟨(R Z2989 u26 26),(R Z6741 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z587,Z3886,(R Z7808 u110 110),Z587⟩,⟨Z1503,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1503,Z1503⟩,⟨(R Z2370 u38 38),Z5706,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,Z7081,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,(R (R Z7427 u92 92) u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4440,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R (R Z5153 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,(R Z5869 u124 124),Z2669,Z2669⟩⟩,⟨⟨(R Z269 u38 38),Z3595,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R Z269 u38 38)⟩,⟨(R Z1071 u81 81),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2121,Z5309,Z2121,Z2121⟩,⟨(R u127 Z2840 127),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R (R Z7682 u92 92) u110 110),(R u65 Z446 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4903 u124 124),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2245,Z5593,Z2245,Z2245⟩,⟨(R u63 Z3030 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4040,Z7848,(R u79 Z657 79)⟩,⟨Z1534,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1534,Z1534⟩,⟨Z2477,Z5735,Z2477,Z2477⟩,⟨(R Z3227 u110 110),Z7106,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,(R (R Z7496 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z917,Z4541,Z917,Z917⟩,⟨(R u102 Z1956 102),(R Z5188 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2707 49),Z6043,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3642,(R (R Z7564 u24 24) u88 88),(R u102 Z293 102)⟩,⟨Z1110,Z4773,Z1110,Z1110⟩,⟨Z2144,Z5359,Z2144,Z2144⟩,⟨(R Z2885 u24 24),Z6559,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z485 u26 26),Z3817,(R Z7715 u104 104),(R Z485 u26 26)⟩,⟨Z1400,(R Z4933 u76 76),Z1400,Z1400⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z5615 u36 36) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3089,Z6927,Z3089,Z3089⟩⟩,⟨⟨Z695,(R (R Z4116 u76 76) u124 124),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5056 u76 76) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z7133 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3517,(R (R Z7512 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R Z964 u81 81),Z4628,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2001,Z5236,Z2001,Z2001⟩,⟨Z2764,Z6147,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z343 79),Z3692,Z7624,(R u79 Z343 79)⟩,⟨Z1168,Z4827,Z1168,Z1168⟩,⟨Z2170,(R (R Z5379 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u113 Z2943 113),Z6679,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3860,Z7754,(R u79 Z550 79)⟩,⟨Z1467,(R Z4954 u76 76),Z1467,Z1467⟩,⟨(R Z2342 u110 110),Z5662,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3151 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4213 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5087,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),(R (R Z5783 u36 36) u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3274 63),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),Z4261,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5116,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3528,(R (R Z7517 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z970,Z4648,Z970,Z970⟩,⟨Z2022,Z5246,Z2022,Z2022⟩,⟨(R Z2776 u38 38),Z6163,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z357,Z3701,(R Z7635 u92 92),Z357⟩,⟨(R Z1180 u88 88),(R (R Z4849 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2178,Z5400,Z2178,Z2178⟩,⟨(R u113 Z2955 113),Z6702,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z567,Z3868,Z7762,Z567⟩,⟨Z1478,(R (R Z4964 u76 76) u124 124),Z1478,Z1478⟩,⟨Z2349,(R (R Z5669 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z6985 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3326,(R (R Z7403 u24 24) u88 88),Z35⟩,⟨Z758,(R (R Z4332 u36 36) u100 100),Z758,Z758⟩,⟨Z1783,Z5140,Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z5852 u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R (R Z7536 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1046,(R Z4716 u124 124),Z1046,Z1046⟩,⟨Z2095,(R (R (R Z5275 u36 36) u100 100) u124 124),Z2095,Z2095⟩,⟨Z2801,(R (R Z6370 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3742,(R (R Z7668 u92 92) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1287 u81 81),Z4879,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2218,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2218,Z2218⟩,⟨(R u90 Z3001 90),(R Z6781 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z619 15),(R Z3966 u124 124),(R Z7826 u104 104),(R u15 Z619 15)⟩,⟨Z1514,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5712 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R (R Z7086 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3399,Z7456,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z794 79),(R Z4464 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),Z5173,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2686,(R Z5939 u110 110),Z2686,Z2686⟩⟩,⟨⟨Z275,Z3616,(R (R (R Z7553 u24 24) u88 88) u110 110),Z275⟩,⟨Z1084,(R Z4750 u76 76),Z1084,Z1084⟩,⟨Z2133,Z5341,Z2133,Z2133⟩,⟨(R u127 Z2850 127),(R (R Z6394 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3774,Z7689,Z455⟩,⟨Z1356,(R Z4909 u76 76),Z1356,Z1356⟩,⟨Z2254,Z5600,Z2254,Z2254⟩,⟨(R u127 Z3057 127),(R Z6827 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4064 u76 76),Z671,Z671⟩,⟨(R u90 Z1539 90),(R Z5038 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2502 u104 104) u110 110),Z5744,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3235 63),(R Z7115 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z139,Z3460,(R (R (R Z7501 u24 24) u88 88) u92 92),Z139⟩,⟨Z940,(R (R Z4568 u36 36) u100 100),Z940,Z940⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5195,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u113 Z2732 113),Z6071,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3651,(R (R Z7574 u92 92) u110 110),(R u15 Z308 15)⟩,⟨(R u82 Z1121 82),Z4781,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2149,Z5365,Z2149,Z2149⟩,⟨(R (R Z2908 u88 88) u104 104),Z6590,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z503,Z3830,Z7720,Z503⟩,⟨Z1411,(R Z4939 u76 76),Z1411,Z1411⟩,⟨Z2304,Z5646,Z2304,Z2304⟩,⟨Z3095,(R (R Z6949 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z708,Z4144,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5063 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3298 127),(R Z7332 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),(R (R Z4273 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5124,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5825,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3536,(R (R Z7521 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z990,Z4664,Z990,Z990⟩,⟨(R Z2028 u104 104),Z5257,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2781,Z6306,Z2781,Z2781⟩⟩,⟨⟨(R Z374 u24 24),Z3716,(R (R Z7639 u92 92) u110 110),(R Z374 u24 24)⟩,⟨(R Z1256 u26 26),Z4856,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2185 u110 110),(R Z5410 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2965,(R (R Z6717 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z574,Z3876,Z7768,Z574⟩,⟨Z1494,(R Z4983 u76 76),Z1494,Z1494⟩,⟨Z2355,Z5692,Z2355,Z2355⟩,⟨Z3175,(R Z7017 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R (R Z7408 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),Z4352,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5145,Z1808,Z1808⟩,⟨Z2645,Z5857,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3582,(R (R Z7541 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1053,(R Z4733 u76 76),Z1053,Z1053⟩,⟨Z2108,(R Z5290 u124 124),Z2108,Z2108⟩,⟨(R u63 Z2820 63),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,(R (R Z7672 u92 92) u104 104),(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4887 u124 124),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2235,Z5493,Z2235,Z2235⟩,⟨(R u90 Z3011 90),(R (R Z6796 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4000,(R Z7831 u104 104),(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),(R (R Z5010 u76 76) u124 124),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5716 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,(R (R Z7090 u24 24) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R Z7479 u110 110),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4492,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1900 102),Z5178,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z5974 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z284,Z3620,(R (R (R Z7557 u24 24) u88 88) u110 110),Z284⟩,⟨(R (R Z1097 u18 18) u24 24),Z4757,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2137,(R Z5350 u124 124),Z2137,Z2137⟩,⟨Z2860,Z6438,Z2860,Z2860⟩⟩,⟨⟨Z472,Z3797,Z7702,Z472⟩,⟨Z1382,(R Z4917 u76 76),Z1382,Z1382⟩,⟨(R Z2263 u36 36),Z5605,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3068 u124 124),Z6876,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z688,(R (R (R Z4084 u36 36) u76 76) u100 100),Z688,Z688⟩,⟨(R u90 Z1543 90),(R Z5042 u76 76),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2511 49),(R Z5752 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z7121 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z152,Z3467,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z152⟩,⟨Z950,(R (R Z4579 u36 36) u100 100),Z950,Z950⟩,⟨Z1977,Z5204,Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6091,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3666,Z7583,(R u15 Z320 15)⟩,⟨Z1141,Z4788,Z1141,Z1141⟩,⟨Z2153,(R Z5371 u124 124),Z2153,Z2153⟩,⟨Z2912,(R Z6615 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z512,Z3843,(R Z7727 u110 110),Z512⟩,⟨(R Z1415 u26 26),(R Z4944 u76 76),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2315,(R Z5652 u124 124),Z2315,Z2315⟩,⟨(R u63 Z3125 63),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4168,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1628 u24 24),(R (R Z5078 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5776 u36 36) u100 100),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3261 127),Z7164,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7351,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4292,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5128 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R Z5833 u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3543,(R (R Z7526 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R u82 Z1012 82),Z4684,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2040,(R Z5266 u124 124),Z2040,Z2040⟩,⟨Z2790,(R (R Z6350 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z379 u24 24),Z3725,(R (R Z7645 u92 92) u104 104),(R Z379 u24 24)⟩,⟨(R u90 Z1264 90),(R (R Z4861 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,(R Z5415 u124 124),Z2189,Z2189⟩,⟨Z2979,(R (R Z6734 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z581,Z3881,Z7789,Z581⟩,⟨Z1499,(R (R Z4989 u76 76) u124 124),Z1499,Z1499⟩,⟨Z2364,Z5702,Z2364,Z2364⟩,⟨Z3194,(R (R Z7068 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R Z7416 u104 104),(R u65 Z63 65)⟩,⟨(R u15 Z766 15),Z4368,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),(R (R Z5150 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2660,Z5865,Z2660,Z2660⟩⟩,⟨⟨Z249,Z3591,(R (R Z7545 u24 24) u88 88),Z249⟩,⟨Z1064,(R Z4738 u76 76),Z1064,Z1064⟩,⟨Z2115,Z5303,Z2115,Z2115⟩,⟨Z2829,(R (R Z6382 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z437 65),Z3762,(R Z7679 u92 92),(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z4896 u124 124),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2240,(R Z5504 u124 124),Z2240,Z2240⟩,⟨(R u63 Z3023 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4028,(R Z7839 u110 110),(R u79 Z647 79)⟩,⟨(R u90 Z1531 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2469,(R Z5730 u124 124),Z2469,Z2469⟩,⟨(R Z3224 u110 110),(R (R Z7094 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R (R Z7491 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4508 u124 124),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u102 Z1907 102),(R Z5185 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2701 49),(R Z6015 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3637,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u102 Z289 102)⟩,⟨(R u82 Z1107 82),Z4764,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2141,Z5355,Z2141,Z2141⟩,⟨(R Z2882 u24 24),Z6551,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z482 u26 26),Z3813,(R Z7712 u104 104),(R Z482 u26 26)⟩,⟨(R Z1392 u92 92),(R Z4922 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,(R (R Z5612 u36 36) u100 100),Z2269,Z2269⟩,⟨Z3085,(R Z6894 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z692,(R Z4104 u76 76),Z692,Z692⟩,⟨Z1550,(R (R Z5052 u76 76) u124 124),Z1550,Z1550⟩,⟨(R u49 Z2518 49),(R (R Z5764 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z7128,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z162,Z3503,(R (R (R Z7509 u24 24) u88 88) u92 92),Z162⟩,⟨Z960,(R (R Z4587 u36 36) u100 100),Z960,Z960⟩,⟨Z1984,(R (R Z5212 u36 36) u100 100),Z1984,Z1984⟩,⟨Z2753,Z6125,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3689,Z7609,(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),(R Z4797 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2164,(R (R Z5376 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u49 Z2930 49),Z6667,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3849,Z7740,(R u15 Z519 15)⟩,⟨Z1452,(R (R Z4950 u76 76) u124 124),Z1452,Z1452⟩,⟨Z2338,Z5659,Z2338,Z2338⟩,⟨(R u63 Z3137 63),(R Z6959 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4184 u124 124),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5084,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z7172,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,(R (R Z7398 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R Z4307 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1756 102),Z5135,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2622 113),Z5847,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3559,(R (R Z7530 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1026,Z4700,Z1026,Z1026⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5271 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2795 102),(R (R Z6362 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z401 u104 104),Z3732,(R Z7655 u92 92),(R Z401 u104 104)⟩,⟨(R u90 Z1271 90),(R (R Z4865 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2211,(R (R Z5466 u36 36) u100 100),Z2211,Z2211⟩,⟨(R Z2990 u26 26),Z6746,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z588,Z3914,(R Z7814 u110 110),Z588⟩,⟨Z1504,(R Z4997 u76 76),Z1504,Z1504⟩,⟨(R Z2374 u38 38),(R Z5707 u124 124),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3198,(R (R Z7082 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3380,(R Z7429 u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z787 79),Z4444,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R (R Z5154 u36 36) u100 100),Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z5870,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3596,(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z270 u38 38)⟩,⟨(R Z1072 u81 81),(R Z4745 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2122,(R Z5310 u124 124),Z2122,Z2122⟩,⟨(R u127 Z2841 127),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R (R Z7684 u92 92) u110 110),(R u65 Z447 65)⟩,⟨Z1341,(R Z4904 u76 76),Z1341,Z1341⟩,⟨Z2246,Z5594,Z2246,Z2246⟩,⟨(R u63 Z3031 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4044 u124 124),Z7852,(R u79 Z658 79)⟩,⟨Z1535,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1535,Z1535⟩,⟨Z2478,(R Z5736 u124 124),Z2478,Z2478⟩,⟨(R Z3228 u110 110),(R Z7107 u92 92),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u65 Z127 65)⟩,⟨Z922,Z4543,Z922,Z922⟩,⟨(R u102 Z1957 102),Z5189,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2718 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z294,Z3644,(R (R Z7565 u24 24) u88 88),Z294⟩,⟨Z1111,(R (R Z4774 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2145,Z5360,Z2145,Z2145⟩,⟨Z2886,Z6563,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z491 90),Z3820,(R Z7716 u104 104),(R u90 Z491 90)⟩,⟨Z1401,(R Z4934 u76 76),Z1401,Z1401⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5616 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3091,(R (R Z6932 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z696,(R Z4120 u76 76),Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5057,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z5768 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z7135,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3521,(R (R Z7513 u24 24) u88 88),(R Z166 u36 36)⟩,⟨(R Z965 u81 81),Z4632,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2002,(R (R Z5237 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2768,Z6151,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z344 79),Z3694,Z7625,(R u79 Z344 79)⟩,⟨Z1171,(R (R Z4828 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2171,(R (R (R Z5380 u36 36) u100 100) u124 124),Z2171,Z2171⟩,⟨(R u113 Z2946 113),Z6683,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3861,Z7757,(R u79 Z551 79)⟩,⟨Z1468,(R Z4955 u76 76),Z1468,Z1468⟩,⟨(R Z2343 u110 110),(R (R Z5664 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6977 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4215 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,(R (R Z5092 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39021 ok39021)
