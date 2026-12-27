import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 57349) (lf 57349)) (node (lf 1581217) (lf 16107462768) (lf 1581217) (lf 1581217)) (node (lf 58829979639883) (lf 122604942393356) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 990868890009927692) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907719) (lf 3178821) (lf 9731907719) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564352197) (lf 1004413778718703654) (lf 14564352197) (lf 14564352197)) (node (lf 140753663541480) (lf 909817290051633188) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44531361898509) (lf 3309933) (lf 44531361898509) (lf 44531361898509)) (node (lf 16376103090) (lf 1117015860944044072) (lf 16376103090) (lf 16376103090)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528440295481) (lf 118759201898546) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698127515) (lf 94568939094056) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021037) (lf 9298239982621621616704) (lf 139100906021037) (lf 139100906021037)) (node (lf 1597603) (lf 8559919828922833928200) (lf 1597603) (lf 1597603)) (node (lf 1056879) (lf 1044932977064804402) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597575) (lf 3490077) (lf 1597575) (lf 1597575)) (node (lf 10773348923201055662114) (lf 1135026963804553306) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14832722061) (lf 6375800852) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314358828) (lf 655380) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624500363) (lf 3342667) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106587159) (lf 12819251250) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 8707628905994274553894) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 113261241024556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 1062972120223285308) (lf 15101304989) (lf 15101304989)) (node (lf 141303956185305) (lf 111063291478076) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127537679366701088780) (lf 11544059948) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 138553095848026) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 8707610875103090622472) (lf 15638241445) (lf 15638241445)) (node (lf 2023663) (lf 115454224498744) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 94567664025616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 43435743043599) (lf 1004396186398179364) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 91270471270436) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246859) (lf 3293529) (lf 10537246859) (lf 10537246859)) (node (lf 11142112669538808283150) (lf 819749693805658152) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1549304248956297302) (lf 655423) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980549875) (lf 7969840207837843128358) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 734172510832263184) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 136351119769646) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800609) (lf 122609103142986) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980598971) (lf 134153572876356) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 927841589735833654) (lf 778273) (lf 778273)) (node (lf 581699) (lf 9298276025712291807322) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375)) (node (lf 8657838145) (lf 1044942872669454404) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 1004418176631062564) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040714415) (lf 118758262374436) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 12550856883) (lf 864793387331960872) (lf 12550856883) (lf 12550856883)) (node (lf 67626206978123) (lf 15839256684) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896951) (lf 127554758180906) (lf 7986896951) (lf 7986896951))) (node (node (lf 14563942537) (lf 819744752848519196) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 1098993770618060882) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 129756465823826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 927847087293972544) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 122604941901836) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 765688907835981836) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 8117540285406610391122) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 90119) (lf 90119)) (node (lf 15101075617) (lf 16644595832) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 1044912086343999500) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 90165322481684) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 102265050841116) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443400389) (lf 1004423674323501094) (lf 16443400389) (lf 16443400389)) (node (lf 8255348851) (lf 990882084149657636) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389081661512728588) (lf 3408241) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 122609103093816) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 66528305946681) (lf 13153894456) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 105564055535656) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 123159127523406) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 74772159561736) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 990895278289027128) (lf 974943) (lf 974943)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 1135039058432458864) (lf 11611185285) (lf 11611185285)) (node (lf 15906414733) (lf 122608834625556) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 15570108436) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740152582155) (lf 3178833) (lf 24740152582155) (lf 24740152582155)) (node (lf 130303739125901) (lf 138548935098396) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215052822) (lf 12616982588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 107763280150566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 3391869) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 131952938975276) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004418178778546244) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 120958896275516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506572230797) (lf 981879287706239020) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 136355548954736) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 7453250292487068925960) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 1044950569250865208) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 9150359758868735950864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 1004400584444756004) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 93469494558756) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 3490139) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 981879282806915112) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101272279) (lf 14094426194) (lf 15101272279) (lf 15101272279)) (node (lf 16980582645) (lf 1098969576328790054) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838921751) (lf 837759150552727568) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 9298023804341949300790) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942040) (lf 1044946171204460618) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16846250171) (lf 118760812511306) (lf 16846250171) (lf 16846250171))) (node (node (lf 778255) (lf 1080963977066709046) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1062924286098538504) (lf 16040911015) (lf 16040911015)) (node (lf 17249050817) (lf 9003074065242245660740) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 9298167898639304491024) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668972421186) (lf 1044940127917113380) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 62129722695761) (lf 134151425392676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956875) (lf 3260771) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 1135009369000722472) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 16375513183) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 846770193803214890) (lf 16712130791) (lf 16712130791))) (node (node (lf 14496743560) (lf 10940022812) (lf 14496743560) (lf 14496743560)) (node (lf 35738221912093) (lf 138550948364346) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 1044956066809110620) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 127558113624156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 1116998271643877440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 1004393985764278284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131957033582820) (lf 107761535320076) (lf 131957033582820) (lf 131957033582820)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 16913031292) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 105014366601236) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478765) (lf 972868784883023892) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 3227975) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 9297996768450533867548) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482309) (lf 122606955462698) (lf 16443482309) (lf 16443482309)) (node (lf 7986896947) (lf 8560280132286187012132) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520417976457) (lf 3539313) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258023) (lf 7084387488397454164012) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810651) (lf 122610042732600) (lf 1810651) (lf 1810651)) (node (lf 113643749955258445950943288) (lf 14093533240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944730714125) (lf 1597480) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 119861129461846) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 7305649318299359805448) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 107757508788280) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7600761199080276983824) (lf 1368103) (lf 1368103)) (node (lf 129755929673868) (lf 122609640030228) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 118753161838612) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887580933094851559428) (lf 3162451) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304812884109) (lf 8855419025868775440412) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 13154115652) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681444) (lf 120957419880486) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262908968) (lf 8855364991469339918380) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 778319) (lf 1099000917779185732) (lf 778319) (lf 778319)) (node (lf 8389615707) (lf 108864805060676) (lf 8389615707) (lf 8389615707))) (node (node (lf 846764701413228684) (lf 1116999921515298860) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601568) (lf 8265123242996786741326) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 97865662087176) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 1098999263142838328) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 105562780467216) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 891817740586237988) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194347) (lf 97867541135396) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 3277149) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260750) (lf 819750793317302312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272279) (lf 14496292952) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 103365502009386) (lf 16980549861) (lf 16980549861))) (node (node (lf 1499287) (lf 927831143100301328) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 131953610063926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564909216) (lf 122609640030288) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 68727732084845) (lf 14093533264) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319055) (lf 13087752250) (lf 1319055) (lf 1319055)) (node (lf 178127595151426) (lf 74773166194696) (lf 178127595151426) (lf 178127595151426)) (node (lf 9076870068535266164902) (lf 6567779557548658819084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952545) (lf 972892974139195472) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 819740897712603164) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698602707) (lf 1062972118612672548) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132323209296) (lf 1044925280483213348) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 13825065000) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 1004410480989077554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880247) (lf 8707773023381373927466) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 113262583201856) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 1099008066416705644) (lf 1990887) (lf 1990887)) (node (lf 139104127525053) (lf 134155988795496) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346513) (lf 14362001443) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 14966423564) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 118756651761676) (lf 8255283307) (lf 8255283307)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1080977171206242382) (lf 1400995) (lf 1400995)) (node (lf 14832722117) (lf 1564692) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 12616957972) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3195211) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 9150449837458353291292) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184259268) (lf 1044928579018416170) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846332147) (lf 7305676356389798494246) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662154376) (lf 3342709) (lf 87970662154376) (lf 87970662154376)) (node (lf 93696104730988573316399126) (lf 105564659515436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853149) (lf 1004418178241675324) (lf 14832853149) (lf 14832853149)) (node (lf 136905775456473) (lf 15838576696) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237020685) (lf 138549404860456) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401632412) (lf 138552827412566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 9002749773083725561864) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 972888576092618808) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 864770297587630096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 129757338238996) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 127550328799252) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605188) (lf 3342675) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1062952877763674252) (lf 9150593952646429409308) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061472918) (lf 14966898758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1675407239156768868) (lf 801731998506172454) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 151734483853330) (lf 10939293736) (lf 151734483853330) (lf 151734483853330)) (node (lf 32439015923739) (lf 113261375242286) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 1044943972181205062) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 118760409858116) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282651873420) (lf 837769597188259894) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151776) (lf 9298239990318203011150) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 9127460872) (lf 7986798631) (lf 7986798631)) (node (lf 8658034785) (lf 7969939299124273365052) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 119856431841296) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434513) (lf 1004413778584485924) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 108862657576996) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 12214255656) (lf 63225878437907) (lf 63225878437907)) (node (lf 2040025) (lf 15570108479) (lf 2040025) (lf 2040025)) (node (lf 8121147507) (lf 11409162282) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 105565599039546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827459) (lf 1004421478253002834) (lf 827459) (lf 827459)) (node (lf 68727329235005) (lf 15838576720) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 1080966176089964602) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 909801897895477256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 747674507715854348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 1062970465587003472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3473729) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 1008892084880736284) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569875) (lf 1004400584578973734) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837160) (lf 8707745998485074772004) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 3178861) (lf 13892968591) (lf 13892968591)) (node (lf 16443220147) (lf 16107044904) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9150697582724241866934) (lf 103366038880306) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 136352327729216) (lf 12685107373) (lf 12685107373)) (node (lf 1925315) (lf 76974940848136) (lf 1925315) (lf 1925315)) (node (lf 9445872513899808129212) (lf 990889780730855474) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805813393) (lf 14631329882) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 882810539720867852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 134149814779916) (lf 16040960235) (lf 16040960235)) (lf 3244301))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 90117) (lf 90117)) (node (lf 1843361) (lf 16107044931) (lf 1843361) (lf 1843361)) (node (lf 50033081278475) (lf 1004418175020449804) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1044912086343680012) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 3195205) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 7084369465202851627036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443449555) (lf 122606687223846) (lf 16443449555) (lf 16443449555)) (node (lf 140753663525096) (lf 8707773020082839044132) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44531361882121) (lf 3342701) (lf 44531361882121) (lf 44531361882121)) (node (lf 16376021156) (lf 1135043453861691432) (lf 16376021156) (lf 16376021156)) (node (lf 68725987057693) (lf 107764957872184) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528440164409) (lf 120958225186866) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12550627475) (lf 107213926793256) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 9298276011418640646208) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 9002641686692668473352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 8560262125584258891826) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3522845) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1080987066810892384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906463885) (lf 14965735444) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 14093533204) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426915254343) (lf 14966734898) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315731) (lf 97867675353126) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220062870) (lf 117659287601196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2072797) (lf 1099000917242314812) (lf 2072797) (lf 2072797)) (node (lf 9445854497302812360920) (lf 12617121852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280084) (lf 13087637548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 131956428636256) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 93467615510536) (lf 16443613413) (lf 16443613413)) (node (lf 2023647) (lf 120952453726264) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 7600833256674315042832) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929465358) (lf 12819136548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 747687703466000420) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 3359067) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594852366) (lf 837764092583575592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 189122443157590) (lf 1564752) (lf 189122443157590) (lf 189122443157590)) (node (lf 16980549875) (lf 8560136018197622521894) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691175955) (lf 89619861667856) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648923) (lf 138550143057966) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 1004418179181199434) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846315739) (lf 127556637229126) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 963870386754863158) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9150666047623862812768) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8560136001704948105224) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 1062957271447371844) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 9150512881256066826256) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 972867685841567780) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 120957285662756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 3539297) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 12482723880) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 15838576735) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986798647) (lf 129753781469226) (lf 7986798647) (lf 7986798647))) (node (node (lf 10738647176) (lf 837759151358033948) (lf 10738647176) (lf 10738647176)) (node (lf 33539064438813) (lf 123157785346106) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 1099000918718709842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672121417788) (lf 127557845188696) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 981890282822516800) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 860277698176778252) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 97865930522636) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293443) (lf 8560262143176444936274) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 16912449571) (lf 1335331) (lf 1335331)) (node (lf 12175328519691862294538) (lf 1062926485121916940) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224444023324234301610) (lf 972867685371379732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3342661) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 8264979100320919928860) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832836805) (lf 1099000915765919782) (lf 14832836805) (lf 14832836805)) (node (lf 7852679251) (lf 1062939679261327396) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728584) (lf 3457393) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 7084369473998944649260) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 14965932088) (lf 15101305051) (lf 15101305051)) (node (lf 70926621024345) (lf 13288128568) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14698373275) (lf 327715) (lf 14698373275) (lf 14698373275)) (node (lf 106115557073053) (lf 131955220676686) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258181) (lf 6272631650169745866760) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 1044938474622779448) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1135043456478969976) (lf 15369347237) (lf 15369347237)) (node (lf 15906611341) (lf 111057050353684) (lf 15906611341) (lf 15906611341)) (node (lf 139104127639725) (lf 15838576660) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944059559941) (lf 3211601) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460010125) (lf 8043708243428550230044) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311441748167) (lf 12819333180) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 111061815083046) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 136350985551916) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 1062957277017636932) (lf 794719) (lf 794719)) (node (lf 1153058410315186392) (lf 127555966140476) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 103914654638221) (lf 1008900885470511148) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 138554572243056) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 765686708812726280) (lf 16443547813) (lf 16443547813)) (node (lf 9445859000902036996286) (lf 1062968266563715128) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 95667175669776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998051014) (lf 122606552809508) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960495) (lf 7453250307880231714852) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 3539291) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971407) (lf 1008900880973791272) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711885015) (lf 14093639762) (lf 16711885015) (lf 16711885015)) (node (lf 16712114405) (lf 8560280133385698639910) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777044238822162438) (lf 864780748316999696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816351084699) (lf 113261912113206) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764448) (lf 1062960569982378058) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16846119099) (lf 127556905664586) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614215221262) (lf 1135007172595253302) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 122606552866852) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 738667307118788620) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 8560262136579375169606) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 9150666003643397701648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470404365078690807826) (lf 1044925280483532836) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577380161132323242088) (lf 801730898994544676) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 16308920467) (lf 12885426216) (lf 16308920467) (lf 16308920467)) (node (lf 138003542139083) (lf 16376389748) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130775) (lf 7453367404769078444074) (lf 16712130775) (lf 16712130775))) (node (node (lf 118757994446984) (lf 13087506460) (lf 118757994446984) (lf 118757994446984)) (node (lf 68723839311917) (lf 9298167921729048674362) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 1062972122370768988) (lf 1876163) (lf 1876163)) (node (lf 141304224653501) (lf 129757136912476) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830097) (lf 1135012670153392192) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 1004396184787566604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093924) (lf 108861046964236) (lf 136355080093924) (lf 136355080093924)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 981897979403911246) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 122606552645652) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930661) (lf 11408850964) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3293511) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 105563585773596) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960776290500) (lf 882810541734133802) (lf 120960776290500) (lf 120960776290500)) (node (lf 8255332403) (lf 9003056033251550101540) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724123619464) (lf 3178869) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 102266124582956) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353243) (lf 129757338239032) (lf 16980353243) (lf 16980353243)) (node (lf 113643749955258445950812216) (lf 14496235576) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237069837) (lf 119857706909736) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091053) (lf 123159664394326) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 7453223270889304653832) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 1044942872669356088) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 8264843985735028801552) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682572) (lf 122610042732564) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507057823917) (lf 120952453529620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652990688889487364) (lf 3227987) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846771849111306380) (lf 9150566931048665137180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076798002144061571270) (lf 14966882372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675407239156768882) (lf 127554489745446) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 14161436819) (lf 3473791) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058732695592) (lf 8855446056262632734764) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1843423) (lf 122608834707526) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 111063828348996) (lf 8389615675) (lf 8389615675))) (node (node (lf 990879889489084556) (lf 1135001675037114412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 9150593980134220103758) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 9127264264) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 1099005860212703288) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 8265006115321614434320) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1004411579561197604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 11006312484) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988677) (lf 3342685) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664227982) (lf 11677319208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711885015) (lf 14765514844) (lf 16711885015) (lf 16711885015)) (node (lf 2072821) (lf 107763548586026) (lf 2072821) (lf 2072821))) (node (node (lf 1761431) (lf 963859940119330832) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 136351656640566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 122610042732624) (lf 843877) (lf 843877)) (node (lf 68727732019293) (lf 14496235600) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1564833) (lf 927843788759089210) (lf 1564833) (lf 1564833)) (node (lf 178125514752004) (lf 738665112055087112) (lf 178125514752004) (lf 178125514752004)) (node (lf 1908841) (lf 738667308461096972) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 990907372917112912) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 837755296490520604) (lf 96218878664843) (lf 96218878664843)) (node (lf 16309215443) (lf 1099000915631702052) (lf 16309215443) (lf 16309215443)) (node (lf 13577380161132188991568) (lf 1098968476816965668) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892706443) (lf 3211625) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 14362001448) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 1004411580500721714) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781975) (lf 990885382684540970) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1008895937198424092) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187757) (lf 119859653066816) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892547) (lf 630578715964833800) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131228) (lf 134156257230956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830161) (lf 14362632278) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173319) (lf 1004400582834143244) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 120955675049996) (lf 7315742795) (lf 7315742795)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 1135020366734786638) (lf 1466531) (lf 1466531)) (node (lf 15906463941) (lf 778260) (lf 15906463941) (lf 15906463941)) (node (lf 13429734148749317144620) (lf 13153894420) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624270987) (lf 3244363) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 9298023790048298139676) (lf 59927477723149) (lf 59927477723149)) (node (lf 134155184308420) (lf 1062942977796333610) (lf 134155184308420) (lf 134155184308420)) (node (lf 16443662547) (lf 7453250308979743342630) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 8855301941074556616748) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 1004423675799896124) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283625) (lf 16375513144) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 819749701120606252) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 123159932829786) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 6272640657369000624136) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 1044946171204288568) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 9664004112) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 134155384815636) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 129749620490260) (lf 16980484325) (lf 16980484325))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 9298167905236374257692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798001593970114710) (lf 13557555274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 990883183661088806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 151734014066692) (lf 94568939282476) (lf 151734014066692) (lf 151734014066692)) (node (lf 67623924949035) (lf 117659421818926) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 1062958370959122502) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 120959433146436) (lf 16980599027) (lf 16980599027))) (node (node (lf 990895282853224588) (lf 864791194952532022) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 140750441922720) (lf 8855446081551400173658) (lf 140750441922720) (lf 140750441922720)) (node (lf 6912794663) (lf 120955406614536) (lf 6912794663) (lf 6912794663)) (node (lf 8658034753) (lf 8560262131081817030716) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764917767) (lf 3227955) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 123154966773776) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 122606553006116) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 111061680865316) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973579) (lf 3440993) (lf 1140973579) (lf 1140973579)) (node (lf 11289668611578869858322) (lf 1008906378532012072) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711950553) (lf 15570821224) (lf 16711950553) (lf 16711950553)) (node (lf 8121147479) (lf 115460130095146) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 1134996725959720976) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8265006138411358617658) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1004423677276291154) (lf 827427) (lf 827427)) (node (lf 68726792364093) (lf 16375513168) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 1044909887320743944) (lf 1876165) (lf 1876165)) (node (lf 13282196226605860044900) (lf 7969741114352389636108) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3187075) (lf 1098999263142838352) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188959098322862084) (lf 3506497) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167022219) (lf 1116978477548240924) (lf 129205167022219) (lf 129205167022219)) (node (lf 16309182611) (lf 122606687027238) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 9002893903664964468772) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 3195245) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138213) (lf 16643981352) (lf 16443138213) (lf 16443138213)) (node (lf 1810525) (lf 1044932977064927282) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 107764085456946) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 1116982328255512604) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 138551351017536) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 6567671468958578475016) (lf 1925283) (lf 1925283)) (node (lf 9335178535360133824700) (lf 846774591849726002) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953329821) (lf 15033720928) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 1004410478438940684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 882782497342423052) (lf 16846266603) (lf 16846266603)) (lf 3260685))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 16107724912) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 1004421473555382284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 1044912086343876620) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3227973) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 9150404801462079504412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832787653) (lf 1004418176765280294) (lf 14832787653) (lf 14832787653)) (node (lf 1990771) (lf 945846087204864036) (lf 1990771) (lf 1990771))) (node (node (lf 44532435656717) (lf 3285391) (lf 44532435656717) (lf 44532435656717)) (node (lf 134153036513444) (lf 95669054717996) (lf 134153036513444) (lf 134153036513444)) (node (lf 1567320846489067610) (lf 122608700391480) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 66528306077785) (lf 127555295051826) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 100066497314856) (lf 14698111123) (lf 14698111123)) (node (lf 12953559213) (lf 117661569302606) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 738665108095533064) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 103359462211640) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3359007) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 1117015863829921888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611397) (lf 107764957872148) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 14496235540) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 131951865233436) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 1564728) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315699) (lf 11140530214) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 119858310889516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 1004411581708681284) (lf 1810589) (lf 1810589)) (node (lf 1153058410315284712) (lf 115461338054716) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663781805736280076) (lf 927836092177694764) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 136354475212896) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 765686707202113544) (lf 15906676933) (lf 15906676933)) (node (lf 2023615) (lf 134148203872312) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 8264916043329066860560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929432590) (lf 11006631972) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8117315080136474017828) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3391835) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 864785690750451752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 189124053770326) (lf 778320) (lf 189124053770326) (lf 189124053770326)) (node (lf 2007283) (lf 882796791798988838) (lf 2007283) (lf 2007283))) (node (node (lf 3691175943) (lf 774708755769425936) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393267) (lf 7084387493895012302902) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 1004421477716131914) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16846315707) (lf 129755660517446) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 981884785264377910) (lf 778267) (lf 778267)) (node (lf 680003) (lf 9298240000213807661152) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 8707754990291166740488) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 1098986069003206724) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355786375) (lf 3309881) (lf 13355786375) (lf 13355786375)) (node (lf 25841543503883) (lf 9298086833846011674640) (lf 25841543503883) (lf 25841543503883)) (node (lf 50033618214931) (lf 1004421475165995044) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 127554355527716) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3162467) (lf 5301723143) (lf 5301723143)) (node (lf 16308953267) (lf 1008908577555300392) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 15839518828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 134151828045866) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994446984) (lf 878304192388087836) (lf 118757994446984) (lf 118757994446984)) (node (lf 68723570860077) (lf 131953878499386) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 1004423677678944344) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 129756868477016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564815) (lf 1008911880586788928) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 738667311078342668) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 9395699724) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 8560280160873489334360) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 155659) (lf 155659)) (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 1062972117002059788) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 11140382740) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3162439) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964965) (lf 8855274910680699322396) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443482329) (lf 12819185706) (lf 16443482329) (lf 16443482329)) (node (lf 7852679219) (lf 1098968476817162276) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512712200) (lf 3482023) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796951) (lf 100067101294636) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305051) (lf 122609640030264) (lf 15101305051) (lf 15101305051)) (node (lf 66527500640313) (lf 13556596792) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618171440365453450) (lf 1335336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 136353267253326) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149)) (node (lf 115457138689183988937637950) (lf 1062952873400696888) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 6862891436130552741904) (lf 15369281669) (lf 15369281669)) (node (lf 129757137682628) (lf 122609103093780) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726061) (lf 16375513108) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957921293) (lf 3244369) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 8265069172313467502620) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804250415303) (lf 14966816828) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867123) (lf 11140726822) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 138550008840236) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 1062972120760156228) (lf 778331) (lf 778331)) (node (lf 1153058410180968664) (lf 129754989428796) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 121506840682637) (lf 1080958479508570156) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 138555109113976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369543845) (lf 8117333079141820743688) (lf 15369543845) (lf 15369543845)) (node (lf 2105473) (lf 1044956066809086008) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 100065222246416) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 882810541331480612) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449927727) (lf 765702101975515172) (lf 7449927727) (lf 7449927727))) (node (node (lf 11611021453) (lf 3178845) (lf 11611021453) (lf 11611021453)) (node (lf 855780147877691534) (lf 1116987273641295912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777879) (lf 14966997074) (lf 1777879) (lf 1777879)) (node (lf 2040053) (lf 97867943788586) (lf 2040053) (lf 2040053))) (node (node (lf 1237139) (lf 10939924496) (lf 1237139) (lf 1237139)) (node (lf 138001260109995) (lf 117659958689846) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005191840) (lf 1062972121162809418) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9298289549712696230074) (lf 129755928952906) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319067) (lf 864793393975787578) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 122606687084582) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9395404812) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 945866977925791818) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 9298239956233342550032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512451469747699730) (lf 1062954526426628132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13577312605488510992464) (lf 972867685371543588) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 1008911876090232872) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 122607492333618) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130743) (lf 8707755008982864412714) (lf 16712130743) (lf 16712130743))) (node (node (lf 14496825480) (lf 927831143905607708) (lf 14496825480) (lf 14496825480)) (node (lf 68723839311901) (lf 9298239979323086733370) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 1099000919389798492) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 134155183489116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346525) (lf 13825761358) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 12818939916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355549880550) (lf 111060070252556) (lf 136355549880550) (lf 136355549880550)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1008919577168183374) (lf 1351843) (lf 1351843)) (node (lf 14698504331) (lf 122606686879764) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930605) (lf 11945787412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 8265006121918684200988) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184308434) (lf 1004410480452206634) (lf 134155184308434) (lf 134155184308434)) (node (lf 7718199347) (lf 9003074047650059616292) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 3277173) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 9150422824656682041388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 134155384815672) (lf 14832853149) (lf 14832853149)) (node (lf 113643749955258445145505848) (lf 14764703800) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143888187405) (lf 123156241842216) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091037) (lf 131955757547606) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 738665111048454152) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 1062958370958917688) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 8855139796094808195088) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970471896088716) (lf 127550328922132) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980517101) (lf 127550328602644) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997286160605194) (lf 3277139) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1062952877763674276) (lf 9298140883638609985564) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8191327264458147414166) (lf 13289119814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675405039932162148) (lf 129753513033766) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 945853788618670227) (lf 3506559) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 9150666019036560490540) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 1004418178912763974) (lf 1827035) (lf 1827035)) (node (lf 8255332443) (lf 13153992772) (lf 8255332443) (lf 8255332443))) (node (node (lf 990895282853224602) (lf 11678277678) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115624304800) (lf 9298167932724164952142) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274535) (lf 103363220307976) (lf 7047274535) (lf 7047274535)) (node (lf 8658067521) (lf 1099008059235991608) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 113259361976336) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 909832139095752740) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 103365099356196) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611119757) (lf 3318163) (lf 11611119757) (lf 11611119757)) (node (lf 8781505959233624260750) (lf 837769590141796392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950553) (lf 14764728412) (lf 16711950553) (lf 16711950553)) (node (lf 2007269) (lf 108863060230186) (lf 2007269) (lf 2007269))) (node (node (lf 12282159251) (lf 981874338628845584) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 138550679928886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 122610311200848) (lf 876645) (lf 876645)) (node (lf 68727329366109) (lf 14764703824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 981886984287633466) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 1004400582565707784) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 738667310071709708) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248821441) (lf 1062964968028782672) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 22541129293831) (lf 3408193) (lf 22541129293831) (lf 22541129293831)) (node (lf 129204361732267) (lf 864776894657396764) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134419) (lf 12819152934) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 846766895268331556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 14630469672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 1004413779524010034) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 1062942977796210730) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644179) (lf 1008913529384468508) (lf 3959644179) (lf 3959644179)) (node (lf 106115557187741) (lf 123158187999296) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892515) (lf 6051162634893771505672) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131196) (lf 97861904039986) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092321) (lf 14362894422) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 122604942196748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 127552744914956) (lf 7315742763) (lf 7315742763)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1008926174237950042) (lf 1351717) (lf 1351717)) (node (lf 13624713357) (lf 1826836) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314407980) (lf 13288128532) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476885643) (lf 3260747) (lf 11476885643) (lf 11476885643)) (node (lf 11068532865973856010252) (lf 113260167282716) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761367) (lf 1062972119015325738) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 765703201487142950) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 9150449846254446313516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843421) (lf 1044938474623066172) (lf 1843421) (lf 1843421)) (node (lf 141303956283609) (lf 107764756545596) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51131384569869) (lf 837764099630121004) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 131956025983066) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 1062960569982206008) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1116971880478474256) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806791) (lf 1004393987374891044) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 990910671452045332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731940491) (lf 3211609) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 13556768842) (lf 1777753) (lf 1777753)) (node (lf 16712114419) (lf 1062940778772758566) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243008891726479364) (lf 105564055560256) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550665754) (lf 123156980039726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 1062972120894373958) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980599019) (lf 127556503011396) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 12215148598) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 9150593986731289870426) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118569510) (lf 127552476479496) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8657969249) (lf 9002983988851651575868) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 131951059927056) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890756686) (lf 945860936114782244) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911055) (lf 11006509092) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973575) (lf 3473761) (lf 1140973575) (lf 1140973575)) (node (lf 11289920813158002606098) (lf 1080963973643681832) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 15570108511) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 118758665027626) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 774708756574732316) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 8855301948771138011194) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 1062964968028889170) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419804) (lf 118761349382226) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 12886237248) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 1062924286098661384) (lf 1613957) (lf 1613957)) (node (lf 13282160193960349040680) (lf 8560036924712169029644) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3219847) (lf 1099005860212703312) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 3522881) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 1134992876326158364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 1004410480183771174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507124990184) (lf 891802891542118436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 16443220133) (lf 16912449576) (lf 16443220133) (lf 16443220133)) (node (lf 68725987057755) (lf 1062947375842844722) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393833) (lf 11946033202) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 8855446067257749012544) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 630578718380752904) (lf 1990851) (lf 1990851)) (node (lf 9445872510601273245884) (lf 7969840214434912895026) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15100813469) (lf 15033983072) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1004411577950584844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 76971183112204) (lf 15906726091) (lf 15906726091)) (lf 3293453))))) (node (node (node (node (node (lf 548869) (lf 3490065) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 16644333688) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 1004423672578670604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 11006148628) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 7084387479601361141788) (lf 1417261) (lf 1417261)) (node (lf 16443482323) (lf 1004421475300212774) (lf 16443482323) (lf 16443482323)) (node (lf 7986913395) (lf 972867685371740196) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 3375473) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16376103076) (lf 9150368781461153497132) (lf 16376103076) (lf 16376103076)) (node (lf 12839492374438441861148) (lf 122608834625592) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 66528306077753) (lf 12616958008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 102265520603176) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 119860592590926) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 9126969352) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 972880879511109688) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1135030262339436640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832672909) (lf 122608700391444) (lf 14832672909) (lf 14832672909)) (node (lf 132507057873069) (lf 14764703764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 15944059559947) (lf 3539279) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884139) (lf 136349911810076) (lf 130304812884139) (lf 130304812884139)) (node (lf 103367511432038939215151126) (lf 1826872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 103365233573926) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558569) (lf 123156845821996) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 122608700489796) (lf 16980353181) (lf 16980353181)) (node (lf 1153058410315284696) (lf 118759872987196) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103914386186381) (lf 963864889196724268) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 138553498501216) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 7305676339897124077576) (lf 15906676901) (lf 15906676901)) (node (lf 1958111) (lf 972892974139195448) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 8855211853688846254096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 14966620196) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 8707610890496253411364) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743109) (lf 3473755) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 11543085096) (lf 96218744414351) (lf 96218744414351)) (node (lf 189124053827673) (lf 1826896) (lf 189124053827673) (lf 189124053827673)) (node (lf 16980582645) (lf 1062940778772955174) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659591) (lf 819744752043212816) (lf 5838659591) (lf 5838659591)) (node (lf 103916399583387) (lf 105565330604086) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471083827036192) (lf 1004423676739420234) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16846250203) (lf 13556645962) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 1008906383028650038) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 9298276029010826690656) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8707773004689676255240) (lf 16040911047) (lf 16040911047)) (node (lf 17249050849) (lf 9003056050843736145988) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 32438747488267) (lf 9150593946049359642640) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227757748243) (lf 1004423674189283364) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 1116994970222805032) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 16376127604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130803) (lf 801734197529428010) (lf 16712130803) (lf 16712130803))) (node (node (lf 14496825494) (lf 864780749122306076) (lf 14496825494) (lf 14496825494)) (node (lf 68723570860061) (lf 136351925076026) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1062968266563772504) (lf 1925349) (lf 1925349)) (node (lf 139105067180221) (lf 134154915053656) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826959) (lf 1080969474624847936) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 1004392886252634124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117024664621465828) (lf 103363488743436) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326211) (lf 9003056061838852423768) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 1099000914021089292) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 91264834125844) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3211591) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898317) (lf 9150422815860589019164) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443449541) (lf 1004400584847409194) (lf 16443449541) (lf 16443449541)) (node (lf 7986896979) (lf 8117540260117842952228) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724190736521) (lf 3506545) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 118760074313784) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943320) (lf 655416) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 548904) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 138552290541646) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 738665109437841416) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 1098981670956531768) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3178789) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 85771570872336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120959836651660) (lf 14965932052) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104396091621) (lf 5369167892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80999653353768227677749252) (lf 3342673) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 8855364982673246896156) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 13154902084) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867109) (lf 118758396592166) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 1405158271937331240) (lf 8265069181109560524844) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 778327) (lf 1098986074036666436) (lf 778327) (lf 778327)) (node (lf 2056315) (lf 134153036005436) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 1116987276527599660) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 8855401038958056620110) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074085041038983332) (lf 8560054936911655288840) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658067577) (lf 1062970465587003448) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 882795696314450053) (lf 3408175) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57727112241189) (lf 102264245534736) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 1004410480049553444) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 8707628904894762926116) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 3244381) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 1135001672419213352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136904298930391) (lf 14497079384) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549861) (lf 11408965674) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237127) (lf 13087408144) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 123157516910646) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 1099000918181838922) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2072701) (lf 134153975529546) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 12483584058) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 630578720997998600) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 972888576092667978) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 774704900767809564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512453668770955282) (lf 1062939679261450276) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13577380161132323242064) (lf 990882084149461028) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892722831) (lf 3506535) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 1135012667535654952) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 1004406082942500914) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 909820588586516522) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 927848736091652124) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 9298276008120105762874) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 1062977062656868447) (lf 1925351) (lf 1925351)) (node (lf 139104664527037) (lf 129757942218856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830173) (lf 13826023502) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 9396019212) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549880548) (lf 9395896332) (lf 136355549880548) (lf 136355549880548)) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1080977167783411747) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 122606955347988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792429613) (lf 458772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624254603) (lf 3162443) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 8855301932278463594524) (lf 59927477723173) (lf 59927477723173)) (node (lf 134154915823812) (lf 1004418177033715754) (lf 134154915823812) (lf 134154915823812)) (node (lf 16577896691) (lf 93469628776486) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 3309941) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407757334) (lf 9297996777246626889772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 882810542942093372) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 15570108472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537050976269) (lf 136350381572136) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 136353804124246) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564517) (lf 8117306057544056471560) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 111056043720760) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 819734300642836496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137633420) (lf 129749620613140) (lf 129757137633420) (lf 129757137633420)) (node (lf 139104396091565) (lf 972880879511109652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652997285959254020) (lf 3293523) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062944631225090188) (lf 8855446047466539712540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 13288333382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1675407238955417700) (lf 134151559610406) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1243008891726479364) (lf 3539327) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 33539064487979) (lf 105564793733166) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 1004421477447696454) (lf 1827031) (lf 1827031)) (node (lf 8255332411) (lf 115461874925636) (lf 8255332411) (lf 8255332411))) (node (node (lf 8117414157133615939724) (lf 13087653934) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 9150666037728258162766) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798663) (lf 107761266884616) (lf 7986798663) (lf 7986798663)) (node (lf 8658034801) (lf 7969885255928744820796) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 117657408552976) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412305) (lf 909817291058266148) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 107763145932836) (lf 16175194287) (lf 16175194287))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 864791188308672552) (lf 1466419) (lf 1466419)) (node (lf 1843417) (lf 14967079004) (lf 1843417) (lf 1843417)) (node (lf 2023543) (lf 111062083518506) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 1008895936393117712) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 9298276005921082507318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 134155384815696) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 15570108496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 1008908582051905594) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 1004411577682149384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 91268860657676) (lf 66528037642341) (lf 66528037642341)) (node (lf 9482761497348356702400) (lf 1044956066809086032) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 22541129293829) (lf 3440961) (lf 22541129293829) (lf 22541129293829)) (node (lf 102815948431499) (lf 10469310492) (lf 102815948431499) (lf 102815948431499)) (node (lf 16309248211) (lf 14966636582) (lf 16309248211) (lf 16309248211)) (node (lf 141303419347177) (lf 8560172045895129923620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 3342697) (lf 13892706439) (lf 13892706439)) (node (lf 12685041829) (lf 15033172008) (lf 12685041829) (lf 12685041829)) (node (lf 9224371956933029609626) (lf 122607492530226) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 11945836594) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107127827) (lf 1080953531236483100) (lf 6107127827) (lf 6107127827)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 6124949611188743929864) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345000124) (lf 972875381952938034) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319069) (lf 14631067738) (lf 1319069) (lf 1319069)) (node (lf 963883583311200390) (lf 1004406080392364044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 129751768203276) (lf 7181262891) (lf 7181262891)) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 1080983768276009050) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906611403) (lf 122607492284436) (lf 15906611403) (lf 15906611403)) (node (lf 13429788191944845590572) (lf 13556596756) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624369291) (lf 3293515) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059301) (lf 117658213859356) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106587207) (lf 1099000916034355242) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 8560054953404329705510) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 9298023798844391161900) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 1062952873400983612) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238745) (lf 108864268189756) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85835946946058649289785356) (lf 864785697394393132) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 136354072559706) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 6936723444023752441864) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 1098989367538040888) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298439) (lf 7084324422609508073488) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028197556295) (lf 860280998322323492) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 1098997064119549972) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049483) (lf 3277145) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 9298275991627431346204) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769431) (lf 14966931530) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114419) (lf 846767994779959334) (lf 16712114419) (lf 16712114419))) (node (node (lf 151734483853316) (lf 1335363) (lf 151734483853316) (lf 151734483853316)) (node (lf 94905178124558541550600218) (lf 131953073193006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 70925010313305) (lf 1099000917913403462) (lf 70925010313305) (lf 70925010313305)) (node (lf 16980599003) (lf 129755526299716) (lf 16980599003) (lf 16980599003))) (node (node (lf 270351) (lf 13087719478) (lf 270351) (lf 270351)) (node (lf 565315) (lf 9298239996915272777818) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 129751499767816) (lf 16040927463) (lf 16040927463)) (node (lf 8657969217) (lf 9003056046445689634876) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 136349106503696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513262256791076880) (lf 945846088077295652) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040911023) (lf 115459727441956) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 1135007169977434152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 15571083368) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986896983) (lf 120957688315946) (lf 7986896983) (lf 7986896983))) (node (node (lf 14563860617) (lf 878296495806578716) (lf 14563860617) (lf 14563860617)) (node (lf 35738222026781) (lf 9150449853951027707962) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1062972121699680338) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419772) (lf 127557442535506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 13087801408) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 76972189450252) (lf 15369543813) (lf 15369543813)) (node (lf 13282196222757368004648) (lf 93467883945996) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227907) (lf 1099008059235991632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8633913991695816810658) (lf 94568469331996) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832836819) (lf 1004411579695415334) (lf 14832836819) (lf 14832836819)) (node (lf 140753663541484) (lf 8707755005684329529380) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9346855575561) (lf 3260781) (lf 9346855575561) (lf 9346855575561)) (node (lf 12617924772) (lf 1008926169741606952) (lf 12617924772) (lf 12617924772)) (node (lf 53332555816989) (lf 1062972119552196658) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295513) (lf 115460666966066) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 9298167925027583557696) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990819) (lf 7231754255613330292744) (lf 1990819) (lf 1990819)) (node (lf 1056891) (lf 972875381953134642) (lf 1056891) (lf 1056891))) (node (node (lf 1319057) (lf 16107044899) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 1004413776973873164) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 972854491232010252) (lf 15906726059) (lf 15906726059)) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p31169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448e10a804521f215941175121831203a40f4511f8b3617aa411c87f104544260fa9108a23b07fc0b14ec18e820d4a0d0d0910341151e29585469c2317142f54ddb9c223b040cb8ddaa237194c3288582a2330e9c0a8831ca22f236c48ec91f123944562e285e6908f16b442351138f221e643b95111877e00fc09d8ffb07ad2c561e683c7092d2a0658a8a99151e0d74540510f82fa02fc0d8510d8f8a18dc3ba510b8a6e201487c86f30971442629587c10a8642241d850f3879618242c14b15a1e62c741af8b14a20f0124157822ea20b15cc010824686ab0e941aa5103839a075c0b1510183aa078c0b150ffa1ea43f60fb81d7036943ee87b90f980c6091a87bc5cd0b921eaa16ec21305b943d60fb8162a1e70d8c1b48b5ea1e30a6c6e750ef8e820d52876c8f50fe323543f8416b83fe05aa875c151064543a61e485c307f1409610b85c504850ede1d1820107120eda426d025109923b606f82c48d2316e434883110ac608e43f488ec86af0e941ab50e7874a1d041ab50e582fe06da871c60901420a0a169c3a905a543861d181fb0769437e6ef8de7052237da86ec58b0bbd436e167865f8cbe196c2c150d9893e131286bc211011209b21ecc29307b10eee3ea83baa1ab36cc0818de4a1a71e643c7872aa1a3054c25b5013878617dc80990ce87ab00ec1ea50cf8422023c13643d98b2217d41df8211011200ec136884507b1222646a8888a19b07340eb816aa197048c01e9043219340e409d481391aa204a7fdc88b102b21c440a4847809a08ba41ec56f0ae21d32402c5cf1ff51f8e3ea854e8287116c0f987bd0a5619241d080df066a235c46e8931121a2094426892f100a242c86282c50212042c337867104c216d402a8089005e17d42c3826d1092211c46a891b0fc6239c41e800f0ac608e40a186e103961e340b7872f06ad431e3ea82090771431632483a101be0b0a861c92912562422860c0ed022942fe3e483b8a17b192430a866ea17714ac3de845b0a8942e610283b8a16f0efc1eac59107a940762c7901ca16b164c2fa82110112413c135901f105d42ce346812102760b747e4c11910153f1639e87c30f553f0e1e485390a6e0ff22a8c7d50aa12166047826a8233248c42c41138232074408945518a6608242a84e799cf2165c2c98fc89cf339e42c78e7a82db05b47e185951fbd05b62c785911f8905a60b481cf02d942c6099847c862b0e7c18a50af806a0f5403d90ad8fda220a855c5a1045d42161cd9084a15300d41ea4ee78422084c77350a78056400c1788320a14b168415090a3809208ba850c873213f24c4426509d91b2206e495881aa1371ef42958647088a19c481288a28e7b1cf439d8582a1333974756824d1b7108be10a822e848b085c1224ffb842e3fea84bc3a30f9e0eea84ac24d1d15424e1d183baa123070c084508f8c9219c2846c64904660b12227c53901f2113a845c74308ee13d2844c87b11bf238446f5087873e0c9c842c1f50765420e1cf82330c920b140e38316a1030544100816aa0ff1ce40bc833ca0fb0e943a486510f5506ee10483ba837306e40e681baa0c7158c831861ea0f7048409e50798b1a089283bc5bb00ba0fb283ac24d20e7088c03e907190621fb649287eca0df195c33f506d852e089a396c7410f551ca639687910e5141ae3e28772a0d323f44195067805e040c05950658fb62202831c8f912462392830c7550d6d413e1068039209d417e334905d8be6186a82dc5f50526186a82cc20102cd20460fb81668fc3221c3f088110279415e1a381e8a0ab0f5430f9053910a23f648d88fc835706ac08880d6a0971d5c35b4845a0962112828c7e1122a1ada827c299044d413637b815d0641225e44b904b92462202824c595007e0f62823c6770cea1eaa822c1230279410e2cb8226a0831bdc0ae84b6a07f07bc0e58543104a24c446b503d878a1a2c091846ea07704f481cc835206f24144085035816e1c6e44b89230fe91c5e38b871b0f5540ce32a867ea063195c169502f812a035a341c5330aa1188638c87210f55187631085550c3919f633e87930d0540b62f9861ea047216449189129077177c811883a889f1984227502b87520b423bec5390cc2114a3bdc77b0f1e1df280bc06d0055001e0038003202d40a60a88162908314e422747e98fd22102449c8d51125409e3c68671125e40964988906911b248c44b47db8fb62232811c92311e140862148e8a9c9717d42f98e4aa03f248c422488f911e226280ac5f5202940763ab861ea037054c0f44eeb8bea17cc77548b58fc222d2479c5df0fbb1f74479488f8fba223a80cc7051bf1405e2f984089167226c48d88b2a02b23e430f501388121f94424489f912e248c47c42cd87520b323f2c7e5113d4046491883aa01f246c423500d8b6a177a805c10d20132374803c90d100940160ab815b0055400e0ac8155005540060a7814d00550ee61d183b89fff037c0854ffd8cfe166c3404ffb80de091a7fcc535081a113a7fbc8671262249a1d8c39b07613fd605681069fe7377c14c8ee29fe3373c73382931c913fbe14c8df88d63162438386b0844708341114dcb9e5a19a479543d3877e0f4a6bacd751fde00bc0198dca9fdf35d46c280391ae535d60188037007a35d27f6c29b0522377a7f5c291052e39227f4c1f5075d) (ReplayFast.packedGroup 6 0x9c481551c3a332244433751c19036209a411c8231259378614c8de0a37f05e439c833ea37b093408351bb834a456408451b982f2139a8dbc063048946d68a88544a12342440d251b38b8a09128d8c84b076146be28f854ea24307f489051ad8caa03bc3408ffd22ba11428d5c18109ed46a60b985010e62139a8d3c40d09ed46962c98299209e41a430f518f83de463a8d1c1f703654686206844ea33f1ccc49b864904c645c6483909f10ce45c4161519d921e19c28cdc40d0ce7062c3a584f68cdb19cc3c0866ca33307b48cbc7bf0761465607781149097201c43d429d87620a744258878a3271f041d851918c761b3c3b9518fa176463684e81a4a317237c42a518981da459a8c3c7c1076246168448544a307038422151818b3a17aa8bfc9050ce145f689d83d0a2f744ec35c5179819a10da8bbc77f0761244643e8910a2eb081c2a75173a2d2151a8b8c1c3067d45be8788084a2db191c338516b8a8a45a646f890ea2cf195c81551658cc240aa8b1c2030a9d458632782c4a2bf167c8aec5c30bd5456e08590bda17a19c28acd007103d455e2d08e10a2ab22d44435153a1861d8a8a8c763229f23bc46c514da176452e804810aa27b095473243bb87460eea890c5210a9d442e444882887b33c647678f0907b2379287dc1fb212543c602f806103d143ae1009092a017116c80590baa1b7072c47350cb821219bc85ec809122142d632a8450a167165489e50af818200aa854c0e10215429e3d985030a85426e32b82ce90df21bc47150878ec2163c3b14143874a050a83dc3a7214d40fe295903ea0ab0efc82a42d1842e0b4283cc3a721d51a461078690a0eb0ea486d5061842e43ea821c2132165404e1df90ae9feb00cc83a4fe9842e442a49bc7b1217924d62c790609267115484d493183d63fd2497c535224124ae047901292530a5c87848ed874223b23f1c5330fc5249610690ca92470a6485a491f877e42a242cc5f710b1246e3e9867e83771f440dd4915807a410a486c20d20f1242e3e090868357010c0d548e1807e41ea16dc21305b5087e106821e87670e6c1d942c387420b0a136c21104d909be108826e84d7084413548d583e23ffa2a2c52b0a890f9e1e083e687db0f041f64317873e0c5a11cc20f047108de1078236858b0e8416242c187420b02204c3c308110c661cf8318844b08341124221841a0882113c20d044d0b7e10982de91930e6c7f443af87360eba1d6c39b075921fe01f83d287a30efc1e8446d878a11b21f4c3c107d10fae1e083ea88d30f14234446b878a11aa273c52d09cd110e2988442902f21fc40b487d90fe21f2437c87f10dd215e43f8856901321fc40441cb91c2072a410c8e11041229647088a490e32384464480791c2201a0a5c8710295003e438800e907321c441c47ff90e21ffa3f9c8710fe5230646a88c08ffb23543fe48b791aa22da482c90d1215214e48688529097243442548bb923e22ea477c92b1251231649588c490d324ac43448e5926223923f3c9310fcd230e49888c2914724c445148679262219a475c9051229234648288d0917f241445f4863920a218a467c91b119d22b648d88ac9137246c44d47f992361fe245ec925117922ae49288aa90c32494430482b924620aa3ecc9230fb122c649188b08f1b24cc3c648e9926e1e32473c9350f192396497878c8b7b23bc2de456391d2158a416c8e70ac520ae4728562905323ac2b141cb9056072a412c8290395205e41681ca8fcf20940e5414b902e052a007c7e7001d1f7e3ef800e8fb31f64007506d841a163c836433d873a0cf219fc39d067d139629684e4894f14bc25344a98a5e12a2222c5310889101e1e1840688170f0c205440587861012237c3c508dd150e2958542a25307d48944ec1874a3b021ddc209077543e610b90f8a1a314dc86850f3843243ca877c3a521dd42ee0f990baa10b1f0484250cf8bee433a899c205218142c635390b0a0930efc824504f8b26413a83fc39d20fd41de1e09076a11714d48455031875240c2167c3a9059d0b561d482d488a714e4229427d843209f2140c219050109fe10c827e89e314d427844178796105a226c5390899112e29c844a88a314e4228431f874e0c7a191c3a706450c961d3832486b30e941ac4353874a0d4a1a8c3a506a1091e10b82468487085c1214249842e0922141c219050511f61e6847c8483085c12043fb87920fea25dc537097512e629b84b8896f14dc25b431d874e0c72190c3a706410bd610d82f4850b086414243fd87920ff21fcc3c907f10fd61e483f487ef0f241fb44b38a6e12ca25ac53709690ed61d183b48a9b14cc2a644f98a6a13e227ac53509e913ce29a84f289ef14d427b454b8a66152a2a4c5330a91153e299854ea20f0f2489951058b4e441a871c21921c516062c09104a08314dc820504d874e41328a4c6570d01451e08b806704890b4612082470b920b42413c8270395451601f83d6a28704f47fdcffb07ad210e48f884290bf247c42f51418cae19ea89fc1ff022d44f635a83d72277222448b51398242444289bc201077144d640989168c47188c3178582a26701bc2e783fca26303d4078802a87af0efc1eb512f803215ac117512d8ae60084122512b874e1bb40a88320a25314ac3e08542a24f389c79481971be544961d480ed2061)) (q (ReplayFast.packedGroup 6 0x87e10f931501654c7e42b88e8a63b0e941d49312a6370e941d491f490bb1a34090931b05ba2174409813aa6370cac98cc13b226a1ad298bc089016d4c563fc8832a627025413e5311807a40e609d903912194c3e2d9805707d94c3601e813b20720892985c5c307f54c2634a812908d94c1e11386b5260b23ac41a53038d1a1ad2980c3a707524bfe0318240a5fb192433752fb873a1ccc47252f98f7e471e0f891c694ab4be452a8b8908b2296a52ac45b08aa295297cca5d1716115c5d151db80820f448ed8222a5ef086410b82cea5eb1f4c87546a18d4a1a82979c7330ec54bc617581350d360c0a977c03d043d45d63e89174a5db081c975c7d10d054ba63ec880b027548560739214a5cf1e443d0867aa5cb08041da52e38066095c2cb92e180fe41c68388224a5bf42b41e9501783d204b480b52dd83161d2c27a52db8f861b1c393514f8f66453a96cc7cd0e4d4b5e07480eb005505f60be817b25ab020c040802aa35f080c3e391ae9097212c1d952d382e21ccc19e52d18702439a3f1c2090fc54b3e3d984fd0a894b363e68682a45307cc22b9228a54b1b940a48316a12f081484b51f986de098c8fc5133840a03b489992a4a597140c0d252c9840a0ed2960c2571cc944ce8998219012a081407692c121261e441da838506e20a0c2b7857925924b2c00892bca59740a412352c98086018c96190f8a58f3c6473382591edd4b166d98f1704b6394a961d00300560b8c19052c185a61e4c1dc8371070a196a95fc2e706a94af6800816294d72e945358ba8a577115455252b983de05cc27f918da31a150a95bcdf50532399295acde50532394a8b6c5d922d94ace95984bf173e13f45d652b3953e140c5cc52b19cc23d9414c8df0a55f398412c8f62a36b1cc48da4fef9cd23fbc7b952ad8db61c4a955c38721c104b6098812d03d14aa623884b2a54f081484952a5a0564a8e3c99092a543081494fc7d3212542fe1c490bea47705fc1bd81b0a3270e940bf81e8976f297c5d4845917192ece1408659247529ae22a8b8c94cf07d4439919294c7298c5e18a6b08ae2eda531ca6308b611645d94a6394ce1154531529d8cc203e4228529594be4a545d4529b8516310a94cce551bce0a2c768529786ba46fe13191bea52b116c5d25293867e4a3c1d8529184c60d7439c817923260cfc947c86910e94a3604a928b8bfe0a02944d0a105854a1e0fa9192a3731ce48dc5285974a297c22b8b8ca50707c486287bf213e21cc1d9521f815a373a2f7c8e5243d17b62f685650bdd42460f5880710424242940d20324ff402408452258f7a07cc9124825904a042293ec04301ad49ee23884b6a4f3015411c52778cc2499293ac2cd03be0c92939c607050549c63988762a4df055418e50e581aa0dfc872526d82ba12e2935c1530971453e2a1914f0ec146d63d991b4a4d344c41695267879a0f2c279526581f20b4a931c17f036942be29281d7029e05348d191e7215d498622790e322c9497e20a818909ed495e2069256a4bb1ec40f58615015a432a92dc18503d1496626684b8a4af1e3c3c9925589ee494e0ec88409047208c0d252518a3a153a927c58b07ad139e19f84e710e221b23f2c1d909ed110e22284430b661f94205524d88e24102925c5cf00de0fea924c47107f5491e0ba833ca3f70dcc8fd524584e2459607c9164a48702cc3ff888aa4831f744415213874a484a91fd14f0a8548f60ec8116a477182442051a78e7e469a91cc6370cfd48de40d81a4a46b05440b3518783ea461a919c0e9022948c645d88daa45f231446c522d87620694915c82110f548a60708108a44f476c1eb52258c8e038486551ff8f8a18dc83751fba3fe09c41dc81cd03a247ea85cc7d3217147de0b891f6a44705ec0be802aa443060c0f451f786ce47da85fc205217d06de0c081b6904b401c412521f920e19ba414c64901be229c451880910ae241c414521d8c92037c46b88dd213e401c4828829a18a20a408447798f221e643bc521b8ffe240a90cc7b506c2471a90bc6ef0f5548563278442a4271d141aa86a18d421eaa908c1fb0fa60ee2907c64f058520a6149866e8fcb1f94414520d807602da905c0df0c92432a904c36d0f6a0ec2903c1eb24061b8e1b386e2a40b037c08452038a061ecc2a252018f9244da8ffc2710f1e1e4c1ab81d9238947f646e8905200e235c84f80df0c92423c4768255021547ee8e2879b06ad47e60b891f78e660cfa8fac5ff04fd406e29b901aa3e71f4489051f18f6a47b28f7c7d30d0147b61d8876311de21d28f5c263067d1fde05b85df0fba1fda8f4c181234d45ce8b9866ea3cf03440d951518f7a454485d51e587fe110a8ecc0ad23b1478e3e3851f22e9196e16682d30cb60a0a8f0c59923bf01048eec3d1044a476e41c888aa3b3037c1318109218a475e84f8800a3ab077c0b151d3a0060c8a8e8c0e70889473e2818632a31f1d2c27c463383de116c05690bb231e23740e190070211031e31985828177031c05d802aa10f18e433e46e38e6605c41ce85030f6607bc29588d711b2219c40d88ef067e0cf40d181a50ec61d8484380890bea1a34090861b11f2407c08c882b04d60b74371864d11c9473622d9186a397054419051838c8e460a8e4c0df238f0ec4425810885e71d140c182f306b1470e32491c2a38b) (ReplayFast.packedGroup 6 0x127c64283cd216244e463c4b97807e3072391cc79266a322a21fc4bd0f2a14cc29b81d503ba1e8c29a85d3172e322421f8c81083a2fa40d98199153e2a8c55084bf09fa150455486c70e452e5e63b84bd0f2a14dc3d185d309221c8c9e58b97090a127c642443f98ee2f3429b81d503ba322421f8c8b260a12245f481b3190a066424f8a9e887f12f43ca87a30ba61aac3828723087d4c1620e8c810a6e14d42138c8909124c1464253cb99161c1464352d184e24b42982c49f09be2e4263bc5370a7232e48838c76987b066c3ac93a097fb4c1411247ed8fda20322a9c03d027511060f181d502ce44049ee93a50b664ed469a93cd0882048c2da93db0aa604ec81b8813110e245c5fe93cb091e4f7a5fec5530abe4d9a220c441007a30f2220c02d0b6a16cc9da8c7f00c6307401b803f17fa110442393e1819a02129efc3d708814f760f187a3064216cc2da85b122024ed487c8c7ea7b714dc29c8d07220e31ea99dc25b26752ff629b853917f930f629b8539187934de04a82808a7f354c29f8d36a017137c29f4bff8a72357c6a88d431a6a19a421d8b8a97d72fac9d58bfe9adb07cc8054d239ae235b43ad8d22a7b3353426f8d5e977f2efc55e53bd978a4ef45dc53d78d161ad27fac0551fe94f5644587ff267d2efe5df84ff1789327614c828b19394f4e21d93bea7a34ed462953cf8bfe0a0a61ec5b50b6630f48838c52a79b14dc29c85b50b6630548838c288a832a9c27f8ba48a7f14d429c843b170d110629b85390b6a16cc63e91071a4910fe29985370a5214d429c8b8d174a2e7c5cb8441087e150429f84e309c2129425190daa79714dc29c8c8b220e34fa9e4c4fd0d714f1e01d80b70ffe222c1eb53c58bfe190a9e1c2591219345e26f8d168fc31f841e953c18a6614dc5c9845517294efe02e85bb07d54e8634593a120894ef622a8baa955714d429c843b09be2aaa9ddc7df11364dba9dcc68d0d6d4ede2b382829f8701947e15035a06a102a9dac5370a724e4a9d9d051110d4ec6090813a8ff702dc3fd9037027d4ebe2bb847ca75b164488853ab8a6a14e49d4c0a10c12105a9d3c67925752f8e01f8be281cb006c06b40e381c603943ec53a58a6e14d49ca53a382764e8689a86b6a73f21fc997d32f1115483e073920ea73b4e5424c48bd917a220a944c0e70c9e4a228bfd17f07654e6e3de845b217645a68b48670a2ff45fc43c53998fe64d0a992c5370a6a046c091812118062fcc353847c91eb4c9447a539798062fcc9cac3cd21612ff65fe910717d14e4e03283f6a7231d2c0c58356a3db1ed439891eca71f17cc9b6c59126d94e361be90eea5774aec54e4fc98f961caa396c7c50e590b7e090868d02763f2416f538ba48217729c4c58b270f1c3412985dea6531624994423780ba08da9c2c29912294e0e2b0846ea64f413c04585f3264d40ee14a903aa6ff4dfc09e53818682438a9bfc46f1162202a9bec19720894dee39f84f0a077065c81d8226a6f30a042b78244a6ef10e42305375820602e29b9c2b705760de4142536f81164dba9b8c5b300ae0faa9b7c5f308114dae8258197122e204c82250d78bea0a4c86b52798b6a49e29b4c5b30bbd4d0645c932f902a04ea985d0c9209d48b63cc8791244f1b443ba521984ee061c1a851dd995e310c2cc8041244e16649b44d61a4121f9c4394d2f83da48b240ec1a50e2a247440e4d178252345a695c5990082089a68bc69508dd340e2cc8c9380820f5a636c5f50c3d248643e892098d323ac47f4c5d8f760eca58bc36d162d315626f846e98a307c490c4c4d8fd2222a5fcc5c3265d15665fc8559188530969b589010c3d156662682f7184a15649918caf18323324655904b26d6245a626c2fb19cd30966128ce0987f0a8498e4c25a20a2fb2608c03f02462f8e09d9037110e41222acc5590b2a32ba2accbf926460e941d38c2519ce1a7417a82fb02363174608803f0b1616442ab855918ea083c1d283a70d3a0bd400e82fb18d22f8c6369341187e04ec40588b108da12742118c55011e1f6402e930b18a1309662682fb1a5d2fe663a91dd0b32165c2c98bf91a5e34ac17c93411a06345c6128c93049600f46b0828921924bba9b4c041044a4da463a536d87ae414c30d52e180aa093497051dd994a32bc63a804123b9358608d8d60968b0d9c5a2536b91124122867c5f50c3e0d9c867504b8d16412a9b4c24b1949477612591dca6cf1c1c35a5341874a0ea42ff9340a6cb022c26f840aa6c741a430d536180fa43b42ee5349a69220da9afc5b30bb94d7605b921b20594d364478408909321243fe931698eb4d3463a535b824604ea9acc7f100fd4d5e3aa9332a6ab15dc1424d6182460e941d3932305ea1a746b0535385760acc2ff8284908b21141eb5351a03e09b29a7c2a326354d36980934b83c2074c0b153498fe24d0a9a3d2fd109a23b29a2c03d04ae4b829a1c05700fd4d0604a8284a67f0224059533d8c120284142533b8066243299cc5f708114cd62c49334a66f14c407381caa073048481c53358d1a4ca2999c593044e41a48165327905e20dc419888d0ffa23f420480b308b2186a915c59900824c9a0d1d22b03454cc62d983e6a65f12ac996c06507f54cae04785f708154ca638286b4a64f489c113532591120f5a991c3a5074e4c8609986a705e9))) (q (q (ReplayFast.packedGroup 6 0x1dca23bc477081a13c2a20c5f90c8550fe0bf837b05c20d52a1ec525037150ee10b821b063d50e63018d36a86f0bdc3ba54358b7e1792a19c6cd0e4d196632e8658a8431334a10543185d20d52a17d42d0b0512ce0bf938c82b7132c23984b70966056c1fc542d879a0f24259542b84360f343538582a8532c9c22a8b20936326bc4d88582a84f0b948e554258e7205e427253e58432085c9f25423a00a12e2a10c47321a149660a99258a83f054c266927aa47f026414051aba47e4bca8a3d1b7228d146e28d91aaa83b201c436541b8f72151aa0cc6310cf9505e170904ca82b05741925211870e4842253c149094d10f625e843c9487116c22a8a42a82742742a1541186e2503e17a8302a81b0194226540b8a1a1522a04c7a10f261c92894c50306da44a28c2c51d0a9123263e09185119141c63de854680f341c403c50ed80ae43b49af53f58daa4fd2a03c12f03d13ec63ad87571f611d463a888e4a80b057419154038082089211bc5bb046d23164628874a80314948d153ff82e6208c93853fd8df617b29edd3ef00de4f6a9fdc34106054fe60508416a7ef01ac12353f587b616ba449c09311254fce28b8772a7e3062c1ac53ef80de09121d7c3af12421c529f6c1d927da0b329c4c06d095e0fea072c01101c9313662693889127069c06b483f907e224c83b53ed868e027432d5129a252422446450eda1da01f29f5c02301ad02e62918772816b02e400180b4a7cf00d49f3510ba21641229f4c06521d12cc622b8b30a7cf01f4856d0ad123d4f9607682cca7c707e40d853df807e1a3485953dd80ca0fe29edc6611a814e2e9c583d6a79b048429f53cb859209fa913c79b0f26489a985c03926154b3626a92cca0f715f483d53c18b2241529b3c58926cd32260f88c88a07700e481d536b8b1e4daa9bac02f26e946d627e91b4a3b716648ed5039807a40e29a3c649268d4ade95b8f6ea44b116491252cb83de4b2a857c1cf215d470e3df91c2a33f0d948cf51c983e24722830d30120c11f560f987d497ff13fc5ff53a7807a08929c4c58b22891cb61d2872ca70b08349c253838b6a4e229bec03726f94d9601d83d6a66f1644816505f8b0e417a99ac4d902cd4c161d09336a5a708040b151e78a4a479a8c8c5232321473e1b791cea39b07cc8e6508d8742423292dc29324b549e612a9278a5830d9c969520983da4822901c1ef2405469e28b91a6a3d314648f443d5877e0f5242cc21110b106ee1d181ba922b083448a508386561b7484148c98f822322855c04521554a36154928ca57303bc85a43b78f920eda956c1cd03b20452936c58b123d496e04491518bea09aa86cc59507ad42c620880f30899402e37b926c9ad7167438f8e109acb16fc2e087aa9ab7140c8a84d59812a02448154d559736296422b8b8683fb07f42a5416583ee05926a3c1d7039e06ca6a2c601082d35062e383f89a3701a40f44c9f84ba4b02644c3ad214223b2643c53901de07a25d7c4bf175d196632c858299071434206854fa4ae153c0e681d109ee1e6c42047d581be116c93f90ba8a9b18543d8866e888b038422c86470889082610487d50a99320604a8282925f07fc49792d50a6a496a63cc7cf21d5319e3668728980f191c9cd4bff82e62ffa602c1f308ae4b3a5ffc1ef03492ebe3dc92ac953f238c43e9084921b00f49d0470b9a9e4eac64f453f8d1a0b72294c5330a6a2e6c550850317410f9e63b81d503ba1c2c48684890a7e0f9c6028d59092206cc60e8d650332174c6a98aab0a5235121f3c90d09122ebc1f384911ab50f9e63b890d093e30740918491183a110463b890d0a7e2ebc29b81d503ba301c0d98a9f032e346c17e8c67006e4c2c09d8d6b1016106c3ed8d471aaa10ec1f34baf98ee14fc5d7849f09f614dc0ea81dd17fe06cc54f4bff893e14cc29b8535172213fc5c94baf921a1224666453f921a122463b84270a7e10743d387950a6e14e42e984290cf22ffc6aa8d5b1a8e35ac334843b093e2eba5ffcc790f4e1e542e9867907c214dc29c8bff093e137c5c293c11a8131e629b853518f2127c5c84c798f4e1e542e986790a6614d46af8d510cd214f45dd453f8e1624342138d65083a35142448d5909be31dc1f0841d0a7e351262ac12318a924364868c1c97d3127c984490d9966162c01f83d7111620e45f493a505f631e40918c61121a09646864c798b1644425f4ccb30b16444408d89f1179b048c0908cf893e314dc29a87238d3611f2385c70b091e32ca385c70b09063332385c58b183a1a3e01f8123265e0f5a21ec7b92571038e60e80e318fa162c21e443f89be4e0c9b240e3887e32140718c870916322463b81d503ba174c641900b190210745f481b3033214a63d387950a6614e420d93a7154511ae21d84df170d10fe0718c87090231f42c5848118fa10f663c911081c7038c63e843f1839038e60e8b970b1631dc5e683c1088214cc29b85290a720f5c440888b110e1f6c458881511d622fc9828c8918f21c8c642849f08da11ac4f88b8517260fb4347873501c6016c09b90d90e1605cc0f781cb0fce239c46b843d0a891c8e29b8535079a42c4243872298f314dc29a8123024232149ca8c78a60b2e5c63b858b07ae222c40a88810fb6110429985370a6a4c145c88b9307da13fc0058136a60b31dc2c585370a6a) (ReplayFast.packedGroup 6 0xac217813309ea3512a97d4731fe642fca7695172a5a0204041815f03fe52ec3d487a7021e521c0f494072a56198c9f686d3060d54b617f876f060554ae3cd87a70f261e8410b9061258628244c8832d13bd53b633a94ecaa532e8c5ce84ff1549545ea398ff31ba654a43a78e531e2e379470b95171e2a163401c8199091e3c6c24093a11e21545ea3981ff2a523fcc164d2330591374e3b8876d060d0b267298f171bca3c242c680391ba6545c44582c910723b3c1458226aa5351cc021811102be0204a4384292a4b3fcca925527849e3a92a92d5170f361e9c3c987a1042e41842e493db05924b0c1e594f8aa47171c2c14dd387ae340c01d8dd2aa43186482983d0aa3f186445588faa7ab00ec9ea83d6aa2f3c5c7298ea52a2e3c22722c25304b2391275dcebb1f5a093c737551d9ec61c243868f70a9f33c247858e531d9e3c3c7868d030bee023c21d94f89fe70114a884ff19fe23b1c7f9828b1bed546e2df859f0bd1248e76c8def12463972a8cc25f1087210c43b5517849e47826a0c0651a81111e2e3844727b954560318244a18343041225513830e529a058c199027a0034058517b8b2a00fc8bd5437a86e3caaa88c5a7045d543e72e8f57049e3ab2a1bce55049e3a9aa14c5c9048545ae3de916b0cdd378656a835f14e137565758afb06522b62488c911298936be6d98f1704aa3a926cdd10915ed3606a148b289aef35dc1468de09aef37541498e4c959b36bc1298d9a958b36041298d7695832b145668329158142563cd879305f650da763cff1051a3fca6e4cec7212a3722a86caf115ee115457c4b0195d62b1c1b48a7695db24448cb4adb95da2b6c1948b00a98307d40f78a9292232444a605339811e4ce28bdd17b07ad542e2ca8e92aa130cb41958b0aaa0f095c6ce5505851a3b32a81c5971ee509162e48244aa03162c89c54e5849a5392a7fc6691b7d53f61468e129dbb3b741468f64a27b44f46de94fd1b1944f6a7f913d1c8153fe12d824d1d654b169628c9f993e36f412c8d8ca9fb096c1278d9ca9f71a2c35b54f9912e1022a7bcdbf1b1a53d61468da2a9c30934a7054f39eb20a3476c54f18bb22e92a77c1ff257953b62df94eb8b3617a2a74cee11e560a247325227a89e48f408b8c8729012b963cd87930eea489c361911a94f32bb453c835f15c9539e57d8af7097e2bcaa72c05500f1538602a94e085930b24a3f54e38be63b5aa70c59300f300cc03c54078436501aa6fc03f2165087e044828b043d53762c982249b4b164473c4d8f9b4a0a346c754db8f361e4c05cc6d30171536672e82991bdd533e7f594cea9af3994770828d1edd5356769828d1cad3b5672c828d1da9534ea668a9316320d8c5ac4feb9fd63b8c1448e66a9a33b441498f2c9fdb0a3c7f68ee2a99f3b44796828d1ca95336a66836906be2c4aa66ca7f06ba2a225adc65d290e025c0a98b5a90d721ac429920ea997098c90754bf96ea52fc5bb54c99bde39747aa8f5b1c423d442cb81991219531e076913ea98b1efc1d954c39bea1c1c6fc54c18f7e19ba7b1cf131ec61c1c7b354bf88aa2dc28b9c7bd22e552f60fa87c10a8e422494354bb8f261e845b5c6c90e492aee206844c95172aec1b0836d15152aee5b5835f157552e6066843096df1cc40b9850109c921be901886f23ed2a3e5b7836106da2a3a5b7cabf06be2dbaa51d4a3060d52de1bc82f4a85f5084266942ea96b075c0ef80a320012dfe3d487a70c060a145bf809903d1468e0c091a2a967115c5b854b187260aeaa57c639292552b610c8215056552ae02e82389673115c59c54a9a67a0ada516c36106da28b2a53c37906ad52960fa8546a93f1e6c3c982af05561dd231ec63d0b051d76477875ca80f501c015510d8f36443431b949f2235528e1bc940ea9430e44183547185c251c41aa43af8dba0ca41d7549f8726489aa44c67529115276288847d092d510e3cd8793288546ae28191aaa80f1ea43d3812b280d2e061c882ba96ff02745c04b5b87f61132331c3c90cc52a5654a8b5b06ce2dfaa4dc361151152662e383fc8cc70f2c331949781de11325bec7b90f762df21d7c7bb075d41ce0199072a92b11d425b4b818c060a125aec5c707e92a5e5c08a9706ce2d72886c3930d864432a11d42d2845513e0e7944ea927086410a82b6a92328244fe84bf13e9523e3dd87bf17512cee25f8b3aa91b0334089548b85720d5414254898b3650d29f3c59127cd15f63cd87a10afa1aa423d802a8cc715cc33154878f521e9ca42c093012207a2a41c04b01ad415e3d487a728ca48fc82b548180d20fe2a3fc603050151f604e81e8a8f7135c0b45479975212fc5ca547785ee0d62a3ac21504360bfa0a4c4bf029240faa39c1ff23aa44fa91ec1cd24794e36170938d28e3075c190546f83b20d62a36c2190436278c9f889cca8d71444278544b839e512aa34c141064940fe27f8173207d519e28892dca827140ca0992caa8cb180c13f5463803603d432d5461809240ba93ac219042e086c93a545f89b64bb2a2ec9a31342160aa2dc5bf0bd151661019250a8af007c1fc545583e6115c2a35453885619f2a28d0a3045e0114089415986420c7c0ac8244a89f077c08b544d8196149495681b2a897077c08a544988e612daa23c6350ee5511631a867c8cc715e433154438d82)) (q (ReplayFast.packedGroup 6 0x14ac0e2845d0cd230da0e2c5850a6214b445488ab111a220c1eb8003080e07120e0c5310a562f942d38c0b0cd21174455888320922f7a054c0750ba608742d780a908562fba054c58500820f5c440888d0152107c65e40a98a6214b4ac2407599d202a466e859b0b421414440888b0392223441c807517ba2f4cac48bd908422f3c9c28bd080eb220c4558881111a14c42958ce32b12117c22e810300ea2f942108c5680eb070403a91e0838b108461541c1806a222c41c906d09f6221c45f88150b0a1e240e281c10f0614bc2958699122a4d1430a917b000a130c40e4699a5c63082282c585123e2f745e98041216d072644388d119c6563466a40a999d233742d08c4501521a64ab580411a06222c41c906d110e234440a80730a5a07140e081c90a561e2c08388031036238430a8c1b0a0a069400248e19a06222c41c891518351e2e9c28c1a815301cc3c585310a5a07040e4878318de1a64681956b1102222c4468815107233ec2cd8c37122a0a1c335890f100e041c49880a905160a5447084071936347c67e93811a9533ee6378d031102222c41c8815111a01cc61a878b0a6214b40e081c90f062454143866b121e201c0838931051602a414a88e11932101c68e8cfb0682438c6a44c6f98de35bc2d38c6aa2ab0f5c8aa84698a5a14bc345846898df166c2d08c6eab1b14b4295958cab1f025c015558d8eaa1412918c1032461562e048809710815626298852d0be6101203ec07d0fe622ba998c5310a5e4cc2ac3c259274d56160458406ab0719a422e55818a5614c45c446998a6214ac681869908bd55ae298852b2ad5023680f808d04da05d43ec46958d2a0b72abfc2a3251505ae040816a881717cc2055231805e01f2269c4d32aa112a68389231095155f6281836d239955ee3de8544919307d44645579808a018c0425577a8ca4cf44205571874e1bb43d540c78c4e031a037c06f2ae155d6101854aaae7178c2f08582aae3173c1fc52738de612e21a4c34924e555be2b785670bd54c1e2cb930681e3006c078824720611a7e351869f0f5555b637787ab0d4612eaab5cd030d321172ab4c5c5048d3fde7fb833e8d3322b444246978d321a5c3d5556783d60dbc05681a488ef1d0c23b556583e20dac1d855638f9641ba8b0c1f106ba0ec2688c0e722c1343e6888d0f03d15586327823311d9557e2cd85e4aabb329c65290468c7b1ba437385828c5718ac31e46238f96188c37386bb0e49556e32384590cdd212e0f8884aaab30544aabc20302cd212e425810aaaab1954aa9c7d10d01423e3de9552a11b17643db80df211e2134846470f8f6e116caa988db11ba2474482870f0f0e19c2aa9c1f308b6151aaa8c6eb0971553e0a98166aa9b135c0b3551396320cb45954b5baa262d6c12c82531c81552e2fe8416aa93172c3d555479aca1792aa2d0cd03652d7692582d30cc22d72aa1cd4702cd550697b802b2262018c169553f842e0b52a9ec017003e0212a9dc1f115d954e60f883b0aa6f0e440dc531f8a620e84327931f058954d64258108a36307c48d88106aa6701a4225553189ae07f629081fca8af15d4a2b410da3620432a95c9a1134600aaa93c57129011c8e24d87230925549618382ff0d3a0bd2a91c5650ade190aa8bc08500be019422855139e2e549c729406987f601a4420550f80ca0212a7cc1eb06de02b49ff54db8bf6190aa64c6d32987148c3bd54bf81aa06e26e5cdcb1e454a4e1c9877aa32f1e6c3c7867e8e7b178c2f0873c837f0d7413187bf0c92465c16181bf03864a4a8cbc84f213e21a4439833f037a465aa5dd20f242a229442a43e787ce337a966c203259904fe3e586808273048c9864005827e001409c548b8b8617a2539c36114e506760cc819d1c31521e1e49522a8932b8c53b835f15d54afe050933d257e00aa55eca7515de0d9c5704a9586c22af2545ca8b15292eee5dd8bc50a022ada84acba716ea0db45514dd59bea0a2c77042c9a8921e6c16483931baa07fc15d82b9212a180c08a92ad01da03a4a455449819a0b22a13d001125d24362cb890ca843162c9b2504b8b1e412a9b5c03726d54a460fa929084ef09dca894da58c1a3692a02c6ef28912df63db8b7ca3a3193c8e853cb8c064f2a9f7c6f1284d146e39f851aa7b71bbca1051e38dee5012867c5cf27dd405e1e49016a1830a448674dd58c820b226e9c1ff297d0b2616494da96b73acc1258e648cc73754317c62f06560cb45a345c98b924f6a164d1e3059118be5a9832716f10b2631a94730c5e42fc7f994ed2976530c16481ff0f42430483c8dd3232a51cc85f8ff329da52ec31794c3059243043d090791ba619843318081010607fc0878b5b280e54b26e9cdd51ba6543a860d4730102020c0ff94bb217e1e6c3d3879320c24304a958151290d530e0ff8429297f512c0b342c9a9da51cc7f98081010607fca9282c901d22d6c04a80971a8253e26e9ca6b065a52fa317d4ed2a2e52eca398ff30bf21d3c3d4862f0852109424791e30c6a1204956944b299207fc0408115190e4304076923f14d6530c6e98ee11d663994145952f84962b1a6e9c7071dca3adc734828b04a62b1a317d4731fe617e46e9952d2a5e194c317942b0da61262a97d4731fe654b410d8dd30102020c0af81ff0f521e6ca9792ad022a321c07480ed0cc6) (q (ReplayFast.packedGroup 6 0x428a71fce710e0a39ca51cca39065228da71bc2a11a6d382e7058e3f05fa38da917c03f02424e7a90bc7910f421a028f2d3cf04fe02641695107a19e20148b2904d220d450e01f9142a3b3080491a518f8caa52628c6c0ed05a545a60778506a2ab07bc27f8544a26f02f4a2542a98bfe0aa46404cfd8e7233f2861c1f3283541b626b9574a077430c3354ffb82a24fda11cc68d04713fb67fd80049bef0d6c7f690de925324a473382951bed3f9e37b94149093212486b44678b6a4e1a1e2c057078a1f6c3ec8467261d35be2d5822e9ad3178c31e4d678ae215a42f24d5d848e4094033902a9a97204c0024d498fb64dc269dc6ed20f104360f88369015a043269cc35f2331347e0b883670349347628093fe87e319541f8845099fb07bc27f957b245e139267dc27d01e655da61fcc3f23b933a643d88a508b2191c07091e501c2116443d8879100e2414084955b014a338e306843299bb14dc90b4cd58ae215a42f54cd181da332e0fc80cb022932f605292ca996f11c4a334cb18d420bd264dc7d1193318e433f44798d16048c98c4185830a11e4279434386860bd2637c1232076155c9bf4c6b8f6a05cc2808d2e98c7195434047cf8f9e44da499c0e1126505263dc814898bf1f4c89b4c578e8a50c2622d429204a1a0261bc27d013251f261ac32d210930ae125824d1b653086a838ea498371b243944c0b8c9230263de908f08b645a25fec7bd211e116c90e4bef83d647625ecc59317b11a56094869497cb1e84a8a832297bf10bcaa5843697bb162ca8540af8072089c98a80ae97b7162c2ca8fe697b300e414c932697a715d42b685e697a30864a9f4bcfa016433c8f14b9385c60c725c8d11b0cf52e1e01b8197016d2e163e5867e91e31c7c8c042dd864e08cc752419d833a37340cd8de6847316d418582530bbe23c480881190472002c16e49f783ce14cc0ea8539022a2952496c2a32a21084610880890fb1238614390aa91a704ec3f6807e915b14dc29c8742904710a433f481d8876127c5c247e5a486247a3c5c59717fa53ea237c68b08dd1b2e86780f900dd1af628181ef229d1a6636586bd0b05134688d8680880b07bc8c64003880a1a64268800283830be48264003800607023a1c5c307e91a6600185310a5a2e1c2028203080a14342a5450b8a2e497a261c1890f1512c6021958e88bf0bf417d83548893208c3b04405ab02000e22f84c3080a1e4c3c7840d0896210422484b103a2000c0b344c389861d0a001c40508be000c24692568987320c202c4050986132626881532aad081e28e82070a95112622584491081117e264851108bd1326264840488bf14ac28584c908bd142e285840d08e21a62297c40d24a9142e3a184c98a3a142c26485488a17320c2614505925a21f41d844f98b864cb20e2c3cb0b460712001c505000613e4a058505000613e429787910a1649ec0e7854a8a5f14c42978b8509f2320c001478b830a00aa27cc5310a562e2400184f908e21d0a27cc003081a000c28886988893076422484f880071014297852d00062e423c4c20325d5000e3c48505000612dc0e7878a8f1314143c8918488e71f1c28f85488007101428280030fca14742a4854b0f221e4c0e783cd0a6214b42978b91170e27dc23984b910820fbc3c447e58a0a07443c5c51d0a951e2620785828f07112c22687a103be12ea3a1c52f0a562e4a377c44b089a1e6c3f2469989e213cc3cd92528a9f062c8c745058a9e14b42958b9b0a9e14c42958b890a0a1a64377884108960764255851109e51bbe28286990f3611c4a3546998a5e14ac5c9854f8a3a134426185050a9e13440e045218e861d1c2c145078caa2102282c52f0a6214142068b850a0a103426495808a0b130c2688404898316549b2446981de114222fc52d17351016296852b17350fa62e086ef0b05072602480d6838b17f42c140b5915a2242054c839267501d645588988007000c03a859f0b4a02d433e8669015102d62d28ce2815314c4296852b17162e8c6418b9c80eb000c67480750b5a167c6358c09007216946b782990b0a14c4296852f0a560f7c054818f038a35a43aa8507119a234c3ed87ff016e4dd405a800917b603f41f4950f1a710716296852b0a3214845cd40a9981200e46b78299015210649938d4881533024298852d1ad210cc0548a9d081a2a82054c199186901d600185ad0b3e31ac2d28d6f0b0a33a4298852d0a56012c213841d1ad235243aa9589113a226444688d1115623e4283845f205a063c07e8287051a40bc64c4003996233a42c280750152000c0e483d1110207144588468838b220444187db11564cc40e28d5d1a76359c25584c3085a10340e041c58a6214acac140038b0a14c4296852b07a2220444187db111a22ac998845d038a101c20280030ac213048f085d92165130e296852f172113062d38c44838b32dc2c281c90b4e32f466884c10986071462f44c38082455466544c18a5a14bc25581c1081a2e420e0c5310a5e2e12054c07519d21614298852b0152070401d81c922aa0f5c44188ab08ba19a426085a718be11fc63141c199d216140e081c588d222d444383d0838333a403a80a9038210ac6748075015207042c285310a5607240e29049110622ac22e86690983357423f8d66839314bc295870507a222f426041c58a62) (ReplayFast.packedGroup 6 0x253e32b8be4921716d42c6824f0bbd21467a88f5b1c42249472e47638dd217422b9c0470109133e00c87450e9255ca0cec19d224d124e0f781ed03d6294a1e6c21b04321d2c1ac43cb83da07ac4a543c98a061d8a1e3c1df02cd0ef60cb8c6e804f1efc8bf401980320ef41e384db13f900667fb80190796124a010c45b241500665028019132200840138573048e0f347a483c7079226fc4a792b9224a27bc4db80e70c9e08cc1628851213e217c43992a5121627d426789fc879b0f1c4ef9089129d006600c802101fa02141e68f491b650f3668783c700e605a426d89fd079a456c249cf490926150a687c0271a1d42263e592a69a1f28141e387cb254e277c0108573048e44944c889bf05ba26da2bcc8790759150e3e08542877b3d242498f12804f0f1c7a484930042009c2bc8019225634ec0a88a05211205a41de8085050e44b40ff918901da0a0c1a58d0ea11313641e3508389b65562829d4a705e93fde8ad83c69e933d241e38021003202147f1c4d902d13d267f183c7132226fc1938f489fc70f1c0ff815126693d2684b89de96d71f0c5b54d6181c2115c8a59454985702b41318dde97fb30ac6104baf911a4ce258ac8d523ae23b2430c86110611dde3cd877687370e6c0b98d60953f1bb419149a381be4704ab346af806a268a356c6af0d5a442a0dec1bd1fed284622d866e92df0e243bb4543953e52921e6c94f08ae116c4f7896f14090f1e2a183c7079a1b4ca0d4a099d9e394c1468f1893f307cc5fe49d19d9e394c1458de48a870f1c1e6854309ae4dc24c1c7b32aca4224a2a496b86f20b8417f490984c621ba2a1ca1113fa25ac4c88a0903ee24242a181f52ad6277a484c32d065624244ef912d21f61e4483c89be8a872c544fa91450f66124c1e383cd13f213f42a188db123a2ebc3558fe292d725ac4fe87b3092607bc281854311b6235c42f909f13a20d6c1b7836d1212277c896820107721e443e9907920a63d244c15053921228244db8a05210626fa4e8c9fd13a2453c82989f8a29f0f1c1e6851109312746249850303de1aac8a787330e62274258ac4cd1629451628a9266a25f0dec93150c785ae0c02829c5030f66124c0f7854311b223bc39887630c1a05cc9b794129fc7149424c4f7d86d6442276ec17f28f92a5e06a95368ebb1d7446c4493879a12f42498edd0a3a524425e8f7c917b394c8ed8f0887a722f41e943cb87920f2c22a845b152d3f2e3df86709f730c9c4644fb783ee06c47c1c1d702cd3df61e383cd0d9a125a7a4d2cb13bd068e0d195389dbb12f458a4e0b8e621ed43b04ddb811600e42cc828b0bee0f5c9a8888097b7095c8f04b1587920f34a164695a51e4b022c0c0ad1a5d15ae76e8e608ab707743d545559cc2092c75743e58b32500a18fc6ed063d0ef68298f49162a431c17e86ab07ca4c24045803b014a08741de83c9079a0bec2aa8e0b1f723edc7be8123228a084c440888b02321f6440a869500ba04f418485811bb515561f29309011615543ff888b26c915569848b871c490f9686393090076022c1f293e10ad644ba1f2c58b0ab615541de83c9079a2f6c7f18fcb05f60f947c1456b8ad615cca4bc6390bd14f86984936f814a0f1c1e58430912f225c9b75309804205a46f890c7225e00649f04f4987963d22249c3c70925456e63c89dea07f1ecc81f41438286116c8fe43e582520f4c440888d11621f6420483e52611431e82990ada4563982829c3c71e713b1e3d99412952f27bca4b894e8c371644149861b20a6247a4d1d0ad00fd25fe3cc878f0e4d25e62dd94aa92eb1834763496f87920f2ca4e4965952e0d041da4909921244cc4ef495f8f6e038422c86470bb2456a484c9df076e277c4d19557129e13eca85958512de25fc100929f12f2116432389092596257a484c7b10a9a243c48488df11de42ec4ba90c706b60dc4ac18964ab0b4aac4ef49a393be555cac292cb13452a5e1008151152e0c825ffc7a1059d268e4d183bb129e542c4fe89ef03d628441b780ad09f6115c90188d91036347c5ff89d187960f344e8854f13f156161db89dea2b345645ff55838c2a4bcaac0c1cd0771555e4ef92ab2aad55de7f8952aaad70e1c1da555793be555c01380192596035aaabc3cb078e10ba371c6e32405552e3ec87eb00fd50b60a984b4899f1bac267942caa7f0d9c979550b8cc20f241e580f908a5541e1319498a93b195422552678302499aa4cd22923ae483a3bec0f90ef952560fb81b4972315942b885e1172151f60fd8387036951ae1c28c5ea8cf201493b53fba7f60c1aa18c1f723251b2e365902aa84f14940d9541b8a461262a0ac5a3152933f60b88cfca81719fc34093ff8b86447a894d12914ed1bde2e586f726594fde22a8af0a70f4b2c117538186c24bca9bfc4cd21a14dd60419426a4a719546a05221856e0bf415c45f98bf217ec3d54b6d8cae494a599c63f0c5a160a598c2c724424f3a54bc79121252a5632f85830bfe40aa546ca97152a2a341b68b6c952b0d7c54a4a47948e2cc459953718a3a124a95fd33d06f24afa9a2c6eb29294cc63d087930e5543861c590e0a64f1d5c8bd53198dda0c9298ac6eb096d4bae3e584d0a3cb17fc8f252e3854e4a2a965c38525c9497e31c8ff2a4ab00ec2c585b52715494e3e28680a487527424d4e73819a))))) (q (q (q (ReplayFast.packedGroup 6 0x250a4c3d4ab037651d410a82172a7a52b41bc9099061a037c4c389991312314405294aea95b54f4012801701ae085410b82191db239746f7909905162602a55d1f3140152968cf89489a37467c4eb406d80da346a8e3c50129f125be05691c68f931f24369896ea92b07e406585252923488c0d9547d81421824140522d83ee440c0d8462b81ee00aa13cc37d0c5609e49168582a8df14540c09494a8d3433c227806ea8bb01942b9514d88b607cc8a654158002002c09d54138aea15b42f548b7916e2402975d4090cf5153e96e84210a9d20fe41f89788b8f171caa4401980324baa9bac01926e94afe00c92be952b006454a540780325052599c019166518ae00c862a972300645c85269803249a26b4c0191ad11a6600c8698896300642584521803214821f4c01907d1130e00c84c289a30064268540380325502911c01924451cf600c873c8c470064311463d803218f28e9c01923a54fce00c9572818f006406353e1803253ba9c0c019280d2b9600c8ae4a6e30064a5a510d8032443295ec0192579196600c8658925f006449752d580324b520bec01902f94b5e00c92d6a5870064961465f8032197a857c019215d446e00c911aa0eb006483a4fc580323f12801c0192005400600c9000a00b0064802402b803200aa2c1c0190b05439629290e4a6df1d5430e5365a8ea3b041cb8962a6a351d41c2894aa68b0e244d95319a8ea4a941c988c913954a96464899a940f147483649f3940e27ec25f89f2a54751d41ad830d04c626e4952837b079a0dc44b089c5254626ea984c59120254a96a3a89b906fa272a951c1ed0a0231ac14991eca51f1e6c340455b83b6156a93fc21b042e4c628d5c1ef23553b1e0f78ec6a29f1ed48a7508986da4222687c3651a1d3f2e3248fca92cb08044b24c6b86da31aa83dc73f27e5056e373815a8aff15fc83d527589964d121f8c0f707e10d0e097834297bb16645ee52718fa641ba0b5c58d2b0d053e0a7816a972705545c944778a2211da662c003198944c600c82bd061a44c2058c037016146ae3d991aa8afb15fc2be421f8072087a82bc60320ad056e2b8815aa0f71bc483d4bfd97fa390472982511b19499ea798e5ca24f449c76c5263851637ba4d8c387133d269e10d82171fce269c4d5857f0ada15ec2ba84bf1361494631a8ff0a467392474b824d010a368a912c0ef108147066ef82891b9d45c610a821716b5452e3e384d50a91428694390a105893dee4e6817112cd2846295830d0742086c10b87c1250e21ec43981cb1ef62392426c6490f7a43144268a10a25b098c4e7510b92ce140c4f250fb93ca252c22b89e0837b1ccc3da9381037a47c286dd0fb0a06436a87dc97109fa25ca86dc501143942f639787310e6651b281dc873213e21ec1d080df03e223b418981ca938f1ed4a9c920912810cf619e89c7067d26c669d89b097a30c344f389e30c922f427bdc6d728d13ba693f854497a31ec45e84ebf83da47c2674c21b042e0c7a0e7c1cf07712f4681d9270836f07ec0db4a2392c602b44a449c784d21a424dac0a52215261688c89849193086c10b911886771ef432390bd24510ce62518952861b26d44e3830d27ca45c4511845724662562186c9c7136a0cec10d821704324f9497b909b059a1e8432287930f36256406c81d903a249d41ac909312921ef410a8219129607d4186894506ba3b6472e828d15d90c364a581f51292251c2958bd106720e4c4ad830d07222502186c73303ea0e7c29581712406140c46b88c910ce1f9c186833c86730e7c10d821704323dec77483391d7d2f461ad90fb238112ce3218ff0867726d419d89dd25ee086410b82cd03a24a8a19dc9c703e603f429589b52296085c10c87c1096633a486d917f250e2f4497b82cd0f42191406c92750676270286dc4b30436086477e83371db133a69198a00896726d44e384b30436085c10c92f721360b343cd946f13b1288e8a582170432426c50c44b38f8207cc8a5821b1446461c9438bd113a60f3450984ff09fa25b42598a1a97a313ec6744a23a296085410c835b17a2274c511899d295a0ad4052860d2449288e10a82191446489414882971c99288e10a8219051e0a5472649c7a25a26d48a58a152466288c32385310436085c10c93e525ee0b344ab91710f421e4c3cd80d903b2074493a8359138e275c19d909313c90cee1cf821b042e08643df81f11dfa3b64756833986720c4619d830f0622436a919c2170432426a905c6d7064945c689689b52296482c8b88956a41744b44da914b08b6116450a51c1929625241af8940a2ff47348c3917188aa25425e8c21b04320d441a981d90f362f428adc0ad06de31aa8a7c3612a71452e07c866117a145162bf856d0af615d4a2e512d936a4bdc10b8219059a07443c99250a24f37bc1458e5ca2171834a494ec1843608641c08ec0a1f70354a5650898a02382a7a4c3931e913fde05294929e93085410c86410569343e3d8958298df086c10a8302879b062c1e64b9b843608641be8ec0817700640ff8b9b01024b5405d923297370064089913f01d602ea529c2630c9245c43354a058f321e441b8958106a927f62cc94e493eb171487c44ab8956492a42ec03f0b2a21724f7c35506a2181c69b49dfaaf2033442349bf974e2a8c2808b9a936f492c4c8c6f720f1) (ReplayFast.packedGroup 6 0x252c1d8887b10e64c1484f92fb02820b1436b8313064a251a19fcf49128908260b8830d0c9251d41ad919f04c6256ca5d920f0f8e0ffc427909f10d221cc483833f1a721dfc3978739129619bc4aa860d0a1e13c410484830ee50e060ba8177070207ac18680df0a360424400909f218a0c3489691448a3700a400f8025002e02b4a954381a8ea0e144ee947502ea0d6c18680df0c9254ec4da92f882ef05dc1c08ec114190e06014801f004a005ca95817502ee069418680df28ea0d6c05692f917360dc44f541a5831e51d41ad830d042a009410c801712b60e041bb80d7128a252c4ba91c282ef0f340ba9475034a0de40bb41a5861a05d432480df24ba146c8a241778f6251d41ad830d12aa251439885010c2a454c49b4175a8ea2564500817702ea151c0d287e906f2275a3f4d4750b6e1fa41c2947506f227323f4d47506b60c343e09187250e472427d850309fe21ec05288a50fd2274c4ed89d5242a1f1431b873f20f60ffc21a848909e11fa61e68ec1144116dea3a835b12c64d941e6837312fa259c86d9186834b151c0ba8177140225643f481a512d207cca3a835b061a16dc43580ad240a401c46e887924064a1c4f589cd0e8251b22dbd47506b613fc2db9187133d069618680df28ea0d6c4d589d712e6279405683cd03d625bc9028a1d0f5a1ed43dd880302e6289c512881b0e82069431a84fb0d8e1dca3f4c54702ea05dc4ac9475061a1fa44d589d712e602b41e6837703d6481450e8a27100605cc86d88919036559a3f4c02502ee005c06b854702ea51d41ad8215043207cc3f4895d12c60f341bb897112fa25d48da47e983e651d418687e910d602b4902900711ba480c448838913b52246a3a83cd06ee2882435c99d079a26a23f4d4750b6e0dc44ce45b783e651d41ad830d015a4564902454782ea05dc4ac94751282255c4a483cd12aa13fc1b8947506b6461c4a5451b86f251d20bac17712b251d41ad830d074205d42a3894112a2255c0f78171070614c4073894b297a4a1c8c3887b09f6140c27f88a50396256c4aa921523a2129439f83ff0a35151e0ba9475070a151c0ba828702ee28043f4886b0c7216da435c20b12ce24f490389ea8fd33d240ba45b7861a51d41ad87c11fee47222a3c95913f50e0e1d5935082eb00940bb801701ae2564186854707060ce40ba89ab12e6098c43591f882eb0c34105817504c6257449d920682eb0c34437920f02ea21522a3c17712b251d41ad830d128225444ab894503de05c413194bb241e0ffc42a884f11be2294982886923a247ac3bf872f0e7215142a3895509f6129428dc4f108e2254a1c1c17712b20c341c18a15135625cc13181eb015a483c8eb920487070c3406f802502ee005c06b895928ea0d6c1c1851b12da27844d287c112dd146ea3a835b061a146c4ae899f0f8252f494391872392269c43d887309fe02ac4cd8807114a427c4ec88d48a3751d41ad830d04c6526490780ad213e299c4b34383a8ea0c341c4833912fa25dc4d94339861a08644b68c2b134905dea3a838702ed05d6186864f0e661ecc0f9852b01be0e8446f8807114a3014a2a9229215248548e8802f00ae05d419c84a311d2215c3f44339a0ee0fb42db931e82eb0f0c045947506b60c34105889511221ffc007889b016e05d4995886b23d505de500895928ea0d6c186817712a2255c4a585310c9e1f04a5e9287230e21ec43984fb114a48548e883ff06fe256c27e895503020f34279894908e20ce497d437fa8ea0c341c183970a3625244a2929112a905dea3a830d06fe27a40bb8a27142a0e0c1cb89d71356098ca5d920f07fe213c28d8869252e28720bbc30d28ea0d6c10a82190f824724052817714360e5c92889a482ef0c34a3a835b0f824724943887b100e23540178873213e22948c394bd0c9e48548e8920f1a22022c0bb84e10fd327643f4417780ae0f0ca3a835b250e21f43e081f30a560c3406f83a1041623a42519077112a2244007889b265605dc508903b137927a6a3a835b061a27844f58383072e27344cf82632976483c1ff884f0a3621a48df89e286ff0dfc4fd89dd0f6651d41ad830d250e461c8e4887b10e613f40528807114a427c46a87e9142626560c094008fd301cc1868215042e48548e8920f1a224cac45087e9213225e21bfd47506b60c341bf89e5142a1ed4a9c8873213e55844ca437f861a51d41ad87b306fe4a1c8c391c910f621cc27e8807114a427c46a802f13da276690a91d1241e5584995939911410dfe0f9947506b60c344f089d9139a0dfc1e6899f13c64b3c8da88d711ba427c803920f052648a24ecc9d9139227a24ecc30d0c9e42f43d9852b074251d436e88e90722215ca65899e9393086c10a89878d9a0c0a4bbc0ad2a0d2566a558987143252b4514895912ee07ac186947506b6424450f83cd13b21ccc0b889c913ce0e144d680ad23d6507490249c992b225dc0f5830d0c9e14c4a3a835b0742086c10b87b5138e21ec439930511ca050436b903b064a2722848c95912ee07ac18680df28ea0d6c0b987310a0242444f387b518d647c44b780a50c1a524c4d65091a8ea0d6c186838506e226b44ec80ad23d6424443654ad930e2564a55897703d62864a3a830d1e9226b405692051002427c907826306fa27624c3d1af042a085c4c3953d2132)) (q (ReplayFast.packedGroup 6 0x54ac0bb947507320f344b480250af6105c18680df0006086c00f82170aea08640f580ad1bbe378c6eb8ded087637ac1fe8fe7254608cc187898913320e6c4c94177a8ea0e641e689a512da286c4f0915b142505d64a68021000251d40128017070e0e141b880d702ea0ce44e9417588ae27ec0dd8a00811b51d41ad830d04c64a241d840218002253422c89ec800351d41ad830d02ea19240bb8021034a037c0c980012a764be494390a110f621cc43c8807213e241446a90c51f9600bc02a85f5052602320c9c1f301be1ef432488a7114620a442b8809120e4314162810b02124bf43388055005e17d4046c58704aa187c9ac8900800305d401081a506ee05dc0f9830d0f7a14ac3249183088a064c1c6800122d645cc27084e307050006186838f0802100c1e180df0416000485d914d0faa301c46b802f00ae161c2d988c30c3e418c47c8735011a0f142724001861a0e3c0f984ff09c2138c000922906fe401c46e907080030f0c0f9830d01be1ef4295864928ea0d6c1d08001181641c46b0858711ae47f40178057213e219c4728849067a0b12000c3e10f7a14ac18686490742086c10b84bd000219c4813890f120e1b5c2519305213e050418982c48003174c2c385b322e240b447c890111f61f6c3fe87dd262e177c00084bf07d90e3e20181f301be1ef432490c52932215484f88df100e241c8aa810b25fa19c4017858726b90e360bb81a503e605d43de852b061a085410c89f9243a151427084e306fe02946bb8383897a0f8418686490742086c10b93470cde17bc48786d709464c140a0831386260c9425c89c286ff07cc18680df0f7a14ac32483a124520cec41288010ba6129484f88e522e20b14189883e832706940ba802106ee460c0bb81f3061a1ef4324819310aa243c86292fd0ce2161c1bf932b0702227490e88d10a1215121bfc30d01be192442a82c5088a01748629183011e1ef448792fd0ce2161c1e1837f070331b444f932a86ff063c18686490f7a243c33885870ba617d442a82c50a560e8410d8215004a082c00b828705260a3406b84431ba245c4349869111cd0ddea3a830d143627841c6838f06ee26944b68bef13a5064e0f9830d01be51d440381090326286c4f0838d071e2694056896c832707cc06f88070212042c3de88df0a8a423c29583a123061114045837f094a072c0c98509119a2234205932b10990dfe06f864906fe241c84f90c5058a4cac447907686ff192497e86710816223c98741a5804251d44ad81a50712252a104c47109690696010895b12a205dc18681750c9251d41ad917f250e07d4576887b10e621e4452909f120a48549078fcb07fe161c1bf8941034a13fc4a4932b04c6223480a402182ea05dc3de852b061a1924a3a835b074200844a8820922fe52f494381f515da13f43a984bd10f621cc4aa88e5114a1b5c8e883e109464aa44a94209861a252c104894124062374482893726a22512010c17502ee1ef418686490cca51d41ad80df03e60e04259866f004246d44878907100e229484f810b005e146c1c1917118f22f4a28dc30d13c223244ec89ba870705dc0f981750f7a0c341c084b30042037c324866f121e201c085802f120e427c45280a522d6140ca3a835b236a45cc3a78665042a15b42bd82190a36190c7f8853b061a0e0c4d389d91335146e0f987bd061a12cc01080df0c9219bc4878807021600bc483909f114a45ac281947506b646d48b993470a7614ac143838b0b6e0e0c97d844513b2128c41f44b389661854306830d0a061f5405281f30f7a480c8fe9493130112ce30a830d0c92037c3de83830966467418680df0c9207cc2598855058a431430786130c2a1ef42958531114e2024085810904aa015449c851a8a630c3406f86490966215416290c50c1e184c30a87bd0a560e841059183088a0f0c047805d0a62095428d92290faa200427e875311ca110c37086df107d14c61868855218a460c04783c301be192416285b50ba6183c30987bd0a560e84105914d09fa1d4c8b8932b0886239c44c86d911e5146e436947506b60c341d0820b005e095442493170e661fd4473808d067912ce307861503e6237c40388a5259e042c084802f2306022c81a4383a8ea25b44f0838b13490cfe30986150c9207cc06f87bd0a560e8443d887311be201c84f908f0a8a042c08490c5058a1d4c0178255011216d419f88e487030c340ba864902ee037c3de852b28ea0d6c1d0957d2a764be48bf94bd250e428430a86130ea621ec439887911ca201c84f89050b7223548628fcb005e0954044833f8dfe1fda0bbc38307020c3419f80df02ea05dc324947506b612cc4b3897d2a764be43068615014a524c4ae44b3a8ea0e441c18381061a0cfc06f81750cca51d41ad82150ada15ec10c8643228a3fc405292f913b90e0e1c0817702ea0e0ca3a830d144e25cc1c583751a3626aa1c1c38102ea05dca989475070a199410a856d004a15ec10c801701ae12cc4ae438182ee51d41c0838f12d10e0619f817712d21d3c18680df02ea1924a3a835b0052007c10a80250432005c1cb89e92a764be430680a52aed0cfe0bb89412a62255a104d475061a0e2c1ba94a5128905de18681750c9205dc1c0895112ae25241048945067e256c3d8838302e20c34073853128ea0d6c10d82170796) (ReplayFast.packedGroup 6 0x4ef20dec1bd15510e6e42381e70a66075429c8429022a18e452a8cc6871f001440a89028707093c623437f99ea33dc21d8cf286ef4e54686433f81c2191c30a90ca867b063c002433983aa078c0b343138eaa1d64690431186260c449d58c9d18e20a4c6204311a7b20a641884313981a2f9c601828d09be2faa188cc5909be318216fc75527410b0600d808484d3066c68c4267a74a33c2105c7c52471073e34c8726837b526c54941a58dca129a0d1ca0528e20c843c781ce833f1894318858282eb18a431d863c80ef1f1431b910d0cfd00962ca8755276642da00bc2f505f24e42000c98d061a51d410b807700020e141bc8174800301dc4c681a528ea085401282170432005c00081bd033e0dc41c3896301ae288c0d1921e837b263400f8215042e086400b9232833f00044c6830d042a085c0cf828b1c8208cc46492a2833f000403b898d28ea085401282170432005c0cf837b01ae373c0d1cdd7049627420cfc30d042e05d64e688c905ba26e2000c077034a09a4000843928ea0d6c10d821913662674435837b06e225741c7899f18d614040b987b5138e02ac0d1887b10ea21c447791a9211224ac16f8ecc80ef0864186898d034a05d40128077002e063c06b8c2b28ea09a419a8399042e067c1198c791d4a0cac4d7419f84320c340d28175004a01dc00b818f01ae30ac952417580ee26341868215042e08640ba819f04c63a5c724824b1d9d067e19e895c82eb26340d28077033e0c3406f81f102ea02940839007100e21e41c1914f067d067e1868215043201cc0de8233049a067a0dec215042e3084720417580ee26341868217043205d474b826305ba4a920bac077131a0c3410a8219046605d40cfce4904c64a920bac98d061a08cc0d281f100ee09a4a3a835b04960eb4439886728ea0cd41d5839906b60c3410a821911924a944e5826312ea4a5c0de89c5024b13ec8d14077931a51d41c2839100ee259c186821711920b744b04077834a51d41c28391071e263418680df000210e41ad83a10416085c0b8817506ee24f40cf80a50582347c8dd8819103e206c00188671186401c41391f72582041c092826700a601dc3ef889b11924ce44dd91a90466278c2068eaa8583442c2808c8313c5067e0ba94930c1a51d41c28377217a26340d2800106b6085410b863913ce356c4f28c8313c614045e885d316b505d64c6856d0aea05d4a49949722e105d60b881a528ea0e141c8838f061a09a4000835b014a0ac40cf81751452195433e90331936174c3d687cb144e34bc8e48a2b0a7a0ebc188419f814a05c418681a501be51d41ad83a10416271c628887b10e6000c410880710ce1f9c0cf810723ee4b04092803100a6099c09d880b127e1f620d2c26928ea0d6c4ad81a526a20de41c887b5138e25244a0887b10ea07b441088ef06721834a4980a50626347a0d2c1a504d2256ca3a835b061a08540128219002e25141318949079a0dec1b889551282035c4a587310a0225d475f41a5842e08640d242699e9209a44c69475061a085c10c8b9b072a25744b182631d2e08cc464896084d32634a3a835b042a009410b8017031e0e4c1c48b9b01ae0f2c13481711ef625244ce8a230736487c6eb9007049615e2134d475061a085c10c8393173609a44a2894904c6069674b88c9034909a63a7947507260e245cd837f100e00940c7801701ae26341868215042e086406f839b18560f1413483c91c8109a6a3a83930e9e0cfc439909f061a037c10b83ed058223b41348649234a26b431a8eb487db0c341e4c23325490f166e791bd1bad0e6e18680df004a063c00b80d7131a085410b899d1446487c498824d1bad0dfe012818f002e035c4c6947506b60c3410a821710f60e6c06f833f243e02b41bf8dd7139a092c1d6433fa8ea0d6c19f83ad064e4c621cdc87b10da51d41ad830d128a252c4a4917723d50e0e13180df10aa21ec1c1438f83e207ac4b3438d8fa251621c1c2c30f0245821bfc30d04c651d41ad885510da0b0c3c291ea86230a1c98c417582e207c418680df28ea0d6c1d0821b042e19243df919910f621cc84f886711da43140ba8a210a5a41fc39c81cb062223940a0920b139505d6186864928ea0d6c6418a2708b605d48e64377a8ea0e141c989ea867f51d49a2899e867b51d41c889b128e90c4e000850306250ce6399800128ea0d6c1e4953f0627255c2808c8312a90c3e0ec81d1036506ee056928082eb05d4a9d41a5861a250c11989468327086c10b898482ef0354a004175861a21e44828fcb141a140c19f408d83ee550a014c1f30211008606f914c800300040108a00800305d4a3a802917360e4c1ca89ed228a273c4ee894d0002115c0f8947506b60c3404682630efe1eec907884f10d247ac94b817112e225cc4bd850f229500a60ba894d000251d4014837b072205dc50d89eb13b626cc22b81f1011a289c3d6912082ef27b48f98001129a115c87d89ab13ae07c43da808c805305d4186894d01be0004001947506b60e84014837902ee25b44e98a1b13c207ac8a7817110f6072c4108141032618e464d9493197a28520c9d14f10e61ed4186821b042e1e84322832525f640ec4e04177941a25341869475005227741ad89c710e6427c31c867d282626346749561137900a64a680010052007c012801701ae))) (q (q (ReplayFast.packedGroup 6 0x329c09b8ceb00ba307466f85890e0e4d9c00286b90d161a3440587590eaa04640f3842908010eb6653813700ba1e8c3ca8725183a337c27d853303aa077429a80a5033206cc1d685890e0e2acc9e48ab8875b355c1bbc5330a722a8c259852d257504de9da8c1d1226245c3ed8813079a0eb4683813717ea277c20e8c7b1a164f4c68441378a6e14d40cc8037026e4ec4091837719d90f3648b881312261f6c60e85370a6a0f346078199006e04dc9d881231a024e546b143cda76a34fc4ef841d1916355c9e98d4e875b245c4098913023201743ca8c1d19be13ec3d3879d000a06640cd81e7085219e41d641e780ba307466f87a703ce078c3d18bf705ee0c845f993cd0616038c8918063053e40ac120439b8622017466f8c4b189e0e6c63983cd088a2f9c60e819926ce352c48b439b83c60754189c48f02cd0c465cb805d19be162c1eb888711d60c441cd831307cd0e6e625805d19be1e5429987a30a6a1c946398707088a2e7c5d284fd0d610c4602e8cdf0b160f5c4458815079e0c4427d81e30f2a14cc0ee87a30a6a30741cd80e307ce1c9424c93b1274a34046768bd506421c1c8918b9f02ee15021cdc05d183a337c2c583d7111620541e784fb08d612649d29101276a4ec41cd8cec88d7017460e8cdf0b160f5c4458815000a066c17d93b105fa33ba1cdc8830fba2204808844104a6177c3838d011a7e0c2c4bc43139896017466f858b07ae220c3ee888b102a110412993830bbe31943838c73090617ba188c1d503c601cc0b1405d83c607540b1833900ba1204188831318c20e6c27d833900ba1204188831318c242ac54b848f0f3a1e541fec77309650c4e18883130a7e14a42604311867201741ed85470902123c45683111a0e34fc6148d3518fe00f4189824b0f150c4619c805d07b6151c188846b07fa0c4c287853e87fb00f43d181e306460ce402e8481091e34346b18c851abe165c1258755044a0ff441b88351066346440988eb11fa1adc25286130d0a33e464b85530682046c17a446b86220ce402e848109f607540ee85390c1a10a420d853f0366300c6a1846f1aa10c4610e833900ba0f6c2a38481091e30c423583108a8f1364708450f8a520ce402e848f0f2a1e7427d860d0ee6143c6a7870b083a17d48d28c0e8a1f143c48645298672017424787950f3a13ec30687730a6a137c5d044c18672017424787950f3a13ec29f860d0ee6130402e84fb03aa077462c841d0a5114fe02e853f083632fc66384df00ba075421481e70a6614d429c81151aa911ae02e841b115a14d429c8c29185e11ac616453f86260ce402e848f1ae230e4345853f18e2165c48694fb0332244c60688b1083a31546a6453f8672017424787950f3a13ec3b984c1a1562a5c25943138672017424785470a7e1d54260842918e20c4c15590aa8a7f151c19c805d091e30ec639853f024642ac6078287033200dc09e880b101e10fc3fc93170e15151e260805d0852107429f868b0eaa30e46a68123007a4d0462a453f80ba107419c848f115a14cc29a85391a7e355c6a784df087635545d880cb0a062aaa260c74f09f607740ea8528887f2234458843e80bb13ec02e849919664404260803f274a14fc680854707ae42dc2cc8d7118e642ac15683008a8f0484997453f8a6e14d42ca9049110e23ac5f1811b08fa15c434285690d6a1bec2f544c183c61e8c9d2832113ea308c61d8c1f182a1654185853f19261304609854717c114fe34685370a6a2204443811911d614fc35a811b0df6335423e4547a1560996155830080bb01745cb8cb280bb16dc02e8c4f05fa07543ca83b91a0a0ce438f81e30f4635ac191866280bb16dc6138339090634a40918d050a8e0f0410685531ad6202c81b8c7d202220d402e824b046e537497787d9057a09946968287010e4a2c64a45b78b7216dc32385991926477c445881506721c7c2ce84831c22183c337c55305f22f32323c33909063184609864582464e7a309c28d18d9183e611824b182909a62a98005024609a22f7cc6126b6304a2dcc2fd0b6f1b4c27d81d503ba06d42594547867222b4692854718a616dc241871f185234d401f8123265e22b4614803f216e34f488090ab0c7217b22dbc8ad1a4a13ec69f849918524e94679857982422f8a2a3c8ad1a4a16648ef8339115a341c27d81e30a6e1e8c29a824b04ae31fc5eb8d6b13ea4e741904531a72a34d2296c4fb0f3a1e54a234529836612ca28dc5c50bd1143e0c784b2862713ec1898d2289cb4ebc20b44e3807e3fb2270c03f0fc112d62ff876f054e190a259c5330a6a26fc29484ff09fa2aa2253c1030fc911be0cc843b1539102e205800d08dd12962cb93b8862330e41e0820d0f2a1e7427d87730a6a164c25284811876305461887550b761a2c5d08c3109be30b49d5841d0622305a252c7950f3a13ec3b98c3b0eaa12946194311862217d483144a58a662e9c29e8c2e894712fc5cc44458d161a341e4c3c918c1110e2f985f518b24eac62044038a6e14d467a93951a85100629b853519fe4e546af43fd852e088441a883311d623f41f6c6b70ac240721e6cc7319be13ec3d3879d0f2a14cc29a85390852316c3b9867918e229543aa866901962efa1e5d32526190f269d28c48878b10a43ca879d09f60eb63b985330a72331c67286690eaa) (ReplayFast.packedGroup 6 0x17aa2eec59b2915176e266924c80d701ac03381e88b93096c8f044a7806a129a2e3c037033241122dcc589201908e62c482388b6f0d2c0f4455d808a35ba2a9c5c90d96433a259c3a9074e12cc63a4547813a07a22a0c73306ce1af2110c63922f101b62c9822080b30164036453f80b2171a29cc059166114de02c85f88a6b0164a18453380b21882298c059186d14b602c8cb08a1f0164ab644e180b2551a260c0592909117602c869e888b016434b444380b245ba220c0592ae1101e02c8d6488070164396440180b21a821fec059202d0f9e02c9192825b016409643e380b2484a1e6c05921e10f2e02c90f68793016483043ad80b23f121c1c0590e2d0dfe02c904686ef016483e433980b21eaa0f4c05903d107560fc944c826f18f4393407d8876015c03e846080bb016410b87650ed218a487b858280b715742044059983a0f2c01f864500b233ac02e8cd7090e333202cc1d500b60f2c2ca803f07ae220402c83771945016644687db0a72440402c93e90672017466b85370a6a086c16b9395080234d420f859b08060dfc9e98137190a17fc4fa85c505ca160a02dc3cb0b2a00fc1eb8881111a14e4880805927d214dc29a805b03aa0e0c1bb837f07fa4e5a1bfc3390a6e14d4201933906fe10ec2984383879615e40ea83cb0b2a00fc1eb888511fa016409b93ab080617cc1c1861922f619949fe438383aa016c1e58595007e0f5c02e8cd70eae0eb41c1818f035e4c942704383875a04dc9d5860d110622ac445883907960f3c1c184311a560a9430a8539220201649f4833907960f3c9d584310806010c8178cb901fa0f321c1c05907960f3c1c193ab086242941e4405b8796165401f83d7111620e49c2805b06ee0f9c0ea83e287cf0f2c2ca803f07ae221c475805922021adc2b0844511c24f021f1c0a50c1a0f2c1e78757075a0e0c9d584308707310417b8c8e86ef15e41e541d598220f2a09bc1d5192d016e1e58595007e0f5c44288fd11161ffc29c83390a66022482d82930cca02cc07e8a5480b30ddc1e5803f00ba335c66f924f110a23f402c93ab083e0ff402d82530796162c19c8c9117ea04dc689405b80b20ff402e8cd7083e0ffc19c83cb007e337c927888511fa162c1f3805b1ae2303c38581378cd2416a02dc05b079600fc66f924f110e23ac38393670d160e0a02dc3cb00b615e409b8d0c8707017466b8059083e0ce41e5803f19be493c44187dd0b1611042ed94df0cd21a34200405b8796337c2c5868e80b332fc66f83772202016402d8c77049e4f4202dc339079600fc66f924f1116205444087db08820f8a02cc059220201143d38795067219e41e5803f19be493c44288fd11061f742c58441077e14e4672866920be17cc30c85db050e08bc2b285ab1f8633ac65c86ad0876285a02cc3cb007e337c927888b0ffe440465f8059220a3fcc5f88287055a022c5c38cac80b3110c66f837707062f2c19c83cb007e337c92788831156221c4758881111a1f6c2c5844106ee31dc1f3843b18e60fac22280090016016c02c932929be1adc20384e10bb240fc22e444386720f2c01f8cdf249e222c40a88810fb611041bb824f18ee0f8e21d941507d50dde1bb887f07950dde1f183770a7e110a1bbc3e311061f7428783cb19be11042c585dd188e337c8808045067219a41bb8ff3045e16ac6b844439116205428783cb007e017466b8c73090e17ba1f1d1010a8214b428784c11972151c63884430a1e11141e5859511020efc29b853915e22bcc4c583e31055151e287833900ba335c29c841f18b210ec578454191061f741e58cdf088243743838ca68a7f4404296d0ab06ef0ce43d387950a6614e457b8af108aa326457c433986720f2c1e7805d19ae354c246847f06ed14a694f86628a1f47841e544c1a76a440224fc06323650ce625e83388797017466b8cb3084a0f2a237d23505e90f2e3d387950cfe017466b8cb30796109c4fb43cb996611bc6a983cb09823542237ccb300ba122c66b43cb88de32cc6ab868b00ba335c2138c0122024ed4699849f185e048c01b83cb08d9130602e848519ad02be0cb8295015d12d62b885690bd112ce5a782331679129625f8b3b04662d32237c05d19ae123419c446b8206404a1fec05d0842335a1e6c43b08c10f2e0919340878b166434743ad9a324e94677439b80664b821bbcc2f1aae35446088d2686231a3418593cd20464d9a134c32d151d099e09188d283cf12340b341e38c4a19fa0eeca51145a29820ead3a5191d0466626897881c7168c25a405d983a017408c83e719be038c127858d274e4c3441b811b102627c433782688233017466f80e30b1a13ec08c8ca704b2307481c849923be099a09bd3a519d9046627d81d503ba307408c813717ea06cc0cc83771a1504de68a805d19be1e9c3ca84290cf20f1208cc05d183a337c071858d04b205ac81c930d106e20d4091881311d600140c78199079a0f2c38384290d721d5420040e383c607540b180e303c6075418983111965038e02e839b183a0c4466f84fb03c61e8c09b8d05093234c49d2832119e21a3418093671226245c08c8813279a0014185819901c62fec1559122826f01743d187950e4a337c2998535026e329c1d681e7031e0f342c487070d7214042818bbc879b13ec3ce8795181e10a41fe41e7875a)) (q (ReplayFast.packedGroup 6 0x4cca5b48098002400c19188690b771e443d0867e87833b9c44d8e431cfa3a347258e6b0b760f042c7875510110e0632d841d084e215c1438825091e120443c8f590702226e7ad8899807a164c113883311fa226477993571ddd22662c986130eaa3d521c0ce891d023a147268e8d09be0e0243cc65b091e21d615283068e3713642f5465b90ae524c350865b0e36122c358801b10f2134a38dc71b10ae10ca38dc85729261c6a32dc85705760de4a4982b70d42167c43a865b08324ea499e92ad01da0b4c845865e8cb721d407e885729620aec1ad84330a3a122c32d4895a6b63f3243ac85705760de4350859f10d221d444a80010e37215c15b82bb06f24cf4350871b10f1225642b828710a2223e248843290ff122c2194879808e0adc139900102ce074440f487589124c84181486982a221a2436ca0714a921ae1c292c890d32a7c19185c10bc9215e31c86b10bda4b3442b808114a9215e212841b08520a1c41287a39eaa3d1c3d18dee901f3d647ad8def1e464dac7a845098336001440788cf0a121d6c3ac8fde909f3c9c6f88f671eca4dac7ae481d90d22c82142ced51e89083e7318edf051a3daa105c6a127d20a142148427083a082c2478481041d082e358828500c2006c0238f0f0416020416fc81101ad082e35086b1003e04dc2e090790b7e109c836806101aa033482c86a10d62017c40f85d300e6295410587aa850b4fa4358806109761a8402f881f003e006c14282df10921c6c789884f0a3a207409bc59f0bbe17a43e581e3026d213e35082df050a212438d8f1327d21ac403084bb00be207c00d906d109e20762b793730dbe17846c08f0e8e371ac4350801d0036123c24584810866213c2b785710b82105c83c92dd281d0b7e1428825077a379478c8f1b006e163c38d848b09023c5442b82df1e211c6e78790ab050a4fa4358806109762094789871b08322a5c78a885720da200e29e8aa28e3710cc242881c877b12444018432850b4fa4358806109761a8402f881f003a006c412859f084a106c435828521560a8c7858de5006e1c6a142cf0b10da17fc140828525c618e433985e90ae211f4729803d1e2a3c346f28f071e22137c1de486d9ca600f438dcf0f1e1a379442b8ecf08764c5c38d933890d70a1c855928b13a1207640e8f0e90d3115c59348579e2a06646f248558b2e4e9a401c419083a1a84358805f103e42ac24486cd100617b2427c6b1003e167c2ef85e90f96078c426c4d9026d1a8603185c50d41212695a8f18908723f49b7483fa59a29523a9c21b0605083e7858ea51e32083c2dd8752826f1a6409b47539e361d4c78a482d83c6160a40ecf0b1e22207478648258b3e1ac40318e21087e281c52a882509b21ffc97a86631c2d20965038824905317ac2df867e904b4fa435880610976388402f8063103e167c7128e1d104a14f471384850832388c40e8e1e904b018c7068af7167a08cc3ff8b4e8d270a04349956e90470b241cc41e38ca2078a349d28b050251fc2b78b850bd115562aa8f1289a718e441193730f96209225dc59f09a61a4c2f584810b8212ea412c6510cfd208eab785ed0c724dca40fd0312a360b4a404c68d20c5196e32d93e90d6201843498063087e3d4c52b8a61145e28ec52d8503097e297c63c8d3b14a23ee4526465ba7d21ac4030869300c207dc02f85350a4a018c00d8a97266a42ac32d827d1db239746618f231ea60f340d392630dbd200e31c922108664cf496e93a89003181420b47ff9a7617ac2e090788ff71d6c30e47f785ea0c1c1d28345080d1fd67458e890eb639d23efd51907651eae3d587d90fbe1f8412f87e99476115c57847e1949a115c5a5425f864e08cc12f47df9672292a3ecd4b314a11eae84a8af714b62d3c5c48b3d16ea08cc327832719111e9e5308b8f08ae2e9a1c0c58f0eaa0e023d1c08b033200dc3fd479d806e1e5618590428f1731d41078ce11976334c673840b19911e060dc877f833a29fa3b9c67308f9133e1d284cf06711d4e786840b1e2110fe04086b0827b048c0cc8037087e202c09e47359cd2396c7338e411cc6397c107840a8e5b07a40af8494882b19cc9ca440b8b1e17cc1e184df0d1620b42b1889b116a102a051d2d7005611f405e84c3082a028a38bc3a30fa6101a385c41509e51ac62b980470d62123c35081ff0aea374c37fc0bd0dcb40040b346e1822a4ab409a92d68d6315cc02386a10aea07fc35885ed0d5a4cd236fcb2b164612fc59346d98a0613f455046cb830e1af60c1802a8d6315cc02386a10aea52542e085c50b7e15c42b781ff20f24a8435681670916120435e84290c6a18e408a81e50d611af695081ff0cfe1e3c3cb87c50d62033405d92ad0866008c27a84168d6342ac181830706860e640f482e725ad1ab689b90008d43167c2ef85e909b21f2c35087a128651a862ef85730b3e17a43e581ff0d42208c08a46a183fe077c99a447b88f6125234fc59f0d2e011c23446978caa516a349d2732aa2177a348c49f2ac638420aac15502691a160fb817d03d2043c0d94679884645a2337c1d123a9191e1d3815103d119160ff80ed03d1188626c86cd02d20c1c855872884bf097c421908488d311a4a8b461995f228ec57b846927ed183e1f4942283470b841b881a28bf3133480545efa1e617fc21845df8b3e) (q (ReplayFast.packedGroup 6 0x195ca0140f181e209fa1aec35d06d62a424dcc9b3018a0d524dac36906de0d8c5b049b393662dec1b28b588eeb1f143ba49b386d60d745b449b1991a0a4467049af9bea0a6c7b749ada90244fa0fcce551e5636d478f858d006643b2062c60905ce07e406292d707cd14e662b90f2849314e41244289991a0a246214295a532470414a828f1c912696143931b134926ae7838de5052a394a494c9291caa379c14c8f2c9353394c8f08f08934f3abc7b383111e012696646929b17d9267e2c585871e7d267601f8e069337164ca8149998bfa21024c9c40127e5262647391ca930b101c88f4981a8ee0e624bed0ab02d125ee28693a88c17182c2c14977813a0a0a4adc59b12b525d62f084cf075a0e624b9c5a1214525c696a92d7227d1c563db87148f5f1ee43d78bc491ef032405e93e08b3316542cc8da51d291d161ac874511ed1176222845d092d13862cd955f2a461dac3b384e092db0b841cc4969977e140c27e8ab092cf1e843c987269203170c939437786ee24024acc79912b1258e17192d6912b400444a48d191a214c24b0d28b11a64c6c07481e892bb38bc7d08dfd1f2e04f47d1495b8a6e190a4acc60b11cd255e02180970962401409684b692ab1d2c9f849538a6e1d324a8c63b0c52239a481c0bd019600ac1cc8183120515ee2bd856d0c852536817809506f609f24a5d04d249525262088840928f1f2c97549458f1e4a3a02cc05907f501ae035824092870744814494191ce0ce249fc067048d21e600d8878927b01641fb493ba9ce2bac57e912915ed24e632b82bd061a0ea43e5863d067124c61e58246921b0ce41e588e7048d240e173835892031d142c14879802221e247dccdd0de6160a47bc7490b0523a60d7902e91cf1bd437885828c0b181419c48e18df20ce246ac5ff0b05234e1a3809d279d23461a381e8919f1d9c3b58338919b38dc2b390a291670b24a20411783a6079408b48a3914622cc7df87091f7522ce383870d1f7922b60658608914f18f439248a5815a2a4a451cf8f1f161c147c342398e0e08e244ec8990f322daa44dc23118ea100418d85370b05226636487c30ee922560c181e890f30074a01486983b207440da480b8f321e3c39246098c12202c549460986d60da455441a9835a06a40f443e3a8ea03b454a8657231248f41f182a88a73195c6ac804328060ea4a3a82a90a72060c801812b13ea0d543c786808a9f025430490e30a9e105a42bcaa506d22dda428c44508020c1205ac0b508c120960fb901a903b19dc2cd85ff0b8a160c20089f5225617aa407c0ed022243e4a0181830c8d02a62c6935f015223da405c36f16f520262c5938a8fef196c52a47f5840a04523d5c0550b6a4d823d1c1ff0229092602180631a6e02542b7824904f91e7633c806e8eb719e49f447318d325022396cfc90e52168c31e42ed82c2057c0f44249a8ea00ac124818305da27ba38dd4510b425062358c6310c4a4fcc00c46a183b2073408a80930caa48f433e801f085a35140c58ccb03b60b24950839928ea4dd2339c7550eb63cba224c1730e62112232dc05f281914a629088008a132dd45a78329174913761d282e709771304015443fa002204220ac491060d0ef6a6c8f58841749ac36f413783a6079408a401f8d620204358805f041610a4212906d0b3e0e0400d86a1103e1a4c030801f2156209403987ff077a04dc0b3808d0b82080420a92db0bc2548a20ac41b0ba617b431a87ab224e1e8a1dec59f0d421ffc358820b07020074855848f09b21c6c2f68cd50cee1fdc181420b887e082a16fd097254217b2105c59f07021ac400d86a100be207c34980612156082c02383bd05be123c2408f591cba3b64146885085bf0b7c7f88ead2a5e39721deca070b3e0e04358801b0d42017c40f869300c242ac02383bd05be3fc41e0c81d14810ef61de80470b3e1a84358801b1012017c1c090ab091e122c24084d902c21c6c66a85bf0cfe0c1c181879706861cb21c0c20b0d42167c023885707020f04358801b087e202426c81610a520ef21e0c43f10ae0e041de919704161a842cf8001026e1ffc38b85e10cc50ef6503843f14a90e0642b820b0d4220949f483810d620f041de8415101e0bdc25d44158702215c9f488250d42082c35883c1077a08542428481026e105425dcead1bde3d6c3ce8efc882b10cc00d856f082e137417b8f550a123c8a1e0c0610976006c2cf8047084e107406a80cd214a0aac40483c109120c0420a93208783281c023859f270e006c404806109760f0417d849509b2198a1e0c301091e1b343698167039a13cc1a88f231eaa2a2c1e092b31efd0f060cd8a8b000a4acc4058fcf1fa222c468b438190ae0a1c350882527d2167c023865b084e107406180cd070220241e084890ce61fd415282fe8feb1fd401e8869105e20dc4588813112a3d547a88d171df921a601e82270b263d623face891cfa3a047428e4d1d0e39ac26f8be911664caa339c427083a011c2cf80c3019a20241e082f9084e1074023859f0186033440483c10d3a122436686d31eb2035420e8427050e21a417a86730fea00f42c98227106e20cc40988fd112a417433285ec8feb1fd47448e811d0a39d426f819b156921a6066801d0ae50f06143849507823f647448fdb10ea22621e0c287060e0a947ac83c10d4e) (ReplayFast.packedGroup 6 0x39e1ad8903061a23244fd898d137a27b44ee823301cd1c5e32b951488c3512c00381ff255a269432280830102045c90b92a10e2e11840354717822e485c83c82872896001c0ff92ad134a19144b0866313a10a2e6fc8e6905163b92350cf351eb638842bc8efc88c3085c0038635050e0c8496182e101d2332c1cc415b81064bd40ad8646822f045c00386750cee166c1438461088e032c31286a10d46086c4c346a38c7a133a350d2a707311a4e72e8f3523c21a4672e8ead04963c3a230d44b08c2045a327c6250c7a067c96a83390d4a1a8c09a446183fe4cd208bc0070c9e118414384470d22513c0ff811709820324a0992bc8d2307fc021810f2826056c06580bd073240041d281e88d0b3b3c7878ea51e1a17dc7854461800e1184327c677254d11862238007026e512c08984610c9e17ec66a94130d0a14641bd874c8c9f001c33b81371309118600381131152111c33b867528164ae409b944b050e0e644c283450e9607fc3d180e908c22f7a294cde91cae0a2c769446183ce0c0a223c635000f001c33e440394f629c41948a7487eb085434c428587320b841ac424d808216d41278808840b09543d5415b810205f405ac6cb07310146140809d05d9001e00385e100a2081432a8d411359014695c80072ac6178c2f0828713c225cc028809728fa08143cd86511a8a108423094ce80a301440039563050e27844b9866501fa0814a1c8e591cb6392403a926680fb00c423c4051800e558c4f080fd00a201f4867815b083a081422380b482b701f400385e10f9645a41fa945702b6078c9f94205970a001a03ec05100fa0a1412692b9000e558c2f185e10f960a1c4f089730cca03f48cb8f451fd63b8c33f8f2d247a194406580bd00ea3d3420e8d45084202d427a82050805093695c80070bc61f2c14389e112e6010c088810f0d223b8c6708f451d6a3fac33f8f2d0bee3d3404b8d450842032c35083cd25424e041264285800e558c2f1828713c20254349407d9eb2014600380510f9640cca2b85e107ea178c3e5867f0ca2056ca434051851a001cab185e30bc21f2c14389e112e64ae4028807d050a025ca3e8217040a409429484411a8a446c91e94cf0196108427a88230d4e0d62142c0fd050e27844b9828d00a201f420e912528fa279c143912528fa53d203ec28d00a2001c3e5828713c225cc33280fd0cfe558ca1c82851b46499c76b803300fa095c5044051a572001c2f185e10f960a1c4f089730cca03f434891970cfe558c3289439050a3a5c93394cf00a23b5c04b8d450842118606586a109ea4a84201d42b049b255441140b59e7e27a46df40758876118403a933880a34f4c21d80b4800f0a1c4f089730cca3354a09880f23120144025915f084e167c45480cb083a45d42f58e112236170448d8007080609347278e471cfe17dc741424d8c9e02f407e824d23a6198c75e8f950bee3e72126c0331d423bb4778824d00f9193e7718da11b8a17dc6e344039fb2372477a8ad314ee2bdc131850315c6100c57e400780a2167c70889e1084e45d48af92b9083a032c454880f050e25cc33280fd000e392c4f18e491c820a144e08e5a800f0a342c9864f29c23a7474c8e9b00ae001a327cdab1b4e36b46d485f308762a744da85031711014614389e112e625c4733880f23121c5c2e28205050e27844b9805113850816102914680a3278c38b880f231246cc02890cf257238442ce849f050e27844b989710cca03f498489e481cf039c32790a093cb36446c58d991b1e17d44f28d970842364c21d8b7113d72bc41968b8c8e2f0a1c4f0897312e21c5c73345f78bee27024dad51f08c11c5e14389e112e625c462189e3101e504c66a8665232e39244e18e410bea26d448d82050e2e195488d859d1cd2279410784211cb6270414293e9244d27962c887552a412706047843b269a4f4a4dac28713c225cc40789c312e2390407e89b529ee015498449719382203c8c491b3003a006c008941312e127064f289c1101e0a1c4f0897301fa270c4f4c9fd1d6927964079189050e27844b989e5093e53da4f2c9e1101e0a1c4b994f725ea26d64f0880f050e25cc50489b50cc619fc3d090789383203c8c49413138246cc008801b003a25c24e0c66513c20a1c4b9956f2826203c8c489e31382279407e89e7851a3a5c4e18055049a4f9a4f2c80f050e27844b994f693830a3407e810f093e270474b89c3008242dc44088830fb622ac230843927d20a149e98ed7012e4dd420b49e3901e0a1c4f0897324cd203e4f0956f050e34dc64089e1012a195c89285c5101e531a454c8a9003d26d64f0828712e6533c8cb804328261f140408902901f010c40748af8c0e09fa1aec9b506ba2a1c1b28a9a9153457c34f40078876118445488af111a1fcc003807a93c30a1c089944b21563fc449489e10f96558c33f81ff20ad2786143811321563fc409b944b255a19144efd56f247e1e8a4edcaeb297a2bda14bcf071ca60a5c78c49d98f962e44973867b0e4a275e328869893ab2fb467082991885274e13f827d0ace004c11745b7874e05742db904c939f2b7c5778329160527367678f1905223c1a4e5c2f70641271e6f28f1905363c1a4e2cdf729a2437a4e1d4d51e7d07e672a8f2b1b6a096c0fc49c1991a33841468c429377027414182810306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ac14c8dcc92af3fec40880ea92ab07dc887843e92a700fc9cf492f9cb2396c7208e5d0bee3922305c0070002182a481cea90496395a3cec79d057517be2bb85ee8c9f198c504864f158d105e21884170aab144421b434386060d0c18342c180260b02110c3212876400a003c007019a1554a258903044216ec19049038442086c00382e3017523ee78488aba456394a454c2b706820aea44cc7cb043619d44c94401a876474a1fac39311310e0609781e8844308840668006844310041fa800713ea449411094750aaa0aec15c8381008a001c2189197255a028495f801d25a9073e2f087cb1ad2073a370c2b311564d4a110c3f50aaa0e0447d82f7000e0114a49944b0442374c0ff847f0dc10e06003838111521f2c81948fb800e155415b83f513ea44943ce48d394ee2bf41b68aea915b1f2c39248ab869a0bfa453ca9906562a0a44ac82d139e100c56d91ab0651214675382531e5511860a9926b0f4a1182416c85110590ca65708ad506522b9a428cabd06da0d7c574482d94fa29cc53a481d85ce0d42407c4b315ed1eae8ee88508f3b0de43bad33d08610c161a683048a7314e499e475da00a12da3adc47109e51d4e0de836d0e630d7c5b4460ba236182a119caeb166e08cc5a346a38e7a1dd2252c4a50ca32d041198b528c47001c06694ae8aab18e400344bb8f661d742a24401a91a001a1fad087000d0fa647d833884171f2c5c8417d86ce46aa003c00702fa2b1a102c657285105f6a398083010207fc102840102fa127cab79569231203b44dd864682fb0814980821701060204105815107d20fd48c480ed0c8a0274497824302fa06349e7812f25ce0c821fac20b040a085c8db856f0aca26240a881ff0102020c98083f50c8e1e8c09784ba87eb46dc37a821701d24b0a1f4c1ff246a082e10287172aa607fc04083f508024a84003824704920fa42e6815f04163c4a200c2050e2e4c0404180810f9604fc2f0849f2ad23fec8c486450882181c4dd43f587ea01ba1f4d3010106020412382410ade46244dd8644840b001c89282050f421002102c20507d24bb2102c20507d34a8489280070c9e057c31187ff0646166c2dd42058c4642ac2aa86230102081432890e92ade504c00386df04161e447fe83e88ca302040ff92b90ca219e626684f88ca3504c07791692572465427c91ad0f221e5c4ab4401a54241e432743f5a32a19e433e4205a24a01cc003945f1a7631e420086510ca60fd42e9820487eb50241fa8b5a8c9f2c3458282dd16310a261448166880304fc85587cb0cfe10043d2879f18ea310c125955c88031f2c09f81e30c9e032c85585e10bc631e43e5800713421a8c6b4840112ea0bfa327c13f0f9617840ff811501d24ab4a2581370cfe42ac2f187310e3e1d4c327473183fe059a38dd1052279055623f81548d9742b479c43e383020f8a351c9a11059188e33e8b5b0b4e51422adc3671621111e1af8b1687c7076c2ad817f12a50f2e596836d14fd0a2638f830684bf097c6e182511d85097e12e82531b3d060e0c192d4841712f41054249aa122c741938b0e84870e9436540b5a44602d2102cb19158e2c14593825f161907e658c94bd164d044631186e916d5032632886530e610316118824300eb31d41e54007850e1c6c0038635088e032485c9475000e0a1c0fc8111247a513c102928d00ea26cc06289ee840b19dc2cd91250b8a0f8a03ac0c90222111c00384291e3a3c8c72a866501fa462476880751b6a03f486789fd1d4d04460fc8447019242e4a3a8111021e09241028289019602f41ae80810b67010c44a802a840b09248c4849f088e001c06485b3084608122d9c0070eb6111a102ced11e463a9c78f85f71e4107e622380070b66081494686a3224a111c06480070cca03f43ce81f8840b16cc064866501fa4624a7482050d47111c2d980c9217251d44a2923d289e26e2102ce551b6a07e42c68033219e081475345b3888e032485c88ad088e001c12484290192462408794750cca32ac78e85b300c60914aa980cb017a10ac9ba86d91e5116ce72a880f29d1092622381110192001c143928d0492449203ac4231e3e01d479044478226111c2d980c921724ab43d54051a47e01422d9c0070c6a001c06482950bfe2694a3a82870c6216cc33b8675103a44948f286a313bd16ce14380c9052a001c2ff88a7255a1994795894511563c7c2d98f1d083610948ba8f29119313dc36c45b38b6639546f38039101209644d548ab81920a1c14a80070bfe229c33280fd24a6554c7958f231caa22ac78e841b084a51a479494370e9522ae681824d11063a9c455937700dd229e668923f1995203e1268ea68f574f8c30446d9937e1b6455484ff17411d2e57e8af70a0629da365c6cb05d9130e26184f28d632bf41b58aea8a1f0d3c09782f4822f512c37040c9819227240038117019218943e58631114e1afc358415ba42e1caa00cc7cb242e00642d1872481934bd406440eb8732039e17091ca8193056c08b850f289e48f414380070c6a032c1cc83a5085645d42119169019218940ff81e90c8a03ac91f894501cd143e0ad811288c3143c939858282b7045c00382870c6a11840218111021e02f4040874b042e4c04800815b03d2234c168474b8102001c2159175084645a402189450c6a0a1c892928d25ea) (ReplayFast.packedGroup 6 0x40c2194c39124590a3e327807702e23c2478c8007232e1994147829f0c350a3e337910300020ae421882290a72028495f85c3200201c20b8cb0d0b4208bc009802d0cde40c47878f091b663a946f2805508d64c2403d85951e321fbc78d957f0ff20bf47678f07051e4cfa03bc64f0b424bd40038001014a25cc88282ab054201dc51e919702d2426c25e8ac117861d4c195882d0806273c19481711d8e20a456d432b86562dfa560d103294d1d4e97a8752947b001c00090790de2170406385ba91cf239c83c479da0f21bc42e0819f0b75193e32786390cde40c43ce864f02d212f4003800100ee2ff497a80c301a60354800816304062bac469874b1b35193e5fe92f50cde40c43278a3d0b361ffc33189a8947b2ff42188ac1142623ea327d2f50cde40c4ab78d370c9e19d42cd867708461ffca058a3c8c9f4bd433790310b7641e43274ac1a5ea16ec218907914262b02195ca8f04d20cac4538b4516912f0e06780bf177f400487a45478132151a5dec01527d52ee606880c120012ed6857816297631c1c2c4807c962726cc58c8b1306c22cb2358c6b1158d0f2e30483ca90531f44414496f81be25ba5cbd11b0cfd2e4699e82b8914b22945284b8d90822abc07b83fa97133ec47da87591f5d182e374860a970b51f421a4b839e5e3cb43aa8f2896ff3a9c1288db48ea73a943a98f0696fb17d45a64acd9b9a040c7104ac5a3c2373a404cdaf0cca2b14404461b9b66379430d8ece958b3c2475292551e2d097e562825f051e2b32404c8091c052d862fa936c8fb31f645ba4acd959a09741288e9e901335f46fd80351bb216d470188091bf502e605c83988d9f14045de427784ee0d4c17383570056075c0ec80708d831b04367858296bf2bd453b8aeb18d62bf25a6c59326c6089a027c0d3009d26ee32b89ba95332dd41968ba48e8738443ff406980d21d0a547ca8f15312d2e7cd87051f3d2d1e1248ac090c30ccc4308224967717844eb8966967328ec0568a7693a70dc44e94b3195f2185457e47e98fd22bda591cb0113b51b9e8938ac6870708641c1460b8f321b9c3054a3d8cc61a1251cca3914792c5e20d8faa9623114407b91b2961f39746dc82571e1d2c3686a8f0e9607239c19142d58cc20b52484caf715a62b8c57e890914ed0b5607c82d4958b2b1412e82511bb92bce292849a95df17146ae4aed892e126c288939495d30dc4899931295cf12741e9c3d309892b962d0851a95c3002c4a9438387061a6256fc59f0a3501ee01a807a958716ac8514abd832e138a55bce171e121ae678d85791ded179e2ce85e68707180c30383828d6704ac17a45578d72155c35947ed8fda0012297c5110a5d2ad632491729563167ca454aaf8cb2112a3a9c753046529a64168a8d14d2176454c43b3a98a0ecc5be8bc295332a645af836717052006871844e89d710dc21884eb100127b62bb89ec95572de42ec8b769523148c21b4a69905a2a342ec8a8e94cb0e4c54843818702299453484591769299622a845b14c92a665478a9895371da43b289409517116c5454a9593d22bea548c64129912a1e3348e2a95071b3424d4a6d874e04ac93749598f4225621c0ca6d178a115c5dc412b82560e0253ed21714eb067c539c6530ba129c65638b2b0bb22ca2537c5a30a6e1d943214a679fe20d0449447258f861c9251aca151a051816a3e8373267918063008604864b0e2c0db42f185e20c92509c287142528b632f8be494574e4c996865d2449093e1278eb694531104498499793d2265a513c44d08964a740e881df16fd25061d38940943f519c94e485d943e3cf47b88e2910ba3c12512cc190af23282511c34b26aa0bd24eec27513b91df68b290e30ef913b602084ec8bdf15bc2b385ee94431bd48db4a1f84a63a8c7548e0d10ba3ada2a0cafd15c62bdc2a08a76943b15bc2b385e894370e1415d453984560a7c29c496d860e25b418143058c0e0d2418282829433114450bc7a10f361aa432c4a15a0ca4efa3cec79d056d284ea3e8ff094234aec5514a0da6061ad43458efe940b0db45ac49fd9ed227ee12c8e628bef323465a85f7197527de0e981b093e300e46e649ef9d623da41278e6293db15a432143cb87962c620bec17d14dd27a6a8e8f631e2e1c1478d417d95962b3c0be8ac293cf123436281c5838a10ba4f2caaf146a115c55b49e38cb21142276c03b1b9d13a627684e9085d2786246842e925f24bc9158f311e663aa479a85f71da5270611e89c093bf3c246f28f171d9e162c9ea42d1a602018c97f80ed05a1277611e858293933c446f28f0d1e2a04f470b440191ce10024e0c2c713790b264a882c9119d25a629d8968899f1f2c267405d8c7601724b7c36912dd0cee22a833a937f07441e349b5936a2a524dec9b5280d23a615288e89167001c45946138b26184a00bc69d002d26ee97b9268937326d483a48cd854251823d7c7b70f5d1c2e0f790a68d4b0a84466469f8d3e007a0c4c1890e1519161d486448c47054487a419f8c46067a287c6a50a1d055e0ab92748c47188c00049b5a7ca000203ac23100e9268e0f589a28fcb00d43f2461b8bea186a4d6c7b722d916061b48580935701149c34149873e05224d0c1f72a89264ea1d92c2930f51d4572498583660a124bad04d047a50aa4b8ce571e7e0a646f449619c0e)) (q (ReplayFast.packedGroup 6 0x51cc05d8429021e020c04080af03fe31bc18183070486045e05e802b02560e8c3cb80b98f3e02e205dc00728e6053c04181ff07b604dc10a822f10d62994a2581150176059c99a80ed0916120408b82f705c60b9c35e841b172104de6e98137000e51cc0a78083010202bc0ff80fd0916135c240830718de0e4c1818115017603a407680ef05c61d1c97f841b25c62d6c2618abf15fa2844280821e8e8f21fc45494a8826f374c50383db000e51cc0a78083015e07fc07e84cd02be0454956813701d203b449e8c6f06064b5c17182e725fe09f45ad8ac7224e3fc445986188de70c0c183834313061dac4f646ad8ea22bda2d4d39327ba1bcc9bf44f3a5ba438c141874709e106262ec8ba2830f07a4095809c829f167c0c3413da5fe43e416886450ade25da057c491091e02bc065808c815f001c2d4848f02d2061c10381ff02ce0544041849109121b3409e94752002062436980af05fe157443592190db2001c3318f8914d23eb2057c5a902d2001c0c382fb25ca05a404181ff02ce51d48008189017a021c0a886d901fa198c7c48e6f1f5a38cc700858d015d04f636680070b52123c0b48187040e07fc0b3815102a6077c0eb8083029e1244244813d05f21b4c17e913304821ab44f987f510d610a420e89a516b613cc2b58ac88d5b2b3c57f8e451d22092c765413d8d9a001c2d4848f02d2061c10381ff02ce0544041849109120be436982fd0d5a27cc58b813d0a12100c28192af139d2c5e0eb841d09e61b6209ecdff1cda3e9c7bb8e31025204f49858b171f3127ce0a989f30db206248004acfa9ce2b3a356c1ff02ce05440b4808317a2085c3564bd18cc62bfe7378f791f5a38cc75d9038830f522c34f4183830e060a470d4412a462382567ce3d1fc23a3c7f2812326212b2ea788ba28ea32bd427f8a768ccf199c3a8413583be04d431545018a02140c57f4ac995922b2c27e8ace978b37547324475804611d43ae4b9b9cca2cbe8f08f3c958b3d048f08e68927f2b146f442cfa2ce24fc1674ae9a31e1a020bdc17b093113a6274847c8bef31d42fb8cc2957f37bc7a38e2117a23d5255ccde51ca63b3c7868ddb1e112ace7ab8e5d04b23c3a523c7a120551af60ce8bd3080629a478b423f847e264a1a8c35124321af2456c63d115929163f8800b00fd288e27e8f7c867f1ec419f49d587d250ba378c2530de1274e14f89d2934b0a94574409d813a288a46ac06717891ebe29d87ae8c0726944ea420b8aea082a165c6030595086610c88d4940300040038a0082871ef40a145b3874a16ca4d1c3a11345006600c867c8893140422444dd84361372054c25b0151226e10d889a867f116419f4279973609e2428c8511e0d25d64ba91e291c327b4a6d87d711c1290e557844d05d618aa367c6cf15722afc27e8ab293cb1e941b788a2914f291c5218a4508b22cba3bbc77728811e964f287a508b6279445387a4978339748f08f348d9f1b3c28184ff178105ee0da817b030211f25f8c62b10810b2e165923e8de31c1c2dc41598ae21bc40ac4beb8cbe40aa5f4cd4911010fa63c883e897cf44d42ab4be1a58a44545fe4b4b96963e624a0cbe512812f760f287a910812f5e420844d0cba0fea5eac0630ae52f4e6f38e191e423ca409e8f249583113c8678ac097a304f47a84bcd8c562f2e32c8840843f37cc76f821f1cc52f1e80c8df4978b0b1c1204bc3a2e2263244ac89517ba39ec2c48e76976b18ac2284b5f9e7a476c7324b5d839a315a4a4c02b0c5625225a4cf3d1c523dc42bc8f04968b18ac258844c927b321c49e43f79c0e48ac70d40f596ba03d407c83f68fdb1fb403f42cda2620b32367c6cf178d2ab655690ce967300d401f8d84961b19040de4adb832e375a560c44d089603dc1224aada2ca01bc4dc952705990bc65ff82f0953b4f6c5994a859cba3d5c12d8db8940b1b6473191db1e751cc67318f6904b636ea178c9b9059a077c1789130837b06f43988a05066a0d9c0de4a3d96ee2eac1b68aa494732eac5d38455171d28c651d8af908b62bda4c3c525297d1ebe3d787b30f7a2f22315c0f30c551dde3c98776930704ac29648a788aa28c244acbdd0b2e16347e347318e622dea336c5d90cd921be0c084f28f4b2794519845915590fa63cc87a10f4a0fa216ad29d100a0b52414c2e101ce1e641a9436386c60dbc5b44809978648b23a9c0070002032409f471b86e21f3a29cc01500464edc117432b95ee2b8c57e886f14ed01de7f1832b00ed100e3ce8402849b006c9e7407780ee093227bcaa308ae2a7203bc0772889093603b908700ee4bd427b8007000209343e8941903c6202412fc8e70cc5093603b8007000219f4318862511ce183403b8169097a4bd427b894510122d1c1269511220619bc009903125161c6c12f8538849b01dc97a84f7000e199489e87531bae37a46fa824d1b9d1e76453832d064e2a123a9cb47147202b420141bb83e606ea38dd1031301193e59c8ac689ef193c31a84f68a734bd44a2921706ae41e444a44f78c9e01dc97a871b0a7202944a28423220613dc5af464f80ee19f230dcaeb15fa2bdc51d8ac713062bc229cc07728a50ca65e1832888d7080c814432b83ee001c0008bb4851f1f144c3867e82e3379c79181031b6901de03b92f50f3a198a03bc0770c9e05c431c828f0cde) (ReplayFast.packedGroup 6 0x42ac0b1469583360012349c5ed1c2201da112c5970066095c11246478102543a322c0630c0b010c042460180c602122bfc7fd20cd09ce10a822b045209cc2bf89dc80f72b8403d45e9a8ba1a7a05bc089201e1fe447e90d7016e0d9c636409f813e0bb22d9c04311260b040d584428b33022c99b921b241915ee8c590c48adb076c4fb4397872e0354258455b8f761c422a7ce3f0e1a1c247494541810214e6022950e8a5b15740b44501846249da136c5f504d913ae34a920885d70a9c9e2422385d61aa2009c01b002602160408084807300e411144c394be02b455344b18a4e06e2202cb291482116c5934371802a007404242df852a1dfa07dc05f01f50b5601887ec826b076409a42d187de2752164cdcf1af2096c6fa42438eaa155c634902c843f149c3bd42078852109c3bd41ffaa4616942bd93c50e8907565bb8aa5173a31ac5d541938eb219cc7b941899ed61d5c7b641838ab62c7a0bec58f0b0e3dc20b7c5f529c505360a6816682ab0c7451091ca827b34eca5141318a7e0fea096d1170e2904ae7878f5704a63ab208bcbab0bb22eb208acb9f0bb22e72089ca2519cd043e1858ad481df29dc55385d9154903b640082d48173504418340b58b3239e2057d3412079028e5bb94bd1745020e095834b0a5902060ea81ff000e02e405183a702a2130407680810106043c05a85ed015e085401585b3025603bc1908a470c0103be1508538816b054426c927f0dc902be05c80ed021e028c0a881ff074e1304057808303fe1b9410b80b4815f02e4076810f014605440ff83a7098202d410b80b901da043c0ff8081014605441d384c10b66020c015812b0c020c843d0902b055213344db929d025a02bc066854f026210b205ac30903fe29b45ad819325a9028e05c80cd016a055405180b9016a4b240878083010251d426c82430cc6534c78340bd8b1e309205ac0b9014651d447b40a3817203340ff80e9016a02e407692a70f2642fc1dd82df021e020c040800701fa028c3068ff30846548c2bd8a2b017a43e437285b3231a2d6c25e8619121205f2051c1ff01d202d405c80ed254e1e4c1dd82df0106020405780ef02ce053408a89a522660b44051800701fa1a4c5ad861881df07fc07480b5017203b495387930f5a31e485f83bb05be043c04083a306b602940578007097a057c17684c102de0dc409e80ef042a0bf417b945125aa159409683fb0932114427d8113059229ac50884050312217410f4113800e03f430c86a081df2d6c4c681ff0172020c25e810f0102045c18186ab0a8103b605c80ef02d2136405c80070bda4b144c688f681d31334aa740b5815e02e4a3980e9016a3fcc8ee80070306081c07686cd0225060e7f980b9021e060c17640b5817202bca39810f02aa136405a82fd05ee198c55b40b5815e477405a4155817207fc0038167029a05542ba856d0bd22f0a0aac0bd25a904569968a2b0aea12c205ac083010207fc00384d905da057c2f680b521f24fb45ad88d10cc6282456340b58ae215d41a186d3016903be10a88f680f700d496f807a81db10ac24d40e9819a02e205dc6d90e6102e60ff80b928ea1e8c0ef80e901da447496a80bb05c6180205dc0070f46077c05c947501d207fc0b384d9223a03bc26692c909ae4b5404180ed03ca076405792ff01760454261892d103a29940aa44c3a6a60b9c17f41158bda4a2ca88829516b629c45af40bba592045454880bb02ab198c0de8f068227168c36988e08173130c08981ff017205543d181df02ce03b40ef808303fe133426c84eb0a02180618e83210b9a451a280c21b12c513ae00385ed054e0ab41688b5b10d61904331893a82ab374c0898083255a07fc27586470172524c96b92ad015e10dc171815489d74ab4089815f0c8a02e405781ff09d60e8c1768c8701d252e420b86050ace26ac15b44eb89b2133405c80af0f46079407480ef022b001c54894b9082e1f5c2b785770df2180205cc0b91ba5028e17e89d30146125a05cc0b90746044c0418081255a02bc0ff800701fa133426c815f05da24f42f68645190e03a495387910f2613ac12081151fe64a2c5ad86190dcd13ae0748992822b09042f68431082e159c4d58b5b14262b1a05cc113255a02bc0ff800701720e9c0a886470c8a321c0748dd3022a3fcc2758bdf085e104c28086430daa25b2280c1510ede1dac3b3863b18de2502275c523091a25b208aca91086213aca3e82848173374c0898081255a02bc0ff8007099a13640af85ed0c8a090405c8ff316b60454074928b0cc6274456340b9800e17b405c81e9190e2a4421880e909d6198c49d947d13022d6a05cc797074a02e2051c215045e15a405144ef95962bda272c27f0ade4e22261c4d7040d0b2616484c31f023f047ee85791c71130e1298eb91d92383c2bc8ec485933e947178f910af23dd210fcf931f663ea46088e348307001c0c1821b2a5a15ea0c1c0830102076c0ec81ff000e060c05a88230da60b243794131891a0c0a065c1310195053e3cc878f14dd032e04f84ef09c902ee21884eb28fa0d5a057c0bb019602ec0578525011902be0ff80bb026e020c04080af091631bca48413782c605a42458d46817751cc04180bb026e16b4066822e826f02bc0039473029e04dc05d808303fe1bfc394821716b6265a09bc0bb019a))) (q (q (ReplayFast.packedGroup 6 0x16444228858874f0b445eb428180760a021d2c65500d252721d1c81500090cde53880ef015a193c3cf84c28627297c5d28b79239a2ea212ac5b504a90b6e0038d80853736fc7b78f731ec22ec471541e18b2616347b741db81be00a20e9c71716b506c63838e2c8227165c3b3408b8786022c9dd410f88a2007a01dcca5021e336c01d81e103a617a40b1410f807607840e98313021e328460c9323199231d42da803b19ce162438393d7122e2464409883902d6310c17b8cab26fa2fb4213841d08521e2a087cc751832043c1888ce6821f00ec0f081d3062500ee9a5807300762fb461f8c8d18ea32942ac8ca10616044c12991dd0ba61ea43cb83a707520e8c0409105021e2b5c5688a370cf60cdc15f871115b900ee63a8ca523ba00ec67382fb014a044c12981d303b60bf40d886bc807732bc01d8ca50226162c63a88f50de1044e16d8113195e31d41d283a70752336c6558c8d267a32ec2b691f5263a09fc13e8ce117da15dc01182f519420a6c1858ca485370a6c1d283a707462c24585835f06c216622b6c1e103a615b430181668adb03542b64603810232ac34f860317da23348ee469f994a30648ee808107520e9499e8cbb074e0e8c9a788cd19c22fb420187b90e3e339a16dc113074a074c0ed83a305b6477466d8cab19c21a7c15781b116191a7e0f081d30d3d0b6e16d91dc8c071e8c60c42db822630646558ca505b63284991855905f633249b58ce685b709843068cab136232bc2c88c75074a0e9c19b830b02422c2416d85e50572216c669900f08421ec465d411398321fb40528113195e0e941d1932305f2332467381230b2a412444388eb228653ec0c7874f07320a1c17b922b1885044e65781131886180c9154113822632ba3f6ccaf0ab24774089c2fd0225043e63a83a5074e094c08747e588a21e923edc62b08991d761f4875c8f730a6c2f9808b203a486c5c347b185220cdc047826c815f048c05747ad806e1eb2121c58f04851eb6018803f1afd0fb63ab858f07d91ade35b856101791e8e0cb8caa8f3f176452e46b78b1e1adc89d83d48e631cc470480311b29045608a8af48cdb19b449b8ad2858b192416242d3937e0b4a338c57127de091a2e4cac114a908461ed8e1b0b0a45f42e485a71c563894382858504211726712870507b6386c7038d0311061f744858e0d0ce217246c3477f808e1802338c4a71c0e0104681888b10724f0c70b44a7810255e2108d3030aae38543ab82f71c31065600e8015010906460448591094e0efc2fa8195032200bc9e0936d123e1f943d8888101fe407c92d86490ce2243c0e5811d00a608423b3c03d10aa4c3452288368e73095c9864079a61a002c03c472d82421a349d1447583ca1cb20bcc73902f1075e0ec81d6825f005423a409d825e02722f4c0810bd11d7e1238571042e15945f5824084ef51d413b4751891e279a0a1c1f302851d1e32c8b8c876742141d9421b8436290a28ac043168901a62e1806887fb168c54d40c18302145450091e9081a1e6c3cf886f030a1d1c22981f71402479c1fe80c1284d1d1e0e891e70c550c9628c80d506490ca603983288a8f50fc5ac42818a8e0a023a2c0070fd112b625680f487033c5c78a8f190cd20e0239bcdbd02063d5a398c033007a362238ac7150f721eec5ba4715974a1f045bc457596ea116c5bb41df8cba112c1f992250ae615d432e844b0b86077c0f3c4d90e51077e32e844b10820fcc302842f03be07440f347118f7e46c22bac44f0e2a1c4432e884103be07440ec844b244a2f742b785650b9e15d4581844328ba010c0b3843108865174021873106e215c431a842f23ce123405c830707320cd43318ab88e6315bc2b286430a4610ba38ac65d1082077c0e881d90896173c9128bdd0aea15bc2b28b03088651741b8804302ce15c44f094a28e2319742b7947d247e2102380d2770b9e4a7209bc1f7026d1bfe18193fb26411be602380848de714cc0b446e788722eba372c87901090fae9b9828085bf06e416f405b87f6114202bc88d0fb6015c21d805b07d50e064b48bba83270e0453189e5114d06265c1819303110c9e196832716ad1b563e587268d7b31d41d283a707463284655830b1bc22b5a273cb891f1e3e243aa8f8c82f305e4273425584aa20ec93c42d98e6e0b6492345e58336450a252c59b2a4612942f246a98fa24522351c1f702ce02040008bb91f6d1a0e0fb84d902ce48ec335c08100022ee2274c0f525390b2e22582cb08991296390871912b5075e0eb81db11a1118612385710d65000e8cf80030c2a1edc32483650e6611843808a5288c31ccc3db92fb120e249c33587070ebd1176172815887c751d436486a2878b434c9988a2883cb18e4003816906e225f40f2862506fe1e6431a84a50cee19d42cd800108ba067c9f983e30b8a170c23087ff25ea198c2748f091ca6385c1e28f1087c70b04021927d010a0f8c0fb83cc8bef42bc0b2453d94be295c25f8a5a86ff19dc2cd800700020dfc2038d690bd512ce31c8846849b55a41268aee894b001c2f4816883cb18e4661867703a61a0c6678675000e12942f081e509662f74407853d083e334a259d3dd02d10796661931b03ca11443f484b30bee14f466945f7883e17da252c67703a61a0c6678c7503c20e9c1d4911f1202539c25284b28d3f) (ReplayFast.packedGroup 6 0x5fc0fd84fb036904260c084ef010228ec0f98a31022a2bf43d78109014a06dc9678545024a2bd20dbcaf909de236447790e114e2343c1c384fb09fa06dc57a4181810228c451d811515f62be457e84ef0f5e14ac077874b239e480c46b88d911de045c571839d0e660d9c97987610dfa199a08bcac7131e262c8fd837302862b4a08ac08115d62be457e84ef147655f40778115014a045c5718361239a13ec27e91a315e9045e0fb923a822b2be457e8aeb09de28ecabe80ef146207dc4c6810915c604548c38d6d06521ac208acafd09f613f457a8cb723364394a73861a821300ec57c8afd09de07bc077810915d60d840408a3b239a31444ed84fd01b2539c57a8181104904262778afd03de03bc57c810915a6467c563838b064a045427e87d5259228ea084c08109de28ec0f98af915fa045c0848b3106ca0cfc8da8af123422bd208bc5ed23f63d5c277811715fa0cec5714117a3f6045c189833b83de03bc06a8dee83df140c0f79203213a347a189cb670bb22d92084c5ed158e2c9c5388b2d0212381433080f91ff2113c2108b2509fa3f5a084cb2b16522904590845901c226b419d890f164e201c08481eb2a6229fa173d31317090b7659480ad1549017601d805c850331e4140862083070d740c142819fc61bb469d82dd093e0a0216ec6ed05ba0a065b5828085bb0b7469d823d0dda0af403181511396039c8418081143a181416094eb05063fc48b28081114e287430282c129d60a0c4918f5885bb34ec11e912b02a21f2c4a785e30882226c8cb428182a21bb407393350c4207dc1cc418394fe111c0c142538e820fd211fc5cd047d093e5558aea845f00ec37942118f320dda0f3c151102106b6494878083531064aba418b80760ac42d9417b9cd2093c7b8409d808e191a030cb5b00c249dc2ac8045010202741b889bb0ba102760308559040649dc022808100020b041b880850dca400489882cd0f2624b42cc9163230a25ec245843080c3156404e81a902f61be403081dc82f7062c04e884702f60de42d68559008a191c040800105820dc42e890010c56278c5ae8166831700ec04e884702f60de40c585ad0ab20114323808102c2123c221830106960ae433e841d043617420bdc09d0b5a15640228081000205ec17e82f7035206b44f4848109ae174450b9516835b04ac0d48559013a05ec17e81e7108e0a7c1558045010200040d6841926e2077453182078cb602120eec2032a9906b60d48559013a05ec2d682fd03ce211c1c9839105560d6c0c589ab0866020450385d1081a1b3c18941a9831619f20bdc18b0cfa062c0bd933d0ab20114323812b144e064e040886c831702742ac80810966106c0958573140e1fda0bdc09d108e0ae42ac809d0cfa04ac04088510b5a26ac423804502f6123c21380c92aea1b4c0ee417b8ab2214404e85ad1356211c02281e702f627a40648207151d05ee4288559013a16b44d588470102135c4c394c3025619f40ee409d86a6062c1c0862100760d4c0c5838105ba15640c98161008a08bc2b3815f05024b94a888081013a0cd417083d9098213740e4805f07cd027601d835303160e0416e855903260584022822f0ace057c14085692a2202740408001035a478c5c9821109820724015805f035205ea108c851138a29c479e8f711ede37d42b68e28835b1564040837105e9064e2ac818b05ba0d4c1c092e510a2011411785690e5227a40c98a8103ee05342374193813a0d4c0c58559008a5444117838105ba084435287290ad2020417393910936125c23e84c901d207340d694c306ae072409581930f36562a108c9e90e524b9442880811f6e2a0419a82e107b2098431789af138e08441298adb0f3918be5a38b07163a29249418b3487b327145a383d885bb0d4c16e418b83160d4c1c0c2f705b9062e01d8559008a0d4c040869f220a04ac972809d00020b04a878371010a400402f86a70ca227a40b082ed0d6e1af40bf818b089a2ed43c98be5293e1084317916307011af62ac80450102543c00082c120020dc4972885102ce1adc5da80d5293e06f235bc4d70ba11a9e2ac80810d791a7e2ac80450d3e1a9c35b82b88d7b502496695170ba11ade97288510c82261c0de46a7925a1dd2328c12b0ab202045db951717ca194234fc559008a0d4c16e809d04560ba42ac80810002543c042805f13c6281c2e846518ca218bc75243538ab2011404e82fd1ade4b2c1a986d310a204ac0408a07130e07765468a8b03b917460408a5502550d4e1a98559008a1b142d5808100021e643cd87490b06543c2e843538ab2011417d8d6f05fa4b2c1a986a50d9a4464428862f0d3d0326040800112a9027604e80c7a20a19f204ec55925ea01140408001013a446416e82fd1ade214434f86470c5e276406487630d7e031a34fcf171e12379470b8ef70b16065c090914285bb217455b409d8ab20bec97a80450102543c1b8809d13d21ca424b8b4116f21a9c16e8b530bf2490a04ec03b0ab20114042805f05f64bd4176869f128e4b9c83c809d05ee214415c89c5168e3c6c7848de51c2e15b478c469fa4be1562108c2111c59180e4df90308b331a9446682a107ce518a2b6c7570d6d15662ac8daf04ba094475945599b3a36f41298dae85974a74a3e82ca89870ad4a6783c08787195494e8b108753)) (q (ReplayFast.packedGroup 6 0x40988847214a0aac1809293030617145728e110f96078c8cb95630b060b94062418381aa17a4214841d084e012c0c18f5904861bec2f6915f18be465c13b81bc84870a1c7aa82431e8d060e5bf8f84826300642f48b0e819b17a42cf80071ce62b7c84c4019826200642f681830852167c2f585bf123610748af83731c22033406a8427252617a402590a50556326c8cb87a704ee0e9427340198306107409882ab06020b3c26c8018874b06f45bf4183908e04c62f4859f025e38445fe412f8bd23f8a00cc0190da903c60788183025e39a412b8f1a825f17a47ad859f083a04bc2f6915f000e0dcca3d87e8825f107402592cd07a628c43f487cb293a19541d283f10262132c09743d3800e546c912950c86e71a5c225418388523dcc0c182d38556211a0c1c1831eb60c0442382cf8b3e107402580cd156217b410d883e830738b42138665108e0a1c1558f6d0ce63cbc30e819b071d03c62f48dc081d70b3c3c882d302d203ac0a984b927d249840738a1e81d70b4c0b4897d059e1f143e9879103ca001c30185c51ff627d440880eb01e224a41fe94ce81e30b4c16781830fa203c436f42d383060b3c3c881e50cae1994143847506e6472c0b485e905a6102c016804305760be4576849d09821c241e98f3f1cae2d342b09306898339a49158f4088eb0a1c32b81690bd20b4c47d440b8cae1b920c1c2cf0f8a1f4c3c881690c0627d420581e701d63c9c07381828817195c0b482d3050e17a436542d392fa0b4c4df853313e90dce0b489f50c050b3e0f2906e81e3102c2f080f10dda1b541b989bf22cd03c620585e30bc2195c0038001059e0dcc4bf893904ea03c44fa82d288171f2c8a08625000e000423a42118efe0182106c20d081503c63e585e30bc208bc16782110c0e03c21f6c6d91cc50f4603b884717f900e60818593007241cc41b80090afd08ce7b987071edd073e91b84c082db1ffc37d89670c7a073c16992d9010217a4a8b8a551e6a3d4c7ad8ead1eb205b411983d1110e221447588bf11fa155c26383ed0eaa461a29fd0ab0b420204022821503ca53ac49682ad0ade15c42e285ed05820dc4200897f0a6e414c1804537839a3e0a299c49f00c609cc81545318f8e1522295c58904b61d9a293c7371be913de7ab825d1b7113be50f8240850717fc4b282828033178c00c860b214a21d2105c019128e001c000801904161f2c4eb867a82631e64375813081e303c4141412f800e000442083a5025e18aa270c5e902d1134e00380011291130e3c89032888712ec4394435a3c23cfa1a7cf73051a3b921a5c8350ac241421a4d24b00ed0bd63e89162825319bc2834051891e001c38f956f0582014417e812906ea0bd447d884913a20d241bf42f58b3a1c7c6b587ff25ea198a094c48f0b3a1c7c6b587ff00a20bf497a82870cc623ea028c71f19aa167424784d7090623c46b587ff000e0dc4246812905fe0bd496e956f19aa1ffc003837105fe0bd42e1865300a226e438086e5069a4ea4021837f086901463ff800706e20bfc17a816105820d2c02184d300a20b7a1a5c00703de11a41a5834f06fe533c26182b50d222b1a094c1290c7242aa094c2fb091e123424184431e2a3c2478c8ef71e22385c783859102521792221cd6b0b3a1c7c62f87ff0cc50ff604a927c872f13dc5174395a012423a191c0070002446a189c2bd061a197a10fca71080a3d5a01dc443043e1b0c1ca839705fe0ff429381f7072a1de487e8869225e43fc189803b0086264c031832287fb0e541cb82ff03ee087c36886c3010200043b690fd10d244bc87f803b145a18a41fe4397872e087c5618442832333140c844dd998a268a260ccc5104d072e66281ca897733143f344b1998a205a252ccc50f19125e66288e488df1b0c368865888c311844ce8e5688c3010401e8e1a888f169c4da4445909e389210fc21f08870e5425844078c6a295210fc395060e441410f41598cae0564a14807685b70b6c1e0418b80e6024a00cc18b00320aa638f81e48033001c00080190d7e062a0dac36b0fb1062e0c59409027d062e0f28675064a1f2c38c8329000e00042f0859b0a4206d4267874d06ba0aa4882842922560b3c622807703161eaa049c4bd02d10246048809305d90fd6322806087cf168c3b486290672160a1ecc4cd2859027e2ca90d92166220c2af88f28137026c04f43cd83e254d21e3c1f7078d0f160f5844884f30e4c9f7882904f2039a147c63707260a3a1d6c5d300c10e7653f81ed03d628fa1c8d33b00664d221c5c1df265a527201dc03b0d650e0e01d8460870300ec252409f8076027a1bfc03b06fd0dde01d83c486eb00ec2d94131807604c2041c03b0105061e01d818686e700ec1c1414f8076053a1aec03b11310d5e01d88ce80a300ec028405980760162176c03b05d90d4e01d84e0867700ec498406b807601aa19cc03b0a7d0ca601d8536864b00ec2994315807614c2189c03b098107ee01d844483df00ec22141e98076101a0dbc03b079906d601d83ac830300ec19c417f807607a2092c45b2979045e01d890c822b0194302410989de1ebc57e8af915f604540408a3b146207cc0c081fb02122b8c1ba81252af6236c46e811710be2414598854d2ab619b43c3878515e212ec0d180f90d561c1c56c83e70282431c18a412586ea) (q (ReplayFast.packedGroup 6 0x27c201bc0371b9d06ae00d80110356020444981b683cf1eec3db8b1a83971ed42828e0a8327433ca14845082db072c793401f80f205b400f81e70cfa064a0b6c16d008e107410341ed937e21020b6c04728ea05b42d681ed013a11a4362865883db079c0b681ed10fe50f4208840d008e16b4a3a809d010a11a400e805f06021964174818d05d907b60f385e90cfa17a4451872903ce372c5d4416d83da10640f3816c83db079c20a843283d326fc9b8884117ae501432c41e783ce1204212841b08522f4a0f3c42520da10942148f2700f206e40ce88031e51072e783870d1e55055e557844d0d361a7409a413b81d21b7a095c64901be3ffc8eb82c281ff05a4a3a8fb7008610fa03cc0cb1ea6388403c8f5b01fe04ac7ab813b009a14b417e8f0f1e461c340ab84910d9a3d540cd80c914f5055e095813b1e1e13dc2538060827704ac7ab80ff00f23d6c7108e5d0b1a12247a8812315664c32095c0cb09c203fe07f8e5d00f23d6c0ab859d0256388479a803f0196072c81b813b26b604847a88efd05f23c8c34a84871ea9072e41a83e505521a4207fc07901fe3d6a0abce211e6a00fc03c8f5b1eae493c4458815074a0f22095c0791eb604ac07fc0ff05f63bf207fcf35245e388203cc07902ae2f047108f0f02ae39740658f530e1201e479a8bdb1b720f24355869113ea47640f38d031116221c41c88eb122a155c143874f12d901e60ab807901fe17a455940ff9c42055c72e803d01963d4c78785970e1211e47a886ab06060b5c660885510c24c344178837106a003408f811d203e204c4758863000a155c35a833109d607b490485610d0e0c2443b887b0dfe217c0e58ed906320afc13740799c42032c7a98f0f0e12055c72e8597007a1aac6608db9161e14ac03c82250e7221847ab8837106a047c08e81f10032204c4758def000a155c07f84432411055e0ab80cb02d1055e0ab84a71d59055e71080cb1ea63c3c38481e91b720b5401f80371e6a37bc2f48f5706223bf417b8f2302ae109c7aa42d583d236e411880cb1ea63c3c38486ab1c421e5477e82f71e460b5403085e90a7e0ccc79a42d581963d4c7108f0f0e121e5477e82f71e46055c7aa82d5000a065c6f784271e6a4414199d3271eb10b560658f531c423c3c38481e91b72203481b87dd110e41242dc8f350bd23d5a0f4ce2101963d4c78787090062015412887951dfa0bdc79181e910ca245c199855706da0b520f4ce2100624d62065c3771cba02bc065848103d23cd21d2c2fb0276048477e437781960ddc1de8f570b4213643494377890202be06580af1eb6123c1bb85ab077a3d5c38f869286ef032c6dc80af1eb63884018848f06ee3d5c54283b886ef02bc7ad848f074a3882057c6ab015e0ddc71040af9ea21a2c0658db9091638847aa8031024602bc09d84df10263d1c48b841b126a3d620f4cb0f23c104ae5878bc08197032c7878e210bd207a47ab40cb9e6a38840658f5707a6011401f83b90c0204aa1e9cab323c239721e4cab317810ef679a8db90ba600d478784f707733cd4710858b23c23974787809f1eb60bec89c8efc813f1c1c04f43a581960ddc38f859d074a3cd21bbc3771eb50e9672e91e11c2242621bbcf3518223d421a6c5a122b9032e0658f5102663d6c6088f3482671c7c02885ec8197120c5fc808100020d3402285a12af2021406687ff00be17ac66a89e305da170423f9259019604cc350434d9e6a39745e086910c8a171426c911f077a48aa0f4c4810916123c7a88f551eb61a2c9b38913122e22c44098c550b8e3d1c20e8dee80bb1dbc01d87690eca18ec314843900020b2c1a686c30b0601744f18aaf03d2076420d842321ce534c78e8f1f1bce3cac7538a1528410d363b7876900020ee40e8846f08a10c962339241249d0b9650b8bf084e701842e48a84847708ec13942cd86e20b32169c21713120f22154c0630552146a167c7cd06ed0aa607591b284ef0c4c815404180822ce2121c83d03d108566a390f4841b0c940f485ea835b1f0c83d41838f761ed45e4416d857606b20abc6950eb22f9a09cc6552a2d04c61468b7c80730a6401c40f193a222f2066c5a1042a03343e580f105521afc5cb40f1819a1f2c26c896703ca19fa066cfe30d9a31e42d0804521560a1c50e821509b214fc0b6407d896601da034c0190b3e01f42f680690bd6211c8af89290b8206b492c848b090a11143c486de80fb17b400c859f0bd6457cab785bf0c7217a415c919702d2440c337848b090221fc22884f527f101a6a4480190b3e19dc88f88471c2210940f482df06020d348f2401980321074025859f0d2e0dcc912884100d2457c00080cc803304e400c8429041a01f400f813101e2167c214841d084e17ac70885b102d212040ab407d8272007c098801901e2060c11787990f1e01f20c1c01902724b343a281828273007c098801901e2167c3d087930b7e546c2f58007259a1fa403ec6fb0852109c39384810e6204e42c78243123220e4a6e8d951c1201f474242438b1e155c35a87550d163f4a09cd0211c763f542cb8138841b060c003867f0fa21fa20c1cab10bda4b3441f80fd0c3104ce99081330ee5055e39a8f551e8e3d641068f5082630b4c00c842708521dec0c48afc819b055c31540c58102295200cc0f10852167c2138019019a) (ReplayFast.packedGroup 6 0x433c020922b1b1a392472d8e5907ae023c02b888087930f24323892e879301e405a8041245636347338e491cb6390448f8e4b00aa22049b6888d26721164984426b85560ac400c80b5054a0a1c72b8f3f1da63ccc1e48eeb16fa023c113882f203e22341359339057a10e422c843b1e624fa48678db71fea3aa218dc9f500c6264c18d830287930aac00c8460877b0a1c7338e4916c2395a0abc0470b46000432d81df02ae2a741fd43b99e5636d478e8f1f17d249b21d9cb19165a47b459243a595262aa48f68aa086ff1f845a741ff83fe0e621bace11204a1f2c22e832308810d4e28387e8850747b45118282832709040338192868b17741b942439ace4ffc5574059876e0d14121820121261e4caa7805906a326fc2284059a65a433402c434fa19e2014925897520810d1696592f52a450cee0408332848702042a8824286530204394807913d24a52188c08111d10c16040800085d34b342f642a79ca60a9c75242df937e278a169c525152d06ee28181ba831753fc6de412588b61efc1b4810d0316049207fc35b03ee443c07f42c78ace15dc2fe8aae8567433c1e142a79e1628d47844139946204e43f442918ad227b429187768513482446291a8850707c452d425faade384412f424580c22a52121d2f50665085e6bf8d831af635cc38393de83f73cf470d8f411d520c4477d40c792e6031a0edc34f1cd1075e32a84d283a7116c0ed41838f7e060a0d6c6c7035907162d09114837307340eb41a1815a07ac0d040b7852202da0d9c3ab076505560a88154833b51e45d14117a8ea0d4207dc08106e902e6170831c810703ec1cc407597361c1c562405180ea3fcc040815f015e020c0288bd5019607745ad8a308107135c057808100ea3fcc028841b28ba2f54a4e80cb16b61fa2028c0af010601d47f9805101723c2470b8895135223ec34780611e22191437f89d08173136404180b90cc502be03a8ff300a20204000815f02c2166c05787190e420ca408b813d051102be03a85ed2ade0dfc04189f51fe6014404082c1015e0c1484d40af8bda18d403a911f0b8655bc1bf867719aa166c0418ff300a20204160928b015e0dcc211841f081a0b7c12180fb868a0c0a057c08101f60ba2041c0750502020c2cd874281070204000815f0172020c31286311606191431a894f2aa601d41408ff3058205840658945033a15c411e85cf251602bc56089e3083e07644c282de815f1fa43ec9285015e0f020cec0630ce2067a041c07500a2057c0418ff301020674031800112a218ec1838671145a0d5a0cec0810002254483c4083810201d47f9819d16b6020c05c80751fe601440d9419d80ea548c05c8ff300a202041608161236e06740d9d53112d90676199916501f24f3c2db84e8817301d47f9805125ea0eec97290eb01021dac3c8952313da0b0419980b920f246dc1419164817302041b880b8827f1034560413d86a653b41c0871906ad01d6965863900e9045e16a88ac80eb01d409f85dd022e014418382a70aa6018203ac11701020dc4028807529d612d42f685c5027901d609f811700ea02040b08641033a135c199419d80c2191494e8ac12a2a114420f840d03b206cc50386d913f904fe04080cb140e28c208bc1170102058402281ef2a1e0004160837100560ab40288301094e169c8828075019604fc31384010a1e0dfc4568662827f017c028813f09ae031420f865a827f02040dc819d140e1f943d2862d09321974a15411781020dc40228001058200ac882815f083618e4212848103ba196c0628abe80eb014470b8075220a0ab408b841b084a12044e441179e363c246f28f0701e3165455e407580ea0a1c47d407582be020420d8639084a10a42b984810cb6077452a895c80a3135c099805100ea020403080839462032a028c6390aba014400380830caa074c3f480ca8107014409f80070582020c21180010c4a168c03a88e70c721574028848f099a001c03080cb25ea1fa4274928b0cc603c2041c48f010618144f04083800e18e431a805100ea12f4032865b14fa07ec3e980610c3501d626b80830aba057c0408217091e191419d82c100ea1c742468483038a13343e9924b0196045c2ae8063253a0b2c277815505f20b7a08bd28517be0f043ec87e909e602be19689d080eb020c19d86451ad6085c247848d0ea207144a280748107136432085a300c60acc316863909ae120c24680810582191410b824525961f5c08b808306f21d341a480ae8567085c2b883a5048d091603187930f36091434e82d28107129c0b082b30dc20bfc16389c101060bb20e2c9ed2a46071219dc0630c8a129c3b28769067601d43b794750eda168c1d2821905bd0e962bb869d13110d260008a55081a1bbc0c2856507b610b4217863f06921e6c8f484f101ca49221a4c40d1ff254cc0ec875a830b10340c284770cb22f3429783dd0a4210b421780d32a45070e9968348837706ec90181c31122236213cd38d0dea09e2189c73f0a261f22122c31304890dde5e38df0853b0dac14e4343812a520a192c58b06490cce52a8078863f252c18f43199b9e396c72b889707a90ba61a182ec85ab136415442bf894e0332154c08103ca1f2c0008b3b0cfd09be37485e114e5081e207845283031f0c0ba8180836f077c1fd4037836e00dc70341b7807a))))) (q (q (q (ReplayFast.packedGroup 6 0x13e50380810106198c9f7806f02a21c541968af70fd20444094904d23c60fc417181d70bf22b0420783ff027e2bd45718017010200041f790cf0b060f7c116804f008610dc27d91b9119621f48b0914f158e47fc57e404f810243d4027816914ee5124327843c8253005c09489b7249601dc83c915f25cd04a60888ae30caa4a74a4e845115a610340ec8af5252219bc563815514ca05dc16b8afd09d629da088c01702a2039ca0b80b925ce492c1e14083a52a0cb4518407da3221d1a037ca3b065a297a032c07302d1016633e8017802e0164a4e8423083e01940f2807900b2005c32a84512aaa0f1ca4e86390d021f141ff91ef000e183420686d902ce020c6f9405980ca1e2403c80070c720f0403281e5242e3f24942840700b201f40b687d9002e05a47f987e901f649ac160832d1e2637944e8853d015a4f3c1bd839680cb18e4318806500de014403b8185000e18d400b81110846527497a8065097a186c02880c725890446032807900de18c425e800700020144088812907761f4c63187e923de317c26892c505ee0562094c077002e18d431883cb128a061409484390caa4a7422882cb03260ee40ec8284830b001c00087d10d52134422e8c44825301e4003860d072e0f043d387e90fb2124c3da920910f6237c3858a5b015a0b2410e829c822312f40949211022104a60288214822347cc31a8079002e001c30684fb083e1464a4e8d5507821e9c3ec807d050504160f581f11525020e1e58105074a02b41d9406f80f2005c20d949d084a0144032800701061e4c8b1806e8107019403c80170836527402880072aa601be42392c50fd1019631286350c6201e400b80070cea19dc099820d015e0194214841b084a211c0fe837306ba38441e887e903fe0eec041806880cb1e6433a8631000e000403b8693099e0a0412640178c720194037801700ee109400383d100f20bd43f4407d82221e9a032c065002f014400b40658caa019400b859b0cee08349ff85fb06ba0c7c402807700fa07f2032c065219e01dc20d812880cb005c25680f524ee12bc1f788050642421c93082ef033d005e31c8065000e05a47f98371030a0c1c2d193db05fe06d42ed8017283e172c10c41b5800e019431c8169030a04547f983070582027431285a302a6001c00083e905a2102c5ef4185800e18e40b489bf06e2494c04e8ff327260e2c7fc841f0e4504460da83c080cb079484381691fe601940f28007242e01e47e4878925ea04440309079030a0b0408a8ac70cc64b8c4e84185800e49dc3f4411182d2173c4ab90f880cb079400380010f8a04443b7816900ca2ba43408b6d048a2f3c10240f38b4a03cc8d7840708360d140c241b784e628c20c2c0f3235e1904314841b084a101c00085a507ba07a4247848126f6086c0db85830cb2172c4208357030a0c1a0dbc0f3235e101c212841b0c820f740f480010b4a123c240937b0436088c31582e510820a4417b81b701e646bc203841b0c820f74a888a31158244f2111c0f30e7615c48d78407084a106c314864107ba07a400085a5091e12049bd821b003a0fec1f48222843716942148001155e1f6c22682cb05e6074418783d30cdd07a607991af07ba190420d8425080e00042d281e9155e017423d87da83d303cc8d783dd080e106c2278641085200042d281690cb607a2079ca0701e50616026866e81e7086c503841b0002169452a83dd0c5a061402680f30cde0b44420924b0f261974426824300c228c2079ca5500021f6c00e80f2830b295420d81850cb615ca0c2c5a5084a0d4c20d862d14aa00040c2866f10821e4c32e884d0bda02ea10dc21b08090d4e2128353085254da1a9c4250b4a5104214841b061e2104a988a548437169420d82872a46510452a95331082074407441fd860607f4003848f03ca05a420d8489242e26fc86885070d8a4e4c5ea8a7483ff001c8f9830f06a507f617f81ff2a5a106c244848f0102000421285a513da07f41ee827b066507fe20d808103fe055c10d41ff891e05a20fec7e303fa152c0e681fe88eb018403b8a3082cf28bc5288a610512296205dc0bb1461043e26c86cd02ce05a44df872912ce054c27c810e88df12f4a3c84710eb911a6a2492d111a5119e3838afa88a71b3457944459b6a3cac12e8f0683cf1efc0f38b1c8887167c70844418b26089a21dd3fb074f04cc0b4404d8bd2020402684a700c2281c09c807884f704d45e5421b90da01e20f4c1e9137e2ecc67d827b074d03ce225844d155e086c07986c50af90c562728314882b3d7c3838f108817121c24684b6836f01942d484cd036d10060408ba5154e297c5bc8ba9024a2caa069c7c301a50f96394824487a70dc40f782c103190f261a486d8877b1cfc28543a98dba156c4908c5c816753f47034009801202ca099c48f02661c7c2ce86928637146c5fe42cda0d2089a158c393060d06ee922833281a7259c393897f0302444a05ac1f31dd1023e0dd86e28083010415582b1054a023c0698665003202d4143846109820ef4113922b10663cec4218f3e84d716ec36a40d3893e02040008043018640041b885ed096a2a7ca51408f8086023c061831a811f010c04082cc8083108406180d305560ac400c80b5054a0a1c03c826b0792023c15e831b008248ac7338e490752396a047c079093e) (ReplayFast.packedGroup 6 0x2eac5008177174601f44ff8a030182466c552808f16c9016e02d831316ed016e1d5805b06b60634a378a3c831b016c1ad83ab28de215c0c2ca651651016e5008177174601f4a5e918709f606140c68bab081a4dec238805b033906360c28177174607cc3e083b110f6237c500807d24060304552418582ee2e8c0f987c1076221ec40388df140201f45c59229014a06145d59203132a2a920c2c03b174605dc0f987c1076221ec4038b8b24520294500807d230e13eca5e82dd0c820ef42aa81ad08660f6c1ee841308dd01f607e807d14a905de0408a5c80fb03f42888477081a495c1a486ef26f61cfc19c847100f905461ad87cf147904fe7b78f710eaa3da209dce0d1c5208e470a412b97462a947638baa8253223c2184125811216440c893c681e7005c079410d95ee2bac3a588d3230d03b603c82d3000e039c1c683c10caa04340928451132203b2092c07905a6001c073838d0782017c0ec811903ee04ec0928f13021a10e40f78ac70ae60114153867900c103b61c6811903ee0b4c073813b024a3c4c0af8079000e0f0432a80170cca114429a951701da14e418a802d1ca63c640988ece824b046490880f68233001c000801705aa2762086c38d05a607dc322923b01ce001c03c80590782498424f4105937e48d43af40e780b2039c16a80fba5ea03da073c287020a03ec0734105820a013470b828701ce3c2417e82f70d71041600b884881cf005c14b80c7138d02e605c801709b209aa05cc059000e4bd403c87d90fd24a1419683710582005cab793e914ca105c3d380430c8a01044dd830709ce1a9421086848147438c43f406f802e19fa02dc08100020eac02d8aa500de0da41af8a3d16522d94320825280df2e8c1d580a3230e12f427d850317561b24069405b87561a0c01d81f716ca2eac0878361014612f4229400380b6198c0a880810232044407b800300de063c05c8b79166e2ddc52888a516b21edc32480df020a0b8417f830306b60df43558b7b0892497419f8b730aea2dc4286919a817301bc0c78081022203dc00e948f027e0cb4094406f8006198c0a880810232039c08880f7021a01bc00e948f024a2a945178a8905c202e417f823106fa4d1c30a8aa8824b01bca98803b287e2d8c4d9812480df151c5494003822203dc037810d02562de45bb8a93000600ec5bd412b822203dc0408663066a0634037810d04c60074092818508d654c40398aa5145e07c40954125810207d4a5e9287097a21ec0b49235100e01cc0fb8fff145d043659b8b41065a2b4a037c08101ee198c0378b3f166e292c00e948f021a0494039846b167901be04080f700de2ddc52e801d291e25ba037c08101ee01bc5bc8a5100062fbc2ba91af16f501be00e8bef00dd039e3978799022203dc331808102a241e40738231033e2c145948a4116562c640f383a10c9223b400e8b1510a601cc252870302ed067e08887990cc6039c45781510102046407b91cb033e053c17c94ce833f03dc088872f0f32198c07381b50102054408c88af033e076c38385ed29ad06d65bc8ba9168206fc5b3419f8f3241e418381510f360d5c4b69523236e43d208cc66300b6067c08c818d01ce0b8405c8799094e440c1aa419f8cc603dc17b89cb209a0c743d0924b094e19bc23584510665046633180f70002067c70c8f2b0232129c0b4846b21ea10043838f2f05f6123c77c95011e39046618491191d4e0bec79781190b121c1c12a8db4833f55bc0e285a111cd046618490ab094e264408c418da9a600ec4d9411980c2007c7958f1f1d4e3c7408c8e1882ef2c6423590f5299a07e209fca5f168225bc553412995f628ec575864f16022b4c3dd801d23910446331811108d6198c088815121ea020407b85ed025204fc0bb86611286054487a8081057a0c348b29277238a327c1308275047a28c419586c1056105de0b48c9f097a28c4591413f825206143318151022243d404080f70bda04fc02d81690802459425e88cd02ee37d4452832d0c9d05de07b80ef049e0da400e94bc827f04a43319165047649da094c08101ee0cca088c08101ee01cc09f84a702ee0444a9883328223020407b811116f22bac5288b7716e204144af4111810203dc331801d00de523c0f88111021a016c4b5812906be0ec443d8807215227aa0bbc66302ee13244db929c82ef198c0bb85db02ee03e40c681f701d106360c28663282e02041b882c100e603dc0c682ed2082118c0cf8a5116ee2a4c5b98b590aea33f20cfc1850e2a020400e806f025204441af810d230e016c53286d8830b2a6457b41778cc203e433189b708a104fe04080f7027e198c0b3c15103b90566040813fa4ee0cca094cae3065a2d9a088ca77065a2a9a07bc6651402005c003866300f2007402c825f01ee0e343ec82b3098641e207bc38d0b4215942cf8007002e1f6494e81c30252478a02dd513158d013ea7389da803b198c50380810002020c02792850caa016c008801d07e203dca8b8bb50a0e492c20788e707b601da02dc081250a1954088801500460dc45c982e3047e19bc826805a8223020494281110caa2e9400b81d7027e056422881d90cde26fc2b98043097a10dc548940109f606f48844159a4960fec2e59078827f005c9f780810002478c560840f0bf20fbc2c1822d0253433c26680eb27e9)) (q (ReplayFast.packedGroup 6 0x17b40b6c051258a0912084c2a30b4e08a4084816d05e2117483c86f502f105b608480170b4e08a41518aad067618b48b2819f08ba0b8c0eb81b482130a8c0848017067645940c941098c82005c0ab85ed00c22be404084bd02b22b4c57b81091816049a0abc0170c7e0cec040805100f203cc0ea8157054608a48b280cd046a2b040c98411047e11740bc40cd95ca03320abc01706364b12040c23b02d2000400b833b038a1ca4040841b02ad02060e29331002e0cec040841f03d9020603c81c5002e18fc316816d0e5605a4000833b24ae020406a808c8103005c3208287010228147b489fb1e2907160e280170bda005c121824d80c209160ea80788487005c402833b253a064a0e2c0170c7e18b40e2833b02d218fc316834f253a54541a8423b8b36005c2ee84b504360cea0d8c23b1c51026e0d88e168123024404d8432847b0e8406f84b084772a1c03c408181020f22079c08101e502ee04080ba8473020441f40838102020a11ac08108e906de04081b6845f020494a422d860a09ea0abc08102ad088e18282c6843f02041bf41bb810206ea10dc30505bd034e18280d28273020409c421981024a120c0c305030108560408342840f0204139405d81020172102c08107f907fe040894c83fb020410f41fb81020e720fcc305101107d618283e683e30c1450c41ef810210120f4c305177d079e040833683cb02043ec4175860a05d209ac30502690776182851483af0c1431541d5810228c20e5c0811779072604088a4838b0c1447341c381021fa20dfc3050e8d039604080e4836b0c144f141ad860a25620cfc3051311067604081c883230204466418d860a10fa0c2c081092505e61828b3282ef0c1434c416d860a18f20a8c08124f9052e040902e82930c1480040d78102035a015c3050055051e0408a4e828b0c142c1413b81022942095c08114c1049e0408a3a820f020452641018102290207ec0811495032e0408a5e8183020451940ab851a0b34309408f9e12395c12b8db6808b020404880d6800300040af81dd011e129c0308045010204e40658000811f000402285a10bd242ac15f81330bda17ac329838d0102545c05c400181560afc040804501560b042d085e90a82023c97280010bda55bc00b860f01820bec12f80c99c2e3c2478c8ef702424eb2060caed060102ae02284a7015635bc1f240ab811e4b9429b8045010203240f78203094e01840558c1b15f605b44f482fb21de5122055c4a700c2011404081390219029e2b783fb040d023e04784a705fa0334394408f894e0bdc17e804501020004026808f0a821684ab78cd505820dc43079242811f27a40478e171e123bdc9ef8f1a811f07ec047803f027638b2047c061011e38a47598f710f2a3c12047c08f064a027c75b408f934e3892045c669001d01f617d801880b7016457c4007851e016400b803b000e016c03c85170842147c07284fb014a0004302807d0cae49c422783c10fb20e5c6aa836902e634bc38a873d045d01f6003803b01ca181402d8427236601da02dc6d3002e41ac00fc017232d003e00f800f076a080400f400f80fa007c0408a5d0116007c100808114ba0d6c02d8b9d00fa2a940b9800f140e2e8c1c48bab025603a43d983c5097a0674355810f0935022e1c282dc80fb01f401d8baa80fb281c5d1807d1652007c007805b173a13f476e8b6506ca0e1c794407da1c2007e03e805b003e0754052808a803f281c5d1805b173a2eac27e808114ba2ddc3e081f5001e007c1ad95390396442443d86ab097a21c41bd849516ca118ca12401f96ee003c00f836b152e2ca200fca071746016c5ce84fd011e2ddc0fa800f0396442400f86ab097a126a047c07d140e2e8c5bb800f00b62e745d584fd014e022c0479109097a2682053ca071746016c5ce8bab09fa2ddc50080a503aa0354594836b221212f42fb408f86b650f2045ca071746016c5ce8bab09fa2ddc0fa800f154a28f414491ed07fe338a03ec03b010229745038ba316ee1f0402d8b9d154a54a40b985810309003e0408a07174629740f9852317561ecc27d805b173a14945528173001e2ddc0ea8a3d0b020a2405391ed0396461c2f9858f08ae417444f8408801f016c5ce8525154a05cc5038ba314ba07cc2918bab0f6613ec4ff8a0300f229540078b2905ba0dbcab391c708923b1c40c88210c2e184425e88c323522dbc1ff84630d16113c59f84dd0282049c250807d08da2e5445c88b50f064c5425b814b0ac60f845d486d7046a193438285bc801f281c2918bab14ba1494552807914aa016c5ce8173174607cc3d984fb050e022c59f800f0742037c04791a916de02ac22481cf1d8e34742c7868b024e128482e88b708d902ae2918aa517560d9c5b281a316a2281c5d1805b173a08040a88ba901d205245ca408f83e6231c46590070962041c0a0807325a5022e8fd844f22ca2d941ff826106ce05e2007ca07174614945528523175629740f9807908ae0a1c05380ab02022cfc007870b011631e40ce408b840203a203ec14523b22d42007c3a100b62e742928aa502e6281c5d1852317561ecc27d89ff1406235c46c909f118612ec47791a916de049c231800f028e05145ca8b5107b2133486886f72101003e045800f2a7e228449584090c960b0a02dca0702ee03f4199851100b6) (q (ReplayFast.packedGroup 6 0x120475a8f6100aa099a034c5d3007a1204247829a80b301047b28e2b007a36fc78c8e6704ae01640348f6f02d605d441a8f4510c6433c402830906620cbc37d83ab022101a601e8dbf04ae38ac09981131ee501667338dbf1d6a0e6c0f083a713350106049803d800e01040008e67007a3cfc78c92c7049617b475a89f524560a1c14040418002399c21a803d9c5617a47b780011cce00f40f0817b1e3205ac41a886300823d9424781610466043c430833107560c2433140418002399c2f48f6f1c563c640b588310fba05ec0f0870d26d202747a240179e7e38ac01f90491ee604cc7b7899f07ad004e114822b047e0512003c05925ea005c00080410cde05a425e8007026e16b40098119071a174c66a834d00d2110c3ff832300f211441ad806e8083005c000811900ee455c02c401780b202bc05c8bfd0232005c563946b01ee023200bc38d023202bc05c80770bbe17045fe915f0082004c0038017050e3fc495893fb014502e605c80bf000e004c00b8fef109202bc08c92c508ce4ada05fc0b9002e001c08c8443015e0a1c7f8843b030102e605c946b023203dc02c8119017d02e697a80af023202e456392c5017f110c47d40b9823203da057d2f5023203dc07380730251004e08c838d000e005c02c956f230204cc2e185c50b8203ac05780b90026039c97a907924d64dcc36f8b471e2502e61d38058815f016409981f481530aec563408d80ee2ff41e78091000e049c0d48de4808312f493594e6802301041834007871a02fc0548079000e01cc04692f5002202441e780b9000e02fc03c80a925ea004407680af03ca086402181390c8a1aac0da83ad20f20ea410f40bf800e045432287cb04de078c0bb800701524b3403c820b011a17a405c40a9800e010c042805f027901be05781e504320ebc10f401f88423b5a003c0070f9601bc0548007003e04cc2f1879b0cae0dd400c80768153001c3e5815b0552001a00fc20b000d004610c81d90385001e07d80a9000e030c00f400781f602a405f80c725ea001c008804b009201dc0b4947b23661334962893a803f03ec05480bf002e3c646d980070cca05241c680cf1e12109c20e81631e2a073400f88c8819f0a1c2c88035271e0f5c5b08f0d110a3b3c21088fd054a3c543fd8f06817f43d405f80cf0291031e07d80a90cae356406380cf03d1031e07d80c70cae356402583db0292058c02c81d11c22207a063c65701520a1c784866f2056064445540a99b664bd4003866502d2031c2668e530cde385c01e81310cae356481880f501ae3c2c00880a91e2e04ccab4862312d904c60638e53002e3c6433281bf01ca04c4767809526f2085403b40d783d2035a0ecc32d03c906fe33590f48353040c03c416d821201740b681a9083e55d20d4c05d0a3a10ba0b6c05d085655d2094c8ab01233c24023cdb3000236cc0ff809100f2011c0b6408d81ce0b6a023c08d084e0834aba841d008e021432d80c4811b083409481a9013a17a408480c5137e4a74228951508320f6c206808d03aa086c4f794430db104a60df8109025106fe78985e90a9e0ddc5ec8b4a82db07fc6d9816d02f717a4108416d8bd205b43348afb0ea6003a0b6c5e91e2d0246048807902f617a40df8e71083a10647018fad0eaa05b20dfc5e9021219a433e800e82f7123c2f48fb31f4a19a424780470bd2003c3bf838d02f604e2048c48b00f21334836815f041a011c08480c501220f6c32d81df17ae00ac0df81d925e108362f4805883ff042478c405ba58a016a05bc055011317d4044802f00fe552c3f587ef203e20ac05b82d904d904b660490710f0e04b20fec45b097e1b6c25481c70051075e9e5815928c906068718430819b0334364880b2812060444e40cd8d92075c066830683eb00040b4414382861512022c043008900761d5801c83db005c2f641dd802e0e020ebc01707c507260408a1a838b005c17541b7802e4f120a7c017029d06d600b85ba81c7005c071419f802e548a0c9c5ed03f906168fa82e682f30a940ff417584b60e420b6c593209e0d2c8d2415781ea1df209ec11521690406966805c8053116c1ca80288177097410b40818776017203ac07513510176040801700ba02ec1c0859b067626fc0ab40bb8102005c05d813d00ba548ca4080f90201055e00b86432882266209ec08100ba005c4f695230202111c4de816d002e0ca2080c0170176433c12640bb8176020402e8017067601e4165822303de190c2d185a70202108c20f828b178a2744383822f28120c3c22841018102017400b833b0446190c2d183290b4e01e402881b68177020402e801706760424080842301ca072c215807921621bbc0ee819d0175040600b81010676020402e80790596088c32185850b46169c1458529178a2744276870707ae08bc44594091072112c9e1840d083e0fb2080c08114fe020400b81ef165201743068b2d02022c9c19d81f30a064a748b5864916090426079807881a7000418340af830a530455140838aea04ea02ec03b0102005c19d863b0a46020c3e1817500ba1c94069813d29da02bc28d820d0f9e1d0439f94d31e0e3ca45bf86ac80bb1aec3b281f500b9020e00b85ed02120184040833b0076003c03c81fd158208bc21185d91e2e37d404183b70391042600b8244810304240ab8081002e) (ReplayFast.packedGroup 6 0x3c3de812b08b607cc29d8a0f14162dec8c3835b037a02c40a18b42804f2eb40138053097a128c0ae904108e22e8401888111551009e5d680270cc608049658b2d076a0804095800f06b60e1c55480290c65009e5aa8bad0256003c22d81f3004e1764846812d168612f4251815300ca01cc7f4895f24ee2e3a032c1530256003c0b28aa900622e8493d82090f420f84402926512662e3a013cbad001e04ac22d81f30a76009c5a1806516f6004c07c820100de430c05a88dd038e0504803810b02fe01cc881406f897a553c2514065804e2d0c5d686dd025607cc29d806f10ee217c03281c701c20c5c2808b8e80cb04ac007845b0a8612f43de80651095009e5d6800f0f7a04ac22d81f30a76283c505864901be02245bd806f1096009c1e68911250621cc2ea85d70526427c43380b7058902265d68089097a128c0a990588113003c32486dd073e1ef4095845b03e6283c50590c3025a27e455a88db11ae17542eb891d092e1c4c2f8868920c5014e095800f08b62eb486188e310fa2bf42ec8c350e1e2dec35592cb165a02240298aa90c460e1c06940b58dba04ac007845b2186236c42f853b062e08c405e408984024aac014c12b03e614ec0078aa90db202b40748b99094607f401483e101b2038455d8b8e80a704ac0c7800f0c660d6c97286088063063c00787bd0256116c5078a0b09fe455446d88d911ba22ec40d900700a602b431981a11ada02d41b1860900e600c406d80dd03462d5438d92d3175a054c2518b99034a119497440538256003c22d87bd22aa238c43e853b141e282c59680531686004c33080f9238a2da469c80c480a7116c3de915511ba241480388d710ce427c471817309fe07cc32480df047a0b1486281d3004247f497e939b00a616d42c38088818b4b2c5bd4097818610b40208097258a012406b40418186005c03c800b015e19a40208e648187031402e83bb00f2042488280c7050e0a8c06189df019604ea061c05d09b601e4062910521aa030c02e40c7818a01741dd9105019e135406340cf89b6000a062d2c5019e042402e83bb018a26a2067d2c5050e01741dd8079021223ec57580cb89aa0072063c00f00f23c5c86a81270bb2032a061c3bb00f2441400e808b0a4e04ea005d1050186003c00b8079031606c43348f3d0b221abc0058be31ee21a3c2418f5e818b040400140c3891e00ca060c09d00f101de03b8078800f001c0eb4083800e020a007c007001d02fe0038238817b001c0ac40b9800e0ba2058c007037502be0038af88157001c0c140a5800e081a051c0070325027600381ee8127001c0f3408d800e03ba045c007049d01fe0038a7080fb001c5f04077800e0752037c007036501a600384b480bf001ca1a404b800e0312019c04713d200cc0bd872915f5011e0038047006605ec03b4047806605ec7b880591c5221544179011043a05840af810900e6011c37c877f013a017c7598f4312f208dc1858309057a3c140c394d7124a12047af403380b201f478b806f1ee236f41128837102600cc2cb860d00d237d4025841d084e3d2c09f80ab26663b847148287067a052a034cf7100f236f411288370ffa204c39b8bd900d23d2c20c8f6880fb001c02c821d258a01de57c807901e6019e334801680b3001c03c805900cd01c69628afa80df042400b40679cca019c0fa4069816238a2033c109002e05f40008dbd1ee2122c2408e29027e3da47af80310e5a30f478282f71e55016e149812480b303cc045801680ab001c0458078809b001c2f6401f856a0036532800c8027001c19d400d800e0154157801700260a84143800d003e013403e80591b823c6c7b8825d15f219a403c405982fa1d5c0b48481083a016447f88eb209610542ab405998da40b476b401f8026015400682af002e0a84143801f1c5a1d5c70985f51c364f0401a803f8002361a00fc01300aa0034157801705420aac1438059003e3b947a08591007e2d8485b8881110a407c44688fd01aa108428e80791e9e4ce422a84592182030200fc007050e0abc15582a1002601540068059002e1d5c00f8ed30bea108428e901d00f23ccc47c86e71471007e1578017002601540068757050e0aac1508059017a17d42f9801e80b3005c02c85610bea3b4c7728edf007e009202cc189002e01647a08591007e415202cc0170b1e02f479d819b071e187a006c2af002e0a8415582871c323cbc76885f500b23cac03e8f1d001a062405e400d9da2386400084fb1e3a32a40528db50b1e247c5f184e311020034005811d023e407c8a8901301be07ac0e74059855e0aac00385d31b96003a02ac2650027000415086c50b56004c3378276802751ec00382af0542030c02486c505f616ac02a80590442004c0d6840f0675016600391072852090403384510675015602485ab05f61b1402a8007083a1224116833a80ab0aac15080d501864b9402486cd05f601e402c81490cde015202cc02b022e046c0de8e1912a63c7202ac00703aa01c403085e7000e0fcc19d404180f2087402d8669165d00f621c83f8802f001c01e8dbf1e32016400b825d04a23dbc5728eb4802f01640208f651c5600f46df8f19006201a479f801711161fcc9a1807f1e8a002c02a8be31d6a3dcc0998f6f133e12ac3478f6080d3001c715803d1b7e00c40348f6f15ca)))) (q (q (ReplayFast.packedGroup 6 0x2e10e8003000a002c915808e801700c410e800b002e24fc01c8078801736dc002ca0700060304532800b25960354002400b843a072402e8b8129620016005803b003e018c042802d043a00a4021803d0026000c0bd802f00e6005c2c98441106e204c44488c1002a42dc1fb8035012237a400281990242048c1968f3b1df63cdc23f93950d961274262403b82ce007c03180b9040654c410e8029008600f40bd807325fe135c46a91af0462004c16780ab007609c41c180468077004c00181fb00fe00ea023c6630191010e031805d235e0144101814d0a6e48d403582470aca067c0e282712a4900a600f8063005201740288203020900a600f8063000605ec017821d056e010c023828125fe1d7c01484db137d011e03f922b1e79010e15b89f50502013200fc00302f600bc10e80610d22011402182b7003e0132022c10103d9010e2f78691086e10c405083eb24ee25ec025403da5ca0e140018c790776028a01dc2490fbd00d610e84610006089c86483f6805f00d410e81150c8a01840bd804d005e01e201ac3f5004a087432289030063000c915402f817e10e4153400b95ee02bc093845b0219001e01d835b000e09848d780af00261efc0059283218a142484f827910e629e4a9c402b80564b2c0018b04805700ac59e92cd00262b4c007804d168217641968f168057003c07e845b00f10096097804c8047000c060401fa59a027200dc5d30186019a009c013010601e200ac05d0aa9004e00984fb20d9004e966804d011614747b4400b8af6423a003c01f0571000e00180230016135c02e801712c2001c53380750242004c00d858507b60052009c00b0006008c26b805d002e001c5338075002610e44b08ff100560a1c07c8a13247e55bc95b8849004a096481c40258632123c02c401b8016000c01184d700ba005c0038a6700ea0a1c0128ff1099a004c01e940112c200ac176804d00fa4adc81c80931b9d001e00580030046135c02e8ff100261334143800702ae010c13f801b0132029a015c00b016900568888970801700c40058023050e1364266801309d234dcab7802f0046002c14384cd0062004c2748d370aee025401a8025008600ac24c919b08fa00540bc404382ae09f201ec1b9068e055a01ac023050e0094015800b0062004c099848d090600d41028096806b069c0fb866b01a205fc09a80f906820612017c031001600ac011802508420c44021803c801700ac143800b002e008c001802f1386164401a84830d1e019201ac2870016005c01780030056270c0ed90491116008c26c80350b5e2f8c1d18123031e0194022847f041e1d54029403580461364026403189ae008a015c0230033123c00c4023804a000c14380810016005c0b480430356008c0158095006217a402a94d680630a1c040800b002e05a402180250356008c0158095005e000c504856b08c2270c2c883d7111620549d880350e9e011c0ed82f90061011e384917a806b0a1c040800b0111008e011818d039500be00180b2804b00bc0b48003004a00bc49494cf012a0a1c3518150805f00bc0018025299e24a4143803b042a081401a8306807b000c0528040806b0a1c0998523012d00be0448025850e017400584d70101002e02e9531085655d48d7804503ba030a001c0030016009414382fd138e2734024814b012a00040f440258002002c0018025006616b400c84e10cde02d44e3848109ae457c17b81f1002500960b48a0700063c248818f1b1c2e002c00b80130af201bc77b91a7099a4e54a0d400b940e0172001c001000651ec02e4003800200bc00182f705fa00640fa80251b6e0a1c4b98b4904ba002a012c02f00060bdc17e801903ea009401a8b490016097405b4035850e25ca012c2fd0092005c1438d871c3638b470a8035077e1644109868d004a389c0d78421062203940ce807902de387c04390b71102223402b882b081238742d8803c807f361c12e8e288007005c143806f019a000a017c017016a00bc143806f00074804001402f816a020401f8001005e0d3426b866f0026017c228402f800200bc17e8046807f000401785a10b56011a017c02f00e600fa017c2f7002e01ec71482fd013600bc0588e2c80f70bdc70a80b522ae383488c830b1b0e2b340834047805e011c17b80b6808f00bc00b8081008e1eb417b807b1bea37e405d809e80f70f5444583a3015a01ea05bcdb10af23702017c01702fa020402389711b6e3cf46f48f41005e0bdc3838efb2606245c40993b11c3502d626c80808163163c04080b1122e22241ea83d7006a35e2058c58f2606155c506875508fe3c0a040c16d002e01bc05880b503ea02dc4b8808109c200ca05bc0b1016a005c04081f51fde163c3a784ed07ae221c4758557016202d400b81f501023fbc9588709256902d602e87710a6102c60fa816d125102060fa8287010224a414a805d0b4611cc0db40818da60a1c044805d01021dbc0a780e305f254c41cc853706b10226037801680eb394414c8de280df009c30a800e80cb397c1468eda803300640194053a2f601f403a4031aa0a3942013c027140e2e9a014d1650025009e01384d9004e04ac007845b006200a43418c7916f6461c07f8b12805304ac0b48073001e00c46b68027155202b463c8028806305a401384fb18ce17a45414029965a) (ReplayFast.packedGroup 4 0x66c8d7814700422d8a00dc1970119005e0048011009a0d6c17e82f9070a002c00980310cc6007401781c1258a11ac0274009801200440268017001a00cc00d8f3d1c523cac7b880f11be9006e00b800102d2005c000800f003601e200bc3070013003c00482ad002201341ad80170066009401a400980220134001800900160c0ca50839306f20e1438382d7011a009c00984eb16cd00960338078803f00fc70b40118d9a1bec26c8fe318ce00040ca8011004a01a4921801f006e2b9c0144035801a000466c8f2b053e3cf46fa8e291b7a016c770402b88d200aa018c111005500be15e81548007000c73240298006395a00fc0031cc100660018e06802b000c72a400b8006394a004c0031cd10016009800512d6100c1b68327139d001600982691059000e001804500060014061801480070874002801f0606005409992c5000601040054003803e087400b80050606005409992c5000601b441b87fd0fe202bc00c8d75000601e400d818b1bea040c0049230803f007c0148019002900a6001801f004a001410e802905f24b1400a802d015100a600f80250065007e00f8028805b135c02e4029843a0014183816902664b1426b8076803f0be401480032456007a014c00323b6001470d8f41022636da00fc005043a023a00ac00502d1)) (q (ReplayFast.packedGroup 2 0x4412e82d3003635e2004c007000a002400080172596440c0fc944911a61d0422f4007800a00340008017002201342228171024d00160078017002a0044026800b258a01c40fc92cb02d2440c093802b0e1a00140168006801f0064965801300e6005c00a800f0022002c16980310cc60234002896b06be) (q (ReplayFast.packedGroup 1 0x13400b800100063cac0068df51c523c5c0cb82d3154e29dc965832d0025000600b8011009a0014000800d000e002400f800b1bca065c0fc808c8017) (ReplayFast.packedGroup 0 0x50380230022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31169 : (runProg 6 (evenMask 217) (s31169,get4 s31169 0) p31169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h84 h88 h90 h92 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4578 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1885,(R Z6076 u104 104),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6978 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3632,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1072,Z5086,Z1072,Z1072⟩,⟨(R u106 Z2164 106),Z6264,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7265 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z357,Z3816,Z357,Z357⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),(R Z5308 u84 84),(R (R u90 (R Z1337 u74 74) 90) u92 92),(R (R u90 (R Z1337 u74 74) 90) u92 92)⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨Z3080,(R (R Z7496 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z648 79),(R Z4190 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1535,Z5751,Z1535,Z1535⟩,⟨(R u113 Z2539 113),Z6728,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3234 63),(R Z7615 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z886 u26 26),Z4706,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1959 102),(R (R Z6123 u74 74) u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2779 u38 38),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3670,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,(R (R Z5152 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2193,(R (R Z6350 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u113 Z2953 113),Z7305,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1390 u92 92),(R (R Z5374 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2389 102),Z6528,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3114,(R (R Z7514 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z693,(R (R Z4274 u36 36) u100 100),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5782 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2571 113),Z6777,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3257 127),(R (R Z7667 u92 92) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R (R Z4789 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1990,Z6176,Z1990,Z1990⟩,⟨(R u102 Z2799 102),(R (R Z7174 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3730,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1150 u24 24),(R Z5195 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R (R Z6373 u24 24) u88 88) u104 104),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u106 Z2997 106),Z7348,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,⟨Z1478,(R (R Z5471 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2467,(R Z6604 u104 104),Z2467,Z2467⟩,⟨(R u127 Z3154 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4438,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5868,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3274 63),(R Z7751 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z4867 u36 36) u100 100),Z1023,Z1023⟩,⟨(R (R Z2053 u36 36) u38 38),Z6212,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z7210 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1262 90),(R Z5247 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2303,(R (R Z6394 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u63 Z3031 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4138,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1504,Z5662,Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6670,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,(R (R Z7555 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),Z4522,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z6032 u74 74),Z1765,Z1765⟩,⟨Z2678,(R Z6939 u104 104),Z2678,Z2678⟩,⟨Z3324,Z7833,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R (R Z4584 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),Z6091,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z7046 u74 74) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,(R (R Z5128 u36 36) u100 100),Z1081,Z1081⟩,⟨(R u106 Z2170 106),Z6280,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2917 49),(R Z7274 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3827,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6464 u92 92),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3087,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),(R Z4210 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1539 90),(R (R Z5764 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2543 49),(R (R Z6741 u74 74) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),(R Z7639 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),Z4726,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1969 102),(R Z6136 u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2787 102),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z250,Z3689,Z250,Z250⟩,⟨Z1112,(R (R Z5156 u36 36) u100 100),Z1112,Z1112⟩,⟨Z2214,(R (R Z6357 u24 24) u88 88),Z2214,Z2214⟩,⟨Z2961,(R (R Z7310 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R (R Z5379 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2401,Z6548,Z2401,Z2401⟩,⟨(R Z3121 u92 92),(R (R Z7518 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z706,Z4294,Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5786 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6785,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),(R Z7675 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z4797,Z969,Z969⟩,⟨Z2016,Z6184,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R (R Z7188 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3739,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1168,(R Z5203 u84 84),Z1168,Z1168⟩,⟨(R u106 Z2269 106),(R (R Z6378 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u90 Z3004 90),(R Z7382 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4002,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,Z5607,Z1482,Z1482⟩,⟨(R Z2501 u104 104),Z6619,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3165 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4458,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6867 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3294 127),Z7768,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z4900,Z1038,Z1038⟩,⟨(R Z2104 u42 42),Z6222,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2871,(R (R Z7214 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z328 79),Z3771,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1268 90),(R Z5257 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,(R (R Z6399 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3049 127),(R Z7437 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R Z4150 u36 36) u100 100),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1514,(R (R Z5671 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u113 Z2527 113),Z6691,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R (R Z7561 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),Z4546,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),Z6040,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6949 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4588 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),(R Z6102 u74 74),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2762,(R Z7063 u74 74),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3645,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1085,Z5137,Z1085,Z1085⟩,⟨(R u106 Z2179 106),(R Z6304 u92 92),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2927 49),Z7287,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z390,Z3832,Z390,Z390⟩,⟨Z1356,Z5352,Z1356,Z1356⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6476 u92 92),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3093,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3093,Z3093⟩⟩,⟨⟨Z676,(R (R (R Z4216 u36 36) u84 84) u100 100),Z676,Z676⟩,⟨(R u90 Z1543 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2547 49),Z6755,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),(R (R Z7645 u92 92) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z4760,Z917,Z917⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6148 u74 74),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2791 102),(R (R Z7113 u74 74) u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3697,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1122,Z5184,Z1122,Z1122⟩,⟨Z2230,(R (R Z6363 u24 24) u88 88),Z2230,Z2230⟩,⟨(R Z2986 u42 42),(R (R Z7316 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5394,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6568,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3127 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z718 u74 74),Z4308,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1630 u24 24),Z5828,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R (R Z6793 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u63 Z3266 63),(R Z7684 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,⟨Z978,(R (R Z4849 u36 36) u100 100),Z978,Z978⟩,⟨(R Z2028 u104 104),Z6198,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z7202 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3746,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1179 u88 88),(R Z5209 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u76 Z2275 76),(R (R Z6383 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u90 Z3009 90),(R (R Z7400 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4018,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,(R (R Z5614 u36 36) u100 100),Z1494,Z1494⟩,⟨(R Z2505 u104 104),(R Z6632 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3182,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4476 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5959 u74 74),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2645,Z6904,Z2645,Z2645⟩,⟨(R u127 Z3298 127),(R Z7818 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨Z1051,(R Z5060 u84 84),Z1051,Z1051⟩,⟨(R u106 Z2110 106),Z6228,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2884 u24 24),(R Z7235 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3793,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1277,Z1277⟩,⟨Z2342,Z6412,Z2342,Z2342⟩,⟨(R u127 Z3057 127),Z7466,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1527 90),(R (R Z5709 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2531 113),Z6712,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3223,(R (R Z7565 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4565 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R (R Z6048 u24 24) u88 88),Z1809,Z1809⟩,⟨(R u49 Z2705 49),(R (R Z6954 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4638,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),(R (R (R Z7084 u24 24) u74 74) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3663,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z5146,Z1095,Z1095⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6339,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u113 Z2943 113),Z7298,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3849,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1367,(R (R Z5363 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u102 Z2383 102),Z6512,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3105,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z689,(R Z4250 u84 84),Z689,Z689⟩,⟨Z1550,(R (R Z5778 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u49 Z2551 49),Z6763,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),(R Z7662 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R Z4773 u84 84),Z941,Z941⟩,⟨Z1977,(R Z6164 u74 74),Z1977,Z1977⟩,⟨(R u102 Z2795 102),(R (R Z7155 u74 74) u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3706,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1126 u88 88),Z5188,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2240,(R (R Z6368 u24 24) u88 88),Z2240,Z2240⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7325 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z3907 u84 84),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1464,(R (R Z5465 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6591,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z722 u74 74),Z4422,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1656 u88 88),Z5836,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2609 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3270 63),Z7718,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R (R Z4863 u36 36) u100 100),Z985,Z985⟩,⟨Z2040,Z6204,Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R (R Z7206 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1254,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1254,Z1254⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z6389 u24 24) u88 88),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3019 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4038,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5653 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2512 49),Z6656,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3196,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4502,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5999,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2665,(R Z6920 u92 92),Z2665,Z2665⟩,⟨Z3317,(R Z7828 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3617,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1058,(R Z5069 u84 84),Z1058,Z1058⟩,⟨(R u106 Z2116 106),Z6244,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2906 u104 104),Z7255,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3810,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1321 90),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨Z3068,(R (R Z7490 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),Z4180,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1531 90),(R (R Z5715 u36 36) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2535 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3227,(R Z7574 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4572 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),Z6062,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4579 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1886,Z6080,Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6979 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3633,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1074,Z5116,Z1074,Z1074⟩,⟨(R u106 Z2165 106),(R Z6268 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7270,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z366,Z3817,Z366,Z366⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R Z5312 u84 84),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨Z2364,(R Z6454 u92 92),Z2364,Z2364⟩,⟨Z3081,(R (R Z7497 u24 24) u88 88),Z3081,Z3081⟩⟩,⟨⟨(R u79 Z656 79),(R Z4192 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,Z5752,Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z6730,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),Z7624,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,Z4710,Z887,Z887⟩,⟨(R u102 Z1960 102),(R (R Z6124 u74 74) u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z244,Z3680,Z244,Z244⟩,⟨Z1109,(R (R Z5153 u36 36) u100 100),Z1109,Z1109⟩,⟨Z2197,(R (R Z6352 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u113 Z2955 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1392 u92 92),(R (R Z5376 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6532,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3118,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3118,Z3118⟩⟩,⟨⟨Z694,(R (R Z4276 u36 36) u100 100),Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5783 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3258 127),(R (R Z7669 u92 92) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z965 u84 84),Z4791,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2001,(R (R Z6178 u24 24) u88 88),Z2001,Z2001⟩,⟨Z2801,(R Z7181 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u102 Z283 102),Z3733,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1153 u24 24),(R Z5196 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u90 Z2998 90),Z7350,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3982 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1479,(R (R Z5472 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2477,Z6608,Z2477,Z2477⟩,⟨(R u127 Z3162 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4446,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5869,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6836,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R Z7752 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z4881,Z1025,Z1025⟩,⟨Z2083,Z6215,Z2083,Z2083⟩,⟨Z2855,(R (R Z7211 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),Z3764,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1264 90),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2304,(R (R Z6395 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u63 Z3036 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4142,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z1508,(R (R Z5668 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z6672,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,(R (R Z7558 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),Z4534,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,Z6034,Z1782,Z1782⟩,⟨Z2684,(R (R Z6946 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3325,Z7834,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,(R (R Z4585 u36 36) u100 100),Z811,Z811⟩,⟨(R Z1896 u38 38),Z6095,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2750,(R Z7048 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3641,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,Z5134,Z1082,Z1082⟩,⟨(R u106 Z2173 106),Z6292,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u49 Z2920 49),(R Z7276 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3829,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,Z5341,Z1343,Z1343⟩,⟨(R u106 Z2375 106),(R (R Z6468 u92 92) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3088,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4213 u36 36) u84 84) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1540,(R (R Z5765 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u49 Z2544 49),Z6749,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),(R Z7640 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z908 90),Z4730,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1970 102),(R Z6139 u74 74),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2788,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2788,Z2788⟩⟩,⟨⟨Z258,Z3690,Z258,Z258⟩,⟨Z1119,Z5167,Z1119,Z1119⟩,⟨Z2217,(R (R Z6358 u24 24) u88 88),Z2217,Z2217⟩,⟨Z2965,(R (R Z7312 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z5380 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6562,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3122 u92 92),(R (R Z7519 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z711,Z4298,Z711,Z711⟩,⟨Z1606,(R (R Z5787 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2576 113),(R Z6786 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3263 127),(R Z7680 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R (R Z4803 u36 36) u100 100),Z972,Z972⟩,⟨(R Z2024 u104 104),(R Z6188 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2821 63),Z7194,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3741,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1171,(R Z5204 u84 84),Z1171,Z1171⟩,⟨(R u106 Z2271 106),(R (R Z6379 u24 24) u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z3005 106),Z7392,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z536 u12 12),Z4006,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1490,(R (R Z5609 u36 36) u100 100),Z1490,Z1490⟩,⟨(R Z2502 u104 104),Z6623,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3166 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4466,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5886,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6884 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),Z7788,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,Z4901,Z1046,Z1046⟩,⟨(R Z2105 u42 42),Z6223,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2881 u24 24),(R Z7220 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1271 90),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2329,(R (R Z6400 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3050 127),Z7445,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4152 u36 36) u100 100),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1515,Z5704,Z1515,Z1515⟩,⟨(R u113 Z2528 113),Z6696,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3218,(R (R Z7562 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z760 15),Z4550,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z6044,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6950 u24 24) u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4630,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),(R Z6104 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2764,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3649,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,(R (R Z5138 u36 36) u100 100),Z1086,Z1086⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6310,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u49 Z2930 49),Z7291,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3842,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1361,(R (R Z5353 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u106 Z2380 106),(R Z6488 u92 92),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3094,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3094,Z3094⟩⟩,⟨⟨Z680,(R Z4234 u84 84),Z680,Z680⟩,⟨(R u90 Z1544 90),(R (R Z5775 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2548 49),Z6756,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),(R Z7649 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z4764,Z922,Z922⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6152 u74 74),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2792,(R (R Z7114 u74 74) u92 92),Z2792,Z2792⟩⟩,⟨⟨(R Z270 u38 38),Z3701,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1123 u88 88),Z5185,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2236,(R (R Z6364 u24 24) u88 88),Z2236,Z2236⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7317 u24 24) u88 88),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5412,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6576 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3128 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4310,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1631 u24 24),Z5833,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),(R Z7686 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z4855,Z979,Z979⟩,⟨Z2029,Z6200,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3749,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1180 u88 88),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u76 Z2278 76),(R (R Z6386 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7401 u24 24) u88 88),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4026,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R (R Z5615 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R Z6636 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3185,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z745 79),Z4482,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5963,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2647,(R Z6905 u92 92),Z2647,Z2647⟩,⟨(R u127 Z3299 127),(R Z7819 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1052,(R Z5061 u84 84),Z1052,Z1052⟩,⟨(R u106 Z2112 106),Z6232,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2885 u24 24),(R Z7237 u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1280,Z1280⟩,⟨Z2343,Z6416,Z2343,Z2343⟩,⟨(R u127 Z3061 127),(R Z7470 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4174,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1528,(R (R Z5712 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u113 Z2532 113),(R Z6713 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3224,(R (R Z7566 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4566 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1810,Z6052,Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4646,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1956 102),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2776 u38 38),(R (R (R Z7085 u24 24) u74 74) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3665,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,Z5147,Z1096,Z1096⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6343,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u113 Z2946 113),Z7299,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1382,Z5370,Z1382,Z1382⟩,⟨Z2384,Z6520,Z2384,Z2384⟩,⟨Z3108,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3108,Z3108⟩⟩,⟨⟨Z690,Z4262,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5779 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6764,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R Z7664 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R (R (R Z4774 u36 36) u84 84) u100 100),Z960,Z960⟩,⟨Z1978,(R Z6168 u74 74),Z1978,Z1978⟩,⟨(R u102 Z2796 102),(R (R Z7156 u74 74) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z276,Z3719,Z276,Z276⟩,⟨(R Z1128 u88 88),Z5189,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2241,(R (R Z6370 u24 24) u88 88),Z2241,Z2241⟩,⟨Z2992,(R Z7339 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z3911,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1465,(R (R Z5467 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2454,Z6595,Z2454,Z2454⟩,⟨(R u127 Z3151 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4426,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5863,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2610 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3271 63),Z7724,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3557,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,(R (R Z4864 u36 36) u100 100),Z986,Z986⟩,⟨Z2050,(R Z6208 u104 104),Z2050,Z2050⟩,⟨(R u127 Z2847 127),(R (R Z7207 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3760,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1256 u26 26),(R Z5243 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u76 Z2287 76),(R (R Z6390 u24 24) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3024 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4046,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z5659,Z1500,Z1500⟩,⟨(R u49 Z2513 49),Z6660,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3197,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6019,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2668 u36 36),Z6927,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3318,(R Z7829 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3618,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1069,(R Z5071 u84 84),Z1069,Z1069⟩,⟨(R u106 Z2119 106),(R Z6248 u92 92),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2907 u88 88),Z7256,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z349,Z3811,Z349,Z349⟩,⟨(R u90 Z1323 90),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2348,Z6439,Z2348,Z2348⟩,⟨Z3071,(R (R Z7491 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),Z4182,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1532 90),(R (R Z5716 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2536 113),Z6718,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3228,(R Z7581 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4574 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),Z6064,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6972 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R (R Z4580 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),Z6084,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),(R Z7019 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3635,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,Z5125,Z1075,Z1075⟩,⟨(R u106 Z2167 106),Z6272,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2912,(R Z7272 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z368,Z3823,Z368,Z368⟩,⟨(R u90 (R Z1339 u74 74) 90),(R (R Z5317 u36 36) u100 100),(R u90 (R Z1339 u74 74) 90),(R u90 (R Z1339 u74 74) 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6456 u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3085,(R (R Z7498 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),(R Z4202 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1537 90),(R (R Z5762 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2541,(R Z6731 u74 74),Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R (R Z7636 u92 92) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),Z4714,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1967 102),(R Z6130 u74 74),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2782 102),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨Z1110,(R (R Z5154 u36 36) u100 100),Z1110,Z1110⟩,⟨Z2198,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2198,Z2198⟩,⟨(R u113 Z2956 113),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3868,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,(R (R Z5377 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6536,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3119 u92 92),(R (R Z7516 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z695,Z4282,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5784 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6781 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3259 127),(R (R Z7672 u92 92) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z4795,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2002,(R (R Z6179 u24 24) u88 88),Z2002,Z2002⟩,⟨Z2806,Z7184,Z2806,Z2806⟩⟩,⟨⟨Z284,Z3735,Z284,Z284⟩,⟨(R Z1154 u24 24),(R Z5197 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7355 u104 104),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u15 Z529 15),Z3986,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1480,Z5587,Z1480,Z1480⟩,⟨Z2478,Z6612,Z2478,Z2478⟩,⟨(R u127 Z3163 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4450,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6854,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),(R Z7753 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3586,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,Z4882,Z1026,Z1026⟩,⟨Z2096,Z6216,Z2096,Z2096⟩,⟨Z2859,(R (R Z7212 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3765,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1265 90),(R Z5254 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R (R Z6396 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3037 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4144,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1509,(R (R Z5669 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u113 Z2525 113),Z6676,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3208,(R (R Z7559 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z754 79),Z4538,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,Z6035,Z1783,Z1783⟩,⟨(R Z2694 u100 100),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3326,Z7843,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4586 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),Z6096,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z211 1),Z3642,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1083,Z5135,Z1083,Z1083⟩,⟨(R u106 Z2174 106),(R (R Z6294 u24 24) u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u49 Z2921 49),(R Z7277 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3830,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1344,(R (R Z5342 u36 36) u100 100),Z1344,Z1344⟩,⟨(R u102 Z2376 102),(R Z6472 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3091,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3091,Z3091⟩⟩,⟨⟨Z669,(R (R (R Z4214 u36 36) u84 84) u100 100),Z669,Z669⟩,⟨Z1541,(R (R Z5766 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2545 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3247 63),(R Z7641 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨(R u90 Z910 90),Z4756,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6140 u74 74),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2789 102),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z261,Z3691,Z261,Z261⟩,⟨Z1120,Z5168,Z1120,Z1120⟩,⟨Z2223,(R (R Z6360 u24 24) u88 88),Z2223,Z2223⟩,⟨Z2966,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5381 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6564,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3123 u92 92),(R (R Z7520 u24 24) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z712,Z4302,Z712,Z712⟩,⟨(R Z1627 u24 24),(R (R Z5788 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2577 113),Z6789,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3264,(R Z7682 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R (R Z4828 u36 36) u100 100),Z973,Z973⟩,⟨(R Z2025 u104 104),Z6194,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2824 63),(R Z7195 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3742,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1176 u88 88),(R Z5206 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6380 u24 24) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7398 u24 24) u88 88),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4010 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1491,(R (R Z5611 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2503,Z6624,Z2503,Z2503⟩,⟨Z3175,(R (R Z7544 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z742 79),Z4470,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5890,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3296 127),(R Z7797 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,Z4902,Z1048,Z1048⟩,⟨(R Z2107 u42 42),Z6226,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2882 u24 24),(R Z7233 u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z5264 u84 84),Z1273,Z1273⟩,⟨Z2338,(R Z6404 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3051 127),Z7459,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4158,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨Z1516,Z5706,Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6700,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,(R (R Z7563 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4558 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R (R Z6046 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6951 u24 24) u88 88),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4634,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1906 102),(R Z6108 u74 74),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2768,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,Z5144,Z1093,Z1093⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6312,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u49 Z2932 49),Z7292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3847,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1364,Z5361,Z1364,Z1364⟩,⟨(R u106 Z2381 106),(R Z6492 u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3096,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3096,Z3096⟩⟩,⟨⟨Z682,(R Z4238 u84 84),Z682,Z682⟩,⟨(R u90 Z1545 90),(R (R Z5776 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2549 49),(R Z6757 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),(R Z7658 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z4765,Z935,Z935⟩,⟨(R u102 Z1975 102),(R Z6159 u74 74),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2793 102),(R (R Z7115 u74 74) u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3703,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1124 u88 88),Z5186,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2237,(R (R Z6366 u24 24) u88 88),Z2237,Z2237⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7318 u24 24) u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z455 u74 74),Z3885,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1447,Z5415,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6580,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3136 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4330 u36 36) u100 100),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5834,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2598 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3268 63),(R Z7687 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R (R Z4860 u36 36) u100 100),Z980,Z980⟩,⟨Z2038,Z6202,Z2038,Z2038⟩,⟨(R u127 Z2840 127),(R (R Z7204 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3756,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1181,(R Z5235 u84 84),Z1181,Z1181⟩,⟨(R u106 Z2280 106),(R (R Z6387 u24 24) u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7402 u24 24) u88 88),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4030,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5616 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R Z6640 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3194,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),Z4494,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5980,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2652,(R Z6910 u104 104),Z2652,Z2652⟩,⟨(R u127 Z3300 127),(R Z7821 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z147,Z3615,Z147,Z147⟩,⟨Z1053,(R Z5062 u84 84),Z1053,Z1053⟩,⟨(R u106 Z2113 106),(R (R Z6238 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2886,(R Z7241 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1287,Z1287⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨(R u127 Z3062 127),(R Z7472 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4176,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1529,(R (R Z5713 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u113 Z2533 113),Z6714,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3225,(R (R Z7571 u92 92) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4568 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),(R Z6056 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4694,Z864,Z864⟩,⟨(R u102 Z1957 102),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2777 u38 38),(R (R (R Z7086 u24 24) u74 74) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3666,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1102 u24 24),(R (R Z5149 u36 36) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2189,Z6344,Z2189,Z2189⟩,⟨(R u113 Z2947 113),(R Z7300 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1388 u92 92),Z5371,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6523,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3109,(R (R Z7512 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z691,Z4266,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),(R Z7665 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z4782 u84 84),Z961,Z961⟩,⟨Z1983,Z6172,Z1983,Z1983⟩,⟨Z2797,(R Z7163 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R u102 Z277 102),Z3726,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1129,Z5191,Z1129,Z1129⟩,⟨Z2242,(R (R Z6371 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u106 Z2994 106),(R Z7341 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3931,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1470,(R (R Z5469 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2465,Z6596,Z2465,Z2465⟩,⟨(R u127 Z3152 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4430 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,Z5864,Z1659,Z1659⟩,⟨Z2619,(R (R Z6803 u24 24) u88 88),Z2619,Z2619⟩,⟨(R u63 Z3272 63),Z7726,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,(R (R Z4865 u36 36) u100 100),Z990,Z990⟩,⟨(R (R Z2051 u36 36) u38 38),Z6210,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3761,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1259 u26 26),(R Z5244 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R (R Z6391 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u63 Z3025 63),(R (R Z7406 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4126,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,Z5660,Z1502,Z1502⟩,⟨(R u49 Z2514 49),Z6667,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3198,(R (R Z7552 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4514 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6023,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2670 u36 36),Z6929,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3320,(R Z7831 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3619,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1070,(R Z5072 u84 84),Z1070,Z1070⟩,⟨Z2135,Z6256,Z2135,Z2135⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7258 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨(R u90 Z1332 90),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2351,Z6443,Z2351,Z2351⟩,⟨Z3073,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1533 90),Z5747,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2537 113),(R Z6719 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3229,Z7583,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4576 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,Z6068,Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R (R Z6975 u92 92) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R (R Z4582 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z6088,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3637,Z194,Z194⟩,⟨Z1076,Z5127,Z1076,Z1076⟩,⟨(R u106 Z2168 106),Z6276,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2914 49),(R Z7273 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3826,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u92 92),Z5325,(R (R u90 (R Z1340 u74 74) 90) u92 92),(R (R u90 (R Z1340 u74 74) 90) u92 92)⟩,⟨(R Z2372 u38 38),(R Z6460 u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3086,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R Z4206 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1538 90),(R (R Z5763 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2542 49),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R Z7638 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),Z4718,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1968 102),(R Z6132 u74 74),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2783,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z249,Z3688,Z249,Z249⟩,⟨Z1111,(R (R Z5155 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2212,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2212,Z2212⟩,⟨(R u113 Z2958 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3873,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1399,(R (R Z5378 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u102 Z2394 102),(R Z6544 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3120 u92 92),(R (R Z7517 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z705,Z4290,Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5785 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),Z6784,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3260 127),(R Z7673 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z4796,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,(R (R Z6180 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z7186,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z285,Z3738,Z285,Z285⟩,⟨Z1167,(R (R (R Z5198 u36 36) u84 84) u100 100),Z1167,Z1167⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u106 Z3003 106),(R Z7381 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z530 15),Z3998,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1481,(R (R Z5598 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2479,Z6616,Z2479,Z2479⟩,⟨(R u127 Z3164 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4454,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6861,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3293 127),Z7767,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z4899,Z1037,Z1037⟩,⟨Z2099,Z6220,Z2099,Z2099⟩,⟨Z2860,(R (R Z7213 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),(R Z5256 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z6398 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3045 127),(R Z7416 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4146,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1510,(R (R Z5670 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6683,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3212,(R (R Z7560 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z755 79),Z4542,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),Z6036,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u84 84),(R (R Z6948 u24 24) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3327,Z7847,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4587 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z6100,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,(R (R Z7061 u74 74) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z213 1),Z3644,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1084,Z5136,Z1084,Z1084⟩,⟨(R u106 Z2176 106),Z6300,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2926 49),Z7283,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z380,Z3831,Z380,Z380⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨Z2377,(R Z6474 u92 92),Z2377,Z2377⟩,⟨Z3092,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z671,(R (R (R Z4215 u36 36) u84 84) u100 100),Z671,Z671⟩,⟨Z1542,(R (R Z5767 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2546 49),(R Z6752 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),(R Z7642 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R (R Z4758 u36 36) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6144 u74 74) u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2790,(R (R (R Z7111 u74 74) u92 92) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z268,Z3696,Z268,Z268⟩,⟨Z1121,Z5169,Z1121,Z1121⟩,⟨Z2224,(R (R Z6362 u24 24) u88 88),Z2224,Z2224⟩,⟨Z2976,(R (R Z7315 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5393,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6566,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3124,(R (R Z7521 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z717,Z4306,Z717,Z717⟩,⟨Z1629,Z5825,Z1629,Z1629⟩,⟨Z2593,Z6790,Z2593,Z2593⟩,⟨(R u63 Z3265 63),(R Z7683 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3538,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z974,(R (R Z4839 u36 36) u100 100),Z974,Z974⟩,⟨(R Z2027 u104 104),Z6196,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2826 63),Z7200,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,Z3745,Z290,Z290⟩,⟨(R Z1177 u88 88),(R Z5207 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2274,(R (R Z6382 u24 24) u88 88),Z2274,Z2274⟩,⟨(R u106 Z3008 106),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4012 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,(R (R Z5613 u36 36) u100 100),Z1492,Z1492⟩,⟨(R Z2504 u104 104),Z6628,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3177,(R (R Z7545 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4474 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z5955,Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),(R Z7798 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1049,(R Z5057 u84 84),Z1049,Z1049⟩,⟨(R Z2108 u42 42),Z6227,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2883 u24 24),(R Z7234 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3791,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R Z5267 u84 84),Z1274,Z1274⟩,⟨Z2339,Z6408,Z2339,Z2339⟩,⟨(R u127 Z3056 127),(R Z7461 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨Z1520,Z5707,Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6703,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3221,(R (R Z7564 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4560 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R (R Z6047 u24 24) u88 88),Z1808,Z1808⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R (R Z6952 u24 24) u88 88) u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4637,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R Z6112 u74 74),Z1923,Z1923⟩,⟨Z2771,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z3661,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1094,Z5145,Z1094,Z1094⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6328,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u113 Z2940 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3848,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1366,Z5362,Z1366,Z1366⟩,⟨(R u102 Z2382 102),Z6494,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3099,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3099,Z3099⟩⟩,⟨⟨Z688,(R Z4246 u84 84),Z688,Z688⟩,⟨Z1546,(R (R Z5777 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u49 Z2550 49),Z6760,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),(R (R Z7660 u92 92) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z4771 u84 84),Z940,Z940⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6163 u74 74),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2794,(R Z7123 u74 74),Z2794,Z2794⟩⟩,⟨⟨(R Z272 u38 38),Z3704,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1125 u88 88),Z5187,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2238,(R (R Z6367 u24 24) u88 88),Z2238,Z2238⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7319 u24 24) u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3886,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1452,(R (R Z5454 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6584,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3137 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z721,(R (R Z4332 u36 36) u100 100),Z721,Z721⟩,⟨(R Z1655 u92 92),Z5835,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2608 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3269 63),Z7700,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,(R (R Z4862 u36 36) u100 100),Z984,Z984⟩,⟨Z2039,Z6203,Z2039,Z2039⟩,⟨(R u127 Z2841 127),(R (R Z7205 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z294,Z3758,Z294,Z294⟩,⟨Z1235,(R Z5236 u84 84),Z1235,Z1235⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6388 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3018,(R (R Z7403 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z4034,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,Z5652,Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6652 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3195,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4498,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5996,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2658,(R (R Z6918 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3316,(R Z7827 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z153,Z3616,Z153,Z153⟩,⟨Z1057,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1057,Z1057⟩,⟨(R u106 Z2115 106),(R (R Z6240 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2896,Z7254,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z344 79),Z3800,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1319 90),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2345,(R Z6424 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3063 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4178,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1530,(R (R Z5714 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6715,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3226,(R Z7573 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4570 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1813 u100 100),Z6060,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u26 26),Z4698,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1958 102),(R Z6120 u74 74),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2778 u38 38),(R (R (R Z7087 u24 24) u74 74) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3668,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1107,(R (R Z5151 u36 36) u100 100),Z1107,Z1107⟩,⟨Z2191,Z6348,Z2191,Z2191⟩,⟨(R u113 Z2952 113),Z7304,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1389 u92 92),Z5372,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2388 102),Z6527,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3111,(R (R Z7513 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨Z692,Z4270,Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5781 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z6768,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),(R Z7666 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z963,Z4788,Z963,Z963⟩,⟨Z1989,Z6174,Z1989,Z1989⟩,⟨(R u102 Z2798 102),(R Z7166 u74 74),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z281,Z3729,Z281,Z281⟩,⟨Z1141,Z5192,Z1141,Z1141⟩,⟨Z2248,(R (R Z6372 u24 24) u88 88),Z2248,Z2248⟩,⟨(R u90 Z2995 90),(R Z7346 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R Z3935 u36 36) u100 100),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1471,(R (R Z5470 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2466,Z6600,Z2466,Z2466⟩,⟨(R u127 Z3153 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4432 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5867,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3273 63),Z7731,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z995 u24 24),(R (R Z4866 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6211,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z7209 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),(R Z5246 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R (R Z6392 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3030 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4128,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z6668,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3199,(R (R Z7554 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4516 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1757 102),(R Z6031 u74 74),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2671 u36 36),(R (R Z6932 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3321,(R Z7832 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3620,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1071,(R (R Z5078 u36 36) u100 100),Z1071,Z1071⟩,⟨(R u106 Z2163 106),Z6260,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7263,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z354,Z3814,Z354,Z354⟩,⟨(R (R u90 (R Z1335 u74 74) 90) u92 92),(R Z5303 u84 84),(R (R u90 (R Z1335 u74 74) 90) u92 92),(R (R u90 (R Z1335 u74 74) 90) u92 92)⟩,⟨Z2352,Z6444,Z2352,Z2352⟩,⟨Z3079,(R (R Z7495 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1534,Z5749,Z1534,Z1534⟩,⟨(R u113 Z2538 113),Z6721,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3232 63),(R Z7613 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4577 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6977 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31169 ok31169)
