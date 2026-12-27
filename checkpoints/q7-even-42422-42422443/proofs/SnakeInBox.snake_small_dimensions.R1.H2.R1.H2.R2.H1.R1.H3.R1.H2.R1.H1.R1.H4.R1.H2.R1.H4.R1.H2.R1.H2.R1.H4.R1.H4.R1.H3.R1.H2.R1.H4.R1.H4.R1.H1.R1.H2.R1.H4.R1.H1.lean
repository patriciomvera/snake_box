import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s29759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 1098976173398655026) (lf 57349)) (node (lf 1564815) (lf 136353133035536) (lf 1564815) (lf 1564815)) (node (lf 100949364644899552838074382) (lf 846751503112175624) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 115455097012306) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 113260637044803) (lf 1098987168514932806) (lf 1138699)) (node (lf 11142328850567594819598) (lf 1008892084880932892) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843415) (lf 891794096455729172) (lf 1843415) (lf 1843415)) (node (lf 16980599019) (lf 8707745983091911983112) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 1597486) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 100063074844726) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 1004403883919212594) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 7453250299084138692628) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 138552156643452) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 138552290541646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 9002776811174164250662) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3342691) (lf 8560172056890246201400) (lf 1204363)) (node (lf 123156108116120) (lf 1116976278525034520) (lf 123156108116120) (lf 123156108116120)) (node (lf 62128917192783) (lf 1044940126038065160) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 134155384815708) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 117658683621392) (lf 1099008059235991644) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1117004868243882012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072629275) (lf 1098959680724000788) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419804) (lf 7748299120674179547148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537312403) (lf 1116992774085738550) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 112162668806202) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 1062954527366152242) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7453313349478921994260) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 123158389456992) (lf 1286173) (lf 1286173)) (node (lf 127008023044231) (lf 981897982155374670) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930661) (lf 1062957277017636932) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 9002947947960004640806) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 8707746011679214305340) (lf 9463472261)) (node (lf 1908903) (lf 123155503644696) (lf 1908903) (lf 1908903)) (node (lf 50033618214931) (lf 846753702135431180) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393833) (lf 6124985639985762959368) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (node (lf 958485) (lf 524334) (lf 958485) (lf 958485)) (node (lf 12839492374438441861148) (lf 1004418176765280294) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703804) (lf 7231970430594467725324) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893319) (lf 13691543616) (lf 10268893319) (lf 10268893319)) (node (lf 8389107741) (lf 14630469696) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 936849883938816056) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 7674728321559367811092) (lf 3522833) (lf 3522833))) (node (node (lf 88521223348365) (lf 981870486713761808) (lf 88521223348365) (lf 88521223348365)) (node (lf 113813212455051) (lf 1135043459230433400) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 1062958370959122502) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 7674728333653995716650) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 9003074060844199149628) (lf 11208351879)) (node (lf 15771984011) (lf 85766202310684) (lf 15771984011) (lf 15771984011)) (node (lf 16443400341) (lf 1098955282677751820) (lf 16443400341) (lf 16443400341)) (node (lf 16712114361) (lf 9002776794681489833992) (lf 16712114361) (lf 16712114361))) (node (node (lf 9346855575561) (lf 837759151358033948) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 136353133035566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 936853737262678058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 1044912086343974924) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345582600) (lf 14631329882) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 96718788228421268288241696) (lf 1117015860944044096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 882808887433527356) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 936830092528189460) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 1008908577555300368) (lf 778267) (lf 778267)) (node (lf 130306155323533) (lf 122609103093823) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679219) (lf 1098989367538212938) (lf 7852679219) (lf 7852679219)) (node (lf 3260753) (lf 9002839868166017318962) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 7305757431078695960632) (lf 90119)) (node (lf 2214830097) (lf 1135030259721961488) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967751) (lf 1004410478170505224) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389599349) (lf 1062964968028889170) (lf 8389599349) (lf 8389599349))) (node (node (lf 5033271307) (lf 136350381572163) (lf 9003056054142271029322) (lf 5033271307)) (node (lf 7717969971) (lf 13691486236) (lf 7717969971) (lf 7717969971)) (node (lf 2040033) (lf 936853735786283028) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 9002947931467330224136) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 136352529055790) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475160) (lf 117659958689846) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 8707628896098669903892) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 936856487451033668) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359031) (lf 6936804525309719674918) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 9002902921859335503928) (lf 7158066364012550996100)) (node (lf 19596607492) (lf 819738702581776408) (lf 19596607492) (lf 19596607492)) (node (lf 1513271053890756686) (lf 1062924286098661384) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986896951) (lf 1099005865245966440) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944059559947) (lf 10939662352) (lf 15944059559947) (lf 15944059559947)) (node (lf 499763) (lf 981870488190664732) (lf 499763) (lf 499763)) (node (lf 1126021967331868874) (lf 1004396186532397094) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792886373586534460) (lf 9002677717688710758412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537312389) (lf 12483584058) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 123157785346106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 893029) (lf 1098976173398679602) (lf 893029) (lf 893029)) (node (lf 3178761) (lf 8560117993903508357140) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521677) (lf 136350381572208) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035945575395639430) (lf 1008923977966157910) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868458) (lf 1098986069003329604) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506497) (lf 6936777505910978658346) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 8560199080687033729084) (lf 13221601413)) (node (lf 1515657) (lf 963882480644571160) (lf 1515657) (lf 1515657)) (node (lf 12470512451469747699730) (lf 891789698409218060) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259515496) (lf 6936642379230459625480) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 981874339165716504) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 7516717102) (lf 31339772698647) (lf 31339772698647)) (node (lf 794719) (lf 1062972118746890278) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 9002857861673805905932) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 119857706909760) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 16912449600) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927751) (lf 1004418177973239864) (lf 7449927751) (lf 7449927751)) (node (lf 3326229) (lf 9002893894868871446548) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 4295344144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8043708269824413548682) (lf 9150593980134220103758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 1099000917913403462) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 9002893906963499352106) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 9002920942854914785348) (lf 13356032135)) (node (lf 1941675) (lf 1134992876326207516) (lf 1941675) (lf 1941675)) (node (lf 16443285653) (lf 1004393986301149204) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302812360888) (lf 6936804508817045258248) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 44531361882121) (lf 112161126055964) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 1117012562409111598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 93464864456746) (lf 15101206689) (lf 15101206689)) (node (lf 2023663) (lf 9003074034455920082956) (lf 2023663) (lf 2023663))) (node (node (lf 12416393367) (lf 917571) (lf 12416393367) (lf 12416393367)) (node (lf 581699) (lf 13826097230) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 936853738470637628) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 945837291782946836) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 136347495432208) (lf 1319067) (lf 1319067)) (node (lf 1062963875027697804) (lf 860268901815189512) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8255332403) (lf 114362027835472) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 846774592655032370) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 8560136028093227171896) (lf 1106053)) (node (lf 4362346521) (lf 8043483061248158040088) (lf 4362346521) (lf 4362346521)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 1099000918718709842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033517067) (lf 107212852920336) (lf 1062963868517236816) (lf 5033517067)) (node (lf 63225878470707) (lf 123155772080156) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354475983000) (lf 1004418175557320724) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727732084829) (lf 9003074032256896827400) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 136351656640566) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 936853737799548978) (lf 1925315) (lf 1925315)) (node (lf 141304157634784) (lf 7231925398996240449556) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12550643867) (lf 1135024764781297750) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 136354072559706) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 945863680263340100) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 7231970444888118886438) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73733) (lf 3195245) (lf 1062950674377703480) (lf 73733)) (node (lf 1324114368627269638) (lf 112160387104792) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 123159329751244) (lf 1099000913752653832) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130743) (lf 1099008059235991647) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206973497100812292) (lf 107212584632344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 499769) (lf 1134992876326748188) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 6789203536828359393292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691192343) (lf 981886984287633466) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 1008918479200059450) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906709733) (lf 882810542673657912) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 7305757411287486660628) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 83567178874896) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081278475) (lf 119860458553434) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726093) (lf 936857580520210502) (lf 15906726093) (lf 15906726093)) (node (lf 3195205) (lf 7231952432688632627242) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 8707800054874742849596) (lf 2617319431)) (node (lf 127555698213000) (lf 8265069170114444247064) (lf 127555698213000) (lf 127555698213000)) (node (lf 16309248211) (lf 1004418175020449804) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710125199416) (lf 7674512142180183867400) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154239499) (lf 89620399128600) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855654) (lf 13825065006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 860285396771553322) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 9002893890470824935436) (lf 974943) (lf 974943))) (node (node (lf 1253401) (lf 136352529055808) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 123158993305664) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 1044957721445335096) (lf 16040927463) (lf 16040927463)) (node (lf 3244315) (lf 9002902902068126203924) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 7516569616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912724082885) (lf 1117010363386036310) (lf 114912724082885) (lf 114912724082885)) (node (lf 70926084186217) (lf 111057050501194) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359055) (lf 9003056036550084984874) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 9002947964452679057476) (lf 13745036271621)) (node (lf 1548429) (lf 837755296893321244) (lf 1548429) (lf 1548429)) (node (lf 47834326425623) (lf 860288693830090772) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 7453331357280361742344) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728584) (lf 1008895937198424092) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8120639543) (lf 1135043453861691438) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 1044957720505810986) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079))) (node (node (lf 12416393365) (lf 16912769148) (lf 12416393365) (lf 12416393365)) (node (lf 1630403) (lf 1671280) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098150) (lf 103360469106748) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162407) (lf 1098959680724238356) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 14630469648) (lf 1826977) (lf 1826977)) (node (lf 44535523139655) (lf 1004393985495842824) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 1044949469739343952) (lf 16846332147) (lf 16846332147)) (node (lf 3424599) (lf 7674728338052042227762) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 7453367412465659838520) (lf 1597573)) (node (lf 6510092321) (lf 9297861658262689251352) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125297806) (lf 1004418174752014344) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980582645) (lf 129749620613212) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624254603) (lf 1335312) (lf 1098993765584699474) (lf 13624254603)) (node (lf 837769598262853778) (lf 927853683893977116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278171) (lf 1044957719029415956) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 6936642381429482881036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893637) (lf 981884785264377910) (lf 1677893637) (lf 1677893637)) (node (lf 94905178124557991190806554) (lf 963870383332311094) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8929278100447367282850) (lf 97862910967858) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 9002812830075578630164) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 1117012565295038554) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 138553498501216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 122608700588100) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 7674728331454972461094) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 9003074058645175894072) (lf 4630618117)) (node (lf 127005875298439) (lf 1116976278525181976) (lf 127005875298439) (lf 127005875298439)) (node (lf 15034097870) (lf 765688908842614796) (lf 15034097870) (lf 15034097870)) (node (lf 16577781943) (lf 7231754255613330292744) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 878304192119652376) (lf 10537246859) (lf 10537246859)) (node (lf 7852204053) (lf 102258876825646) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057693) (lf 1004413778718703654) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 6936804511016068513804) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3691175943) (lf 1116994973108994106) (lf 3691175943) (lf 3691175943)) (node (lf 68723570860061) (lf 1135009369001164858) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 891813887665029176) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 846758099980615700) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 85764994203664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 1117015866581385312) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135037413930598604) (lf 122608834805830) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3342661) (lf 7674692304856976687146) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1062952873400959036) (lf 9597689991)) (node (lf 1342130966160039946) (lf 9298140881439586730008) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 2007251) (lf 1044912086343999500) (lf 2007251) (lf 2007251)) (node (lf 16712130745) (lf 9002677715489687502856) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301985295) (lf 1134996726496591896) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 16643981358) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 882798991828877354) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 9002920912068589207564) (lf 2105591) (lf 2105591))) (node (node (lf 84626873552489231146975240) (lf 13826023502) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 1008926169741606976) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1098983324787834936) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 8560199058696801173524) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 12214255632) (lf 270351) (lf 270351)) (node (lf 112713566560397) (lf 1135030259722092640) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323209296) (lf 1044957722653294666) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3539279) (lf 7674674294856513683506) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188963496839159812) (lf 100066497421366) (lf 9003056050843736145988) (lf 1188963496839159812)) (node (lf 129754989936780) (lf 9297996768450533867548) (lf 129754989936780) (lf 129754989936780)) (node (lf 14430134471) (lf 1004406080929234964) (lf 14430134471) (lf 14430134471)) (node (lf 8255266907) (lf 8560136001704948105224) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570224147) (lf 1134996726765027356) (lf 5570224147) (lf 5570224147)) (node (lf 4362543129) (lf 12214337590) (lf 4362543129) (lf 4362543129)) (node (lf 942187) (lf 1098983323848310826) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 9002758786880050085908) (lf 8658067569) (lf 8658067569))) (node (node (lf 6789122479188201341064) (lf 117661435977814) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 178127595151426) (lf 119860592590926) (lf 178127595151426) (lf 178127595151426)) (node (lf 136355080093924) (lf 1098981670956818492) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162411) (lf 6936741474914936373286) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 16912449552) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 1004400582565707784) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 1062972121565462608) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 9002902918560800620594) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3293533) (lf 9003056040948131495986) (lf 90117)) (node (lf 8191210140627507527822) (lf 1117005965339246608) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858300615) (lf 1004406080123928584) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867123) (lf 122609640112210) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1006739467) (lf 119857706909763) (lf 9002947967751213940810) (lf 1006739467)) (node (lf 1466419) (lf 85769423683612) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 1004411578487455764) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 9002893888271801679880) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 117660831105070) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 1116992771199598646) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 846774592856358962) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 7674611227969055965204) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644179) (lf 1008919577168183374) (lf 3959644179) (lf 3959644179)) (node (lf 15369609413) (lf 119861129461846) (lf 15369609413) (lf 15369609413)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 6936777503711955402790) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3178857) (lf 8707746009480191049784) (lf 1335435)) (node (lf 1368227) (lf 819738699360550936) (lf 1368227) (lf 1368227)) (node (lf 53331750412305) (lf 1044909887320743944) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147479) (lf 1062977068226936936) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 119857706909712) (lf 9003074085033454960744) (lf 13624500363)) (node (lf 466995) (lf 1135019266753396764) (lf 466995) (lf 466995)) (node (lf 104576584825608357357961242) (lf 1098983322371915796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 666609716838957068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86321931657349) (lf 1116999922186387510) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010609527555859234970) (lf 102262098100282) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 860261) (lf 1062972119552196658) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 7674674278363839266836) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 1117015863829921888) (lf 51129237069845) (lf 51129237069845)) (node (lf 1035945575865442498) (lf 1008919579919646798) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1062957271447494724) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 1098969576328888358) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 9002893916859104002108) (lf 10000343173)) (node (lf 12416508041) (lf 10201464856) (lf 12416508041) (lf 12416508041)) (node (lf 63227757748243) (lf 882810539720867852) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440295481) (lf 6272559592575707807752) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13758472325) (lf 927848735823216664) (lf 13758472325) (lf 13758472325)) (node (lf 11363716799950966112276) (lf 13690732590) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567320846287716380) (lf 122606687322150) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609204256956) (lf 7674692288364302270476) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12282175639) (lf 13691805760) (lf 12282175639) (lf 12282175639)) (node (lf 11658900736126696767516) (lf 15033172032) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7986815079) (lf 1004417078461595704) (lf 7986815079) (lf 7986815079)) (node (lf 3227925) (lf 882786896999645204) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638229) (lf 1008892084880637968) (lf 103914654638229) (lf 103914654638229)) (node (lf 129207314784459) (lf 8265105228598277226574) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 1062972120894373958) (lf 7449960527) (lf 7449960527)) (node (lf 3342663) (lf 882798991627550762) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 8707755023276515573828) (lf 13355835527)) (node (lf 1053944578863022218) (lf 10469359644) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2007237) (lf 1099000914021089292) (lf 2007237) (lf 2007237)) (node (lf 17249018089) (lf 6936777487219280986120) (lf 17249018089) (lf 17249018089))) (node (node (lf 44531361898509) (lf 89620667170844) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 138552156323886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 936842187357421610) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 1098955282677727244) (lf 2056431) (lf 2056431))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705601568) (lf 1135030259721961536) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 1004410481660166204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 8560226080294565445652) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 524304) (lf 188431) (lf 188431)) (node (lf 130305886822541) (lf 122609640030271) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 1099000918181838922) (lf 7986896979) (lf 7986896979)) (node (lf 3293521) (lf 7231970451485188653106) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 7674692312553558081592) (lf 155655)) (node (lf 4362346525) (lf 702645109048705048) (lf 4362346525) (lf 4362346525)) (node (lf 114912858267791) (lf 891817738707189768) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131109) (lf 1062972121699680338) (lf 8121131109) (lf 8121131109))) (node (node (lf 2885804043) (lf 89620398407696) (lf 9003074068540780544074) (lf 2885804043)) (node (lf 7718002739) (lf 113260167282716) (lf 7718002739) (lf 7718002739)) (node (lf 1843353) (lf 936830092729516052) (lf 1843353) (lf 1843353)) (node (lf 16846119099) (lf 945830694713180168) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 837769597188259894) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 119858981978166) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 891817741525762098) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 9002776801278559600660) (lf 17249050873) (lf 17249050873))) (node (node (lf 85232590957988797898440714) (lf 117658683834454) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 56630687948871) (lf 138552827412566) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 936856481008582724) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 7231952430489609371686) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3342697) (lf 9002920936257845018680) (lf 1089541)) (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 1062972116733624328) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 1099005860212703327) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 136350381572112) (lf 15944059559941) (lf 15944059559941)) (node (lf 417813) (lf 1008892085954936860) (lf 417813) (lf 417813)) (node (lf 999919527894007962) (lf 860285396503117862) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245805) (lf 6789149493632830849036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 702645114753925252) (lf 112162669617210) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227823600260169882) (lf 12483166266) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8707691946493453205524) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 138549404860528) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1117010369023246422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 1099000917779185732) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522881) (lf 7231925411090868355114) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 9002920938456868274236) (lf 13221666949)) (node (lf 1908921) (lf 981896879154085912) (lf 1908921) (lf 1908921)) (node (lf 12470512453668770955282) (lf 1004411577950584844) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515448) (lf 7231790284410349322248) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973579) (lf 981891931351760920) (lf 1140973579) (lf 1140973579)) (node (lf 30239992635415) (lf 136347495432238) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 1098983323579875366) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 7674728317161321299980) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 123156241842240) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 113263388508224) (lf 16980091037) (lf 16980091037)) (node (lf 7986798663) (lf 122607895281720) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 7674737328758622568468) (lf 3375385) (lf 3375385))) (node (node (lf 720662262378037388) (lf 376848) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634004080183119200394) (lf 9298167932724164952142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 1004417079669555274) (lf 131407344877774) (lf 131407344877774)) (node (lf 3260747) (lf 9002920928561263624234) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 936856480807256132) (lf 7305658333200028598407)) (node (lf 12684976269) (lf 100066027552796) (lf 12684976269) (lf 12684976269)) (node (lf 134154513055892) (lf 1004396185324437524) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 7231952413996934955016) (lf 2056315) (lf 2056315))) (node (node (lf 44532435656717) (lf 927831143905607708) (lf 44532435656717) (lf 44532435656717)) (node (lf 1515577) (lf 1135030259721961518) (lf 1515577) (lf 1515577)) (node (lf 17248821409) (lf 122606955757610) (lf 17248821409) (lf 17248821409)) (node (lf 2023647) (lf 6567788569145960087572) (lf 2023647) (lf 2023647))) (node (node (lf 88520954912905) (lf 1597552) (lf 88520954912905) (lf 88520954912905)) (node (lf 614467) (lf 14362968150) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 936852082962071612) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260709) (lf 8707809040083765051412) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 1671184) (lf 1319063) (lf 1319063)) (node (lf 1062962225558880396) (lf 666607518017028104) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7718199347) (lf 114355585384528) (lf 7718199347) (lf 7718199347)) (node (lf 3227987) (lf 8560136024794692288562) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8707709980683172020280) (lf 1138821)) (node (lf 6509830169) (lf 8264843990133075312664) (lf 6509830169) (lf 6509830169)) (node (lf 131405532684431) (lf 936853734980976648) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114419) (lf 127556167467100) (lf 16712114419) (lf 16712114419))) (node (node (lf 9597722763) (lf 100066497314832) (lf 1098992666073071696) (lf 9597722763)) (node (lf 102816619585683) (lf 10469900316) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 81370236551188) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 6124985642184786214924) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677893651) (lf 13087719478) (lf 1677893651) (lf 1677893651)) (node (lf 67623924883483) (lf 963882482657837110) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925283) (lf 936846585403932722) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7674647256766074994708) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 1008926174237950042) (lf 14698127515) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 138553095848026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 1004418178778546244) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 7674692302657953431590) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 1098979471933538360) (lf 4630585349)) (node (lf 1324114369164140550) (lf 981868287690801176) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 123159329751244) (lf 666609717040283660) (lf 123159329751244) (lf 123159329751244)) (node (lf 16577880279) (lf 1099008066416705644) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930122) (lf 819744752580083736) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4094107669) (lf 100059853537326) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057755) (lf 882796792805621798) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 6936777489418304241676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838675991) (lf 1008908582051905594) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 112162669199418) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 882806688410271800) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 7453331363877431509012) (lf 3178765) (lf 3178765))) (node (node (lf 85835946946058649289785356) (lf 10200743952) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328519692063694914) (lf 1117012568046501978) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 945864779774967878) (lf 16980484325) (lf 16980484325)) (node (lf 3227973) (lf 8560118005998136262698) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 9002947960054632546364) (lf 4764803079)) (node (lf 1400875) (lf 9298086838244058185752) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 76972190040076) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554793) (lf 666607517815701512) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301723147) (lf 107212585173016) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 14362001454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1004403883382341674) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 891789698207891468) (lf 909407) (lf 909407))) (node (node (lf 31337759301641) (lf 138549404860480) (lf 31337759301641) (lf 31337759301641)) (node (lf 516155) (lf 13691125824) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 1062950674377728056) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 7674755343157132083220) (lf 3391773) (lf 3391773))) (node (node (lf 846764701413179532) (lf 136347495284752) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 130306155323595) (lf 1008926170815397978) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722695761) (lf 122609103241290) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408207) (lf 9003074050948594499626) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 1062957271447470148) (lf 9739988966106397196292)) (node (lf 1941693) (lf 102265050841116) (lf 1941693) (lf 1941693)) (node (lf 12617996332616565440534) (lf 828743701672427540) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 7674692286165279014920) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 89620667564060) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 837769590544482358) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 1062954526829281322) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 7305658332095684329492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805780617) (lf 16912449603) (lf 10805780617) (lf 10805780617)) (node (lf 1663171) (lf 16644669560) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098148) (lf 1044938474623066172) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3211559) (lf 8707908119275567382548) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 15033171984) (lf 1269911) (lf 1269911)) (node (lf 61028331806795) (lf 860280996443275272) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662515) (lf 1044957723055947856) (lf 16443662515) (lf 16443662515)) (node (lf 3490135) (lf 8560172053591711318066) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 7674728341350577111096) (lf 1138823)) (node (lf 10805813401) (lf 819738698689396760) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092566125265038) (lf 105012488011784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114405) (lf 129757338239068) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476787339) (lf 1597456) (lf 9003074072938827055186) (lf 11476787339)) (node (lf 1089973376620322978) (lf 981896879422521372) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626206978123) (lf 1062954525352886292) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 7231790286609372577804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182728842672787832836) (lf 1008906383028650038) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 9150593966940080570422) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 122607492628530) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 6936804515414115024916) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 1117012567442522202) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 16643981424) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 1044942878508122180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 8707745999584586399782) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3285391) (lf 7674728343549600366652) (lf 172037)) (node (lf 1035927981061849222) (lf 13691453464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15034097868) (lf 860285394758287372) (lf 15034097868) (lf 15034097868)) (node (lf 16577650871) (lf 630578720796672008) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 89620398735384) (lf 112710479093899) (lf 112710479093899)) (node (lf 499733) (lf 12482723886) (lf 499733) (lf 499733)) (node (lf 1567320846489067610) (lf 936839988334166054) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872513900345131196) (lf 7231952416195958210572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838659591) (lf 1135009371618508858) (lf 5838659591) (lf 5838659591)) (node (lf 4362575901) (lf 1671232) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 1004411580903374904) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 8560136008302017871892) (lf 3375377) (lf 3375377))) (node (node (lf 86322065875085) (lf 837755296490422288) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 1135030265090900064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1044943978019749958) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 846770194608521258) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 1098981670956793916) (lf 10134560903)) (node (lf 1342130966965346314) (lf 1008889886931681304) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1728661) (lf 1044957718492545036) (lf 1728661) (lf 1728661)) (node (lf 141303956283625) (lf 6936723444023752441864) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706443) (lf 1134990677303123992) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 16912449582) (lf 135802102669479) (lf 135802102669479)) (node (lf 70925010313297) (lf 1004410480452206634) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105583) (lf 936825694481678348) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598996) (lf 14362632278) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 1117012562409111616) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1098979471933562936) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 8707773011286746021908) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 1116992771199516688) (lf 778273) (lf 778273)) (node (lf 130305886871693) (lf 122606687084582) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 1062960569982378058) (lf 1990771) (lf 1990771)) (node (lf 3178833) (lf 828760194145517618) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10268778631) (lf 10939293760) (lf 9003074065242245660740) (lf 10268778631)) (node (lf 25841409253391) (lf 10469507100) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650887) (lf 882810540257738772) (lf 16577650887) (lf 16577650887)) (node (lf 8255266875) (lf 8707709954294892953608) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422773267) (lf 107214597963822) (lf 3422773267) (lf 3422773267)) (node (lf 8120705081) (lf 112162400370742) (lf 8120705081) (lf 8120705081)) (node (lf 13060808272824844976194) (lf 1098971775352168490) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067553) (lf 6789167512429386874900) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 119860458971226) (lf 1269787) (lf 1269787)) (node (lf 178125514752004) (lf 123159127523406) (lf 178125514752004) (lf 178125514752004)) (node (lf 1925227) (lf 1099000917242314812) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 7231889380094826070054) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 113263388508176) (lf 1237135) (lf 1237135)) (node (lf 100948774286038799349235726) (lf 828737104602660872) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315699) (lf 1098992671106433104) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 9002920932959310135346) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 9003074055346641010738) (lf 155653)) (node (lf 1318945) (lf 1008926169741606928) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 882810539452432392) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121131123) (lf 1044950569250971730) (lf 8121131123) (lf 8121131123))) (node (node (lf 1812045835) (lf 123156241842243) (lf 9002956974950468698186) (lf 1812045835)) (node (lf 3959873587) (lf 1116978477548437532) (lf 3959873587) (lf 3959873587)) (node (lf 1761433) (lf 909808494965243924) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 9002920909869565952008) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 123158389325870) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 13691699254) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876131) (lf 882810542271004722) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 765693306687799316) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644171) (lf 981902377450422358) (lf 3959644171) (lf 3959644171)) (node (lf 13758931077) (lf 123159664394326) (lf 13758931077) (lf 13758931077)) (node (lf 8255266859) (lf 909834883244310596) (lf 8255266859) (lf 8255266859)) (node (lf 3506479) (lf 7231925408891845099558) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3211625) (lf 9002893914660080746552) (lf 1335443)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 62127843434513) (lf 1044957718224109576) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 1062977062656868447) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 119859854393360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825623061) (lf 8043708243428550230044) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357895706) (lf 1098959680724262932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 8559955859918876213260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537345173) (lf 1135007172595253302) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029098) (lf 1135009369000771642) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 1098976173398417458) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 7748461254658811691028) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 1117015865977405536) (lf 51129237069837) (lf 51129237069837)) (node (lf 963883583311200390) (lf 1135020369486250062) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 1062972120760156228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440961) (lf 9003074048749571244070) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 7674737350748855124028) (lf 13221568645)) (node (lf 15637880999) (lf 136349643374616) (lf 15637880999) (lf 15637880999)) (node (lf 12470512453668972421186) (lf 882782499154460684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122665) (lf 6567707497755597504520) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13758603405) (lf 963859940656201752) (lf 13758603405) (lf 13758603405)) (node (lf 1499191) (lf 113254932676654) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067548) (lf 1044926379995160614) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056891) (lf 846753701934104588) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 113260637044800) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 917568) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 945860937456959544) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 8560172037099036901396) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638221) (lf 85769423388688) (lf 103914654638221) (lf 103914654638221)) (node (lf 120410282221707) (lf 8265123242996786741326) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 8560172049193664806954) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 9002902928456405270596) (lf 11208417415)) (node (lf 1548459) (lf 85769423536156) (lf 1548459) (lf 1548459)) (node (lf 1613973) (lf 860278798225293332) (lf 1613973) (lf 1613973)) (node (lf 17249018041) (lf 7231925392399170682888) (lf 17249018041) (lf 17249018041))) (node (node (lf 44531361898505) (lf 10940022812) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 1117005965339246638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450596896) (lf 1004417077522071594) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056415) (lf 8707908114877520871436) (lf 2056415) (lf 2056415))) (node (node (lf 10268893333) (lf 15033983072) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705568800) (lf 136347495825472) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 891816086688284732) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 8707800032884510294036) (lf 3178789) (lf 3178789))) (node (node (lf 778263) (lf 13690732560) (lf 778263) (lf 778263)) (node (lf 1062963875027697860) (lf 127558314950719) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986896947) (lf 945870277333106768) (lf 7986896947) (lf 7986896947)) (node (lf 3342673) (lf 7453331380370105925682) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 7748479288848530505784) (lf 155659)) (node (lf 6509830173) (lf 85772107743256) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967695) (lf 1004411577682149384) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566565) (lf 1098993770618060882) (lf 8389566565) (lf 8389566565))) (node (node (lf 2885902347) (lf 107212584452112) (lf 9002956978249003581520) (lf 2885902347)) (node (lf 7717937171) (lf 117658213859356) (lf 7717937171) (lf 7717937171)) (node (lf 2039961) (lf 1004417076045676564) (lf 2039961) (lf 2039961)) (node (lf 9298289549712696230074) (lf 1098953083654471688) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 100066497396790) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 123157516910646) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 1004411580500721714) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 6789203541226405904404) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361555) (lf 1117010366271782998) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 123159932829786) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 1004417079266902084) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 7674674288259443916838) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3506539) (lf 9002947957855609290808) (lf 872488965)) (node (lf 30239724199943) (lf 837753101091291160) (lf 30239724199943) (lf 30239724199943)) (node (lf 12396716473473078771728) (lf 1098983321566609416) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130803) (lf 1099005867393450088) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 138549404860432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 958515) (lf 9150593952646429409308) (lf 958515) (lf 958515)) (node (lf 1126021967331868826) (lf 1004400584578973734) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067245757) (lf 9002758782482003574796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237015) (lf 927843788759089210) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 136351925076026) (lf 1548349) (lf 1548349)) (node (lf 958565) (lf 846777891391242296) (lf 958565) (lf 958565)) (node (lf 3227913) (lf 9002839851673342902292) (lf 3227913) (lf 3227913))) (node (node (lf 51129237020685) (lf 1135043456478969976) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 1135024767532761174) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868452) (lf 909835982755938374) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3547567) (lf 9002812842170206535722) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882786900221427845) (lf 3195253) (lf 936852082760745020) (lf 882786900221427845)) (node (lf 1908873) (lf 1008918476918358040) (lf 1908873) (lf 1908873)) (node (lf 14698602707) (lf 909804096918732812) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466164280) (lf 7305577260705321746440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154255887) (lf 1008895936929988632) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 138546787123246) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 1098969576328912934) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 882782498953134092) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 10939662400) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 117661435084864) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798631) (lf 1044940129259290680) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 7748524305053594992660) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413228692) (lf 13690585104) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8634058123378647646346) (lf 1117005965339525198) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293515) (lf 8560226092389193351210) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8560226106682844512324) (lf 1122313)) (node (lf 15906349227) (lf 7896026204447548293148) (lf 15906349227) (lf 15906349227)) (node (lf 1761367) (lf 860285395295158292) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 9002839845076273135624) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035172900632860393480) (lf 963877533110681628) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543159) (lf 136347495825454) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564843680) (lf 1044940128319766570) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023615) (lf 6789149498030877360148) (lf 2023615) (lf 2023615))) (node (node (lf 10805780629) (lf 16644333688) (lf 10805780629) (lf 10805780629)) (node (lf 680003) (lf 14631403610) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 1004417078730031164) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309861) (lf 9002956945263654748180) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 13825064976) (lf 1319055) (lf 1319055)) (node (lf 1062963875027648652) (lf 1004384089891045384) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 111830139851395719213236274) (lf 122609505894480) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3277139) (lf 8707709977384637136946) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 9002857885863061717048) (lf 1204357)) (node (lf 4362346513) (lf 702645112269930520) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125297862) (lf 1004417075240370184) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980549875) (lf 127550328922204) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403029131) (lf 102265520603152) (lf 9003056057440805912656) (lf 10403029131)) (node (lf 133603213631667) (lf 136349911810076) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 122605479362580) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 6567707499954620760076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1946329107) (lf 112162401181750) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550665754) (lf 1008918478931623990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 1004417078058942514) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8560090972305744085012) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 1008926176385433690) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 15033303136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 107764958068804) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 8707709970787567370278) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3260781) (lf 8707908139066776682552) (lf 1409392645)) (node (lf 12282290311) (lf 1008889885857677336) (lf 12282290311) (lf 12282290311)) (node (lf 14027440332) (lf 1004384090159480844) (lf 14027440332) (lf 14027440332)) (node (lf 16577880247) (lf 5460866824533992112136) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 878301993096364056) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 466965) (lf 100063074762798) (lf 466965) (lf 466965)) (node (lf 53332555816989) (lf 1004410480183771174) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653501) (lf 7231925394598193938444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691175955) (lf 1008913531397734458) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 1135019268766662714) (lf 4094124061) (lf 4094124061)) (node (lf 15638241477) (lf 1004410481391730744) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 7674692292762348781588) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 1008889885857349648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175256455500754599946) (lf 1135026966556016730) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676941) (lf 1004418178912763974) (lf 15906676941) (lf 15906676941)) (node (lf 3260741) (lf 9002839863767970807850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 9002956967253887303740) (lf 2617434119)) (node (lf 32438747488267) (lf 963853890657894424) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 122604942491660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 8559955857719852957704) (lf 16712130805) (lf 16712130805))) (node (node (lf 3154239495) (lf 1116982327987077144) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 14630469678) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 846770194809847850) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 8707754992490189996044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 1671363) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 136353133035584) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 1062972119954849848) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 7748542319452104507412) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 138546786975760) (lf 270363) (lf 270363)) (node (lf 114912724082829) (lf 1135026961187209306) (lf 114912724082829) (lf 114912724082829)) (node (lf 70926084186193) (lf 1044946177043005514) (lf 70926084186193) (lf 70926084186193)) (node (lf 3457359) (lf 6936804531906789441586) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188959098322862084) (lf 10939293712) (lf 1098986069003305028) (lf 1188959098322862084)) (node (lf 1941645) (lf 918836589034422300) (lf 1941645) (lf 1941645)) (node (lf 12618104422856248672278) (lf 1004403881905946644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332443) (lf 7748479262460251439112) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422724115) (lf 1116982328255512604) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 102266795671606) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 1062942977796333610) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 7674593213570546450452) (lf 2105473) (lf 2105473))) (node (node (lf 12416458905) (lf 16913031292) (lf 12416458905) (lf 12416458905)) (node (lf 1728707) (lf 16913105020) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 1044957721713770556) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863))) (node (node (lf 1269903) (lf 917520) (lf 1269903) (lf 1269903)) (node (lf 61028331806791) (lf 1004396184519131144) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 1062963874087403600) (lf 16577880275) (lf 16577880275)) (node (lf 3539287) (lf 8707746006181656166450) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 7748515317645549535288) (lf 1204359)) (node (lf 15100813469) (lf 83567179055128) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 74773166784520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549861) (lf 134153237332060) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 13691543568) (lf 1062977062656868444) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1008918477186793500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398212635) (lf 1062930883168428052) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 7453151215494289850380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321931657363) (lf 1008913531129298998) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399648923) (lf 1116992771199991862) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 1044940128856637490) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 7231952420594004721684) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 1135026963804553306) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 16912449648) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 1044942872669577284) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 9002893904764476096550) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 882808887232200764) (lf 4630683653)) (node (lf 1515687) (lf 113259898847256) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 828739303625916428) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13758472331) (lf 107212584779800) (lf 13758472331) (lf 13758472331)) (node (lf 958525) (lf 112162668757038) (lf 958525) (lf 958525)) (node (lf 1567305453124927516) (lf 1004417077253636134) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609606975676) (lf 828739303424589836) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838921751) (lf 1335360) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 13825065024) (lf 8389140541) (lf 8389140541)) (node (lf 1099008067021611204) (lf 909828286174543928) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457297) (lf 8707709960891962720276) (lf 3457297) (lf 3457297))) (node (node (lf 103914386186389) (lf 85766202163216) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416455883) (lf 136353133035632) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 1044957722384859206) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 8560136020396645777450) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 8707908141265799938108) (lf 11208302727)) (node (lf 12550758539) (lf 9298167903037351002136) (lf 12550758539) (lf 12550758539)) (node (lf 16443400389) (lf 1062926485121916940) (lf 16443400389) (lf 16443400389)) (node (lf 17249018101) (lf 6936741458422261956616) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 119860458373166) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555735073) (lf 891817740988891178) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105567) (lf 9002947933666353479692) (lf 2105567) (lf 2105567))) (node (node (lf 10330428896601853558792) (lf 14362894422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806208975238779568160) (lf 1135026961187029056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 1099000916973879352) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 9002920916466635718676) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 102258876825616) (lf 221207) (lf 221207)) (node (lf 130306155323589) (lf 122608700391487) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255348851) (lf 1062972121162809418) (lf 8255348851) (lf 8255348851)) (node (lf 3211601) (lf 8560118010396182773810) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10268778629) (lf 1335363) (lf 936857580318883910) (lf 10268778629)) (node (lf 61026049810471) (lf 112160655540252) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430036119) (lf 882786897200971796) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 9002857859474782650376) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 4496818222) (lf 5570256915) (lf 5570256915)) (node (lf 8120639513) (lf 963870381587300406) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 1099000916034355242) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 6936741465019331723284) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378259) (lf 123158993854560) (lf 1946378259) (lf 1946378259)) (node (lf 1459221259480481796) (lf 13825343566) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 891820491177246788) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 7674611237864660615206) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 119860458373136) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 1004403881100640264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 1098992666073096272) (lf 16309182643) (lf 16309182643)) (node (lf 3178845) (lf 9002947954557074407474) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7231970454783723536440) (lf 548869)) (node (lf 2214830105) (lf 1135026961187029008) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300559) (lf 882780300131205128) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867109) (lf 1044957723190165586) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885787659) (lf 10939662403) (lf 1098989367538188362) (lf 2885787659)) (node (lf 3691405331) (lf 1134992876326354972) (lf 3691405331) (lf 3691405331)) (node (lf 16711868569) (lf 1004413777510744084) (lf 16711868569) (lf 16711868569)) (node (lf 16846315739) (lf 936823495458422792) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 136347495456814) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 113261912113206) (lf 16711622809) (lf 16711622809)) (node (lf 1925351) (lf 882803389875388466) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 8560054943508725055508) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107127819) (lf 1008923975214694486) (lf 6107127819) (lf 6107127819)) (node (lf 1026932878448541828) (lf 14362214486) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 1004413780731969604) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 9002812839971183280166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3228009) (lf 7674737348549831868472) (lf 1597587)) (node (lf 1466531) (lf 918834389742698520) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 1062954524547579912) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896983) (lf 1062977070374420584) (lf 7986896983) (lf 7986896983))) (node (node (lf 1155085) (lf 123156241842192) (lf 1155085) (lf 1155085)) (node (lf 7852204083) (lf 9150548916650155622428) (lf 7852204083) (lf 7852204083)) (node (lf 138003407790235) (lf 1099000914557960212) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 8707529812508821061644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268876933) (lf 102265520652346) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029082) (lf 13691732026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1098983324385181746) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 828743701471100948) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521685) (lf 1135030262339436640) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035941177349128326) (lf 981902380201885782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639371844329750628) (lf 1098986074036666436) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3473729) (lf 6789203553321033809962) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 909830484996472892) (lf 10000375941)) (node (lf 15637733513) (lf 138548666662936) (lf 15637733513) (lf 15637733513)) (node (lf 12470404365078690807826) (lf 1004410478438940684) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 6789068426640514777096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 918820095354028164) (lf 963877532842246168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772796967) (lf 119852807749678) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 1062940778773078054) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 8560136003903971360780) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 117658683621440) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 16643981376) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 945857083193573432) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 8707745989688981749780) (lf 3293461) (lf 3293461))) (node (node (lf 103914386137229) (lf 1134992876326060048) (lf 103914386137229) (lf 103914386137229)) (node (lf 8634058124478226456770) (lf 981897975981359182) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 1098987168514957382) (lf 16040943823) (lf 16040943823)) (node (lf 3195211) (lf 8707746001783609655338) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 7674755369545411149892) (lf 13355901063)) (node (lf 1400973) (lf 1116978477548290076) (lf 1400973) (lf 1400973)) (node (lf 2007189) (lf 747678908379611156) (lf 2007189) (lf 2007189)) (node (lf 16712016057) (lf 9002812823478508863496) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143082815497) (lf 13087506460) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 1008926169741606958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821457) (lf 1004418177033715754) (lf 17248821457) (lf 17248821457)) (node (lf 2056383) (lf 9003056020057410568204) (lf 2056383) (lf 2056383))) (node (node (lf 10268893321) (lf 1335408) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 138546787516480) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 909830485197799484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 9002947938064399990804) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 123151745286160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 936861435992506508) (lf 860264503768612872) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8255332435) (lf 1004418179583852624) (lf 8255332435) (lf 8255332435)) (node (lf 3162451) (lf 7674692309255023198258) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 9518817189505810874372) (lf 3473761) (lf 846777891189915704) (lf 9518817189505810874372)) (node (lf 2214797329) (lf 918820096091324440) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 909832137216704520) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 1098993765584724050) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033385995) (lf 89620666875920) (lf 1044949469739319376) (lf 5033385995)) (node (lf 32439284424723) (lf 119857237147676) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711950489) (lf 945837291984273428) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 9003056017858387312648) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 107214598045750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 12214730806) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 909832140035276850) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 6936777493816350752788) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 10537361547) (lf 10537361547)) (node (lf 56630687883271) (lf 14630649946) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726091) (lf 945863686705791044) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 9002839861568947552294) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 9002956965054864048184) (lf 1409359877)) (node (lf 56628540203047) (lf 10201071640) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573325) (lf 1098953083654496264) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 1099008064269221996) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 878287699444989976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852154901) (lf 1116978477548830748) (lf 7852154901) (lf 7852154901)) (node (lf 1126021967331803290) (lf 860288695038050342) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067180221) (lf 8560054939110678544396) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1677910023) (lf 963872585778118714) (lf 1677910023) (lf 1677910023)) (node (lf 4362575931) (lf 138550948364346) (lf 4362575931) (lf 4362575931)) (node (lf 827461) (lf 1004406083345154104) (lf 827461) (lf 827461)) (node (lf 3293449) (lf 7231970434992514236436) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 702645106632753168) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829979639883) (lf 1008926176989413466) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 1004413780866187334) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 6936804527508742930474) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3277173) (lf 8560226102284798001212) (lf 1105927)) (node (lf 15637880969) (lf 1135019266484961304) (lf 15637880969) (lf 15637880969)) (node (lf 14430134419) (lf 945832893937762316) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259417144) (lf 7453151213295266594824) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 1008913529116033048) (lf 5301739535) (lf 5301739535)) (node (lf 65424633159703) (lf 1671214) (lf 65424633159703) (lf 65424633159703)) (node (lf 778319) (lf 1099000915765919782) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8707745985290935238668) (lf 974959) (lf 974959))) (node (node (lf 7896026202252887867526) (lf 136350381572160) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 119860458373184) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1044936275599810616) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 891794096254402580) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413228684) (lf 119852807602192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946257) (lf 1004418179181199434) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342667) (lf 9002947950159027896362) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 8707800059272789360708) (lf 13745036271623)) (node (lf 15906201741) (lf 9150404801462079504412) (lf 15906201741) (lf 15906201741)) (node (lf 65426781003847) (lf 1004400583371014164) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615723) (lf 7231970428395444469768) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512728588) (lf 981874339434151964) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825655833) (lf 138546787516462) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 1044928579018416170) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 6936723450620822208532) (lf 1958111) (lf 1958111))) (node (node (lf 10268876937) (lf 16644595832) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 15034056800) (lf 1614019) (lf 1614019)) (node (lf 1621361843598311524) (lf 945859282216828988) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326245) (lf 1062930883168403476) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 14362001424) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 747672311309844488) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 1044949475577888848) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 9002857882564526833714) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 7305793459875714990136) (lf 1335429)) (node (lf 6509830161) (lf 9150287705672744402968) (lf 6509830161) (lf 6509830161)) (node (lf 8191291231262545068174) (lf 945830694914506760) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 127558314950748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476770955) (lf 10939269136) (lf 9003074071839315427408) (lf 11476770955)) (node (lf 133602945163411) (lf 138548935098396) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978131) (lf 1044916484390510612) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926889492573) (lf 6789068428839538032652) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1946361877) (lf 963870386754863158) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550600218) (lf 1135019268498227254) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 105015306584114) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 8707664924895688933396) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 119857707090010) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 136354475212896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 107758515617860) (lf 16846250155) (lf 16846250155)) (node (lf 3473723) (lf 9002857875967457067046) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3309933) (lf 9003056044246666379320) (lf 106501)) (node (lf 15503646887) (lf 83570400428056) (lf 15503646887) (lf 15503646887)) (node (lf 123159329751244) (lf 1004393985764278284) (lf 123159329751244) (lf 123159329751244)) (node (lf 16577781975) (lf 6936606350433440595976) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 837759151089598488) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 958521) (lf 1116992771199516718) (lf 958521) (lf 958521)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527037) (lf 9002812825677532119052) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838659603) (lf 102265521045562) (lf 5838659603) (lf 5838659603)) (node (lf 8389107771) (lf 1116994970223247418) (lf 8389107771) (lf 8389107771)) (node (lf 16443613413) (lf 891817741928415288) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 7748479269057321205780) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 1116976278524854288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 123158993436768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484301) (lf 108858027245638) (lf 16980484301) (lf 16980484301)) (node (lf 3293509) (lf 7453331375972059414570) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 1044938474623041596) (lf 4765048839)) (node (lf 58827831894059) (lf 8265123213309972791320) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728709) (lf 1044940126306500620) (lf 1728709) (lf 1728709)) (node (lf 16712130793) (lf 8707529810309797806088) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301723143) (lf 1116999920173121560) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 15033172014) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 882810541734133802) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 9002902897670079692812) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188937) (lf 13825761358) (lf 31338296188937) (lf 31338296188937)) (node (lf 516143) (lf 138552156323904) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 1098979471933300792) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 909808494763917332) (lf 3522845) (lf 3522845))) (node (node (lf 270359) (lf 100059853537296) (lf 270359) (lf 270359)) (node (lf 130305886871749) (lf 1117015860944175200) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323242064) (lf 1044946171204460618) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3490127) (lf 7231952437086679138354) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188963496369373188) (lf 89620667195420) (lf 8707908145663846449220) (lf 1188963496369373188)) (node (lf 15906349197) (lf 837755300114546716) (lf 15906349197) (lf 15906349197)) (node (lf 12618104422856248573974) (lf 846758100181942292) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 846751502910849032) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 1116999920441557020) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 7896044233139708969014) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 1062972119015325738) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 8707610881700160389140) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393353) (lf 117661435715670) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 117661569302606) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 1062952873400983612) (lf 16712016101) (lf 16712016101)) (node (lf 3326247) (lf 9003074038853966594068) (lf 3326247) (lf 3326247))) (node (node (lf 1564827) (lf 16643981328) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 860285394489851912) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1062963868517261392) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 9002893911361545863218) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 882806688208945208) (lf 1335431)) (node (lf 15100813465) (lf 10200924184) (lf 15100813465) (lf 15100813465)) (node (lf 1712209) (lf 122604674056200) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863588) (lf 134148203995228) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476885643) (lf 113260637044752) (lf 1099005860212703324) (lf 11476885643)) (node (lf 1089973376418857106) (lf 112160655933468) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694811) (lf 1062972117538930708) (lf 67626072694811) (lf 67626072694811)) (node (lf 68726792364093) (lf 7674512144379207122956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876947) (lf 100066497790006) (lf 10268876947) (lf 10268876947)) (node (lf 138001394393267) (lf 12482773050) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 1044957721042681906) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 7305739396888977145876) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 123156241973344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486173319) (lf 138555109113976) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 1044957722250641476) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 9002902911963730853926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3441009) (lf 8560172059089269456956) (lf 565253)) (node (lf 1368201) (lf 117657945423896) (lf 1368201) (lf 1368201)) (node (lf 63228026216531) (lf 1004403881369075724) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 9002641686692668473352) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 10939990040) (lf 10537246853) (lf 10537246853)) (node (lf 7852236821) (lf 1008908577555300398) (lf 7852236821) (lf 7852236821)) (node (lf 12839492374438441861148) (lf 945847187588923430) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606910140) (lf 9002839847275296391180) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10268893331) (lf 1597504) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 14362001472) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 1004413779926663224) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 9002857866071852417044) (lf 3490065) (lf 3490065))) (node (node (lf 103914386186381) (lf 10469212176) (lf 103914386186381) (lf 103914386186381)) (node (lf 129206509478091) (lf 138552156323952) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 1062958376529264710) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 9002857878166480322602) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 9003056046445689634876) (lf 13355786375)) (node (lf 15772115115) (lf 1116976278525575192) (lf 15772115115) (lf 15772115115)) (node (lf 14161584277) (lf 1098983321835044876) (lf 14161584277) (lf 14161584277)) (node (lf 16712114409) (lf 7231889363602151653384) (lf 16712114409) (lf 16712114409))) (node (node (lf 113259295359110) (lf 878301993364799516) (lf 113259295359110) (lf 113259295359110)) (node (lf 135801968418983) (lf 123158993305646) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695248) (lf 1004411579963850794) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105535) (lf 9002956940865608237068) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598984) (lf 14631067738) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705601592) (lf 123152819290176) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 882810542942093372) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 7748569341049868779540) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 112162668757008) (lf 221199) (lf 221199)) (node (lf 114912724033677) (lf 107764958093380) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679251) (lf 1098989372571549770) (lf 7852679251) (lf 7852679251)) (node (lf 3244369) (lf 8707691962986127622194) (lf 3244369) (lf 3244369)))) (node (node (node (lf 83572078723204) (lf 13691543619) (lf 9002947965552190685254) (lf 83572078723204)) (node (lf 11142328850567594852366) (lf 981870486714056732) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1004410478975811604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 7674728314962298044424) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 1335342) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023577) (lf 1008906378532094006) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 860288695843356722) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 7305676346494193844244) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 13691543664) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 136353267253326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 891820484734795844) (lf 8255283307) (lf 8255283307)) (node (lf 3359023) (lf 8560054953404329705510) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 123158993305616) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929432590) (lf 860290892048072712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 1099000918584492112) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3244381) (lf 9002956961756329164850) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p29759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8641084fa8ebf207c27d41e78ec2079a3aec75f03cd1d663b181e68ea31d740f347258eb2079a0c5c7510315003e392800e8e431c84007471d8e3a003a38dc71b001d1c5e38b800e8e271c4c0074753841a1324271880b10ce1d4c0bf81b710ca19cc352880910da1e441578314a33b0f3c1e6919b88060fb218cc35306310c561a98314862f0d4c18b44a38996128a23ac4cd08e911ce266847288ef133423b43fb899e0fea200c4cf08010ffe26783fe876b0dac1da43b986d60ee21d9c36b0765112e1b6844a89c3132427044df8992137a8c6c219231946261ac91888b5b134c2d6517386b245ca8a7c217229d44563849114a2b7161c8ad513786e644da89cc373227145062fe9140a23b0dcc88e50e9844e43a2889c353222544961b99124a21b0da4886511186de4442871c36f21c5107626b841c870f0dbc1c344a989a612a21e7c373079d0f261b983c8878f0dcc1e34a2b844e28aa20bc4d7082d105626b84148837135c20d42e386b60b8a173c35b05cd0ba61ad82e886570d64195432586b20c92191c359064508ee111823a8533089c14c429d844e0a7222ac37508a90ea61b883a888ff135423f42e186b60b82172c35b05c90a8611382a08537089c14d429f844e0a7a131c22504c50e9e1b883a687470dc41d143a586e20e921e5c37307950f361b983cc8963134c25844ad89a612b2255c4d3095512be26984aea1730dcc85c44ed89a213b21d5c3710755463e182918e83a7089c0e950f386b643ca862c04921894666299861ea32f056c8cac80d0e9b21643a6475b8eb6079a8c9c03d07014646284861e8fe7204c3f9478b90b21e2a1d5c0690ac20eaa8c7c35b0c62050c172518d89921c24270518b841a20540db87578f5a1d5a8bdc21922f54626342832489cb1324272518786b6050c17051858c92460e406885790b2215a8c0d181230606bc0d88e34a307394c0d58e3aa303392471b81ad1ced45fe36c86e10d7145f60c780b9039145ee264870909c2445c1b1432786b20c9a8bcc1e903e605e28bbc583010e13ec12c88210efb1e7c3be455f83e207fc0bc455b8abe156c3795175843605e28b9c685064d45c62c190f8a2df20a4397c8070e5d437e2ec877fa1be1dfa8b6c0cd050145ae2a685e5059a13ec119872710410ca61ac8328a2d30d643428328a2cf06440e751658dee182435251638a4215ba8b0c08704b50dfe290837ea2bf2ec45df84b3176d43261b585872192456a1bec03906f945761ac85f10be60c928adc09104b51c56293858306ce021c01c87148f6f201c3db4747900e1d1a8acc5370d6e187a8abc7b90e931e7c3a451558a0e142434651538b820d5c066827ea2a31bf41b0514f89921c1421384e2a29b0d9c1bec52706f9452e04390fea1f7149487d5149a1ae1d928a3c37109ae13541d551458a5a14a483d51438a3218442dc5141821a1152169c35505a544fe39587b0a22b0d4488a513d80660df289dc02902820a5c172513981320f2289bc193031e0f224fdc427084227ea89ac7a1226721b43bf5131901644be4338752a25b1764895d0df0fa144a6340867f0a31449e2c885caa24b02641e551238d061afa890c1810949447e2e085d8a23b02641e6511b86961b0288cc4c90432445427191178f5220464098810a22b08641b251138cfa062418a511180960e1a887c6190d79074e2fe810d053907460e881e903a543e627d90f90b5544362a78057072d442e114910980ea1d9c395c8630e55441e02080c6a20b13d42d35103845216a4880c8330ed143fe01680e9016143f63dd87ae86f30d9c1bc50fb8d3616aa87cc82f10c2205a87bc5810b4d0e061b38380a1eb0df42d587b31067214c41947238f6e1c8c3bcc76d04511c5612d87790e2a1ebc1c050f38c76053417247c58f8a21843d750f187de10d2877c1ad016943b63e288610ec943ae01c852f045143a62fd868b053d1d1641d8744a1cf02d4872c7c510c21cca329c6530cb61bca871c049070d43660d680b6a19b04cc311815f0c9e42f63a7881310b916b634184ac8b5316b427885a88ee316042d5410389ea15b2080c1030202080a361c56f21b21dc2360c6c10dae1b0a3bbc2272179001e00380032199106626b84188e4f1c9c3bb50e18eea1f0640387c0a18f431c3bc50df90da20f286ec8610f891eee38a87baa1b71eec86cc8611045435e4308778a1ab1a642d550d38d3e16aa865c7bd0f8d1fb62c190ca8e3f1c7c3f650d1800e0004867c545072920962b787198e322092862c53521891ef638c87bca19b16041db50cb905e16aa864c3b70f9a1dea863c861105d1dce4318772a18b0dbc1ef83868f9b1c8c3e650c390c21dc2860c80f0e7b210c39e50bf828e052c014414182920514014413f828204fc0144b038d06064c2564a39819a03c21b1c35106c528ae082829c944728ac51c82fd05e2288a51cca2b16060bbc51c4a2b85f60bb417c8a2aa17b04142f9829ca17707ac0f981cea173063c0c983cca16f07b40fa81cea16b0af481950b38446142414a823aa16342cc85a90b0a15742ac15882a31fcd42d615b82a31fdd42ce15890b2a16342c4859c2bd05523f82858cfd5055a4052857cb6f084e27aa856c2f905f6235a855cfd90552402a854c06100ca080a1bdc36706f5429e018803b006e38d2852c21906c1) (ReplayFast.packedGroup 6 0xde22fbc5fb0bed4ad679182c120594ace29d90e2a437036490d525b896619c437d820d241e0d0492d52b180a200cc03b913f06f54abe0ce868b095946ce8d98364a55b05fc955c67306294aa61a39168a54f1c342db83470d7d4a9631c82e8a5471bec25984e2a463085c2119230a54304cc3118474a53f1e2c3ca529d8ede1d82354d1210d514a6e2598bb2a5331a6482b529788422a4a8d6c20d030212d48d684e0a52b415c76381ad1e754a4e0a6847e943312cc50c52918426057a947c6230c954656380821323294a36108833d0dfa0be41b0528b86b20644101528983220ca2943c9f7173610945bf528583260f0c2575203a406498401451bf831e036c8df5255827a4952941c0bb07820f9a940c427172d48a692e90b0a3b70d2491451b1843246c2500c67d23b5276e5008bb9084e2ef23c0c2ed13b50c668a98781063149fe0b8816f04a149f610e9166a4f708548a9870722661e841b25279819e0824211920f24ef4304077478d827a18ac0f3878d05a5047e08f8127005148ae91580eea4eb085c8fc80f0a1eb132409990f509c949ae9358197053149ce29b861ea4e30144119526b83a649ac14d526f80a2433a936c117040e06da935c5fb095949a637090e905c9499e021807ea4cb051417047d58faa203a931c0c5068a459a930c18d0242072a92fc28522251e3e09e878ea4bb041414c525ba2421a923c7c4cd06a618ac14282d30f1e1b5292cc45508d5475e37d91d6a4af0dd41b984aaa4ab18ac1695253803a04aa928c3bd2491493e3ac87d8a49b04f431590c8a49701b407852498dae1b6c257879383ea10623c0c7930f011d463a687508ea712e43a9524786a61e443928315025a0a0c17252458e32205a0bec3ff07fa151490a83b8822b04540be52438e321ec2920c04321b200a291fc74d247b1e941b251c58d06471291dc193039d48e638684eca46f1fc4406523586c648ce0dc87550f5148c606780ee894b214c252522f8e1a4742904c17f241148b60c6818f0051482619c9208a4571cf43ae512ba2560ff23e9c7f90fa548a60c89168a44f063409081cca44b094c13c52238db21b8435f52218b56487e39c8838a43b18cc379521b8b8a0ff22fbc5f70de548662e2827ea42f1c643b352158f9a1d7a909c05f00fd429606685c12149474e19f91d2a4230334077520f8972483637d84e2a4171a1438686bea3df0cfc8f752098ce60c5a353c3630d4e481e41d87a28247048c08e8028a40b207c3f88476a35708648d551a1a342175a8cac4e5232a057a901c0c10252072a89dc7052276453a900c719106147fe3d4881109c9477e38391dea3fb1a0c8e651fb83ea16b28fcd0c109c947de899873aa3eb07ec0bc51f382820b9a8f8c0d907fd47be10584b923d512c634584b082fb05f40db51ed8c5604f423b51eb884e46aa8f4c14305c946a62df91a8a3cf03348f151e5808e031a8f1c363236603ba8f0c5c123bf46dc8eed1a30bad1d6e897875a8eaf1d5c43451db831212928ecc14305cd475e89d84e2a3ab04cc0af51d38dfa0d8a8e8c21d09d9473e0c984aea39b113425451cb8b7e0ff28e4c5610751471e0c084b70ce212928e2c3bd095d470e88085aaa35f08348d751c1843604940e551bf878202928dec8450bb146ee1de91b9833a1a2c25751b7841646d63838362a3671cfc3d44b0389aa113458151b18e120d8a8d7d14f235b44c40dc51ab8e120d8c88b84e2a353033c1fe51a784e609c41f651a5908217628d1c7ab108d46868cf84e48e9f1d3c3d4519f902221128b6c4810751454638f87b4a28719c4251513d801a02d289dc6a7224320ec4055119a29e443e86080f0a2171df43b050f58e4a202286cc05900b6080a867c7210ebd43260f38820a14b03bc2eb8741108d28e606780f090e71bec25c84e090e31e6c40a486f821a17f414f486d86b644ea435c5372285219e1b390f490cb00c48854863806a4362430c52521a921661a8911886ff00cc1bf485381224322427c35722d9212e1a8915090930d9c89e484389964482409c369219d201e385910e86cb0d441b2427f86ae09fa1ddc36b07751fee10a8a3889c71324271439186d20e421cbc369072d0a061ab8280876f0dac1db42d186aa0b423d6c35121490d861a8836086bf0d441af435d86a20d72224c36d08910e4e1b48392872b0da41ca439986d20e62222c36d0889111e1b68446894b132c25243fd899e0ff23acc7ad0eb11eae3d687aa8f371eb43cd478f8f5a1e3a3a0c7ad0e81079e40981e68eab204c3aa47d790261f5a3cfc8130ff51cfe409873e8e9f204c3a7400f8f3e003a3b7c79f0edd1ce63cf87388e631e7c3984721900e1c82401c80710051f8e40387e28e6f201c39b4841908621023eac8430fa91e0e42187828bdb21642f6478790b21e1a3f8c8590fe120ee43388648ff3219c3fc479390ce1e4a40ec86d10391c9643687248fef21b43fb47d190da1f423c8c86d0f211e264368788905b20ec4274801907620023cec83b0f39062e429818a8fff214c3ff47df90a61f7a3e4c8530f911cd642987348fbb218c3ee476390c21d8a389c8610e251f9e43087e68dab21cc36a482190e21b5240fc86f0da9207643586d48bdb21242f6481b909617b22c4c82d0b1113ee40e84fa9033206c27d4817903213ea3b1c81709f5)) (q (ReplayFast.packedGroup 6 0x319407d8c6da64e344260dc5a718274c5c41c4c0f8a8a302e2e9856c980b0ee405a84b70ee103ee632823d18ca03ec2328c6c97ff4c7c6658c0501d2306c0d88bfe980b37a40d88d6897bf01d48b7856c81f7302c60282590a46319497f834f181e01b411487650eda1d9c3dd872f0f6e1c644248bdf1afa310c99f83690a8a369c99a839700ea15bc10781330e26038407d80ff0eb21fd49504c0f980a09642918229180a0964291876d0f6e0e0498e8c64981730146328c0b263a096463292ff1afa15145ef80a70a4607f41a7805304521d943b687670f7643743978719072e0e546d380750ada10941078133019e36241f083d51b42360c6ca922b0b02127404783b89817301412c85230452096429192d2980b319401f80370062302c602931c9817319411f8be6980b07f463283e3047e00c401b803f04b207f463292ff180a2f9c6058c2707be0f646098007181d0966632823f260631940fe825921be366c71183e31a61366e9818c2104b2437c6dd93231b3536ee98190cb04b2437c63292ff1b76308401881fd07be0f646f78dd507e24cf4676809126620eda99ec26704b14cc698b87cea1bf4c0c0fe93310a520f8c7114259a606308462b82591c46437c278933ca1bf4c0c12c8e2303fa319486f826919da161c6ea83d71a614cf69818c6525fe36ec02981fd09de4cc41ee83d71bde37541f88089267a0e5286fd30304b2388c62b8c21006208a49818c6525fe36ec0fe87650eda43743db88491b360f741eb8def1baa0fc4868c089076d09669818c57184200c429490cb04b2375404490d10eca1db43b490dd0e6e20cc1dc80b50b5612dc70950d18a5200c41144259a606432c62b8529184200c498a8ced0452021c3b2876d0ed2435c39b883304b202c487f85a70b56170437c90df109d432e2c1858119da4c546ea400787e2001c86590d0a68b15142b65343816a487c3b8534180ba4caa900c51d0a8a174c2b692010b4d4cfe60280531af94cf686583b699ff1dec39b8cca98db4c9c6368c71055633fa636c2b518d94cee34c8866a6730c3466b41fd98ca09040fe53378cbe15e2636c2a3264e31b299ac0870112335c98a8d82a27f00cc1c0913f00e94cce3e0875ea2171ebc1c042018b0e442c8ad41fd83fa0804998c5230a5e366a100c1fd18ca34c4100532f8a0e16e2996c35906b60414150532b808605bc03f532182664a3c982d0bd02b51dfe963877f109d369e02980769b1f143c30f4d31a5fe0d6499392b91afa3414990836905520aac1518da71abe31ec69886b704860d346028461038e09b401880531b1e310c9828cd6a5b3054496c420184024c9c15682b7047a33fa990c2ad1a09179699083ca840308049929327007e08a42f29329847e2fda993c35906b60a6c14c8509003a08ea992c35906b6369c9668d04840308046cd823f18424c8e01f85e504514c861f78394a63f021c058420184024ae498ec23f18094c6e11f8c2684034bfc10092b91af917963b687b7109108062a2805306d24bfc3788201069e00c498d8bdf1b4208a42f287650eda1d9c66b87bb0e5e1c6498a881300ea15b420e8425086a362298dc03126330da4391837ea62f1dbc114531586b217a62cc80a304c517962a280530b0608a43b2876d0ece1eec3b1872f0e32204c1cb85eb0bd2179403b856d0ade16fc95086ff1a3b1fcc41041fd98ca4bfc0fe851b0a6a14ec29c835b09fa08ec02e835909fe006c280801d05424c5468e93171a160ab46e24d1d9c520ab468e531786b2098c98b8cf9055a334298bc54506d200c498b8d271c5e115c2c18e0d045217ac94e5317855a11941608c6ca62b30b41568bf6a48b49142b75313a42e15b2987c5830ec54c0e1208c649a9b00441c341fd83fa44441c3804508c62fa41608c2c9a8b161c1db4d378a0e0f2a0fec1fd18ca4bfc1ac86f104020d3c0f781f706b6444487183870022004c981823b0396141c1e6841d16762c9c5678b0516da2a245b4813d0312082c2e280d9261a1e141404b13892a2a6a0fec1fd090a2daa0fecc6525fe07f41ad86ed08ae1194231847f169a2c4c52482f3048208f46a68d4518e234dc6ac854501ee014c2ef930ea62308ec28482a0a61f0e5c224871f0f7d4c3626780d903cd4c2e03b93098e561d9c11453078a5a38a2982c08701fe08a4390876ca6071b9c0fb930188ae12b297fc35b0ac201a411d52fd8b1e447297dc53522214be603f92f78036031a97ac7650eda1da486e873710660edc05884250b4d4bce044876d0e6e02d2978c54507214bbe23c92ed80be0ea2975c0910b0e0ee2974c08901694b9e55982f71439043608685fd05414b962c785b8a5c701141c352e18a6a438a2d2c8330b494b7e1f18386a5bb2d9417b8b00a59b17cc14d4ccb810e02d2657c58322c132ae39a876898cb4b3465582ab18ca0a8c65782ad19960d6c0b892db8cc20c2296cc63f06114b5e2a28053072d4b562a29162a5a71db43db8380a5a300fc1bd52cf8aaa0ea2966c35906b60a6c92e85f318ca0b0466552cb816a1a3c964c1a106994b1e2e085d6a58b0cf442552c386a619cc40e52c1866e0cf458f52bf866604f4315828505da0b4c42587890f414af638391e3842a478a95dd2bb257a2dec21289f2a57b109c21089eca57727d45be842317294ae601f92b78e46) (ReplayFast.packedGroup 6 0x135c269871518b644e41ea8df309a2135c95d4715a2ae294c053827911b61d0c64c812522ae1c54678515789a6135c52dc0a30b320f3a38ac7431932294c713871508ca367a38ac36d0b0614a41be87150f660c2c41985ab0d1e0d3252bc5f3053d294e26984d7267e163c1eb83cf1b3e385c040803906f61ee439c80b5036209cc6ba474381ee00d43a18e27267e0f5c6cf8e17035a046c3a28a518f6a0dea519d3651b791d0e01a80f70222283c5198d9f08c6046c3a187ff1c5a167405386e50dba07c40fc84d71c2e072c35c8699098a2a8c1e88a191be528ce01a80f706da455c1be4a0f835a385a1fcc47108de0fe41fb90c881af034c06b871291b7283c23388da941f283c51984d11c2e134c5278a1103e207e406281ca9467385c26884d3141e28440f881f926b628cc13881ca9467294c70b84d109a6283c508935b14661bf452b88db065a18041758111038e316c52884b30f5a1e9423084690f0e381c6cf82c31a1e149c01c8d6894a3385c9ad84d109a6283c50881c718b6294c51988db0342295c17584d714a211a46cf852700720e043dc8739016e4d4c52d4a5394a64d6a519c4d109a628d42598a32a6b7385c26884d3141e28440f881f91aea073c34f8a5984ea389a46dce171c5a4dc446d869914a709cc71348dba6da326470b84d109a6283c5089371038e316c71681a126b6135c52c88db14a6048415680371a3e4dac7038441092a37649b9829f0a12143c1e780810036028c8a38cf11b7a332c1c6934ea6e7385c50784d109a628441a293719c2e283c71684d109a628440f881f91aea073c34e80c5149d4dbe26884d526d318fc2484a0f941e32649b4936d858238b29b5c4d509a64d229b4c61914b94d9626a84d309ae0e8c1d2850700360f3a52ec4d509a21242507ca5d26ca385c37286dd09a2134c9b486b90b6e283c52684b514954da635b84691c4e367c9b3c52925714d961a58a5d94ba1b9436e84670d79297637286dd0d7e35d470b81f103f232640e681af0b6e283a52bd3651c5a0adc6a84a119422297452b84b914b1297625a84b714b94d966a882b526c7119c64c536189a2135c21b521981b248629afc4d509a62e9c2598baca6b7134426b935b087237ca9aec20d233e138a8abd15702354d6e26884d709aa27bc5c2842316ed4d6639a872ca6af108c272535586961afa9a9c7070b7e085421291a506c94d463828427229e467e8cf85d8a69f1cd438d534d8e0e0d7a8d2d1a50f4d481e10c87090ce212cc19e92c5240e1a9203cd30900f14d2e9a38c5aa6930dd48a05347807e148495b4c4b98960eac61b533f89a6135c99ec58f078d4cd602f83a4a6631a2c0ce83288d4f1bf433886a6a65b0cbc1579112a39301a48e45297a306192a50cd297151528465088a1914254ca618082e6a487490c2b65327855a0b0472253258eca08a297ac4f90895465629482288ef31cdc3bc50cd8112160497a48638bbe03dc0d68861105e20dc41a87e70e8e200c4168449023604cc29285df01ee06b434c886102361314307886305724652431c699035a14942ef80f7105e20dc41a87e70e8e1cdc401882d0892046c43184c50c1e0ae407584db21994c8e224800b072d4c7634184a8a637148c11453198b1e0f2a98ac59907994c4628e8c0f2607485c11452ff81d202da97ec089016102161b680fd010a1c4a97cc17502d2080a93ec581246b174c2d352018d3212ea8b7c08921bd45262a280530729437e2c083b69c73151c9384df58a8a15ba6f4c2ab0576399c73e829f06160c6c7308dd58b0608a48a491609b7f18ec9494dbb89fe13f420183a71b37006c1e54d95869249f26c4c037006238e26c1c52f257135a68a883809a6314bc01f82289a431dcc3b34d1799e6192a688c20b2469343e07f85eb0895342e040826299e71eac42f4cdd905a20d2668c7030c96217c3d5836499371c0c1b24c7ba18608c212cc28304b214bc296932498db1424280857898cb010497c4c3b8a6215e250dc2f505fe286a5f9c015003a01fa5f3c0150042031a12cd2b905060d641ad925d264a0b0463d41fd87b64bf207dc1fd17e600c407d82590a46319497f8c6d1a164c6468241fd97e600c45f380fb04b2148c0fe83dd07be0f446368d211876343c68b8581011208a43b2876d0ed2437439b8c0590663012636d32718c9309e2c1886097e731949938bf297ff022424a83b897ef06b46654bf381f64ca46324be781f6319463682590a462fdc5f3803104521d943b687670f761cbc38c8ce097cf334407d82590a4607f46328be7007600dc5f98d31264e0f8c61d4bf381f631941ad8d21184e326c02e932d0a1208ea5f3c25919a22fcc2918c6504521db439b87b707024c7498d81fd18ca0f8c11f8be704e62ffa5fbc0fb18ca4bfc6c14bf399a209642918c6525fe2fcc01882290eca1db43b387bb0e5e1c645fb8ce11b7e09a466e4ce18a8a014c2b68075084a0e525fbccd11bea09a46704bf397e603ec632835906b6141c287823b003a01741508bf697e733446798c65047e09a45f94cf381f631941ac835b1a4233cc613826300ba00849884cd181f631946b493151a2236242c1932719a1362612c80fb18ca4bfc9008d829ad303ec63292ff1ad2360e9938d0a9afb44042d34d6981f609646328d11240216049938d0e9a23))) (q (q (ReplayFast.packedGroup 6 0x11946cc851f07021ec438c84d109aa17543238d4b0e2b05c424845d58116162428f856e8b9f00e42328d988b13135426b85470a8a152666183ab1b7113de1fe87d70b11125e053808b03e207e42338c95190e072c0448497193e13dc22e8c7f0a4200e41c087b90e7202d40d8827318f113de64a80a703e207e40e5853709a6324424a84f718de17cc1398c7903622a6c2db82b10c3e198463a44f789b61fac3e48bff0b0e31ac154826d18f1136e24a8d0e892f0224045851d0b02125c648845d18fe00e41c087af0f721ecc86e87391809125e2c0808b17fe1f3c86e877d105e125c635851d0ee21a7c1328c78892f022c28e8caf0ee20c2c347869f069a31e221fc5f307eb041414f4391836202d21c7c5230e45022e431936307224dcc6cf852f0116316c01c838101160fd470b8c9926e6367c62d80390f721ce41c780b519e202249ad43f588ce218a1c8c08b141e316a1c7c08b18b64dcc6cf803917ed068e020807e8117218c70b84591c0e022c6f983f31bb212540458df307e637649b98d9f10c6119c64c803d06f61ebc3f390dd0e2a0e4409984591c0e03dc1b38be509a2131c269844b09f2178c0d180d70772023c1c784770fea2e34109875887e7134c26b83d522710e3e43184591c0e4dcc6cf8467193200f470b837b0f5e1f9c07b844b06ce1ee41c881a3071a003c2f384f309f21c545f284c70122023c678838b04de389a1c5c7b310661ed4400838b097a12ec103869707f10e2e1098e2d07f1068e43184591c0e4dcc6cf8467193200f41bd87af0fce03dc22584f9011637cc86e84d309ae2e841d983d51bb1022e9b98d9f10c6119c64c803d1c2e0dec3d787e721ba116470380f707e6022c6ec849507e2112c27c83b281174dcc6cf886308ce326401e8e1706f60fcc3d887dd0f5e1f9c3dc8715072204cc22c8e0701ee0d9c5f284c722ae33c41fa81a309ee0e3c1c5844b001e126404587590426083c21541a387ea4dcc6cf84d310c61164703839108ce326401e8e1706f61ed440087af0e2a04cc07b836717ca134426384d7087e125c25e8bc5040e068c06b8758892f134c26b846f971e10845bc43f5a6e6367c26981fd1c4e149c8ab8cf10b06218c22c8e070722119c64c803d1c2e0dec1f9846f0f621f743da88010f5e1f9c07b836717ca131c26b8497087e1d8c2f3854909b60fd436a85cf178d152626884c709a612ec5e986970b9e1b5224bc46f09ee15241c5844b092e1b5426d85d508510fce4318e1708b2381c6de83f3092a4d946ec43f39b7a1ed440087af0fce437438a839102664dcc6cf886308ce326401e8e1708b2381c07b836717ca131c22584f90bce178c23b87f50fe64d946ec83b30772035c1f9808f10421d6426d8207097910fe1c888631c2e116470393731b3e0d9c2698495087e37648ab81fd19e2389c2c185270ec50e469b98d9f10c6119c64c803d08b2381c07b84d309ae29446ec81fd22720f547138df3229a1ebc3dd87e7089213dc519937707214de63248857103d4dde26884d5170a10845c34a51a6e6367c4318467193200f470b84591c0e03dc24a84470e3e29429b9c46310c54db69ac8074a6b7455c6ec43f587ea136c36a4e2d8e0a1bec2d14a5d80ae153c1ca48639c5a1b9436e84d314ba367c4318e1708ae381c9b683d907c637649ad8e26a6db134c26b91391bb2309624a8c249aa30f7c9b04c2589a62db2431ca5d1b3e38b46128c5b03e207e4269845708ca385c7038c99039606b44318dd9092a2a3a431c4651932115c7038e1700da134c26b88631a3f0f1c27f92e2954b134c26b83f1092a2a92431c03522ae0f5c6788e270b06218a612ca5d1b3e347c6ec8c251c2e316c0f881f908ca32640e581ad1aa237cc07489be9aa30f445444d1f98b629746cf81f103f2134c70b845708ca381c64c81cb092a354238ec71f0e39297601f8d1f0c7e1c540a88a5c9aeb13542484d1f9c5a347c2ef8d750a560e043da882d0f721ce43078e1709a6135c24a84b70d323764713933f07b6163c1e78c5b010202d268fce2d09aa134c68f4d759c5a13542698d751a3f381c1ba91411a3e116c1578c989aeb38b429583810f5e1f9c2ef844b01ee1c5422281330f6a0adc6ba871509a2134c5c6821302b61d343d2928d168135d6416852b02a2134426a8743a6d2183a38ac7151bb21d0c2c0936d1b3e385c9b98e07092a434c6ba8e2d0bbe112c006800507724dd63e2914ca1a716043f5871f0f921ed41dc8003229935d69ba8c9926da367c70b93731c0e1c546ec84950e86149c2c0803f229a1ebc3d990dd0fce20cc1dc8d0f0122347c67885f3020a0a7c18d90d31ae94dd69b68d9f1c2e4dcc70387151bb212543a18581007a03dc8a687af0f7243743a48bff0772046c62d8091035e33c41358d74a6e7135426983752282347c22d82ab19314dc602f9146a1cf439c1dc536d88ae381c2318e2d0e2a37643a1859d0dca1b742698e1726b71ae424a8699172529662c084950765236e26a84d726691d0e3a18a5918b51d0e3a188db08b2381a46dc4671c2e1c546ec849511b6029c0fc91c109a632646a8c1ad151d1d0e7168743058232623a1ce2d11b60adc0b88d508e2b1c54703874308b63262529c4d509a6135c1e483c70042143c22a474389aa134c1b987151c0e45041558d1e8e2b) (ReplayFast.packedGroup 6 0x377424a8e0a87ef1904558428b8d32183a005c00b06e6022c26a84d309ba15041458c9f07ee162470591411a4611841568e3287ef135426b85470a8a0fda2c4c4d309ae148c33c85890af60f1c01b84d104521db43db83811b4a0f4495d8df88c8f0084095458986da435c3b191610bd6177c1858d23087e38ca145c5410016022c2c4828b0c8d1d0e02888648c8f32441b681370b06148c33c87630c8e17ac6374679806e148c99246478c8e32341b681370b06148c26984d721ae1d8c65785db06160a7c01083c907a24ae463f46478b0600dc2918646851716242a08583001600dc045852306e61354269914114a631bc1458c7f07a2191c646428b826e00dc29183670702160c3d790d70ec60a2c65745898a8219e49b085888d2b4a7498d45898116160c01b8523015e1db43b487b710660e0491a85891b1919e626e854109a2135c21c8583006e022c29180a707da1624323cc13246919065ea84b517b1162601b85231bda304c61384691bfd1506005915709ba31ac8ab808b006e148c26984d70a82294c1e483c719ce006c2bd850706da451c66f8545015e1d943b687630f6e177c1c08cfd08d2336a2a0d157006e33dc0458ceb0a82148c2c483d119ca174c88184d109a612dc25c8bd28b1300dc2918cdb25a602ba2a0c0370a46134c26b80af0eda1da439b8833016a02041e7857b22ae134426b92350872339226ec0370116148c2a087b9070213722a0c037011613de291931689bb134c00584d70b1e0f3c040933f07ae00dc04585231b321de401b80b5036209cc6b14497a62608a2238c105025511061f88a5c8463151c028823087ef370c1d58cc8815f00dc98d400b892e002c64a8c87015e329c1fb843d08d50fde26a84d319220dd48a0838d855a31ba09bc4d509ae151c2a28c690756320a057cca7015e022a069caa1096a2ee2057c51f09a6115c64884950bbe02bc0698c830a8a1fd42c08c9f07ba2db2069c4d509ae0e8c1d284fd0a7e00441c387f507ba160464f40af89a632340698c8311b602bc5f640d389a6135c1f88b788017119400540af81d227c2005c589092e022c22d813706ce148401c800b015e373c6f185df07021ebc3b184d509ae151c2a28cb9075636ba057c039011614841b3845b09aa131c26b808908e22f8c708844106fe034c3d787b90f621eec86190dd0e621ce438c83b9076e02bc24d838d1b6a0eac660854700a238e411892b10ade15b431285c1026219143be438d8a8a014c1fb838d072d11c601c8bff0f8a0e02220c08b0a42116c26884d5183205bc46d83811b6a1ec438c84910c7e4b52005c45b0016373c2c085871c1609a4673438d8ade01dc32086451a3a4a82069c0390a420e043dc873908e1002e27c8589092e04dc01c808b0a42131c1c087af0f721f9c39c800b17c2378c3238c1101a6112c00680f901fa0e342e18441015e06a4238c0e1016106a692783fc815f00e40d480e7015d1106053841f01d20f9c4f5438d89a6135c5bc40d397c200e429083810f621c643d790c30f7613d426a84c709ae19e424c80d3229236bc1d58cb900a238e411892b10ade44fc2b686250b8204c432280e101ce4322069c67917c200e429083810f5e1ee41b384c701a61374220838d01ae021c23844dd89a213545c2438d89aa135c220838d001e36bc02883ab197111c605384d109ee2dba069c5c3093219e401c852107021ed441687b90e721ebc3f387bb09f212cc30786410c8a207441088090fae034c20084dd08e22092069c1d901a6150427244dd8fae079c26e83fc8c8f125c0058de30b1204dc01c808b0a420e043da882d0f5e1f9c3dd84f906ce029c26884d502de191c33c88db1b5e1a544128441071a035c04384f7109a12cc3a144f78b860fac1f3859d083e13da426c4d116dd209627c84f526450e36220838d0e25150601c84b50a811a5646d8daf14ba32e40b786dd09a213543758491048619a2323c0390a420e043da8801105a1ee439c87af0fce134c26b844b001a03cc34a8b788a83108c057400b8b12125c09b8039011614841c087af0fce430c27c84f5014e1b7426884d503e207e437580890b0e125426d84450896002c079864719fa34ac2a08c31008605bc2488669048604ac66781cf04660c6c16282988a831ec438c87b90e6200e429091630ada150403b86ff0e2b0bf4990464789f2125c2c481370072022c29083810f5e1f9c24a844b01e6002c86e8089076a1ec438c87b5100220b43dc873909ea1c548b1852107021ee4398864726de05440b8807717f91c56044869589a21354036804302de4da430786950256068405784bd0846033c93a41378116134426a8d871b5604dc31f86470e2a34d23fac36b242a2ffa348c4d509ae151c2a28543996a0eac6c045418352039c9b680ae826f36ac22d8d930bbe022c28f8bdd098e04dc27a85810b0e369466d8541104a21322a0c60f0d3a09b46b14137892a177c28f836b17fe1f2c3e6882d0e3e1d7c3078445089615042a185450d221a5409b920481ff0dac26d80ff0e391df624e849b2191175626884d70871173e26a84d7199e0eac6e44589892e022c71085cf08ca366428f83810f621c642ea863f014e134426b858908720f9a2c4c58909a2135c3be84331bd91df626884d70ad62da42108b6e8bab125c0458e210b9e)) (q (ReplayFast.packedGroup 6 0x490e0f982e8a47704c463447178e561c5a91ac62308ed485638284e4a423189417b864e80f300c403c47518ea2056a2a0c211022e0cec2a0815ca41f042c10150bda17a057a902c69f0d3640ca8f5c44d0921479e2a78398a3c300c45ea80532211474e0a682e698f731ec3b251ad821643ba3fcc7f90f451de601b8779263d02ce01b8779016543b69938e590556399a0ebd0ed0771058601d822882bb05840eb815ca32f07740db47538df61d4a8c9ca3b16760bfc5b951838cd212424ebc2f113ad451e022807ea283016c23f513f833a0caa89cccf30c9d440e304929709c943d6304928e8317062c38d447d80ce11f41d450ef863a0a7a789c72900e938ce37b86090c9538b631281312191389e380821309c91f063ba87c12219385e2048069074d364e0098d929b8708446e14e07a32e13926f9c15b03ba06ca6eec2191b853766080812a9b9f463488b87ac9b871c248ff87ac9b7b122421c4db580a244fa05bc6250c9d02ce05b8003016536be07b87129b3f460c2724d818f1236026c9c01b00fd362602f83a69b0f490c1c04d8190aa192a6a5c18d021d01ce018807284030dac100478d899a1e32436c21321e9219e28a886c8a4f149c4334bdd842a2f7269dc0372621348e0438390851714941454c0b8a3a302a68ec02d25fd343628e92348eff17043bf4cfd8e0e478267bc21523cd1d4e19b875297ef15445fb48c7841a231a391c2170e4533c601b822899cf14848c94ce580720e02607c51d181d337e28e927c99b70d5c9864ccf842a4842664c21723d52f8e0a48be294a718ec5294cc182864ca265ec03f1b1132e619c92ac996f1a149534cb58416474a658c21d247532b6106920e86fb0d9c1be47ad8e121eb23fac42f0fe932a62908848993315442a986f2990714d49714c698c4a0b4a62dc4e30faa0ffa625c44d186d11be2378b8c986f064c2564c2580ce0e92606c1f303d6072a602c591079d2fde2c585310a312fc62ac83a697db018c1014be3846a0b9a5f0c42716e10fee067842307f52f761ae9135109d2f6e5ed82ab05823ff25edcf67055a3c4a5e3cbc720060b0478a4bc7855a0aac7ba4073a61201ca5e2c5f7053d2de6108815a94a7116494948c7896a1382462c8c5118e1462527c20b042a08444d74a338ffe1faa507cf610582424a42cc5c70a311fd61de9251095f13b40f481ed095e1b8c20c4723819a109c93b914e8d2b1c2442c45e7819e10942df83fe8ad71b6c37186b88a8716fc9a843f98e024a3a1f9c4b3149d0e3e2f9861e811f1594431934708c6023c15a823d1a690e2e3b1857b141d069e38091ac811f15940478137001630dc22d8cc10a460dfc1b48691034e333c2ef8465196a00fc1c087af0ec60e3c5198cc8834f1594431808f99861c8c65a803f0a420e043dc87390d2a330408884d309ae11ac0478c2519720f2489c808121de30da047c37f0e4632d401f852107021ecc41987b90e721d243d787e721ba1a54660854317b6131c3fa83f319721254223844b09f2179c1dc83b3011e0fc465e83e119920e2c08d81a707f2174434b85a287e71a546608723196a00fc29083810f5e43743f387b90e721fd43d988330f621c6434883f307b6283c65e8cc90af613fc28785d30b4615ac347863f0c3d1fd62a18c37035a28643fa8cb89433125497a8bfe8feb455c6658ca88e471a54660869108c6333c661851f0bbe1c8c6a88c3726c20f441ee8cb9199216043fa47238d2a3304661811106fe07c40fc8cbd0e4632e44128c37039606b426884d714322a42391c4d309ae0fc424a8b788d2b13542698375228232b422c82af199d150e26a84d301ee03d4660934919590eae3e0876c86ff15945f0813706fe116c5ee437f8aca2f840058a53178a2f1c01885230d220db41bf85cf0bbe0eac34a857b141e1c8c6d743ab97c215940058a5309aa135c1d5827506fe173c2ef836d0aca2f840058a53178a2f1c01885230d22332434a838f8af616045078cb886ff0db45f08565026e0dfc234854286ff2f145e38031071e0dfa2a1c4d509ae150a5f0cbc5178e0b0415a82ab0b9e2a845f0936b17ba0db411e8be30eda1edc1bf846319692f8e5e28bc717ab00c498d44f7806213dc4154bc591b62f52391c5870b02337c1378dc28d23159429f85470a8a1a445e393710e4604dc5e28aa1056e119c2e74bc5a6e22f8a391c5470a8a1a445e38cb7056a090c550469189de2fb434880330e462f125f0c4d509ae2f825f6c56517ca15142a382c108c6173a5f2c465026d2f8e1218cb697c334341d58cac97bb135426b8cc1075636d25eac23f196d2f1e26a84d7181a0eac5f84bc589de0e02550c4d509ae34ec1d58cb094a7135426b8c4a94a300c4028930a946709d409b800b26961194623486388ce04da426c2d505351f1629c804925bd04de0058c35026e09d464f41378116148c0058c3510c621346538137190e209463f8c95007e4cea09bc863109a329c3e2808b026e148c1b5875f0f6e28cc6468a5106f231fa528c00b1aa230d2519c863026e329c3e2836b103220cc2e985a30d323252507c4d309ae02641e748638b02160c643915718d52136045934708c631fa412c4d309ae0f6489c47c589aa134c2ef85e119224d24637477d8b021d8a33cc51d261d190617c858982b615063a7836089bb) (ReplayFast.packedGroup 6 0x17c421553f78132031a9fac4651b514fce86b808d04b6060c38953f18a720f741c353ef8b020ee29f6c02d00e94fae3b28bd4a46f1dbc5ea4477a42a48dc23b53bd81b24ef29f4c9eb16de108c5b446178c22185c250539586b618c4379531581464c523efc0690fbd42a6854823a8fbf15841d345f98bee0a6a2fac5f90bea1bca2f8c7df0f6517be2f885ef0de54e2610a8703272a0d92228c68708a1436e3d287a90fe2204491a933b268a436c409462d8c5e18b428c52fd8b5e4e222ebc5bf084a175a8d9c2152365193e311864e860b0c148ec50e5a5fa43948b751b3a36603c291ac13324694f8e38293e2a7cf1c2c35c53e58dfe109c9f1880d101e215c42086490d9e17629f1c217084e13929f0c2ff22294f7e176878e8a830be42a053dd8b1e0f3a5b3c3a316ce4f6e2ae86f2a58332642bc4b2fa5822cba9ecc5bf0b822b429e0c23d27814f5e10a93b4a7ab08541b153d392a232ae6558cca965f2d241978b2ea77b171490d93bd05014f468d980eea79f050c0bc53cd849a092c0bc53cb8aaa15e29a5c50d26954f2609281cca78f109495e53c58752018c20c5139a2720d929e1c5b70d8107763d287a10f161e440ee82d2a78308fc0bc53bf8e0647fe10c91fea77b1f5c3c253bb811e022a8eec70723ba0d7a9aec70526b92f6629c83dd0b712ac61998ab097a72a045b184b716b12aae5e98bd9096e2aaa9c8c20f27212d6e37f8b5aa4770bdc91d414d8c7605328f8c5c523e14c36343930ca3a718ec8e952858d124a126f4c0371bd106a626781a8a283017c8a0537da6fa48525f8c40917e12ece5ca8b8f096a2a4a2e5c47f0921034e0698bb28aa315442e5474f82be1d3c1ae53b98ffe1eca9dbc6ff2641468e8d190eea76b468c8da53b389060e8a8d1d1a3275935160488d44a763148c85153af8a4614a429790769a230cc468840ff812203fa893c40f224d488601d8e4a99e7160c04392210161284e5098cf2a6fb1c148cf51a58e0e46948db4d1182fe344296fd2df09214ab617b92aca647084417f90ee99e74c8c9be49238e0633cc1b248cd84320844466490f921e248a877c70706c9243e87782ff121d0b4631282d0a75b1c1c2eb51ffa3fe44529d5c70523414ea610c870909ca445c8d84aa7a34646d2537ca6f24aa2a9a509d3230422082c5095209889e1242438ccad10e24822491c92311ad4e9e9cb8ad2a74b14dc1c753a38696448a881c70122054e863808d9f07f14e7e63481dd83ba0c529cec19323814e6e19b8b20a2cb1824679928ca24344848b24cf399e6193285eccf31c65277602b8232937b04cc85e928e937726ec4de833913b94e6617e9304950f0cd419b8a86836f0d040db49bb86660cfc4dd53978c121bdc10a82fb258a4e56679928ea7270aec7b353918422081c4de4a7f896629fa9c7cacd066e2ae29c6cf1b05563f529c5c21909c94e262d9851893d30bf4517477d8efa1d924dbc9b713d20bf44d849b785f20bec4db49d785da2ada3c0c78113ae27a23c0c2fb0f014da69b4847ea3cf015c8f352f7873a01aa6f9c207022e37ca907c01125ed465621389f8a1df243c17a88b492a300dc8ca492392a20bcc49146ef8de21bbc37482e90406483c8774b1f866a2c7a907c6f10dde042490753558dc61b6c9aa538784ba02929c2c28516294e0e3818360a70312d45a752dda18638e25afc5f305392d6e380870316bd28de25a8b5a945328a417a8a36a4eb49d496e537f968a2e6c17f8a429633188c3128b18a64708641068213141542b6266932296cf15641d14b23803e006c0088235028201aa541cb6715060ce45914b5d950e12d45ae4b09826604c4584486797c6219a45ed0ad12a20bf445e4a79865e0cec19e8a78a6fb28d41038a808b1304cc2c4537b825611aa588c2fb16214dde381870717354dce2989108a467082c19d9233267d29a619d833d14d14d8637886e30dde1b6c9b05371812a024c101536f8022004c06f536d82160c7414c536980c60e9a9b2c43d08e94d8e1429254a6c3156c11d535b8506444a9abc225044e252489f8926a6a304b417441b78ce212dc0c081b6a69f1fcc3d4490f917a0bdc48747ad99e61eb270bc5591c2d4d2e00f83a6a67f082c19d8360a677085c9ab51978a12143c2e54757822e0cec10383610f4a1ea43a68755232d06de0db875722c94ab6098862525594ca630f90b0a64f10f43f892a0a60b1bec08b84b92609345e17f928d0c12345a97ac6f725e94c8e31192c2a5eb083497a445188a20ef42545317808e04aa989c223044e0b8a97ac34125e94c1610384e1101a202c3a6912f232f465c0ad52f58972182497a84e0a21315442bc4859806244245ea44a18b9221621fec4a107f905360a693051b7d4c3e17c8588a61b114461b458984221622984c60926414c162fe82e88b13045c19d85888d8f0f7c21840b785ea02da328c62b027a1b8c37487f10f1611d492a843d050617fa326c6510d8e193297fc20d13794bd6406880b10ae20ec32586cb22c94a4e42b883b2525370e17f8dc2a527182494952d5a5aa124296fc45708fd4b562268dbea5a74d3c05a52ada60a192a953c70109c94a76010801d01bd4a5e0a682e88d531c0430484b9195a0d04354518ba316138a949c6a30d96192a93ec05f082d49d617f82f31639493e25c833f1b9d)))) (q (q (q (ReplayFast.packedGroup 6 0x13242418bc880071f8413b80031c2a09dc22683db1c09000e00183730fc20f0c26484cf077a12044c184290c7e093c3048bcb089a16b40f993cb08fd1f86a0f84810c651f7617f913887b709dc1278a33282e389438f83d707b61ed46ce8c590fb714ac6724633899613245c645f18ede2542215d1090af2155420d440f8dd2103c23f44298aa618cc28c427784ee10ac127842908ae375c7004277849e10ac13b93f48853093c214842a84ef147c13b442b849e30e4215851f0be2368a215c2752852107c61c83e72852093c28f84cb099210ac1bc87af0f6a1eec40092f10fb636dc62484bd036235923edc24f0a3e0de43d787e7282e1ec43ee87db189a313c70047db8992093c28f83790f6a200426584bb0d3a1f6c1398c408fb7147c1bc87af0fce505ca0c80e90fb609cc6278d6e8fb709cc600442b849e30e426584c9188a365ca028c0708561f6c3f087e71002505c25e93f91b21313e02f84cb099a132423c92ef266a14241de8bcf08aa122c00a807e987350a46e083e307ae30e2626cc530856307261ccc39049d10ae26784c9085530e626584c908ca115c61c87eb282e313c7008dcd191e50540d687cb100212f261cc4cb09921f243ff940b18a6313461984bd282606bc61c826d1881502e3ff87c909961324a0a8dd1281632126e0c24f099613246e08c5d1c32119422b8c9d1c1206b4a0694169b83093ca1187cb0e3e3702a11d42907b2376ca099422a85716342c784a8a8531324a0d848116dd10ae074842aa84f1a0ca10c70d0d79507615e8d66a827133c26580910b0e0eeaa02c2b7049234ca87dc7e5280a48026ebca33058211946494cef8092031a001c003049e33bc6eb85d3099a13245c384811729375e29c846528413706a0b84571c1133be00185390a6a093c7128dc118b20e0c6778e151466381422f8c971ae706b45444cef9c4a38540d080370996132434c84c1100a1ce466582bd19de09946b94dc1800614d429c8e250a36093c6e083d91c2a375c34c87e521ba20bc3b84dc1800614d429c8e250a36093c6e081a11c2a132c26486990982200441a82670b56160c6774dc18006012429a85391c4a093c26784cb018e020404c8dd70b020eec86e882f21f609c46b94837857a3582001c003049e365ca0e8d9d106e31142988da3099e1324a098dc10855504e0749412906f000c1278d97283a36742988da30d32146c1338cd90b0616ac41b8803240150962c191c2a83b000c9fac24f1b2e10a49fa8da2a7f306b422d8c7ca7eb0af48a8c2731ac110a626784c90ba610a46e0c7e110024802001c24f0a364fe400185f186f21ebc9fa8dc084ef17c413b4dc1883e1ebc3d887bb0fba4bc413b8e091b8211e4a0f941b07ca33561de8b7684ef133c264826f8ba610a2001c51b099e132c1bc87af0f764374978941d282a0ed4001809122a20b04a1282bd04ee09bc66a541f899613345c1541d89961324a0e8db725a21ed440084bb0d3a35961398d64a83b146ca0f9427283a00fc8a88275189d509e26584c91ba2313496887b5100212ec34e82711acd507e28d841f014e00e48a8941f283a11e41f3941aa83f0af41398d6ea83b132c266847928362ddc1de8b8296ef133c2668b76a83713345b55415899e132ca0a53f9849e506ca0e853127f2507aa12cc4f08b630caa11c26719e9507e28d8849185200fc8a653f98f6a20049fc8c29240230729fcc7b51002146c9fc9201283203a415e8c5304e235c29fcc4cb099238649fc84bb01d21a7462e82711aed507628d8c231c2a2124a0c87b501d2200462c920104ea3892a0dc24f28361674126853ca837146c01f915125a21ebc3dc90dd0ede1eeca0d85311c125074a0f942185823272a0fc5050a06133c2658043020e00a404083b51bb602648758c5ca83b133c266804f00be0e4c6e0541b8582325c28d803f22a2116c702515187024544a0b5419899e132421585f18be20de29fbc04127ed505e2ef84cb099a1112a09c24d180d28ce26584cd0bbe48045198444a403132c2649200a7eb177c26584cd27e9501e04c8028a807177c26584cd12a21d949fac7e7088944161608c7c9053132c26685df229a4544222437b81d24fb2127c24f1ab64fd415a8ca4849f0dec12747e5899e132c2c083b2849f092c715824f185e133c26484290856174ca01437b86f608f4666437b849638ac3f188290fca1cc49fa8ca5049e30bc017837b1b5201442a38075181603a471887c518c1093e12794130fc620a43ee883106f636a402293f5194a501c71885d30a3a15b402294071c62147488252f1899e13349785413a826093e1278e2aa8271324267842906f636a402293f5194a174ca038e30a21b09c46bc437b86f6146c95c437ba7ea3294a098e0f007a133c26584c91c3e0dec3d787b50f621eec40087dd097a10a40d681af18c235e48868e2b0ba609dc718510d899a13248868dc70aaa11e42bc84891709443626784cd072644340298ccd048e30baa0ac0890769504e01e837b22a25022a08c4830af1503e3b58228a81b28cc25e540b835a12f2a04c4cb099a03dc2235407899e132c26485390f8a0e1c63083d71c3e37840d68089097a0ed4a02d0dd0ff9500e71880e9280309d463053ff820e00a29fec7bb25ad4fd66c193f4a7f3133c26493f8a7f7093471553f9a5a2) (ReplayFast.packedGroup 6 0x23ec6df890291bf0dc41ba86230c4a237a49ac5bf1a09230e20a88c2849f26541278934a5231c1c2ec52778b82241292bc6710dfa1a92924c2f9127d35a60fc86f289b700fc2978d6909b50eee31882e283230644191400f801e1f3c1dd523f8912187a90ed0e90951306e01885291835467e38293e30b7e467a4eec54f13b9224625c84b31121370610b80ee9b73029c07744e3842e49dc271491d9b8236e23adc13106aa1d6c93648b99196093c45c48a5923a36fc4c448919122473445248ed8dfe4a3a46fc8df1b7e23b28fec37306ea4c72421c5bf27551f4e8e587d3108547de0f981eb0399475e06283eaa39b064c92b51b7a46247dc90c518b94ae21bc08585aca2b7086c9455139a05a0ac482951178cba1c4286dcf3d058241820ccc199270d431e10684b5231536ee25c820d23ad2ce61e88dba8b17162c2c686f295630d049cc4a838b6a16c428c45ff8dae17fa53bca83156229dc19f8b3895630cc45584d8f89fe363a7f7c4270ea52c961a08b249b0f071c98b4521807214842a38d869c4b1f549f14e21841a12d42714e1b842e4a9a70ac63b252d33fe67f8cae9c070cdc142925f253e4952221c05306da1eec389844325ad37d62b0823d21e608ea6f6c09d080e0f226ddcdbb08060e1c00880131a6e0e9a6e9c3ef2291370615682bd05823c3a6dccdb905560aec7f74db99e7e0aa478c43058c620c126dbc331236d36862d590c722b506e60bf8339037136662d58d7d8be220e2538ca79150e29c21c8c0890721359629885b89abf50941144d51850a3f5268fc4d52439346e28085b89a0b10949da4197832e114c2554a5fa4ea297a677c52f19c91a8602193fe8c0f181c2d086a099d7033c9e34789866e1e2266bc1932246335613a81ce9987170438293e3084e467a4a1c943128200a264ac211247d2bee2c783cc946328c41778afa98f715d42bb851898b3089413c4c5587ce4f741f64c4f8a5e148c8104c4d8a2614142dc4c4989fa0ea2621c50709fe15e260fc63105c9096612c8c1f0552357a60fcc1f04ca09c41398cd71886368461cccaf21ae1d944a84c1f84b20d6460f8c430552357c132827319ae368429489510eda1da439b883318720d34347837e9873099466b80370342332a60fc26704e2307a12cc2591a09307e99c8d5e936b14a46be895091b7151c2b646c7842208544da45498f4a215c3f8874d05fe08645a68701246a04cc32783f92522147c02990da86ff160c2d540b1810e1c4a003c0070d8e37b2003cc390116360c6cc80071b72236c60f8bd50ed220cc1bf8523016220946e984d109ae337c2a487431c36109c21283e317451b1e6c18d991aa202c2003cc39011602c46c18d99104a374c26884d70f8a386c00386c71bd9001e0039310987302c46c18d9909a2135c86292bb1bd9300626a84d7149115260588d831b3220946e986910ada208c41587bb0ede08a45ea8001183e236c6dc881307e235446f640b18162307c26984d70a9236646008dd31a3e31542a48d991802374c61c8e1b12a21da4419915719d6160c29480b1183e0f442d38ded0ba609340454c3989a6135c6274c018a923664600852d08c63882600cc55011202c460f85491b3200dc1148c3918020b047104c3988ca3252600c76d11b636e41b48c3918021c8402b8c492775152662a80370a5e4ada058cc55006e1524710852d0162374c114876d0f6e31341c08d98989b134c26b8c4d078e0f2427f8013070d31368ab8ceb07a21de40748dec81631524710852d18aa022401b84d109ae08a43b68737016115262a48c4c989f0f5c99e454989aa135c02880530a91313662a8c4f1ba6455c67580871b06366422e8e0306da3132627cc5506d602246c18d99189b31346008c38989b00dc26884d70e361cd4058c0b101d210e46f64c49848e330a61cc4691929300607b80f51a364dac701484b8dfa0bec42587a525261e8a5e7c5df08952f2e29c92e497870f646774ba78a462f5490b8df496ef31ec114478985e20a1431286730f12215471947898f121e449cf4b4da7c6445c877461b832608740e643db819a48aa1e1c61b0c261462001c3db00060f0a524c55507451a1e0cd86868fc30104a0346c98d921a8a3eec44d095510a6a048d9087b7000c26784c916f509de214841a8007132400187dd09962e32001c003083e09dc22683da84ef1f741de827680071f7400146338a6e16e2001c4cb099213345e78633099613242668bcf0006107c22c83da8fbb1204a0f87f528351e4e0ce868b064d1b2643487ab06c51a262e4839b08351a1e0cb80288c670ef45d444b1899a132c5d344af882a105c374842983f611fa1edc4a909561b8c3c9424f833a12c2001c3db0006133c26684c9049e12bc2148bc323fa2f2a214c429090a120c20f800307b612bc8f58633083207d42554633895e0f6c8f580030dc612a2257c3db0c65093e1ed84cb09922e341ed8429049e133c26484af090618245e444af883e000c21484af083210540fa8479095512be00184290dc64732214c4cd09922e141edc481283e000c20f83c3249212ba1e1c48116ed076e34386890a31000e0ed8481000609de2648b6e83b7132426681db00062ea20edc27700061b440ed86c9099a2d34244848b17561f745244003800633543f040038902000c3f083bd099e)) (q (ReplayFast.packedGroup 6 0x23fc2e08897019a0b2c1ab822704460b344868e15118a0c044a3894f11761334311813321910b3609d81d5129a23fc44b80cd0596092c12482cd11c60d044348927033a252426584b70eb6242446bc8bb0916252a434c2cb10f623fc1ab82270f120a144b0894f1a061e6418381e7026222ea166c6f9059621ec47f8227044a230c4b2892704f20cdc142859d12c2398c759879701d2210496341d5912e223410788e31176230c1808307124e24343c4894e827723fc1ab8227044625bc4bb813b112e25344a380cd0b821be48588959099a0eec486862b027a075416590c9042e235c4a542cb8cd619c4339935683ab1be447f85c1044e08940bd8323124e19cc0bf878f11c60bbc4b291c1117504ee4bb833d0dfa25bc11382232162256430083bb12ea075409d82ed12ba0d7c69787a90f420b2c166820b042a08440f981f5111e22548ad888a82771bf447f8357112621e448f8917019a08549ea85c10f521e843d181e7226620ec09d9153109e25e443488c3121525e63c885c10ce60c5496182570d4616848b541d58446089c4ac83bb12ea42c43008977067a1bf44b7801f004608940ea817b06c60c8c3d087a310760b34485867302fe1a8c46e859d04f2031442142cd844e089419190b10dfa23fc1ab822305da25747ea8f891f5e4e3413e82cd08c220743358671095a24c24bbc96f11fe0d5c1138223044a254c4d588ad132225640668215099a0eec49282ed027a43bc3d287a90f16079c9b1817b064624ea4bac22712ea0cf468182a31a5925d62648227134e235c85842cb91fe0d5c1138223044a0bb47ea8f891f5e0b2c13d81e692df120c4ac496b8f4244cc3d48357019a085442788c7859e079a434c925118e21a446e48c791ba242c463819d12312596062894092070c54481831692c323fc1138223044a0a147d48f831fd60c547318257045a2f5401893f30ec925761768d5092b3145c1138505265123161138223118925560018d6a927f115c25448cd919a252c10988ba926b086c9e44913844e088c112832506461b84921490f8b3a09e2484c8ff044a44ec39189058b3a029c13c490384ae45aa480c355044e088c1128fe71f723e4c18788fb86220b2c16690c891ef225c44a8331111d239e66491ab0842227a46fc21521dd235e28b8505247d234e10a8934919f089c11283472311232e13986b890d321a43d58cb4918f12dc92b48c586060eea461c227044a0d140c848c18a520dfa195c5b7018a31620cec19d065522f610e81ca88f311e48e448b98caa197437948b581324792458cb99152212dc5c6462f8c5e158a457c33d1545229625c869491373b0c82681ad1e692246106820b0412279a195c227044a1a2c195488d8416082444b4843804a005c4a189771256260495f89148a2b293c1ae401992d6145400c848912ca226c10b8b4d127d1eb610b842721491c5e38491fe8cdf107421c4515a492230424680188a1717042854423819e108c887933a8a231b8c35e450b84560a02257c63105cd0ff6337866d102d0dd6133928886e71b8435e4371841e4ab21b7c71700ed0afe10890ee804f1ba423f401992de0064242802712b9069e17d93be80330dc41ba82bf1b7e069c4b2801923fa0dcc1b784af0e02132495d850b1136202410b88c112d62584480891312b21f4409886250b7e033c39283fd10390dbe1b7893e8a17389c70d888c86df107c1b88375057e36fc0d38965121e0dc41ba8dbf0e020dbc9c5880d10ae142c300846b0222230410c837106ea36fc3808e070262244a285c64b0c4a244a281c2131c0d0afe0d38490836b108442141a7804e12044ae4027804e122c4b2801923fa0dbc1b982bf1136258410b89550b6e0fac05380c511ce069c19686c10c0206d49d042bf9136109c4b542b388ce0742013c0271181093e1a5827503a106d638088c7101644bc10684b50302069c15981b4804f04cc17e8623127e1c0c1088027247a0bf43a6885702b60afc325402784221c0c17e836f06ea0d8432087a50222215c682864a803325d400c8027049e25ba26fc33d22f5093e242862312b9009e3d68019090a122c127896f004e217440884df27c625aa26fc891231a24fa127c357134a262445286f7099a26541278855004f009c719424f86e60dd440e92c30ce2093a00cc7ad06ae145428185110a1622f400c88d7116a1bdc719885509be233c24088c5099a234c40e92c31171137e45a8e3310ba204442a86f706ae0dc41b984c925ea22bc8e688cb0ce212cc40e84df0b76171420f88c2803324fc00c88bd0a2a140c30f833d251a1e943a688df116223da46fd28d0f4a215c37e8609251e237a00cc5150a06187c00c48b98ce222e23d6c7ad121122c68e6898f133626942598dce8f5b1eb4458893e91bf0cf437b836f06e20dcc1ba8d170032084431088df1096167423581110c8204b423f91d712f122c637b88b11a2e188c31288fa8f5b12142459293121224fc30486f7067a240c48287ad251d4a4e484802785f624fa00cc02706de00641ba81a126f5263e1b7837508d61204088898f02662de245ac5150a061444285837106ea188c31288c51b7e22d293bc217221d3416300846a9343126495048a586e20dd43118625114924061ab8900932b49dc4d048b986e60dd445c48d38b82234a47dc37106ea) (ReplayFast.packedGroup 6 0x8948c482c7129a03b413a86c10d7e488c300866b0d06252426580f5121a078430c894e83c3252426588ff0b820d5c37f8e2d03ab122c45d40f5844e088c70a81e1118a0b8c4a3885d129e0bac47640ed82760894116827881ab089c112813b23120cd419d892680e70354039833b00e6089c112813b23120cbc47040d591c601cc11382250276462419a892681a3461c45d4073851e03b4039890d0e1204ec47f8225123e24542db8279014e224c2138cf680e703b41b781d5044e089409d918900e623841648927044e089409d918911fe034413d89370e12089c112813b231224ac2db8279014e19dc44a40d1844e089409d918911fe46c409a87a91256077c06680d501a21d5407a42c9844e089409d918911fe170449b4073844e088c03982851f0508b62db8940826b46c489a828080e7075447f825504ae03b41b784c902761a3c1ab822704fa09ec117832507f21c248d887a100e60c8c0bf83130b6e21dc40e8fed0c5214a487c4073a3621ea411388ff045a0dbc264813b06ae079c098813505923f5403985b704ea3acc1258249006e3fac7318bd50eca21fc3894073844e3fb4294822504f2029c38482491cc601cc60d8677884e478a1fcc22711fe08bc1b784c9044a04ec8c4868f06ae21ec47182c7112e25343828427120225042db82791fda029c1ea83df0a5246bc91580ef1fca3f8c36090f9096a04f409a82cf0e7e434c3008677088e206a192c8ff04f609f42648357061e0c9447d436f8432083447143258e121c144a640ed851e246c0ea88ff044e089409d918912660954478832502fe221447f83571296229c448899f1b6e033495e87a900061d5439f81e7036603b40988139026a00bc1b743258276089405382790b6e25f2147c28f129623c44be8227044638544c384cd0416089409d9189126605fc47f85b7114e03340f087a927aa0d7438182eb0776268a0f0c13b11fe0d5c113822303ce04b40f0428f844e089409d9189051e05ec16383230b6e09e405391b10f521cfc19288e1111e062491888ef238a23aa192c17b044e089409d918902fe060444a8931246247144964323844e089409d9189125605fc47442c7924e05fc471428f91fe0a3c066889711fe0a3c066888f11fe075414791b10f521d5413d80d101aa03340ec80f511fe033444e40f58446089c7c1813b0d1e08942db82791f2a029c2c18529036621d42d580f5007620cc38d428f82760a3c2db859d128223a447f897f19fa109c44e428f918a132411382231c2a04ec47f835724461b0417482e31982180409682eb119a1c943d088552362251c1fc894e83c3488c17441d583c207544a588f111fe229c4cf9153226a36da0eac1e111fe08940ea889711c6253406682090e0a454c213878522661cfc41e80ef120a4b1a0eac8ff044a08640ea888f11e603342e09153084e1e14899873f107a03bc48293ac83ab04ec47f822704460894198817f1ef23ea48d887a122661e4418b86cd0cf619dc13f80cd01aa034443a81d51f5e227416385b71126488c17141e1844e089409d918911fe23844998927041a225406689370b82454c2138785059a204439f91b1229e06c407741d5844a089c7d482231ef2092c1248fbd1cba151c29180310ebe205c3908773051e49c209dc971027607540f0820b042a0844447888b11860c04183889511261e2445541e183aa1bf409d82eb044e08941b281e10cd61b343388673064a24c449b8895059a1094213892b125a1fd449941e183aa1bf409d82eb06ca1e84125824911fe0d5c28b850503c20c04183833d0c3e0c8c43486a30da622aa434c8ff044608942e089a90c123efc13e8f968d471e8437e88ff06ae1a8c4d486d38c4a18246bc881c8d471e8437e88ff06ae0b34001881d121225aa191c7a310761e8437e88ff0da6247c49085c1059a182435185d320bd07860ea86fd02760bac1b287a111fe078419186d310d2170417588a106c921a6434891e914323fc06687a10f520d5c1138223059a000c40e81e70c4204b417489108da723fc11382231152224c2e08e15122623144508895215a22aa191c1d50dfa04ec175836503c21ea419186d3111621d43d087910f521d540ea813b0496092419e8961112a067446188a3111e221e25b926c8da70d943d088ff06ae259c166800312d62072191c8ff06ae1b4c2e088a911a2033409881e683c31e843c881d50276092c12488ff044e08940bd832303c2170449b88a9110e0ccc4348961123d21a611382231c2a23144c5939713510786113822502f60c8c0f081df0f4620ec3d0913303aa1bf409d824b049223fc1ab828104fe20742a6891710d218ac311833d12720c3c73192711a4224ba49cc90b118a24e2497c6fd006208a419e85290c1a1a8a434c7a12266077c47f827f044e08940bd8323114224bc4c588690599245e3d08227044a05ec1918791044638544ac8875112a245c4494959844e088c70a87a1044a05ec19187911212247c49b8887122f0ccc4b049098f4244cc0ef88ff04fe089c112817b06460b34494886986660c3c7318feb01d2174c75982751fd90b363d388410f521cfc47f8225275a241466741d5827623fc1138225112e25342e086f903aa0b340bd8323124e05fc0c488e31292259413c8cb10b3a252c21391a0859b04ec0ea894d0df2))) (q (q (ReplayFast.packedGroup 6 0x133c33982f90b42167c3d0927b17ba46cc3c892c304aa00b402880b5120606ce9f98732822b02a44ba88e4815323fc4b385c10152045444f88a7112a06cc45686f902fe23fc06c84cf00e60cb41138223111a225c1b187a90f42336c89992c3025a0a0431082cf05d2224a0d9c17f11fe1704039832d0d1e223444b91a50e0e33f41b1822d0a3a1ea43d08755226606cc90c803719e5045647f80cd12ce1704039832d022a1a3c49e91a50e0e4f5c95e93d50a3a1e8489991530a9735f41bf42018ade4b6403b41d5822e075208ac0a903420d3403940a98152233c4b840a992ce1be40ce830b11fe1704039832d06ae2234054889f1146225c26780d9030219c425b86a706c61f4c2d087a90f421e7c3eb9133103a450c8f892190a960452054c19d015212dc4af40a9861602a449e41158bc60802054c8ff019a1be42e08073065a4f5c95e93d50b3e02a405587a90f421d5439f87d7226604543fd9153050201448b0877b0e420da42f3888092f701cc1968927033a233c4a4895303021bec4bd497d833a233c4ce497ba4b60b04863497780e60cb49d44975869601ca4b7c133026215c24b2c0bb078a0f9a4b0c06717d9257648281ca83fb07f41e685950d7d256610d91790391250640a87ab27c124fe06e8028926b064c49a4933884e085c88c492fa6660e52496c50d0aae1554035802892571ba436d86688f8303c40778053005a022403b9359016915ce1a581d08ae31f044ee44ef8ae613bc2b8491b8ab24f6a48bcd0b0e25244e17d90bd2589006600c8a829217006497e46a180321a82484c01918f50f0e00c83c28fc300643f041db8032076a343c0190d0d241600c922c8c5b00643164901803247ca30bc0190c2d23ee00c8b228943006425048f780322fda091c0190245047e00c811e91e3006490148ed80324902435c01910d523ae00c9128828300640a0413f803204fa474c019217d00a600c80288a33006428c48cd8032194c2cb83c2916f1a642d448ab80e6233c1a588e09153309c66e828a81a3089c11180d1121922862d6834c913b24fc1f3474f84221d3a445c1f71ad121fe10a836490eb1704948486980d237d2433c6830d71215610c8b4c86471c0c19143118a2e0c4240dc70927151b1e10c86c68f5b02645e1478d87ae2f2a3abc00319151c960018d8a8e37000c6f846d3800637aa351c003197519ee0018d128cef000c6a0464b8006338a2c4c0031bed0fe60018de486df000c6fe432b800636c2192c5231bd10c8e17f8588862318d443342cd85f21d5a0eec341260904ee1aa878c81ab0cbc54340b78e0602da039c323113a0c8c06a897f042a0c8c0ee8073027623fc2e091b5059a107c2138310864701cc195813a862348bc4be42c9a266213a0eec07302760b24917841f01aa089c112918911fe0c4444a8937042a17040ee4311865e0352164c0d5065e035411382250276462447f8895126e24cc10a85c1084e077616690ef05f60bb449c40f58e0a1eb206ac227129a141428680d50af2197c33390b081ab225c07a894b0916035207ac21701e9035647f8897019a089c112813b2312249c0398357044622ec10780d504a20bac07a894b043a1c349178cd7083e2524265818903ba09d40e881110ea21204099894683bb23fc066813b06ae089c111822504f2488c36080a70cc248ac9a8830881eb23fc2e080cd044a109c9f193ab101e167439e8db904f1035600f801700fd01ce47280d5044e089409d9189112a22a444b8db70f4223fc38388f70b8203d40bf887500e608b414781dd1e1e0924151938c851f009400b848b025508b608b848b111507763c888ff06ae089c11182251dfa31dc7878eef1e763924188852300a2240c40e40f581aa01cc1138025002e03d4245888b0256045c78782a304964e3207ac0d5044e089409d918911ed03b610f84ec81ab23fc07680d50412033409d8073044e08948c483570446077470a822d01ea24dc4c5817f099a0b2439287a1051d0b2611382231c2a262c099848b11a103d611388ff0412033409d870d044a46241ab85c10e0e46d43d080f52266454c42782c90e4a05ec0bf89310d0616b422c86bc859323fc2e0822704460b141ab812d05c20ba4310881d0592089c188824b04923fac7318e391a422f52164c227044a04ec8c48928845b089c11181dd11fe03b406a8209019a04ec112918906ae132c0c0822d0b821c1c8da87a90f42079c09682e90c42207433e8928845b23fc0668227044608b4147d3d506ba1c0c17583bb135108b611382231c2a262c26588ff06ae1ea40f3812d02660b8418088d083bb03b406a8073044e089409d9189045a0a3c1648937123e26a433e870305ea18949ea828503b90b260c084cb11fe08240668227044a04ec8c48357236a1ea40f382c9121604c424588b6859323fc2e091b50f4244cc42791530f221c1c26580cd06ae444c47d8910851f08b407680d5041201cc14791b501ea23fc10480d5236a1e8438385c1027601cc38683570592266448c8625103a19ac35f85b712f50b2606a88ff0b8204ec039870d0d06078435e859d23be107c27681e908b216b2147c13b0e1a247c4d489970e060bd4312868327aa1af43d2860110ae192a116c48900e50786386912281eb23fc2e08003059903b610488ff019a04ec039870d044e) (ReplayFast.packedGroup 6 0x95c139832d269a1e843c8817f045e0d3410a82710152497c143895f051b064c1de84ab08ae0faa143c30b003e008c2418842845f01cc196834b0e16237492f886711dd05fe1448073065a4d343d08791061609cc0ac81b303420d34385891102fe01cc1968285045e0c52001c07311fe09cc2e082570512034444c81b3065a000c1a388ab0e1624e44938707269a0a1c4338930850f1e8447f8357099606044b5881d045f19ac35c400391fe095c0ac828911320334039832d06ae000c4a98925127608549a688c312fa1ea447c84cb0302079c098813d11b2121c4c840039252095c0ac8289113202a41f7819d118608bc0018287129206044714287850e23bc8f7848913250a1e0c088e4845f01cc19688ff121a246446e934d051a49ea001c8ff1186067412b828911320334039832d0006252447184cb041212dc3ad82ca800723fc2e08073065a4d3400186d112d5000e039832d269a1e943c588ff0b822f7411787a10f5249ec37c80cd05860794265800305a623bc4418cf727ae46948d985a1050d0b0e10a86f911fe1704066835703ce2074098813d0ce2261424388c884af03444b642558e66332a0acc28901a223fc44c80cd01520fbc039832d06ae089c1118e1504e223141d889a9111226344a785c1099a0854383934d24f62f743d287a90f42095412b874d0f0e123c0f3817b061e05fc0c1831311ea2074310854d0c4e330417488d503d6072c08882c302b214b4018926e891f088c1138e15118a2634096813305c20c0446a43b1858a01cc19688ff118a24e44d4894f033a230c467934d24f6266447a89ad051b1ea425b81810ce21e7c252428981a2089c11182eb05120eec8c388d505f2253a144c28905de0be44864289851222ec17688b285130344246892105da253a068c28905d60bec17882fd01a10a2644c83b1091e1272143c051005a021c2c1828d1c720a1c14490ce851b1dd43b98721051a205a100cbd500621d943b6876721861cbc38c8e39058a080224ec63f044e088c49e938912b638542428308891f01cc1d882710496092431f8899036602a41f782270c12123c8768bc7214e12744b3893d11fe17040a88073065a4d345ee87a500a21fc403b87290f76430c8a48e3923da12144ad449d8c8a182c302863f00e6089c11183091c2a12741a3834b09462534468898b064623ca251c56712b622fc037820f11fe03341ab84cd0266128c16388e3022e1d42251c20f00e60cb447f930f24f6190443b88e104aa095c08990ce893b18244b8448f80e60cb411380250446005c088817102560c241a58e1512a626444d588d9042a1c1c221c1330c810ec61d8860b0c1206cc1d78073044e09cc1388423855a3f7c2a58eb0876306cc1d7889901520fbc039822704463f847c7827304e240e475f858312a21d943b490d7218643744198caf22de0a1481589dd2052100c81680e91a1a39b41269036875f089c1128fa7055a3ed2167c181110d08b606291c0836701cc28b8505045a187c1a585050a2e08b430f81b3127a1a3c039832d11fe259c2e08707113223944b693d719ee469405582fb0ad2357c93d422d836608b44b18073065a4ea449e42cb891a22ea116c01f0446005c330848f0cbe01fc12841b3845a12240d9422d883e02a40398517003e141401185130a1a187c11681b38366259a116c6ad2472120422c846303d207b41d484ad082e469c1e641b39132109c4b14115841206da054c967015222642128956815301cc1968967015208b471293a912ce045411689450152085c47f85c12352179c0d993ab11fe0b2c1d783b106d60334167914f12661c8c2a18809005a014c28e85450fee16ac87c882f0cea4fcc22184a2859f23fc1658217096a126c24e82cf24621cf44079214859f0dac10b88ff019a1c1426485c100e60cb41ab8cc3242a108c28e8809005a014c8998791103a33fc481828085970ec410b80cd0e0a17048a991b70f0a44cc408873f107a388407892c70bb200b428e9342836708b44b38115128a46a405488ff0e0a17040d98785108a454c96385d90a3a05f2116c897022a22b444f80a911fe259c2e08073065a239c8d88219276a1ea43d087a70fae44cc420921b243221d428e8975111e12d40bed2eb21ba1fb208ac0a900e60cb408a93a9112d04564b380a911fe170410b81152756251447f80cd02fa12e449985c1195a2024899828100a21e4410b8705102216842648073065a0d5c62d8369059620844bd817f120505f647f85c1019a1c144a2822d237a23fc06685c1042e08b43c2828122a6167c2d08705099205f43ec874101e203bc028887b059d05f647f80cd0b8208b43c2828122a6167c2d0870509920d5c8d485e706d6024402b85e3059e48c4391873b09661a4c40e817d0c52189c2b845e3842e1c1421142cf8f3201cc19688ff06ae00b467f8ccb0ce61ccc41093f3120508b62cf821710221cfc3eb92a301e203bc01691a90112439a0d9c81127c504564bb80a991fe259c2e08073065a0d5c0548899019a04541168983110a252c4d384cf0e0e4f5c95e821527aa167c3d487a10e7e1f5c89987fb2352179c8a982810f8200b4028808912de02d40d981e6845b02a4472848b022a01cc1a2889912ce02a447f80cd0b8201cc1968971127a255c49488bf10fa1be49eb92bd27aa)) (q (ReplayFast.packedGroup 6 0x93460c815503e207fc0bc813503f20f8c1ee81cb18a2379c0d680e9135d0b0e0f2846508ae32440478d49049a30640aa84631c2207c40ff8179026a13440fc84d30d1e1a645088e0b07c6072a15cc1e508c61b74372859d0d72134c24a8b92854f07942328463011e0a9c63a82b7194d0a9e0fc81e508ca07c409a83e303960f741eb846318020a9c0d682c11b92378c5528dfe854f0b0463141d583ca04d41ec83df08c6134426984d71bfe07546f14289a1ba1f9c50c41e59b0607942338dab011e0adc69a41e5811e0794235936b051231d465382a718dd0a3e17b8da685134dac04782891aba0abc6804289a6d60ae41528d2a84af055461841e583ca31fc04782b51a69079612b81e4850f4f3424842578cbe14cc04781ff09a21354375852f06f21ecc4198287056a0aac680838f0be61a3c35b8d5506fe095c66942878cbe14cc04781ff09a213543758c75054631bc1c785f30d1e1adc64f837f18d6095e18d829b05ce1244123855e83cb023c0f28c75056231e20f2c2b5057634ba0c4c0430255035e61886991855023e047824b0115023e06b846304ae148c06b808f0d22134426a8661092205440bb82ab03ca0de495887b105762fe438c81890be615b48ac8c2b0ba6175460a41e589a2135406b8661092205dc0a882570076148c047869103ca30242f9805100ee0aec3988d63105645642b68da50ba617546c642578aca218c06b422f8a460806028820083cb0aac68441d5892a11ba0d9d3ef001a2f3a06bc24b01ae075408881b3058204d41ef84d109ae4aec6ff41b388d64dac0d941d58116148c06b81d5026e09c495c84651ac5075609b8465057a4ae46d5413b8ede34c206bc08b0a46075404584d109aa07c40fc81e518c6002c0d680370222072c22b8e1101ee0aac1178491142618fc1b6869105d6135426984d70ade2a2c5478a8d10460c0c06b8499027629aa117c03702a2046c3a2940e83cb0b045f241d583aa36ac62382c1001507569a3808a833b271c4e084b31385062660192b11ac505fe9a48d4882f70844221413583121b9409a86dd0d7e134c26b933d0d7a0a3c26881d502f606742338459086232346b68dcb02fe379a0eac1890dca04d436e86bf03e207e466a4189826a0a3c26881f103f2134c26b81d526be07340888125045e084c099818902b61d34406915f13f648520c4c4d3051e07540f881f9026a0734092822f05f2095a09ac28f09a6135c19681e50696095c10c8709026a2e840c483610f52204499d89fc831307941a584d3051e095c14382f9031104d60f2834b09a2134c09a915e83131234117413583ca0d141a5828f09662cd40c4867d09ae2e9426982570e124d7c143832d0b7e4f7c58b8289084216fc384835101b221b409a822f04560c120f2c2870dca1b7416981e4850f0cb414784d109a60a1c14680d3051e05ec26982fb033a3772143c32d051e134426984d70696095c9af82870432188c17d89131bba2e94210915e851f1b9426881f103f20a3c59882c303ca0d141ba81ce85871b9436e81f9068e4aa413486be851f134456f84d113fe0c2c16184d109a62ebc26b8ba303fe1bac5db8437084a379c24a8dcb277a0f1c1e4822b0a1e008414f828f1a290b0e2688b5109a24dac1638b3109aa2ea41a882c3065e0b2c5dc86230e060c3c3d0835e861f13442698baf0cfa135c5d184c7103a16fc5db42cba6d60b0c26882c716621b941658bbb100e13449b582c716620b0c1658bbb0dca1b74169c61911950b2e26884d3175e062426b8ba309aa2ea47018b15231e29340998211251a1ea466d8ade858f1b940fc8327068e0d140f242c383fe134437582eb05860b945dc8b1505e6123452642c383fe134437582eb05ea0b9458a428f85d24e12146d38114f90a2657184b315b90a1e94d8bc084af2d3c2598b56845f0fcc52541e589a2134c0ea8bbb175e12dc54e41d583aa2a8c2598a9a83ab12d425c8bb4836706cc1c68ca683670b041558d2a833b108454f84b5176105fe0d78b1282f7134426984d717422e8c25a8a9882b303140e840d185fa4592054c0db01ba047a02ac1051b0d009621393a880072264001805511e608240ac891f04ae0a2406881b301520fbc039832d044e2534139827106ba1ea43d0879f0f2200941d7817b050a32e47f0852d084505ee49b819d119e265c4d58853238d00961138025002e09241258307025643b45e384f709dd01560ac8003123e095c44c8073129a0d141a58215126e26ac95f84831315008e1608f0c8007056444c81b311fe01cc113827304e2000c18580230d8a1c1438386f9129624344a9828506960b1c471828f0632075478b8e951e3214942a54023800601cc47f82730b82095c0ac8289113206cc0548025003e008c00b8055121a250c142830b00e605ec1a5870b058e238c4338209129219f40f2417b850a254c339878f128e05fc0f2817b031225241de87dc83cb23fc0668073065a0d5c18a87950f321e5c3cd878b0f06213c11781e50da20b4a117c8c70da905fe10b820f11ad0156001830b00e623fc13882730b82095c0ac8289113203340d980a9065a0d5c10a934d24f62f743d487a10f461e4441d817f045e0d341438879124a19cc48a828d1232132c0c481e725860154481860d12f10a1e0398003061606cc44c828902b2) (q (ReplayFast.packedGroup 6 0x11fc227892c9097042c0f2478996e62c9c5ba8789160915065cc8a411686150454847238e462e6206ac0d516491d4e5cf8a950ea62cb204fc09f04c518de31b81f09087084441ec33d109520ae18f829a904f124422d8dbe904b0c7c19348198dc61afa2a0c6fd0a8118ee248863b25bd07fe07d81fe902f303409487fa82d722c40b58a97096a2e4a343c68709551fee0f980a502811fb61ad81410052079408582e8829f053c0f247dd896a2dba3ecc35903c91f4e1ec91248f830fa41c347b187b24b823d1c52f1b691e6e1d183a509fa35323cccb6f16ea2a2425c879796de46ac59d479596e618245ba463d858a18f23c7cb3b0e2e2dba3c3c2b5056e3d9a3c2c6eb23d11bce37989f28f0714cc356831887ef0fdc25c84b315511d4637087508ef73f446a290888eeb015499547738baa364a3adc4b914fd1d462cd86ea8d171a2c89f414f8036053a0dbc117036d1d265a48609168d1c8e594872316191d1601080de859707fc16547418dd607c239dc10104ad18de68f86370a3115362a68b608e4f189417891028e471e245cb46f3937e27e44d98ab113ed084e10989b08dd718e431a85188d6b070c10145958b2a07c20a7c021029d1abe35786b503e11b9632c866503e11b7657c82f1168d0a361468b5085e72adc1798a208da323a461245a58b4a209a2e5d2090b951a4631686688cfb05940b681e48cf3158c4754675845603ec15c82df06c21462329c70b0d75191624191c88c1707d4302c1ed039917e637086d70cd117de80a82c11e3517d61608e988bdf14e41ee92e2898f131c82945eb87be438a2f1c0510a8e2f7a2eac16702e607922e7c1ff0475162e48281e48ae30414014455f80b249f2289c5230a523b920a2ca5705360514289455b91d61ae22a6c2f115fd152e05081e4895b1a1c256454383b612a228bd2751452297a289c4af05ce154c2bc44fb8d3e1a7484b44ef88ca115c79241358e4e04d451e44dda20222da26dc5290a5a3dda26bc4f90af6112c24983ce89ab4abc2f444d389124aea0ebc58103ad134659e84251689131e1608f34894b0ae414e44a3894e12762ca83ce891f1a7c2d444878b063682237c86f23724d220d9c5250b020dac24a85df103213ec3e4871f0365110e0f886b906b20d3221bc3c5095505ae25c84b3151d048e023816302d60c3c09180c70376080a218c1ed23e9108e4a08e268843036c21c43f39cfa03a482943cb889a4aba1e4c31b10dd048e001830f008e048c063406583e2001c5f8406180ca01840f2415583ea44dc85c85c7083501de0298155005e01da1dbc8e9025230321d8c1e5120a0dd2003c00712c10ebe003891a871b001c466438b800e22e21bcc0070bf10dd60038dd886c3001c2c5435f800e4be2193c00717890c6600392c0861f001c9b84305800e17d217bc0070bdd0b4e0038b668597001c85442c7800e4e52161c00719310ae600385f6854f001c9454257800e23b2101c00721b107fe003855a83f3001c3294101800e04020f8c0070de50796003820283ab001c0dd8dd882ff001c4b083a68017166405183d10795001e0058006826f13d41db413585ee277206bc7670e324d12047c5df0cf1022e981856e80ab0044929400b80160544268805503aa35d202ac05501ae07e202ac00b02a2134426a80d7026e022c04780551a6a339c3d88719092218fc04780551a6a035c045869122c50156005815101ae023c36e84d109aa1bac0f8400b80aa118c047813501ae022c005852300764adc69a400b826a023c37581ff01ae01549dd822b05ce022c2918691026e002c23484610eee30fc69a8d491a020d9c1bc84db0bd61ebc1c58d3e826b035c02a82b510c501560bf82b502fe04d406b813700160adc15882a31862318c6958d7b02de01520bfc0d7026a023c5fe8d5d02fe30fc0f2813704ae0ab46804257811e35740b782bd00aa34ba0f2c08f04ae04440f2846b26d634020bfc0d70116148c04782571a6a0de43dc874902fe002a12bc0d7011e119409b82570582357212bc0d708ca07e615a813683e3118c8c1417f811e135426981ad006a046c0f280f702fe34020f2c08f054a0abc6ae413581ae04d409b808b011e11940f88d35195200cc95887b903ca2a820f8c2b701ae04d409b846508ce022c6d58ca900664ac43dc85cf03cb1cc46d341d581ae023c36e86eb08ce19a209ac11103e207fc036808f02f204d404780d7277608ac128413581ae023c36e84d109aa1bac8c140d781ae0a9c16140d7849a0794232808f03aa035c0fc8c2a81af0b0c04781e508c6119412681d504ae177c06b84d1026a13540f881ff02f2124431f82b90516214439b82cb058e321c8ab882507a231ac61a914b19190b2e16185df09a2079426a81f103fe1194047824d02f2124431f8c1122ae22a45fa42c7811e04d40aa8d3f22ae20941e88cd3187e452c6a142579aba095c65340d783aa09340f2846508c6023c06b81f90d3235740aa8ca683f3327c0aa8d5483ab079423186dd0dca1ae416181f103fe1194047824d02f2115c09a84d103f2134c26b8a1103960f7c1ec82c703aa1a6426e846f1bf10b1e0f2846503e207fc047824d02f2291a161c1f103fe0794232808f049a05e422b84630dca1b746488d491832055416182c70d72291a163c1e508ca115c648808f1a92) (ReplayFast.packedGroup 6 0xc0411e83b1029a09241398275092201cc29081d10252048410092bb12524a0c014452191ce1bcc4cd898301d214842a046eb8f6e33ba1d8c0f510e609cc13a859d05d608f41d881d1024a0c242488e1512da08143c78b75167620f44ed43b181ea21cc93982730b3a0bac37589a507611bae18088b28737124422d839d08fd053607a8711087616c42da827300e610e439183090dd608f4125814d0b92158c1cd8490829b01cc00c849106b638540a6840905711c8e07a843b083e09cc13482eb060223fc49f88cf11ce22244bd93310e921c5c391493f84e610ec47f8073087203d400c8451111123fe0928158916705c44ac846a9113239c0b58974840322cc4bf8d8320da39fc2a382008763284c47f888907621c5c2e08ade8763284c47f899511110dce06d893e81eb03d424489a2839329f419a8b2081eb16dc0e480f5245e122c0cac48114762dcc59d8a8906462daa07ac3730d6209cc03981c90b6e09a413a859d01ea0c241ad895f14a6124207ac9a7060206544d2898301ea0ec24d3c1250ae524ee1978a72832b4624954819516bd03d607a8b3a86e707241348273047a268c91c848b0e1a0dcc28881e903d607bc8b4830905d221bc49d846a934716dc17589a3134b42bc5b849a38b6e1e3a4cfc2291b061d9481f8f9125ba39ba1d8cd8320d507262d785b70b6609cc03983b10c2a10ec24583090392128421a40f581ea26761978a748a231b6c28843b18b6e09cc4ce86850876139c35e423980e6074485d90b702524a9411c83b081eb0cd40d88b3316622af407a89de933b092c2db827300e609a413a8373133a13a4273848b0d7a262c18486e30dce19fc11e8563086a102c20188f905d2205c4cf8d831311267e59d833b151126762db843a91ff2d4c56188ff16a1266e6c18ec086e71b641b94999865e2cc24cbcb3b16e22dbc42a89ea932b293c8d1462b96322c743158bd0921707fc485499391ce25ea290c4270a4126464c38190931f083c9db42599b0609623a1c0e90e8526362a38b76931701cc2d988eb0d7926267f182ad2085261e92e8a2b130b17ec94449679b0640fc4b38ec09307360c81d432183ca0c8447c414182820ba24c0c1ab1dc125fe297852d0a4641e24bec9f9173a10945c0497b9b06410a4bcc8e9033e00a423f806303c925de9a7923492eb360c81e4971a1d230da4b7c193095519be1e9866e92db07448b383f492d71c143bf49679b06224c73780e920750f6e1ab83da92c70a6c8cb837892c343844ee495f8c2a1aac1d7890a92b7256c4af88c892b70aec4ad495f8556360c7f1495b8552360c788495983a62472470c6e10dd21bb431b410b82160a72263c8e1098d1e66457879892af2b2c17e8a1c86670ccc9d44941824a25044ac4953a38e2d62290ce791cb61484737494f88ce1b024a6c5830b023eda4a5c7011b3e1c043244949807a00cc724417f800e07940bf80db005115362a682ed05f62c6a4a3c13f00d5251637591d8928707d44964941817e02e449ec13f22e9030606080bb027d24ee082832685c30c74170493987460e942838d9a926f007406f884a909f213c51782ef15f122d61ea88b49263481481c869d20611b2637e86c89253052c498485192520bec4284933857a4092498c0dd25ed24a64f48b46855f0abc7eb47fb83f61fea493c1210376001c014492597ce4c5a490c6150c3a146248fc0bf0172214a187c30f018d246e73682c11c8d24667eb82ad2049097e12f8518922b1c048c28e1a89bb14a426e822892234f1452449039b06401a2cbc9031fb10e36112838c85c71bac17145938b26165c0fc490d857a402a481c2ad2059240625b8a0491ff17049d548f990960a7a47ac4a1082923ce877836516b62f5a477d39b16ad23b6197833d1669239e4738b49068229ea462d2af1189239e19e833b152d234646883a891cb2d245a184b31681238e5c28b8b09662e0a345c68b04ca1e4a470c2bd272523761b08d648cf34f9c2b5867891b3066401448d785ae0c740f248d5857a0aa47fb48af915e2d5c1a08a7c915f0cec45748d1a2aa0eba0e4c6b10d561d020e2c1f3039106fe0e281bf03c91d463748750919f13f48c848cd853e465c193484b8212212a465cf2905563f72464cd831e5d022e291808a918f46e443747d996be17cc085c10b02121f6414d48c5986e0d32461c2f9234522fe3858668912b22549684595a32e0bda2c8c5910b2922ee98083cc9173277483f48b39b063e62458cd8f0c6522b61e1892a915713f499748a78e161a42451c4031a6e362244fc70b0d791d061ad87409133413476d81ab1ec1225e5a287171729225687e8a5c9127148c059488f8942106a446c53907ae4b8a444ca9f16a62edc9278bbe910f1bac42948738a1e346a0e4c1eb03910fde26c83f68eeb05bc3ba46d1a6961b42415c5fb105510de10688728337066c21b4885884a46a2441c003005107fe11581fe864b0b041924881899a4932007c36b001d190610886408c0f1bfc303487d85760af479645e18bc245da43dd331269121e677882ab1f091e1e3c392b4836f2dd45b98a8914762db410381b685cb0b9498981408e271c4c8854877945e045c53d486d9b06406a431c491241236fa429d3131201214617c8a448dbb1b741768b10909f0bb417c8a24889f154c2aa849111d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184630889088c0b181405f81290ae518161a581cf0b6e269455280f508762432127c605224906360fa818d1259073e0e7824f0ae50e7e4f58b6b27122dca127d22f15fe000c217824f039e13a43868b0527460d2c9aa80bf039a1afc0fe81f5120a1a0420e839f12412c16127911a95ff073c917834b02b210d252dc8fb0611262e35c8aff0d0219fc484424f839e093a268d315085e296a190d3b9070108e60e386c0839f073c13a834b129d073e1a5894f134e16dc917834b09d2073c0fb90b721763654088870d0902119ca10898b0cfe0c8411c84d116760cbc5934aff8bf21ae2268cb71027a28ec3208b3a893f00dc9798cf08627332c90f837e831716fc2e08ae482bf074c957926a811f0db404740fd89a2278a046c2110c460bfc668407185fe1bfc31185c1019a083c1ab8133099a4c8c93d87a50f521e843a687f103ce20740af92a1011a127c07e831300de01c40c545498a924f8257cc5c1223e0364895425b8b06096a553c27307d921d6553887495bf360c80f48198db620621bcc1f105b20de256ec03126152af65b889eb084a2da255bc05901bd2aa602593f085d31fec17445ff8db217fa2e7c46507d50b6e0f882db0b9d0ba63a882e8954b14d41c34aa38b824ed2550cc49070d28fe3e280f48ab3156489345e38ba6178a320c7070c811e6e240879a944b15140d9449d893a0faa09ecb09147e04f45124a9f8a8e08ca24ec867093a1ae24ccc7171331256e6c1895a953b14a46cc4a9b8d0a1c3435d4995875e0ea249dc995067624ea54cc509235a4a92253c0a1094e222a329c6850ca52a3e07a85b10b6e2f622d2c51d0ba616946074a8d8a5e4512543c22300d200a2541c5d3208129f63718a7c94ff2d149d48b94894f129c1e64a7980e623ac44f4a3795224ea453d4a3591c211fa4cacb1f14f51f7617682fb16391e5e3cb8a890fba2db24c4c4852669228695788a091df3a3c1608e548d8f28dc54242138d8e084a46ac6c711aa083c4f348ed91da23ba46ac6c7042628d23adc75b16b90f6e10783da8e8b23544c44213842e084a252c995094904ae0de812a8ddf0a7c3a286ee949f293c50549c794f225120a7d00f05523f6a04fd0b7138d026e131809f0136053a53ec1f10ac6076a53cc6750f0922767f482a3201d1e3e44e82b10f1d27f651489fd21620d6415c4a75813a223a539cf3b1dfa392474c8a718a46257a535c0f514bf118c0db490b8c2a1aac358890a829b053406a4a4da0fa3a1c5d3908e92670ac44994a4b8bee0fd485841d583ee0752514d2290bed209636b8824817702ec8df44a38142128a2b8c2270ae1113e286844e828b17cc0a2481783f6205a497c369125d284e2aa93b28f071acc3c14675844e19d20eac1e903a907f604c81fc91030d5444048258dc620924ffc5f708e242c24fec5f7145642c2179c2f3159527ee4f781b1035e3a5a323c0130c8d271e4e3889b825204840144899913622624f7cf1b201e06b475c49e98186013243ecd8320491e3e15b905a8bef1e3c43e85f691c31b6447049c184ea11942b9490d921a0adc89c490d921a44e24d6c21725fd227685a900e8f1f0ad415882b71e7d1af67698ee1174e38ea2fac24123a516e611b82e68a2304cc98741b781ea09cc0db89ad036e09cc13a80f50a7244440e841b7913a122444e848b138206dc2db80f507ba2274139827505d609242408511098e16e48c0878f07e603a42fa45b9952a2a5c5468a7b272e26fa288c5b711cd06de44e80f50a72115c244848b0a2216e4a1581b68a23227407a8539070e005488882730e1a1af428886e70d0a0c9c48e49df882a105c36d894693b73b140748e76935b11940ac489d84ea227413989c103a1227607a89ad04e609d44e089df134a0f5c2db891d11ce276c0b5889d032e43a24efc0f504e626b44e084c693b73ce4160905a938f063c05249c188ca03d21f9c3f31d9126be20c84170b920ea24d6c3dd087526ae71a82c11c7d26a61b984a1083122ce01d80371d3d226e459889a815302a420d470f8e1e47424d1c1c3037a080a4cfc4e70e21266e16c831f03e126561ac829893233d141558ff292ff12045b5496788d61204237495f81d21de24adce83055a39924acc48124b1251e0f684ec924f0704493493fa16e42ec035492980c6037a459c1af03623a7a44bc6ab0d620c62302c41b02aa1812444c94700511e3e4d989bf022e26cc4fa89f913ee26fc4f782070df24c22391c21d24c51bce10e81cf22ce027a2a0c0b9032302fc014414da2ba49ca07ac191029a03d413982750a82087485b90bb054e2cba2a0c19101ea239a290cb45173a0cfc5494191849609cc0a680f50322122423393a512b50ec62458489061106461398249029a122c2448275047a06441628308832332f44bf899e829b053418180f504d209cc13a83b111ce2cbc0c8898703a10ec6124824b076203d4139827513064aec4d285210342259a1d8c41f029a0c0c125823d01ea0924134827305d636f444b843b0762239c597899102b10ec6039859d05d625d41d8853f0b7a00648ee845111c90ec66c1903f1f2208bc73740d594e229e406a4201a09e39cc5d39044829b09cc1d8824b04020c2447f814d01ea09d44738983257614861f383bd111108061d885b501ea08f41808201071e3854248420181ea) (ReplayFast.packedGroup 6 0x1e472c85ef1eee25443b290dd1eea148c1dc4085811225440eb8581093e12dc54e40799eea2f543b68737051e088c4c78ea9010a3ddc06b82eb0a7200b408e8f5d0b1e1e3445381370a4603a403c815110a104760428f7702a6013c0298f51023a09a4785411d9eea0a3c5ea87650ac2437408e83a682a73dd45ea876d0e6e263c75480851eee00b442c80e9026f15b47b340e1811200b407481371e25035e4a28f2c810b3dd428e898f1d5200b40368ca5194225147968bd50eca1db43b387bb21ba200c38c81031ece24747a8859300a6035c8f08ba710264b5c0ab81530b9a1744070864307de10d4042843907a23dc441084d91eba1a4c24d84ba931f3dd44a2895784e217da4a2c23d051d13de1398f3e87b7014c0188add045221945d380d7041e1d9437f932127f9040e29185d3020626d21b8c5f10f9d0a3e77c84f7083e0a3c1b88ea91b063d2459c87c51eba3ddc1b585811d52151c028803126361d9486182330eda1cbc2918b77194a01d4528813107b6099c9f98f0a86e33be4147803126361d9486e84f70a460dc47bb891d1263360c7a4491d96723d741dcc5810112127c54e83b9096e3dc2147c54700a200c498d8765218608cc3b6872f0f7601b47a88593174e035c1cb91e1051e263a1b8c0311df24c6c3b6873709ee0dc47a4856d9ee24fc4009853907ba09cc79f83911eba4b9457d942708750dc62a3805100624c6c3b290c304661d9c38c876d0e5e148c8b1807511b6294437f837089ef3d9c77c805109ee15b475444f79ece3be42a382751eee13dc60549018546000246cc2f91475225e84f8ee7035a3dd233ac1f503da072a1cad0f30cea474a09bd0dd0f76014c1f88137072921a64748a34908b1b8c61b8c0487ef0fdc555481f897224023fdc46504b11f868658e228f2724c480a900f0d32404a361c6c31c711d6e3c981d101a91d4611b89448e7714dc44b45939cb227047a8455196ea0cf459d438d8b260e3420485508dd700dc98f454b94ae17da16ec22310960b7446c88f885bb088c42582dd0a9600a235ac75b17a507260e4833b133918a648485f8892f029c912430f82da059418744538ff61d44173422f8aaa039e299933680ef151c117400181ce3e1c03b8ffd08a6400c0008e6700a2125c75b856d81d2216224bc0771ffa114c80180e71f0e151c0008e6704ea2f5480287670e32302a000c497006e3adc00082752009000624b80371d6e00ec78c803f1fee0004015800301ce3e1c22990030a8e148c03b8ffd1a4e174c2b688230f7618a49098ff908820e547fd83ef01320f643d68ab702aa070439d4629892e00ec0b78f18892f114c80180e71f0e151c291849700ee3ff422990030ba6401412485ed84e642c21ddc3bb109d114e2298d831fed114e2328f1904960ad47f0407788a61db43db807725a23fda03bc0771ff22ce47fd84530eca1ad475b83df04ce3eb423ad0dd025710d408ec3ef1a8901de03b84651e3101de0738f8708a61d9486189dd0d6a3adc86290030eda1cbc08e8e67174e270406b80770dfe18946c0923a823b039c7c384530eca430c4ee83690d6a3adc86290030a8e0f7c23a90050a521da441990dd1a523494800811d1ff616043b890f70ec61a4c37c85cd0c52207c21a85ed07de296208ec3df25c613fc00180490256047235ac4530eda1cdc01b84651e3240040d68ccb1f5a099448e447588a61d9423a85ef1cce0f741348fad21ba09d475b843515520fbc78c86b51ff22ce46a28ffa8d6b039c7c3805100620da405880f70d6911d623a82751d6d11d67fb84530dd61db2229c4531d6e25448028d311fee2aa4139891c88a7114c80190c51a623fda229c5231a4e34c45ea931b19e205847fb8e6700563adc78c83df0246075403f411d81321f8488e81a327ee114c09f811c81cf039c11f8e6681cf255c12090031a52349457f80e710d23fe2073cbd50eca1eec018852306d2151402991e1174e27048a492d701ce038437f85bf0c4604cc04288451042175c2bf87630cda2a72042c7f303ce021423a4aff847a255c12090031d6e09d480285d304ce3eb42c18bd50eca1eec0188d291a4a3f844348ff906d2014c8f089c122924fcc10780cf02a648aa4abc241200608fc7338bd50ece1c644ab40d78a46035c5ea4a2186164b224e0c52300a62b724abc2412006148c43493451ff121a643491c8917f18c445f492d8e6e43fa35ac4571ffd178e07485e28257092409541d580aa016400881d50382080a095c07b1fc200740088d2721620ad478c805502561ad2485c3d921c5241605087729117160c2c08fca8c6f18dc4ca48878ce60ce46dd418d910e063406285b3039e265a443c573223516ce2b9834b0d8218642d980c523251ac64ab82fb05f228822d9c34b0ae6063436045af923e42ec1734573839e16dc21d82750ae609a48ed86b1047e364c0e785b7134a184407a85af0b660d2c0398043110e497485546b1869601cc05f85b70c2203d412881cf134a10ec485890c8c232704231911a8c0b0cbc889431984ce476a05fc34b063202fc36041cd81de370446a411d823a352a05fc619017e06362338572817f073c05c80bf0a6615e41a5824d0c0a119c8fb818d039918160f6821b089d0c661a580730b6616bc30286b10d56184461d93730632154c44581ef19a9)) (q (ReplayFast.packedGroup 6 0x3a6479980851e710d6e6c18f2f25c614ec00f8249056e3c6a1acc463003d0d3e1708f3b069e39245ea876d0f6e09a477e827506b20d6c5398f3486b73cec7248bd50eca43743dd83dd086a0fbc8a48f3116723514799435999523cba1a7c2e11e76148c13a8e9904d23bf401b82290eca1db486e8737069e021c01b85390bde4b8c4468f350b6e3ccc05a8f3925d6351425b83ef12f90d3e13a8e99006e0b8479d852304521db43db8ce51e5d0b862b688c884fb012c238427b806e14a4189425985fa43d20fbc1f305c107be2a386c2835310bc27640fb84b2118c07d835b06b228a423286e70de21b7c0f781f70dda09cc13881cb088503ee07d846304b103ee1d8877901f6092461640fb86b206a471780fb0b06160467c85e91bbd06a6395825904d21f149f88cf918be257c6fd40fb8e5238a45ea87670e321d9401880fb0a8e0d6460587e118be09ec6ef81a90bd233e213dc0851c3906a607d872b0e5238a40188051131a09f413d8dfb17aa1d948618e390f7609641a78ddf167237141b489c123c245249f98131041e06a23f0c0fb00a209643fd801f04ce33e441084571bbe38341b580911b5d1de639583b10e5220941248c2100621de471187e104521da4419872b0e52435470947798e52096413487c510b233b43bc8c5690b31ca412c87c527e2315c0748dee904b092442c87fb1049220664a8b7890b301dc07d482585822fa2410c2590dce07dc04c890b07b213fc45d472b8e52148c98343b18e560d6c1d8472b84b20e1412c804b134a10ec6fd82c119111ca6125825908c61fec39482b505823562394cc710e270adc00f46e5840e4e4452746bf80f601f401446af8b062a72297c52f007e08a41bec76d0f6e0df234bc0c507d91a4e383933e8c8744f408d436786ce014c389463d9b4e3b5a2f5d057213e1a6c84e45e58bca06bc0d68ec68bcb260482b4593861a121a2bfc5811e010a062e082808a6314c42db91110adb118c27bc24b0bed13c6181882b0dc9136e28c88eb06c21afa091c12303aa499a042c529010907563fd81d489af07cc54c41238ff6048a253c70d10cd011602292128427235426c821289371b9c4124441843226b2216d11511e5051629981448857011c493441592c229721f8cd831d750f1e17689d887730f3453a83c6866b1bfc37c8b9e840f081c104820b13610a3e8dd816a84db42cc28c8237053906ae4fd89ef1d7a06ac793423391c218b42484225822e05ea0ebcb6f134a4ea20e6c031007639420abc5d31835054e52089b3084e290a09acb5b172e1c245a3411d842e47e40e640ad9686109c5a2407980f21c1c37e8bbe80f32d4c37c8b5680bb0b0483c401f926201d400f83d11eba3dc41ee8f7700ba431475484db0109007e7b3805d049a396403a801f07b23aa40748f7107ae136c3bc80b31e1606c41328f3e803f017408e8f67015a3d4450983ef02a6093472c8f5d003e3aa401680e900f2038613985f6803f3d9c08e8f5d00ba14d40568f5114260fbc2aa87c51eee3dc422b84831eda4b3c488849514b2007c25087cf0f96176c3b7871f0896001426d8228815b01741268e5900a604d47ae80e107e23aa43e28f771ee2115c7b68a590f8e1ef422080ac826b01741268e5900ea0f6475480e907ae3ddc02981d6823b3d9c0a98f2d023a01d402e824d1cb214d42bc91090aaa155c7a88ef900a6055c7bb813507b23aa407481d7a7da1cac3b38950826b3d447b38f5d082a11041f887c3026a2dfa0abc05d049a396429a85790aaa3d4402980750f8a0f5c75480e11eb9054e125805c823b0174125805d049a3d9c21885350916123421592ba80f343947bb407580f201d2056c2411df101d602e824d1cb214d41c3801100ea014c7a8855528220ea203ac05d049a39649708ea9023a429c03a87290e5a1cac86b87350ece25447bb8cf109e2054c785808722c202b419a84f682a709b409bc1b70bed0476074843b1ecd01e602e8535070e004c00892e11d52093472c80791eee136c4a887650f7612042448f71259e15e462180851ea214fc7ae80530bc901fe07489ea80f3017429a838700264b847548ca308ae12247b88f6d0af244242a988ab017e1abc79f942703622bec5898f5c80bb328c7ba80791cb20114291807f1d521f147bb805d07be17ac001843b086a13fc22b848b09d23dc47b68bf31b26068c632820306e6016c0df82a721723cfc1318f5d0d3e3c2c075c49502f9035e245843a80bb01fc7548f6701d63dc406b8f5d1eea1f147bb85d300f239640228ca30706115c7b6849500062e3c34384a900be017437086d714f903ae03f8ea90f8a3ddc7ba80e38ba62dc206bcf7500fe3aa43e28f770ba60f645b8407f80fe3ddc7b880d71eba3dd429182731e7e06c424f407f80fe3d9c06b8f5d006e3dd429190cd2635035e03c8e59111a3ddc7b88f7500fe3d9c2e980791cb200dc02289511a7626d43b2876d0ed23d442c1857f0afa430c3f387370fc620cc02f8f0b0b5208940518697005203cc27c84f508ae3db426b844908960fbc23684b70966126421691c9016a038c0758ef900122204119407f80f239647ba8523008a17bc7bb89510eca430c86e80d7123a3d747a883d125c613f427f8501086a101421d8ca309021224273848b09d201fc11f82031df2129c31e89dc81af) (ReplayFast.packedGroup 6 0x120407a84a7097a01d41e884cd175a1a6446e44b187a212c41e8848111912376a018e008f7f1efc38f8801282e480470048c9899613245d748a3897a01d44518d911466365a451cd972402200441a82bd184e0ab46b08cd90792341a3edc075097a133c8b787cb100248046cb84cf22de1f2c40092010e3e505c70082c108be324a3c6c4cf099a479a25ec0f5097a368c07a8465193a1c761608074897b01d407a84bd1c12505c38f87b50fb512f607a8e1901ea01d426584c90fb61ed440084bd035a116c64e439199b2504c6c2436fa1fa4bc207ac27500ea0dbc139827500ea1c7407a8539070e44440158391057a31021c8c07506fa01d4a0e84cf099602241da87cf0e720e44160834e8e3b09cc03a871d01eb03d413982bd056e34b238ec0750e3a14e41c3801315f610eca13878c86df09cc1b7871d857a25521b7c27307a60f74547836f18820ac461e436f86de20da1bec2bd1ae10dbe3ed87af21ba0af4a0a8d6680eb01d4718940106de33ec03a82691c610dbe043836f1b0636a21b7c8c91bc2228c617802d00ea38c41b78aa91672007c6e3836900a60df4a0480f70e3923264648da900ea38c41b78aa9003e228c617802d282a1f3c134873919f6332c0d68e1e919350543e7876f21d5228e451805f04924cac6ad82b5003d228e9fd8dc700ea38c41b785ef1b524bc4293c7bb0f5e4b421d9d2370f9d0e4e1ea88a280eb01d49b38da886e3133c2668053072501d603a80310a520dc4630932506de431471584cf0f7643748a48dc716721f946f0437186de0dc4715813b1bc20f4497d801f12a21d943f3940906fb115c707437180ea0dbc2678bd50eca1eec86e914922de371c59c8de080eb30bc1b8807518c20dbc1be8da907a2387c0428de086fb01d4630837d00ea25446304371985e01d463083710a5e36a21d5c09d11910dc603a8c61006e14a41b78c831c560dc46f08b391b8e0eac11f8ccc8757151426784cd00ae08a41d5839886e301d4630813b899e0dc48b74075827636a41b783df024601d415d910c82770dbc09d8de101320f544518dc704e2099c6bc8cfb0b0600fc29484cf099a0e0429387af066e435c3dd825b00120e4a09dc4cf099616041d9813b0f9d235e3d683d525c6048c27f911d11ab186c21d48d184e607420e2c2730389225e6c18e6a9057102c26d47439d1a270484046b9842a4f422b1c00300fa01ec12a44f18006102c02f825489b7001c1d242e98a52470c11442db874a0e8c00e8a57254908d611b823511d60b6a13ed2230ac6136a0a4c4630916052213dc42f128e223a0a4c5b708ca0524244884f0e1a1ae4360882b0612008e011801f03530aac0004023855a008a0a4c149035213a4217870d0d721a1437881490e1a0e0c001855b0aae1ae4340824b05c506a638683830006156c2ab917f09da07ac12582e682931c3435c82c50d82073c34283830006156c29f86810ad645fc3478385029209f41938021003a2fcc24082370ac60e9421781a903da098c4d7890b04f613c429182e917aa1d943b48767218620cc38c92710e860dfc6058f7c8e870b0477b42e985820ba2278d0a70d5e13c447746af85823dca278c52518260dfc7e68eaf0e863dfa13dc01f0d5e13c485188971dce09ec7e846af9d22398471f8e8d035a09ea278c52309e2425c7748a711fa513c6278837f0b52174c7e744f1905e20c4861871924e2302c7d041498006099413882370292158a174ce571c861abc71a414985d24a9470a814102920f041d240fb81f613c226dc0fb09b50e3607d838c8ee703ec3b942dd81f60b7239dc0fb0e750c3e07d830e919b03ec4d148c981f6241231bc0fb0c6d0de607d8378917703ec4ca48b781f6235a16dc0fb05b5229e07d899a90b303ec4b1409b81f6026a215c0fb0855212e07d897882ff03ec0bf482581f62342410c0fb11b91fee07d88f88fc303ec42547d381f623320dfc0fb037d164607d85908b2b03ec2ca478381f61e0a33ec0fb0cf9175607d85d4859703ec165406181f60182032c0fb00c9001e07d8006875f03ec1d7438b81f60e2a1bac0fb06e90d8607d836086bf03ec1af432781f60c9a182c0fb06090bde07d82f685a703ec16942c381f60b0a15cc0fb0571095e07d8256840703ec10141f981f607e2080c0fb020107c607d81f083cb03ec0f241b989720834656913103711de66c18f1c8e570a8c15a8f148e530ad47a246f181f6233401089368ddb14a46af46e783f64da206dc0db11351b7e6c190408d870bfc9c145a585da289a2c5c2f91461064610e917d244e06440e8425581f6086c2c540b181620952221c40312710ec63478a2085c30d6c1708f3a86b7360c797834f1e7a0d6c7248f3907623cd42218e9912a202143b28f330f760f4459c8f310adb43c48a4444387623cd479c835b1c9200c41a78f3d0a52360c79783df26361d943b487bb1066438c95984ff003e1a643b88f3316721f4c6e98f3087630d6c7248bd5069e3cf479c85d30a52360c79787690ece20cc38c8c0b09ea168c34c83588207040c90b895086b70d6c1a78f3d1b063cbc79c84431d320f64799858107623cd42b6801f0d321694798804502ee17da2b6cd8308c63cba221c34f1e7a0ec479a85d30a52360c797803704521da441988b706b10ec61ad8d831e5e0d3c79e83df07a2))) (q (q (ReplayFast.packedGroup 6 0x7435986ad044e187430c8481232622ec436888f1579035e35b800d068e04748c580330d660cb407689a50f2d034e35b846304e200342f98347053e0474084843f06321acc11381ed09da034c06b811f0c721a3c4d288b3124215ec07a40d783da1ba49e082e681a71acc00681ed09da17cc1a3829f02120074010822701a61ba406f84130c2e172a069c6b700661b94359800d03da13b42318347023a462c18c86ad0c020b1c08f91930c422b7c0698cd10519003613286b70be60d1c14f811d231600cc18c86b30d5a089c06b83210fc237b45f9832b023e0de42cd82df0c720034128432b881a1bc206bc6b7023a035a190c4e90441047630e85f304e2118c1f582270d5a1acc18c811d07da0d1c21c84e90de10c661a392cc83fb285c17d8a0a823b12841df874080670d2c15980c50065036686093e280670c6421f860b014e206430c81cf0be60a0c113829f05361fec8c58015003a00cc10286110b6603640fe86f5134a073c08e8717085a1ea43d0873f0f220c8466789e10c0a2812190cae70c0a2afa08ec1cf16862b0c4f280cd0239036621d841927d2260c4cc8b5516b62d2c4f28ac316a2036408e409f80e6027a135c275134e15ca002c00526f1091e0029246848b00143ae41e7800a079a101c0050eb107e600286d48277001440e411f8d661ab40f840f585d2360c04bcf47056a408a049c21b039630340fa856322f101d6385898a8083016c933403382860952006c53305ee1462002c00d000a08bc0194005800a00cc0208005001a0cac07a90c51afe00cc96887af0fce502408f400d801a00cc6c180971b3a119c63e80931b22502491b87ee801b00cc03a800d0492119c5f592d10f5e1f9ca048459182d003603a800501ea00cc265800d17f619dc69c805f040600f49958d3d03f231cc1f084591aa6351c8699408801b003401982b502750036006826b056a1d5a006c075000a00cc00682b5023f119c640404188b236ca006c0f5007a00cc02f81f92656116415a80f5000601040068c8e80eb001407a8033048a118c6bf805f023e4cac0bb807518f909160198463180d090e01e81f98006047c02081f8840702641c941f9827e441c24584f10865047e02f81a2812b000c08f400d800a03d426784cb099a0f5496887af21ba1f9c223800d01e60ed4014805f1b5900e601c86b7012a01cc47b4039989a22ac01c40958e761aac0fc403991ee14cc61d80390a310016002809301ea025460b8271049235bc1588d46812b001404b80931b22149c1b8409388b200ca01ec093012a1dca002c097000a00cc1be800528121fa43de878d196600f41228075856a34ca01ec78d1966133c6ce9149047e301a002c0050f5e1eec3f3940900e9001626584cd007a111c222800509e60e0209dc46717d500f63f487bd007a01d6978878d006601d409d824708ce319a09dcc972682331203ac37104d62faa01ec7e90f7a1e341b8803300ea00f46118bef0a66197c470403d80ea1fa43de878d007a1a8c123871a807b00f403a87e90f7a1e3409d8cc504860ad46a7413b8f1a091c09d914d198d04ee019865f01ea30ec1f0873b115503d66c1809701ea00cc3928d970722367429982411966080c6c294150f9e1f1c39c87bd0f1a35fc2aa8579071a00dc09d8cd91b46348c8a842039b2e080c19082731b450c861908241196615546bf878d0be21f0a190c0e70065080e392803300e635841018da3064217c440242038a660f4c2c7820325ca196c43586ab05850e4607a83910ed602ba1c8c71f0066119c22c842918f90df62338c7c827704ec6c2436f832622f212dc08706fe332c1d8825a8643132c26481b10d3e1302135c4670065080e2c7873b1ac903d604b8d831889025e231803280eb0dbc67340398b1a07e2019c0390066025c38e8c32806700cc22b809701ea01d426584c90e3a32746478c93282e1a6487d87eb190a1ffc3d681a1097d025e2328033812e01d41018033072212c41be832104d60f2407a8075116a071c15e8d7686fb080c04b8033072212c41e480f500ea38641fc8dd1116a071c1be426b80ea14ac1c087b510021ebc86e80f50996132419084bb1bb61a74a098d7704d633d2258c203012e00cc03a82c101ea01d464983211939080e03a80f51b46365c87d8d85007231141e48203116a071c41b4203a20a01d204bc003079200e407a8075096231146d18d97180e1a6487d8d8507aa4fdc88284cb099206840dd81c1097e080c3fe90dd0fce025ca0b86a11b2112c62588003079203d425e8e19183a1c74649803f07f2374404c88b5037607040908256897b01d416084b101ea01d401f8321193a30a4995816f03a912c601f8390864314ac190439180ea14ac01c80f518ba314c190c3212401025e04c809707210fe69ba87e4807300e41e4c07501ea162436984b107f248044008835057a309c15689550c960f2433d44b194661b4a01cc075097a1494258803910520e043da8801240238042588075097a00e429283810f6a200490087af21ae0af41568d711a3221bc1e4830b195e33a2258c8a308ae1f6c25e807509623734a0b87eb0ffe48046e844b1914612f403a84cd09920f4459c87bf096223245d48dd7090a120c6d9878d197e2374702853511c3155c2bc48dd899e13342a292d70732305c02791469193) (ReplayFast.packedGroup 6 0x24231811d08c6002422b809108ca11b4240819d01ea125410680f912de2db2106c4950112177c16084450fd61f241da83ef27d210cc7b240f581ea422a0cec463001211941e483551672067403f9096833b0b0403f8f6481f33ba46b9801e8123002423190a108ca0b047b74009879203e41388008801f118c23285f68013118c004845708ca03e40ce840107de083414882431672007c00782bb2095003e01d80f70092160424a8a590f961c7c223846d1542013c00780910576099c7df42918486007c15d905a84870af416082e0841b083400f82bb20a9083616082bd1e6d067613884c681f30e44232800908c60e7c07c8a0f033a3b741608e9e833b067434c82c11ec60af454e835b0b060994781419d86da429c00f90951d12090c07b81ad17aa3f3c0ce889305761d943b6908307e62f6c1488599063601bc48b40f9873e119485383910012118c59c840107de0f3410680f9003e03dc0d68a8903a206740d690891d0a2f543b68737199609947e540f98712149434c80f905823d6415e8a9d06b6160c1328f00841b083476c8e3f1dce0ecc52c420d8b3a144c1c480f905820f8207cc6990bbe160424a8a590f964374416871f100220bc145844b088a12ec26185a30c4603e41068476879b0f3475182c11dc50f361e68e8d210e427c1d9916e879b25443b290dd22de0f321cfc46508ae118c1cf846308ae119400483f9081a2ce484282c11ea910367af82c121190fe6231845708ca02141fc44018f3610ca1fccedf05823a821f0ce9f16723a721e6ca0f05822ce47ab4009801226921e4c045090a0ec697184fd25d900261c8848b07621194231804501c623bc0048ea505823b9a1d8c27121c613fc0248465083e2694240879b1542006c06e920f0c3608741e684ed0db610621d0c2710d810e7e7b48393858242621c8c5350aaa2a942bc801109064b3a1c6c6af21450da6231909708ca0d661608f6486ab395c1608e9085031bfc8a982810b0a015c2a78415125e15a49084353856e240201ac035005e38da150d0510d324132148c7370e8e06b432142438b3a0a441858242852304442c18529006e131c0b082e90eda1a3c39b92c91995090e61c909683670d541a8835315e504ae231805180a2037e160800a816300d40d6819c80a317dc0288e6d001640cc01d85ef207209c41328ebf1f6a06b49e940518bee002c017903300a240dc8628ebf035a02c481592e90e6643743f38457205e03dc50c40b1a066431475f81ad005e2ce4814845700a640bc07b8b3920520da48628ebf016209947da4051a066002c29180df205209c40288bd520561d941e887bb0ad9037e59c902b04e2014675f81ad093d002e3bc800b1d2e3c9c0288f2301be3cac0428f2107a2014479180df1e56002c74b8f27010a3c8459c8f1f12a21d943dd812b1e520e342b68e468257014479180df1e56002c74b8f27010a3c8459c8f1f06d225443b290c30a5209045528eed002a153c4ee812b1df617a498a8457255d04ae16290d70b0632bc3b1830b0522176c1508f0c81bf002c74b80511e4609a41ee8efb01be3ca40d98f21025633c4296801f007300e430a8872836714e497282730a6104ae23a876481bf014479193f100263bec1c88e4707ba2f543b287bb21ba037c0958f2081bf0e4472380511e460f7459c93191ba63c7a005c77900a23c8c8628f2907be4acc3e2801f08ae002a028cd831e3a014474b81b31e421ec406f41b39b063c742778d831e3a0d647938495087a0eb46c18f1d01be14d40288e970c024b843e28f2b0d3206cc00185430af201d45c941b380a23a5c6c18f1d0a7e0e8206fc0511d2e09d46c18f1d01be14ec02889571d2d037e0288e971b063c748718d831e3a3ca4795851d0ba6014474b83d91e42099c66f8efb10620df438c8e47047e236c776405180a2391c1c88f2b01be040c79440df80a20934723408f8fae1002028c05100123caa028c08f1e5203a41208eed00a24fb4396873501d21bac1c9408f8a46040c795895f0725002e79286011e560f7c0058e4725c613fc0478f1f0a8a00f48838f2703663c848928407217217548a380df11ad023e1ef824280173c9400f800b1e3e4fac59c8f210b023c942ef836d0a3a43743b185471dda1f7c1f78a591e4d002e2a2805327d61eec04788131df60fbc005839e87430f641cfcf2703663c821c8cd8307223c721cac00309fa141c3a8439384d23bea1c8c24d1e52148c3e28e97111a3c8424f827303550e36795838d07a23c840428f26871b3ca4971853b003e00dc98d876910663c9c61382bd1df6099478d437d8b0e055a1bcc0d312350dc60238101150d0026074852919e221943b6800912590cae0d58a888633474c11b839485e7424434d9092858f0bcc50d92e681bf483c02d80de851b1a6434f9042851300c4910422795ea444c58541bf88c642820cec2890e664ba2084c1090339047675382c11dd1042640f8a07096a282207ac2c11eb503b623f840b0dcd037e02c81be81af101c55b40d3856a1c4a019c3a10921003618c800d06021acc1a386ad001a0de435b85f3053e047418c82d90cc22134175801d10de00cc30080d301ae36fc1cf8b3a81af0ebc8b640d3853e042400e82210b961f8420986ee801b17cc1a3829f01a61f8435b803301ae0884231800d023a)) (q (ReplayFast.packedGroup 6 0x1b1a0c4cbf324ce23340c444778a8e15147cf43df87be003a23ac5292761112e0ce8054887b154c61d415582aa2a22215cb9b05fe2d12011c24b0be9000601182b700010a8665a87f9238d095e32f8408812704940494239904e0c22100c2a120a5071e205843480e701cc062843b018a10ac0928201092101ce0e081c7244e01cc0dd80b904ae0314244843d086a099c11c442b88b602e40e38073024a120c2158dbf061108e651f81c109da1b5c0dd81c70652119c11c80b90402003c0918003087a2cbc55e89828403070433284ed134a199c31f812308ce071c00182eb017228fc11c842b149a080427d8b99088f27e45a48855173910f6092889b0856037452d443384ee0fca214c21513e5106681f8f9100ee39ba20bc4c701f62f6a1e4c3c905cd10563a1909e88272d244fc8b99004a2e7210cc2191079100e20183ea881b1e042a683b319860e9a204c78307250fe628083f8859f0d041674395843a4982071c61901c50a26006838e807f00fc14442dd84221b0a136c3010729088e111826c82170b740854401a2fe19e21a9c32d0eb50536196814c861f0d4c48c42df808e0c3a152c4a505be0122000c01f00020a9401143f98a1e17cc3c243f388621242061c003083e4aec1de80c3070616d41f240c3877a065c22889a9070a030c1f3432b88321b8c8e7419184d61b02017c41f005d005e29c83f30876122c2448387002e0044232800f14be464c139819106550e7e0e8839e87e7003c232827303a22a240178898807b00f488343c7878e278a1e6c0cd19864f8c2b283cd10110f8606682150e0e4f5443a87a10aca0f36899850b04a10f268c3863507e90e9e3ee83a6876b094c48743b387660bec4eb43b395660bc456543a796020bc45b242d5955e0bfc50a428d84ca1bca145c7070efd010e25584a903e649a2015c127232612240939193051618c409482eb0086269414682510aea15dc2338663005609cc53c8820851b090423388bf0f3100ae2338d8300550a2e518858b0b49096e50b82f91509012e00b80130022226a015c04b151a010c023802b002608a43b2876d0ed2435c3dd8737100620cc1458e8320f63b44146826504b63f22146d07520f63b440429069151a09e4821828d0b3206c42d485ab098a130c0598d1d0afa085c249919d079e41941f7914926f90a2e015804b151a08a43b488330eda1cdc3b290d7008e0a2c8398ecd057a40f4132825b1f850a2e093802b00962a3414582d504521da441982bd0d32230415b900704ca3ec216ac04b056e408a145c24b0056012c54682290ed620b402182d50c7e0ab41d3869905d213e414543a78cb2199431f80430096011c00a801120ee3a047678ff5174e418c15e904104ca126c0248fc7075e257c1d3840920dd0b5654682290eca430c18482c505aa41dc7408e39047a3e6a16ac309058a08a43b488330eca430c15e869905d2230427a83b30e8a39bc16a92711f210ece18482c504ca397c11e92711ef50ec61a9859682c700fc01b8eca8083058c02043a186e600a420c80a103c90e7e44c8a88866f18c442942af855e409203ac61900e90c5699585f6850b19cc14283370629009e474802906e60e74013841c872731b48cc439188c6119412485f6808b2624022438da532417a1b6c46505c10da617082b527190d6e21c843b078210721a7c19724390c9e337841a863711a417042c383a24604544429d81aa0a46957816a85034a045cd424f8882224454042438db21b843749289064d0836016851d0bc506760de81c303c905568c98a3b16e22dcc59d8b6b0d2604cc311808d0f4a18043f8936508d504768aa82c281f330348ba40e38e16219a017c02f1349024634c8bac805f2af41f7802f09161b94244848116e227ac8c98b7314762dac59d8acf27121bfc3118351193603342e087a50f421fc442b9133027648d42ee8280805f0024232800f117a055400489df1579003e0078249005d003e138800e80d70a644c2829c809307c418f8326805f002423290e308ae13fc017804912de30dc371806b04e2093a035c46504e22352024c27108ca00bc305804921c613fc88e800908c61844282806b082e038c04893e881c7413415e90928123119430584630012122c244819114b617da035c50501c50126871800908c61194017861101224b84138804923ee182c282843b032201ac11e85f681c709c48fb860b087612240c8821d054e23ec3c4404980922dd434f905301c6417a024c69916e900be3e2846307421eb4871850508ae0124017920f0d0d00be024809121c6146c22b87c508ca118c970800900fe00bc74580f9018f0b04746402f80fe031c017801f1ed23d3c7ab85df06da15143be8bd4805f01fc0178392818f2dd413885ea805f03dc1b6802f00fe031c84082710485031e02980c701021c843b6931a81f3007c7298e4f1caa289472640f59e560b0481c40918f8a1194231809080ff2db454484b716e90026231800908ca01fc3e2809184e2090c00f82bb20c101fe03f827308ca118c044846308ca01fc14881d1069e0b046b98ec881130aec15e801e80ff119422b800908c601fc84d82c11ed501fe232800908c6024407c83b1072204741aa838d033a0fbc03f80f5011212541d983b480ff002459c807f06d10676004879b08024fa41b440f988ca) (ReplayFast.packedGroup 6 0x39e232801707ae29ac07382c1056e002a073c0d3205503762328378817f03747b1409b80e64c5a04cc1fd05fa096a02bc003124100e69748ccb1e0100a6066887f0d7209fc3d040058cbe0e4c00280290cbe073c54a865f005200e43c1920b01ce155c2338057049605140058369035e053a02bc02901ce197c24585571886000c29982eb0136288a002c029090200e412b8463000a107c1f683e5013200a432f8c4300ae0f3c252878303c1015e299865f18da00a4117800300ae095a002c0290006197c636822f04ae14cc05f800500af09ec3868392800b00a43008565000a122c3728b3d12460bfc51e40058052001402b848b0cbe18042b286e514461934491885b168a2104077405781ce155c32f8c6d00ae4a9420481f322e6466202bc0290cbe31b401c85330512482c8cc400581ce155c32f8c43000614cc3008565000a09b4372805701de20fc42b864d05d6026e0a282e280af2d14381892300ae0bfc3118a5480af192442f87ab06ca0b541b140058052039c2a985330cbe4424300856500ae001436286cb0cd619240f8885b0e1a21041fe8a76800b06cc04d86ff0b7e03bc00288470c4a188c3d58af715fa36dc536409b8c562d14381809b000a248c2e282f51569015e014848b00ad026e10a820b1389015e231803904ae197c30085650dca043c1d683e50aca180432f86e5021e119c01480e70aae310c22c8463045e0c84273809b023a1e0c96d8a2310b23f547c4900f200e40248068faf049a015c4a480fe823b197c01484e70aca1804372810f075a119c073845908c6095c08e819b049a27a4255819703e6250a087c10f0c9a248c42e885b0fae210490d80ef1591043e28b82c70dfe2be2077c5bf099900a6073822f0cbe310c231803904ae18042b2802907de10e41f683e5075a02641e784cb07de4aec0778b5b021e2e544f980cf0771043e0878b0f13ea189448a410f8b7e0ee40ec937c81df0fbc95d8b9b13ee467c5cb40298cbe14cc073855308b208bc23380031886092c1268147221200e412b846301de0fb41ad804d089e04fc2ab888922f2043c144893d10a600a40a58aad0a9a06aa0a5c65f0a66039c2a98459045e119c0018c43049609340a391090072095c23180ef07da0d6c026844f027e155c4449179021e0a2414193cd040a24f44348853083e00a46369199259a1a140f886f509ca20343c5814b035629ba0a5c65f049a08bc299800308b2310c233824b028e442401c825708c603bc1f6835b081903be299865f000608bc22c8c4301ce154c233824b049a051c014910904ae159420d843901dd051e0fd8431146a1242077c0ef25762f345e48a03042e062c9be40ef8866106a014c1ed0052029c12680390006095c22c846307d60fb421c83bd045e101c299865f22120d6c07384670aae18042b2824b009a113c49e813f22f222249e6810f040a0a2413b864d124606ac42e8adf1502204424a402983da1164117865f000614cc62186010aca03bc064824d050e0bc42488a350296051c1f9822f0cbe119c00185332212118c12b841b07820134014428783da03bc064824b08b2197c2338c4308c600e412b82f122f20a1c21c83ed01320f3c2d6839287e72dec4f693e516f90a1e32f8257045e118c299910908360fc413bc2570a66197c884822f08360f0420641ed81ce154c22c822f0cbe119c0018533221231b420f92bb111e09dc0f681fb050d03be5ad80ef05e31164117865f08ce000c29991091886118c01c825707ca10e420e81ed03f628d414340ef81ce154c22c822f0cbe119c00182570a660bc41e083f307aa03bc206c2eb01ce154c32f84670aae118c2b2824d009a214c20640ef84ae14cc32f8003045e1164073855308ce0fcc1ea83c11886118c30085650c9a03bc126885b0d9e188c42085d9009a21a45c343f384960fca077c6010aca192442e873f04ae0f04073865f08ce155c23183d5080e093412580ef01ee3aac75d86b90f4503be0018565009a113c09f93cd040a252c07789e687e74424636888f04ee09341f942f181ce08bc32f85571886118c01c825708720fb41258099079e133c26582f1160d132e13692d4877316fc89691ca8663392c1558e6484af095c19880bf81ce197c05f88ce8663197c07388cf01ce143432f8c430a1208bc231853308ce116419883b90876122c0aac48102a90ee647a888f23f60ee2198c435157a360c26542d585aa0cc459b82ff1459133e80d9027112a3e32266c6ff0bb1132e7a082bb207503de2318896816303dc05844c9a7d21e5a19fc347241507e63a687f110ae014e19f91d500a607e21fec6c50d9a17620fcc6fd06a2193c91a808d0c46147c9a285450c06208c38c87bb0ec60ff440985c303f113165ba8a3b1676210c5b940dd8582425206dc0dd01b619d2118d06d1f3208c473f44c395821c5c56b44c1818605aa0dbc4c10c3206dc30c800309860d2c44f44c38d0219fc31444c18c32446a25fc32300e112f62128a3889773d2c7b189c11ca112c6250866f111d0a0614089f6807300e4252c65f072500e62db8038892f074c43791d310f5106e20d83d508390f8638182fb24650cfe1088977193508260668209196a0cfc3d483e10e7e492a13fd133092e09fa122c48b147503c6078873d0489098e287829504c51256272881b0e02)))) (q (q (q (ReplayFast.packedGroup 6 0x7860da89a7000602340da81b714fe4aec06d8b45083e27d45ca870927aa1e843c88b9b148615245c386890ae6014c5c7800307da0fa41c1846508c6115c1df81d10ab614641a485ff26b62caa0dac08d172a2d140298b8f173a12cc26f4181811a2e545a2870900a606020cdc08d172a2d143848053014e03140c0ca93176606046888b9b165618642db814e830302345a28053171e2a4c5d9818107c102362448b9b011a2a4c5a2848b148612041918b86811b12245cd8b450916290c9bf81cf173a25a40cd821103f2326a029cb71036a02340298b9c811b02340da85b703c102360da8481170e0cb41008b9d0292122c2448a4302662d145cd937f26ee023416e88810c021e94088932708d508060da8053891608045a28053148508064fa81b509022e1c0e7848b09122e74100832d17361bdc521820f12d22d149bf93d503f31e943d581f88403031465841b5968a08040da833d173906d6100832d13ea2e540da8683100e2e6c2118a43126a0cec549420193ea2e549d481b581862f82029c2110dfa1a3c29083630f5220445498053086e2e52029c68f04221bf429083630f4a215c3f8874d0f5625a42408b8709122e6c2158052833712045c3419794d6094209ac4630d8104764df8427152503a6074901114d641740cb81350239065e7638d83207e0f7c01840e981d2062e15a82e0826b00c409a820b20b904d601883df20ae00c407482e11d8e17940e88a8907a20214824413189460b4a074c13501d204c209ac27520ba4d9c232903e806300c41c88134806300c482e80e9816204d2018ce79209e167429480e9026a062c2948e79006208a43b48833026a41243b88463071903a6763813101d24a54059418b87b2003a09acd83207d04c6763905d08ca0476297903e811f152c0fe4045823a0802019d285273a04c461b86d70dc209dc98680330006011485d81d108fe1194233849107da29ac4848668808b04c413b9285273a04d41e280c3006630dc36b86e104c621149868aa700060e0c1c2846308ca21a4606849100061464484818b03361a42019d285273a04d41e2813104c61f7c9868277108a30dc36b80c300660e140228383032e119412886d12696146423186e10336062c047419b882e0c22019d34b07da29ac2da8019032e09ec233889b0d2200ca098c27708ae0fb4131845b2576064c0e5820503a20cb42ce813114fe16fc0da93b5168504d64b7845707cd023e098827704c64e740c9849123d60f2c6258b03033612ac370820503d60eb423f8389165e214409a8b97173227cc5a193831226033c3d486cf011d04d609a827f13ee26cc4f192bb1b8509fe99d87d507f5066e226819b18961b840c9800311e20edc003847e84f723441f6413184c609dc5bd813103a20cb459e92bb275104c6131827716f64e7451e819302220484094846508b625c44b283ed0b5a30dc5358b810dc20b9437d8b0702620bbc95d850284ef47441b786d708b630da131c3bd12de0cac1f3845f0ce906ce0d98b9884bf0a845c84219907a086421440f9824a03e212dc509046e28aa12bca6b04da271a118c481171508be87987850921082e1ee801683e307c4139836883fb0da40f8c2b103db0aec00541db94d617b20ecc52d08e902c623180b083672d0c4f98b97272e2e120d7cd83005106ae2ca86130e21065e2aa94111491062e18185b88297052c235416385ae1f620a7c3470ca5052e2419348814b10840524147948e283451788a51481051651d8117151104fe09285b2823b13ec179410f83b612b2043c465005100ee131825f053d00a601d8fc104ce3b2c132903b023a41b40148087112500a601d8fc104ce09940a390670bd20c2c0a2811d20da043c8378ecb12a21da441985a90ba217340148087207500a6087906f00763f041338ecb12a21dac3ce87652186099481d811d06860ac480d8029027e08f4118414580763f04132810f028a41ba0a3c10f20de00ec7e082671d960214835413f8562092480d411d800a41c4125811c821f00ec1348fc0807700ec837810f04e640ea087c03b20de29ac0a54087836241aa01dc03b2076052c043810e807700ec29482711d96058c6ea4087828e3b2c09f808702970ac480d4087810e051c76582712076052c838800520da2f543b290c3047a3e6471c82c50eee0aa47f8414b828e3b2c13882bd2075051e018803b0a5237520a2c1472075021e0438e7f1e8200ec0a2906d17aa1d9486b8caf1d9604fc7a0814520da021c73f8bd50ed220cc46081478d3e41aa0a2c005028d021e1248f41056a406a01dc03b20e204740a280871d960c2c0a5810501360c0492e414b9e8200ec0a3c2c120e100ee0a2830b0a52001421f85f320da3d0401d81472036213414d8f99058a08a43b290c31c72043a0a3c145061610fc15a8f40828b021c7658ff1061a04fe138903a810f0c2c4a8876d0ed21cdc419813f010e00dc96588c0827f029c1da411d856e406a087c2491cfd03fe44287d5229d03be3a98b9681cf031404940af84ea3aec1348fb104e6401c07382bd015e4094002902081cf1db439b80371a46407a058ca6b08ca03bc1608465002e039c07f8465003e115c53580b1056a40ba058c465003e29ac05882b5206502c623280b1003d03fe1f18a6b01fe034c75f40ff94d60b04077c0d30015) (ReplayFast.packedGroup 6 0x5c535827300f5030e00c807114d60304231848b10a221b2060c0710619006600c8071061a006453584890632030407e805f032e24ac1398275018642dc3228326818729ac00c848904e60c6406083d30bf242c43c7848308de12a40b540c1891a122418c85b104e616d412082110cc6082c134801900e229ac2ce8213121a17dc85883d3092e0ae42fd878f095216ec06086b51422230c1fb40c18b5e261a00cc0fd14d60014001865d0caa0d843198a6b05ee1234231848900be0bfc00c884f035501c603880c1015a014c0b3833d0632017c0588a6b04e6240c0b082f905fe054c17180188183122403888b108ce122c061827302b101c603880c10916030e37288e700a6030c5a48a2f10ee1be42408489167e21445a387492641030e029859d0e0e030c41e8a97148e12041918b8a8187030c2448a44818712042448b89044a2a52060c8e700a6167405684130e0e08641408483091a054c17c80c1084e2a442888b84818326fc0ee89f280e301c418c80ad018227e44f9833d22f612cc06189f08183014c03880ad0e0e0d4402f8319016229ac2ce8427042a2e6441e833d0502030c9ea80c109062e343d287a902a62e1433886a70e9a1fc417c8181026605ec36491d503ce044408c81130c1a061c24c814b08e60d9c157407180a6107c07e8a6b0b3a1c3c245821d066a21440388b49168e278c3a48a2f090204fc6ab9033167e13b459d8259026626f4928885d10be03945a087f31342080a038c48b00e227e44fb8843136501c62458851066a068446f84c50f421fd43c8817912e62e7c5238481171601c456d4179842a0874245833d107a29145c884810ce22e24364817b265a498c5964167a32a2e62060ca6b024a086c0bc80c1038903f60b392bb0916059c11b928703e216744be80fd108620f410a89b2846f134c0b341f182ce16dc55e416784e609d40b381f1046e10e421a83d307ba16dc4b38dbd274908de0f8816714d608dc02f890d073e16dc24493a4846f07c4263805314d616740e88899137e0bfc1158a7b0516298a0f8c1f114d6119c48641f188ca10e46de848b10a206ae5358d83015d059e0ed8a6b08ce07c209bc32103c901f6535805f1876094203dc5511205006611b801880bf09cc02f807b17e60c6453582690b6216d4119807d26561dd45f1806b216101f653585f700bf01ec5f9831b01620c64139805f24ce056422c807d14ae4abc535816b05e101f653581fc80bf0c6c03e865504ea09cc03d8d9317e602c4535805900be2f8c5af86130a6e0c641728467257610e462a8353130501f6139831b063204dc03e8159029904de058807b0922364c18c932b08b61dd402c805f03aa450437086e9189619bc1938c5480fb09cc09b407b891a01f40b3816f00f606ac12a82730c1506ae18d833b029b14dc134831914d649cc1c7814d04e606ac228816b11390cee535816f01c10cae213927727c50c6e2db8319887609cc13a89a514d62434233839e815b02b44f1425794d6095c18c84908037006c0108222861b29ac139890c85ff001412842fd918e0d3a0b0c161078d0bd6746907525623e8a179c74b0e9a1fdc40684e116c6254c54042f185e20aec15a900e85e3360c7a14245929e482c0e78a8903920b8408b824484fb08544e1419b903209f2001c0030335036e00180da84af000c12b422f800608ba087c003021d00ee001803a85df000c35f42e5800612c2171c00307f101d60018074804f000c01342dd80060e8216ac0030a8109f6001827c85a7000c4a04235800608d212ac00304a908ce00182328283000c0a042c7800618da161c00308a50af60018a34856f000c20042a18006226a144c00305c502a600180a8850f000c1b9427f8006212a060c003018105fe001817e84f7000c40b427780061fb2135c00312b9098e00183b68033000c00c421180062422107c0030785082e001862c8403000c25041f9800623c20f1c0030a3107861c289e882030b04812409b8202026a0dac4d509a1066e2e385c9115906368e984af0921058602980ad084e0bb4586403582c2066c7378035041639ea01ac19b1cde06d471b818d01d2058428e8e7703c20f447388581006a078c73e86990b5620bc22f90dd17fe39d20f1c19b1cde11a401ac1b505c200d48c08161033639bc0f083d11ce2160471b8e7725d21ccc39c90dd10722ffc4308e7508ba39f20f0c1b5033639bc23282c2833706d40c680e903361db43db8cef1c6d06d60b083df1cde09d49b38e7a831b001473e82b7036905860b081b502c20adc0c641b5849639a20b0c16104ce03a47398161036a09a473d85d31c6e00dc73b846309ba39f20b0c161036b360c737416182c202c473d41619cba39cc2c181b501d2148c2e985a710721dbc0b0831a836b39f4160836c8337148c5ea8cf11c6d06360028e7c8303078c072874e827f085c1078b43091628ba071d1212419029e0718ad480a706d40298b71011b0d2c47f818c80a72dc40468b95168a1c244fa8053171e2a4c5d981b5027e16dc0c080a706764f548d587a9083e1e7c1f683e903c20e4209fcb71036a066c0da89f5011a2e545a2870900a62e3c09f8a93176616dc19d93d523561ea420f89db0f3e0fa40f0c347075a2804595413f836a2d140468b9503c20cb40e8813f0e2e107c13586110d2d)) (q (ReplayFast.packedGroup 6 0x12346368a2b23b21b64370843d00460d1c35d4023829a49fc2468c6d1456008c002848b024a239c07c816f02a206cc07684b922f61d2417a4157879249720a6c16f02e209440028171022f360c1874057a75e037408b80571092408208bc11701b9052e1f581b504f1052626089a4828b0e7416e40ef81de294a028c0d300a102160428c391e0101be0379352810f021c3c340ef80be04ec1f6402d80be03ba00dc1df0306061400d802d0655050674681ad1c7d03b60768a36827f0acc0c8413b8876100c21c40f581a603d209bc05f08720fa209ac21d04d504ae21c83bd0875048e4d283bd2575020e2088082823f109c92d411d9e1235147ad40cb85f62152037c0cf0b7e1c1c10a83510f521e843d3873f0fae210425e83ff0bae01bc2a285a10b3e49142b7866d104604ec3dd8627072d02ae2cf81190e0a1d843af87310f9a02ac93c84e30196437a055d14f101e1cf440487d1042e02ac86885e71b4e12f208cc5670b7a4d7208ac4b922f504360c9822c820f08fc248824923a502962e082150e0e0d8c55188750f4214740f782c880af045c1c089c1202d00c624581cf0062015c08686192326119c0a2800a8063043430a861d0062015c21a82010e1a18642458309046a29ac19f81cf03921804052800d023e38543108106814b015c535824480af043430e86150c3218042458031083e1c340e7868f029210bc2db8cb7000a015c1248309047a0294529819b04e2099465e82eb0dca014c9ec81150dda468c43b8b3f168e4edc5174115822a360c72f41159b063f1403b8f7a80af043465b85b702921864245870d039e24ec428811500ad045e3dc87b30ede20cc08b837f17aa40d208bcbd51f65015e002868f04a2240c356827103fe0fc402b857b1b062a74811411580da044e6c1803c814b120461280a4820f1b945448a3b23262cec1ae8cd10f4a041c5d5410d821a122c0e7848903290436018870d029210bc08680210b6e4f0c138849c821b052408685b702250436018842f0292122c38681cf0b6e4c5c323849c806300c40868149234d00c608685b7021a05243608005022a014c6c18030822b482c0e7893a82271c34253856b08d60c144ac410d839e2a2491c8205043e28ec59d84890902464c08687a5020e2daa086cc9b21de2ef2083c1330e9a045c5bc40fd83f6058a018c029150600c202ec05d1e8900de6c1803681cb1014602400f88c61194007801f01ca0f7c15d827120a5003e23283df01ca09d41ac800f01ca0f7c1ec8a0f0d3203f42c082e9039a09243c340fd85823d4a072c27108c6041c2328275001e03f41ec80c504ce0e4423180e5006a03a486d894d02ad03f6231800f07b20f7c95d8271020e03f4124855f0629041e23284f681fb003c13880c504ea04d4260826711ce0f6413a803501d23eec823837d20b103e607b8b9901f2122c52340f9969203dc5cc848900a62b6c4fc80f7173225cc5cf84bf046103de4fc8053088e0bac07b806d079a2b6a07bc05313f20cac0668ada81df0fb41f583bd087103b608e8a9081d7466c1f540c7818e394a06fc22106e9035e1af8136816701cc23880d6815f360c8104083813a24a201ec037049a037201bc0b101ba313c06f80af204600dc0d0803d1d76020c00581ad203d020e05880dd189e037c0579023006e068401e8ebb203e06c480382651f62160c6788a9d0eca1a6425b90d70fce40948b0830b08c210fc80e8d0f1fad00f61338271007a3ec480383d52032407c15d869f001603ac2c9848702fa40747eb830b0926041c08685fd047e474c22a40378162037406f80371d7609c480382671f6202bc627902105523f5c11f8f8b0a8e020c1ea812303d9020e8039023203e1a7c80c836b0576121c8b8800b0616176c21f8a4a806f02c480f80ed04ca401c05880df015e408c34f8037083e313c8108cf101661db43b587690e6e1e7441980b5091e020c2e891b306860aec49982a90616002c21f8fd681db00dc057902327a63ec206fc0b1204200a402985d3015e408a058c0dd016203b406f8463049a40dc81685d300a5037e23280de81631194058846301e903b6232812a81bb03dc6c180dd1cd5039649d8a9b11cd03865ba89eb16e604545b6402d805a01bc96940d983c60a5414440d78c8e050206ac2e9118215fa061c2f90d29030604e80d68177049416f40a58fbe0b6a04fc267051901f60fd80ec80f7222c174407188420d6a013c0bb004d017e18d80168037109c06c8dc080332244220827d049d005e00c80fd14d6005c18c805f04ea09a413985b10b6a006c05d82d3092208cc0e882a104c60e6a00dc017003205340608017063216d42d8827304d209d400c871100be03f453583d307ba01c403e814d04a2006c00889e900f6385c9b08127104d01ee535807a80fb005c18c85b50b6209cc00c871114d600149b9807a8037006c00b831907ba06aa038c0f903a242ec119839b013d006e00b831907ba0f4c2da85b104d209d400c807114d6030c284807d04560384188822f014a006c0c7801704e60064038814d01aa104c4bd860901dd03862ce83b3074e1e044b5854c8187005c18c85b50b6209cc00c871101fa29ac30f820100f7095c4fe4017802e006407e80c3085e21cc45884e914d6122c0ed827501c200ac139896d13fd005e07e80c3085e) (ReplayFast.packedGroup 6 0x5e029801709b2109c35884c2802f005c10b812500a6109c015802327c620543d5803700860ecc64d4043806e1c9c5594037824a086c0a18563279d00ae02982eb10aa2b02011c0c9086201b41954017802e299c5328427034e298200bc05323de2cec8f78acb084e23f425c8119229e20243c8880b1076008c55c821706822ac430486a901c6005c2d0866d015603fc8dd8ac4804712e437d8673067206e4438888719721a9430385e0802f2b2408f8ac68027001c2fb401188ca001412583770022014404340118496001423285f704ca049c07a824d06f2034c007800b058214a47da895f1d7d001e0088465002e017c003813b0876031421c840b008e037c00b805f08ce001c008843b08ca04ec13886c1017a031421c840b02e205940b690b10f1e0dc41478156800f005c02f8465000e008c02a817108ce004c8d386c1121a05243c74013800e008c02a801100c619f4233817100d2019c00b84650176269400983b1063a055a011c01708ca008c8d389a5035d008e003801700be119400884670026011c01180bd07ca02544ff82210106026a011c0bb1249004e02f83ed134a017c3608022800f005c02f846500221a5c4d280070026269402f8467027e008e02280f880270cb4009400784e2011c0dd81c100e602e400385712155005e018801708ca004401184e709d200ac2408037018a173c075813109b500de240845b004600ac09284e909ce00c40088111038e110c4b7803700ce0a9c51d8b3b11da01e40bd8b6a806f048415082d503322092015c03100221224088848b090201541d2842f14762a241038053066a1e545b9871516d5008e018801708ca0444011802b07da122c59d8a3b115e01e40bd897e8057011c13880110912119c245848100aa27fc8e483a906121574059402388ca00c400b8697043a13b437a81250912044459d8a3b23262204099897e802300ac2328467022e0bac01180370dca0044196811100862cec51d85150f4a1d340ad813312fe265a021c111002209cc011818908ce119401582eb0496010c0088271004600dc13985cf075a11948d3841f08ce092c29e823d05d600ac372832d0222014c0258303056e120c1a68dbd091204f40a380f90d160a3c0ad86410df20bca025c111002209c4132802304e60624125802b006e119c232804b0612209c018834d0d160102021c04312b5010607c87490c12097a015c023006e116c232846700220624139826504e20444082847100ae0c840158041093601ac2e7807126de36f421c8309006222dc1a64071804610bc20280fb047101ae21d8a890062122446280e0805700441398023006e1194233806b0a7a015c238810500aa062413882eb005609442e7885100ea36f41a683bf044501ae011803708e211942338011031209cc13282710482092c02088510056213c03a85770aea195c33185cf069a164406c4041997a2a3443e80411b06304c56f8c272045015e011803708e200440c4827108ca32f41398467151a1b941968111234e00ac59d8a3b151214543d287a90e9a1d540ae815b1be604bc1148d830eda00a4397837a806f008c008818904e60994138811103420d2c1a280370496119c232845b0242012c92e83031b7e0b5c0ce80db0fa61c4427391a701f227ac59d8b6b272e2dca025ccbd12b60bac0218d8300760ab47d58cab1d69010e5468d83021e41e201bc46708ca00da01dc1d9045100de00883450342008c0c4827304ca09c45468cbd006e21f408b83f50bb62b7c0208d830076408c75d8609062501066c18fb08077360c4549022806f008c42880230022012c01b8241068a070c139826504e215dc33183bb24ba1bc419b82c30782236459d40378022070c0de802303120944030804b0242220c19688511256122403891a70027075c59d40118046024423390b1002201b41268041047e1dd4995812703aa09e4021818d109e00da008c09108ce42c408280230026005c0088241007601ac1338057013e28a412e82a0813f041400b824100d6099c85d804300460632035c27900d6090c48f4043843a099c04f850f12d900ee011809108ce004c00b90b1020a4c5c22d878f04f2094c02180a3091200ea021d2af02be17a402140a394221ad408483f705f249ec42a879315d5004e018805f0d81004604884672162094412d8465020a008c00b853d002627fc98b801104f1004e0488467002e008c009803b81f221443c940138122119c2fc863f0046116c244878f186e014c07c88e50f260cf417c82ed006a26cc50f8153014900460088013007608ea048c467029a06442328249049629ac29e814d00e609e411e80230222116c090812900ae42ec441825d014609842e782bd11da01e459d8a3b12f625d436f817b01210536535846708ca1b0447380f912ea1b7c34c899281db014c07c80ed02d61c1c92782cd1481049e02f8031002d043e1ed8d8320c902a635e86991dca3b545d38e3c80af24fc02a402388ca008c1208171024a116c233848b091a121402f80570f1e1b0414e80f9036612e40764057824a05c40b7846709161234242845b02a20cb4138826501da015c07c81b3097210548bd874880af017c29e8127024a0544347917f0ad6015c36e8be304da0254087807107da02a42644057997a015a011c14d24fe00140b8816502ae))) (q (q (ReplayFast.packedGroup 6 0x20c2ac88b709d6229a00ec01d1dce428c61c8fd0803b007c0018037008630e41928e391f01005e0098a6b001a00440018465214e00ec3b687370eca43748618265047a076422b801706120b1416c82d70c760024010849103c202340d083450e22009c00e8297006604dc1f78045058200e44d58ea5008f38e474940458006429c3bd8043093e332c7e54043800626ac71c8eac806f000c01b403380120e0c2c885591672078c163803322a9009e02487d3081e009a01ec8b91f4100a6148834c8043004c110801706120b5c16c82c514d60034008800308ca429c01d876910661d9486e90c304ca08f4004849103c20e0c010868f068e15ac01482c1007a1f8494e808308161f0201ec00d00120a7c284817f007a0bf409b819f07de020408e88c121be3c0201ec1f5058a004459c80a1028a09dc95d804f017e2a7c77a4029801a002422b80110006429c01d87650fce00f404187e103ca1fec2ed8028807b000c853803b0eca4374861813707de1dec03d803786aa38e47d2402988da028459c827f0926048c222908c80430b5c388834d063a0c7c14983af02fd005e0068213002629ac008800308ca429c01d876b105a1db439b8265065a076431f80fb0606199424186e30ad6057c01481a1068a0a6414d8859004200742ed83ef1176005c160860f015200e466580e51e0e3bfc7848d3b1e05005e14c800d053600840af801314d615ac008800308ca429c01d876521ba08f4175828300a6005c072803711ca238c87787a50f4219443c88226806f00440019093037e031c35e909f041a3e8a014c265065a29ac175834d061600a4015c2c102d600b2014c01f01da21da011c0d50239005e3bd84770115004e009800d04e6001c00880f501a60144005878705823afc0819036801b005c0068007049608f40018d8300460aec7788f4500ee392a011c0030831005e003800d0056002c15d8902801b001c1388017007a003433085f3235a0cb40118d83005210ec24588bd02a900a607c805300522cec0eb848b098a28ec5b985d301a1008e330827307da0fac011817509d24b6c07784908047003422c86611b1e17cc8d680fd0396035c4508407013a0f3a00bcd8304e200f400182ff04e600140298045006e00a402685f3235a003400b843b086a22f427384e9069a018418f810b05960a4c1434017807a09cc2f991ad000a014c02280370052000c17f8043045600fc9d782290eca435c00680f904ca005c04b83eb075a4ef401188bd085e2a2c4f682091679008e0068439222e04ac2038405054a1f840118093069a05ac1858ecd195e3f0a011c00d222e17cc1108345259a008c43140458e5202ba021c4792392158423e847b00fa0794274813a807b09c46c1803d0086092c02e8077047a3e741608ef08087000c72582c11d0500f60698127001603d416081010a5e3afa01bc5d3012d006e16081a88007000c0b78249003601b401b80b0805b3a8c7b78c391e09006e003800300da05dc0168003047e00f4245801a807b000c0bb806d0226000c0bb8127007a122c0b983eb07da0eac21c840705de1f8493286dc807b1234001c06d0492000c058914700b601641c8844b006f118c0694003800e0924001803700da464c08940378006122400dc9a5087606ba001c23f17e6092400d81e903d6000c01b826704e2023c2fb81fd06522d7c37082e6806f07ac093806d1b060fb401e84e9031a288a001c01b03d608fc5f98249095e000c13885f716be07f200dc24900da006c016c2711b0600f4015c2b10315006e00d8127047e2fcc124800300da360c1f583ed007a030415882a3056a288c06981e51e220b840fb8a568007093411f82490005009639588ca803708fc124824d024e07ec02d81a3003617dc0fe84590fb2000c083814b07d9006e126805b034607cc096823f1b260924012801700da07e46c186e5234e00f420f82b5136e026474d8f43034a006a012c05b0346000e012812700da36f42448d83000604ec1f5803d0c5e0efc10780d2804b049c1f640238caa0e2c2c8868c80370d5c06680f0802f2b044e58023159e00ac0188017004a0be402982bf0f521f5c56d801b11a633ac44285a1093d00ae011803114d20cbc19e8abb0e462b8a00bc023002e009417c8053057e1ea43aa80310056274c4838af1059e2b8457487f515ca1094037402b804a0c8c2408ad2804b287c2458023802e2b6402982fb15ae21544e540178046136402f80531396005c53191ef01ee18640a7893b199212d40534017804613640db80f9002e0d1401284b315aa4abc56780c503a2117c01640258046123450f80531396109c061402389122b5a00dcad114c610bc3878ad909024e9a00bcabb002e2b341978017159a27540128aee802f005c0298abb0036008c7f78a60803727244dd81151371005e4e58053002e2aec0118b3b271e2aec01188fd27c620243c881a100560c0c1838ab3143a006c142402b818a2aec01188fd27c620243c88217034219cc0738a1d00360a14955831715660a0c129863117c6091c60f80cf03e607ac13d8ac5078207e2011c4270665005e011801715e1008e4e58017159a032c5774017802e274c4e889c9004626cc19e884301a2174c6e14023802e27344e989c90c120bec90389cf021a4bd44dc4017802e2bb4565833d0049) (ReplayFast.packedGroup 4 0x9e056842d0f4a1e843c588570f22089c63482d124aa04e42248f4d016e151c1cc40218006429c00f8415023605040d6863c803b0d34185802b0022000c0148414801305a49b6817503ca29ac0048083090a20ac1f44017802e00c40098a6b001a00440018465214e00ec3b687370eca430c132823d09120c241628021003a068433a8345072a22f452d829f026a143c1c290b9005a0b0401380391d49009e1608003214e00e4013402d805e004400190a700761db439b876521ba430c0ec803d086a0fbc022401d80260b14006845714d600440018465214e00ec3b290c304ca08f41a6830b05264abc14a801d058200b403f8011058200dc00181e1006500de7528f0718723dca019c2c1005a004400190a700761d9c38c876d0e6e1cbc3b290c30f7607640138033010a0d5471c8ef680670eb41e880331106013c54f8ef51c82338477940338102010405a40278006011c4d54021858a0034240848909b229ac008800308ca429c01d876d0fc61cdc3b290c3001207841c18021034204d445e804f09ae0e8c1f7842f004e0b0401988ef1d4a34747b14033953e3bd41378ef6804f000c853803b0eda1cdc3b290c3004e23bc7738d1d2129009e00190a700862a7c6658f8080430b640188a6b069a0c7418f80210f82267c19080648043)) (q (ReplayFast.packedGroup 3 0x32a4788401187023f5a007c007001d002e15182ab0015003e004800d08c60002006c24b001a08f4003800f1b0600240018330801f00246c1899100ee21e2006c463049608f400380090036000c8768bc7003e0ab403b8eea80130034007800908c60032004c009002608f400680110006119404482e1006a03a416080771f2d002600b848b0026005c1808307001a004c004816926da05d40f281d302a229ac008800308ca429c01d876910661dac416876d0e5e1d1c3b287e721ba1eec132832d03b20bac14191c102be006400e868f068e0a6414d801501e64a742ed850107de0e1c01082c10c1e009c25d83d10045) (q (ReplayFast.packedGroup 1 0xc0038009000200140124003800e00340058003001e00fc98d876d0f6e0042005c00b0012000c06e82b51c8900460058003007e148c0048011056a) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29759 : (runProg 6 (evenMask 217) (s29759,get4 s29759 0) p29759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h82 h84 h86 h88 h100 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R Z7629 u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z4874 u38 38) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2003,Z5987,Z2003,Z2003⟩,⟨Z2965,(R Z6659 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z194,Z3943,(R Z7793 u110 110),Z194⟩,⟨(R Z1154 u24 24),(R Z5144 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6135,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3152 127),Z6846,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4332 u36 36) u87 87) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1428 84),(R (R Z5605 u96 96) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2527 113),Z6404,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z7074,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4618 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5767 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,Z7306,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,Z7649,(R u65 Z28 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4964 u87 87),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2038,Z6018,Z2038,Z2038⟩,⟨Z3018,(R Z6700 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),(R Z4026 u72 72),(R Z7851 u110 110),(R u65 Z238 65)⟩,⟨Z1287,(R Z5163 u38 38),Z1287,Z1287⟩,⟨Z2315,Z6165,Z2315,Z2315⟩,⟨Z3198,Z6895,Z3198,Z3198⟩⟩,⟨⟨(R u106 Z492 106),Z4462,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1492,(R (R Z5654 u38 38) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z6442,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7110,Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z4712 u120 120),Z671,Z671⟩,⟨Z1811,(R Z5791 u38 38),Z1811,Z1811⟩,⟨Z2764,Z6562,Z2764,Z2764⟩,⟨Z3614,Z7382,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7695,(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5017 u36 36) u100 100),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2096,Z6059,Z2096,Z2096⟩,⟨Z3073,Z6732,Z3073,Z3073⟩⟩,⟨⟨Z291,(R (R Z4084 u36 36) u100 100),Z291,Z291⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R (R Z5454 u36 36) u87 87) u96 96) u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R Z2372 u38 38),Z6272,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3228 u110 110),Z6982,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4518 u38 38) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1519 26),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2595 49),Z6467,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,Z7130,Z3399,Z3399⟩⟩,⟨⟨Z708,(R Z4763 u72 72),Z708,Z708⟩,⟨Z1901,(R Z5816 u38 38),Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z6595,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,Z7446,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,Z7732,(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R (R Z5091 u87 87) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2172 106),Z6099,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u108 Z3113 108),Z6792,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z354,Z4142,Z354,Z354⟩,⟨Z1388,(R (R Z5479 u38 38) u87 87),Z1388,Z1388⟩,⟨(R Z2477 u44 44),Z6322,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7031 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4572 u36 36) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1629,(R Z5748 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6495,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z7154 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R Z4845 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1966,Z5922,Z1966,Z1966⟩,⟨(R u49 Z2921 49),Z6627,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3692,Z7577,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,Z7634,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4900 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2009,Z5992,Z2009,Z2009⟩,⟨(R u26 Z2978 26),Z6667,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z201 1),Z3967,Z7816,(R u1 Z201 1)⟩,⟨(R u26 Z1239 26),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6142,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3164 127),Z6868,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4364 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5611 u36 36) u100 100),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z7080,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R (R Z5777 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2724,Z6542,Z2724,Z2724⟩,⟨Z3572,Z7332,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7659,(R u65 Z34 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4988 u120 120),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6023,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3031 63),Z6706,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z249,(R (R Z4038 u72 72) u120 120),Z249,Z249⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5184 u120 120),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R Z2342 u110 110),Z6236,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3203,Z6900,Z3203,Z3203⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4474 u36 36) u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1497,(R (R Z5668 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6447,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3351,Z7115,Z3351,Z3351⟩⟩,⟨⟨Z686,(R Z4722 u120 120),Z686,Z686⟩,⟨(R Z1815 u100 100),(R Z5803 u38 38),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6567,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3618,Z7412,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,Z7709,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5023 u38 38),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2107 u42 42),Z6067,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3092 u44 44),Z6737,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,Z4102,Z300,Z300⟩,⟨Z1349,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6288,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6991,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4534 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R (R (R Z5716 u36 36) u96 96) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2606 49),Z6472,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3420,Z7136,Z3420,Z3420⟩⟩,⟨⟨Z718,(R (R (R Z4802 u72 72) u87 87) u96 96),Z718,Z718⟩,⟨Z1919,Z5833,Z1919,Z1919⟩,⟨(R u127 Z2849 127),Z6600,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,Z7452,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,Z7747,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5101 u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2182 106),Z6108,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3119,Z6818,Z3119,Z3119⟩⟩,⟨⟨Z366,(R Z4154 u38 38),Z366,Z366⟩,⟨Z1393,(R Z5501 u87 87),Z1393,Z1393⟩,⟨(R u108 Z2498 108),(R Z6335 u110 110),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3257 127),Z7036,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z4579 u36 36) u100 100) u120 120),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5753 u36 36) u38 38) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3491,(R Z7159 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4857 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1974 u110 110),Z5958,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u49 Z2930 49),(R Z6638 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,(R Z7584 u110 110),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z7640,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z4916,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨Z2992,Z6672,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z213 1),(R Z3980 u72 72),(R Z7828 u110 110),(R u1 Z213 1)⟩,⟨Z1248,(R (R Z5153 u36 36) u100 100),Z1248,Z1248⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6148,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3183,Z6883,Z3183,Z3183⟩⟩,⟨⟨Z459,(R (R Z4430 u36 36) u100 100),Z459,Z459⟩,⟨Z1465,(R (R Z5615 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z6422,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7097,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z647 79),Z4690,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),(R (R Z5781 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6547,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7343,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3811,(R Z7683 u110 110),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5003 u38 38) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6028,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u127 Z3051 127),Z6711,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4064 u87 87),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5191 u120 120),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨Z3214,Z6959,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z518 15),Z4494,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z5676 u38 38),Z1503,Z1503⟩,⟨(R u113 Z2568 113),Z6454,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,Z7119,Z3359,Z3359⟩⟩,⟨⟨Z691,(R (R Z4740 u72 72) u96 96),Z691,Z691⟩,⟨Z1886,(R (R Z5808 u38 38) u120 120),Z1886,Z1886⟩,⟨(R u86 Z2789 86),Z6575,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3633,Z7424,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,Z7716,(R u1 Z91 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5032,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2115 106),Z6080,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3097 u44 44),Z6741,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4110 u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1363,(R (R (R Z5465 u36 36) u87 87) u100 100),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6298,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z7000,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z565,(R Z4548 u96 96),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5721 u38 38) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6484,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3445,Z7144,Z3445,Z3445⟩⟩,⟨⟨(R Z722 u110 110),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1951,(R Z5860 u120 120),Z1951,Z1951⟩,⟨Z2870,(R Z6615 u110 110),Z2870,Z2870⟩,⟨Z3680,Z7487,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z152,Z3885,Z7753,Z152⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5127 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2204,Z6122,Z2204,Z2204⟩,⟨(R u63 Z3127 63),Z6831,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4174,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1398 26),(R Z5508 u87 87),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2510 49),Z6340,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4586 u36 36) u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6519 u110 110),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3498,(R Z7169 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4863 u36 36) u72 72) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1978,Z5968,Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6643,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3719,Z7590,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,Z7644,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),Z4920,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2027,Z6008,Z2027,Z2027⟩,⟨(R u106 Z3003 106),(R Z6695 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4010 u36 36) u72 72) u100 100),(R Z7839 u110 110),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z5157 u38 38),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2302,Z6160,Z2302,Z2302⟩,⟨Z3194,Z6890,Z3194,Z3194⟩⟩,⟨⟨(R u26 Z473 26),Z4450,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1473,(R Z5640 u120 120),Z1473,Z1473⟩,⟨(R u113 Z2540 113),(R Z6435 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7106,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),Z4702,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,(R (R Z5785 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z6556 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7355,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,Z7687,(R u1 Z42 1)⟩,⟨Z963,(R Z5010 u96 96),Z963,Z963⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6043,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3062 127),Z6721,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4076,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1304 26),(R (R Z5443 u87 87) u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2364,Z6264,Z2364,Z2364⟩,⟨(R Z3224 u110 110),Z6971,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z529 15),Z4506,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1510,(R Z5706 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2573 113),Z6459,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R Z7124 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z695,(R (R Z4753 u72 72) u87 87),Z695,Z695⟩,⟨(R Z1896 u38 38),(R Z5812 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2800 u120 120),(R Z6588 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3641,Z7437,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7728 u110 110),(R u65 Z115 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5050,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6091,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3107 108),Z6747,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4118,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R (R Z5471 u36 36) u87 87) u100 100),Z1371,Z1371⟩,⟨Z2454,Z6311,Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z7015,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z586,(R (R Z4560 u36 36) u100 100),Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5743 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6490,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7149,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4828 u36 36) u72 72) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1957,(R Z5870 u120 120),Z1957,Z1957⟩,⟨(R Z2884 u24 24),Z6620,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3688,Z7571,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3923,Z7767,(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5137,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u108 Z2217 108),Z6128,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3138 63),Z6836,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4186,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1406 26),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2518 49),Z6346,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z7067,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z612,(R Z4600 u38 38),Z612,Z612⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5763 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6531,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3517,Z7296,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4867 u36 36) u72 72) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,Z5980,Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z6648,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,Z7604,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3747,Z7631,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R Z4881 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2004,Z5988,Z2004,Z2004⟩,⟨Z2966,(R Z6660 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z195 1),Z3955,Z7802,(R u1 Z195 1)⟩,⟨Z1235,(R (R Z5145 u96 96) u120 120),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6136,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3153 127),Z6847,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4348 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1429 84),(R Z5606 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2528 113),Z6407,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z7075,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4634,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1755 106),(R (R Z5774 u36 36) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7321,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,Z7650,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4980 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2039,Z6019,Z2039,Z2039⟩,⟨(R u63 Z3024 63),Z6702,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4030 u72 72),Z7852,(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5164 u38 38),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2318,Z6166,Z2318,Z2318⟩,⟨Z3199,(R Z6897 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z496,Z4464,Z496,Z496⟩,⟨Z1494,(R (R Z5660 u96 96) u120 120),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6444,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3326,Z7111,Z3326,Z3326⟩⟩,⟨⟨Z678,Z4714,Z678,Z678⟩,⟨(R Z1812 u100 100),(R Z5792 u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),Z6563,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,(R Z7394 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7696,(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5018 u36 36) u100 100) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2099,Z6062,Z2099,Z2099⟩,⟨Z3080,Z6733,Z3080,Z3080⟩⟩,⟨⟨(R u86 Z292 86),Z4092,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u26 Z1311 26),(R (R (R Z5455 u38 38) u87 87) u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6280 u110 110),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3229 u110 110),Z6985,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4520 u38 38) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1524 u22 22),(R (R (R Z5713 u36 36) u96 96) u100 100),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2596 49),Z6468,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3415,(R Z7133 u110 110),Z3415,Z3415⟩⟩,⟨⟨Z709,(R Z4764 u72 72),Z709,Z709⟩,⟨Z1905,Z5824,Z1905,Z1905⟩,⟨(R u63 Z2820 63),Z6596,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3651,(R Z7449 u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z7739,(R u65 Z127 65)⟩,⟨(R Z1075 u87 87),(R (R (R Z5092 u36 36) u87 87) u100 100),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6100,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3114 108),Z6807,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z357,(R Z4146 u96 96),Z357,Z357⟩,⟨Z1389,(R (R Z5480 u38 38) u87 87),Z1389,Z1389⟩,⟨Z2478,Z6323,Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R Z7033 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z593,(R (R Z4574 u36 36) u100 100),Z593,Z593⟩,⟨(R Z1630 u24 24),(R Z5749 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,Z6496,Z2645,Z2645⟩,⟨Z3467,Z7155,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z4849 u36 36) u72 72) u96 96) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1969,Z5930,Z1969,Z1969⟩,⟨(R u49 Z2926 49),Z6628,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3694,Z7578,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7636,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z4910 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2010,Z5994,Z2010,Z2010⟩,⟨(R u26 Z2980 26),Z6668,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3974 u72 72),Z7817,(R u1 Z206 1)⟩,⟨(R u26 Z1242 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6143,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6870 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4422,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R (R Z5612 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6414,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z7081,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z643,(R Z4682 u120 120),Z643,Z643⟩,⟨Z1782,(R (R Z5778 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2727 113),Z6543,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,Z7333,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7666,Z35⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),Z6024,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),Z6707,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z258,(R Z4042 u72 72),Z258,Z258⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5187 u120 120),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R Z2343 u110 110),Z6242,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3208,Z6920,Z3208,Z3208⟩⟩,⟨⟨(R Z506 u90 90),(R Z4478 u38 38),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1499,(R (R (R Z5669 u36 36) u100 100) u120 120),Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7116,Z3352,Z3352⟩⟩,⟨⟨Z688,(R Z4726 u120 120),Z688,Z688⟩,⟨Z1817,(R Z5805 u38 38),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),Z6568,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3619,Z7413,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,Z7711,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5024 u38 38),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2108 u42 42),Z6068,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3094 u44 44),Z6738,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),Z4104,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1355,(R (R Z5462 u87 87) u96 96),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6290,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6994,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4538 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1546 86),(R (R Z5717 u38 38) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2608 49),(R Z6480 u110 110),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3432,Z7138,Z3432,Z3432⟩⟩,⟨⟨(R Z719 u110 110),(R (R (R (R Z4803 u36 36) u72 72) u87 87) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1920,Z5834,Z1920,Z1920⟩,⟨(R (R Z2855 u87 87) u120 120),Z6604,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3666,Z7467,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7750 u110 110),Z139⟩,⟨(R u86 Z1110 86),(R (R Z5117 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6112,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3124,Z6819,Z3124,Z3124⟩⟩,⟨⟨Z368,Z4158,Z368,Z368⟩,⟨Z1394,(R Z5505 u87 87),Z1394,Z1394⟩,⟨(R u108 Z2499 108),(R Z6336 u110 110),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3258 127),Z7055,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z602,(R (R (R Z4580 u36 36) u100 100) u120 120),Z602,Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5755 u36 36) u38 38) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6507,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3493,Z7161,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z4859 u36 36) u38 38) u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1975 u110 110),Z5959,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u49 Z2932 49),(R Z6639 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3701,Z7585,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7641,(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z4917,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2022,Z6002,Z2022,Z2022⟩,⟨(R u106 Z2994 106),(R Z6690 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3998 u72 72),(R Z7829 u110 110),(R u65 Z221 65)⟩,⟨Z1273,(R (R (R Z5154 u36 36) u100 100) u120 120),Z1273,Z1273⟩,⟨Z2295,(R Z6155 u110 110),Z2295,Z2295⟩,⟨Z3185,Z6885,Z3185,Z3185⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4432 u36 36) u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1467,(R Z5619 u38 38),Z1467,Z1467⟩,⟨(R u113 Z2536 113),Z6423,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7100,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),Z4694,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),(R (R Z5782 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6548,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7346,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R Z7684 u110 110),(R u1 Z39 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5007 u96 96),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2078 u72 72) u100 100),Z6031,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u127 Z3056 127),Z6712,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4070,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1300 26),(R (R Z5432 u87 87) u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2351,Z6255,Z2351,Z2351⟩,⟨Z3216,Z6960,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z519 15),Z4498,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R (R Z5677 u38 38) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z6455,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7120,Z3372,Z3372⟩⟩,⟨⟨Z692,(R (R (R Z4741 u36 36) u72 72) u100 100),Z692,Z692⟩,⟨(R Z1892 u38 38),(R Z5809 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2797 86),Z6579,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3635,Z7431,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,Z7717,(R u1 Z92 1)⟩,⟨Z1023,Z5035,Z1023,Z1023⟩,⟨(R u106 Z2116 106),(R Z6087 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3099,(R Z6744 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z315 15),(R Z4112 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,(R (R (R Z5467 u36 36) u87 87) u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6304,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7005 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z573,(R Z4550 u96 96),Z573,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6487,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7145,Z3452,Z3452⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4811 u72 72) u87 87),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1953,(R Z5863 u120 120),Z1953,Z1953⟩,⟨Z2871,(R Z6616 u110 110),Z2871,Z2871⟩,⟨Z3682,Z7488,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R Z7764 u110 110),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5128 u36 36) u100 100),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2211 u44 44),Z6123,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),Z6832,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R Z4178 u120 120),Z406,Z406⟩,⟨Z1400,(R Z5587 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z6342,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z7059,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4587 u36 36) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5759 u36 36) u38 38) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6523,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3500,Z7170,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4864 u36 36) u72 72) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1980,Z5970,Z1980,Z1980⟩,⟨(R u113 Z2947 113),Z6644,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3722,Z7594,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,Z7645,(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R Z4953 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2028,(R Z6014 u110 110),Z2028,Z2028⟩,⟨(R u106 Z3005 106),(R Z6696 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4012 u36 36) u72 72) u100 100),Z7842,(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z5160 u38 38),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2303,Z6162,Z2303,Z2303⟩,⟨Z3195,Z6891,Z3195,Z3195⟩⟩,⟨⟨(R Z481 u42 42),Z4454,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1478,Z5648,Z1478,Z1478⟩,⟨Z2541,(R Z6436 u110 110),Z2541,Z2541⟩,⟨Z3321,Z7107,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),Z4704,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R (R (R Z5786 u36 36) u100 100) u120 120),Z1808,Z1808⟩,⟨Z2750,Z6558,Z2750,Z2750⟩,⟨Z3596,Z7360,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3823,Z7690,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z969 u87 87),(R (R (R Z5012 u36 36) u38 38) u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6050,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3063 127),(R Z6727 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z282,(R Z4078 u96 96),Z282,Z282⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R (R Z5444 u36 36) u87 87) u100 100),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6267,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3225,Z6972,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z530 15),Z4510,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1512 26),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2575 113),Z6460,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,Z7125,Z3392,Z3392⟩⟩,⟨⟨Z702,(R Z4756 u72 72),Z702,Z702⟩,⟨Z1897,(R Z5813 u38 38),Z1897,Z1897⟩,⟨Z2806,Z6590,Z2806,Z2806⟩,⟨Z3642,(R Z7440 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R Z7729 u110 110),(R u65 Z116 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5051 u120 120),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6092,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3108,Z6768,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z341 79),Z4119,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R (R (R Z5472 u36 36) u87 87) u100 100),Z1376,Z1376⟩,⟨Z2468,Z6312,Z2468,Z2468⟩,⟨(R u127 Z3250 127),(R Z7018 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4566 u36 36) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5745 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6491,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7150,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),(R Z4836 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1960,Z5890,Z1960,Z1960⟩,⟨Z2912,Z6623,Z2912,Z2912⟩,⟨Z3689,(R Z7574 u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z3931 u96 96),Z7768,(R u84 Z175 84)⟩,⟨Z1141,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1141,Z1141⟩,⟨(R u108 Z2223 108),Z6130,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3139 63),Z6837,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4320 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1407 26),(R (R Z5599 u38 38) u96 96),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6347,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3267 63),Z7070,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,(R Z4602 u38 38),Z618,Z618⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5764 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2700,Z6532,Z2700,Z2700⟩,⟨Z3524,Z7297,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4868 u38 38) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1999,Z5983,Z1999,Z1999⟩,⟨(R u113 Z2956 113),Z6650,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,Z7611,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,Z7632,(R u1 Z5 1)⟩,⟨Z758,(R Z4894 u72 72),Z758,Z758⟩,⟨Z2006,Z5990,Z2006,Z2006⟩,⟨(R u26 Z2969 26),Z6663,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u1 Z199 1),Z3959,Z7807,(R u1 Z199 1)⟩,⟨(R u26 Z1236 26),(R Z5146 u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6139,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3154 127),Z6862,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4356 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,(R (R (R Z5608 u36 36) u38 38) u100 100),Z1430,Z1430⟩,⟨(R u113 Z2529 113),Z6410,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z7078 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4674,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u106 Z1756 106),(R (R Z5775 u36 36) u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2718 49),Z6539,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3542,Z7322,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,Z7651,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4981 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2040,Z6020,Z2040,Z2040⟩,⟨(R u63 Z3025 63),Z6703,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,(R Z4032 u72 72),Z244,Z244⟩,⟨(R u26 Z1291 26),Z5167,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2319,Z6167,Z2319,Z2319⟩,⟨Z3200,Z6898,Z3200,Z3200⟩⟩,⟨⟨(R u106 Z498 106),Z4466,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1495,(R Z5662 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6445,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7112,Z3327,Z3327⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R Z1813 u100 100),(R Z5795 u38 38),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2775 u22 22),Z6564,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3616,Z7397,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,Z7698,(R u65 Z65 65)⟩,⟨(R u84 Z1005 84),(R (R Z5019 u36 36) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2104 u42 42),Z6063,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3082,Z6735,Z3082,Z3082⟩⟩,⟨⟨(R u86 Z293 86),Z4098,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1341,(R (R Z5456 u87 87) u96 96),Z1341,Z1341⟩,⟨(R (R Z2374 u38 38) u42 42),Z6283,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R Z6988 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4522 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),(R (R (R (R Z5714 u36 36) u96 96) u100 100) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),Z6470,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7134,Z3417,Z3417⟩⟩,⟨⟨Z711,(R (R Z4765 u72 72) u120 120),Z711,Z711⟩,⟨Z1906,Z5828,Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7450,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7740,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5099 u87 87) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6106,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3116 108),Z6808,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z360,(R (R Z4150 u36 36) u100 100),Z360,Z360⟩,⟨Z1390,(R Z5486 u87 87),Z1390,Z1390⟩,⟨(R Z2479 u44 44),Z6324,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3255 127),Z7034,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4576 u36 36) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1631 u24 24),(R (R Z5750 u96 96) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,Z6499,Z2647,Z2647⟩,⟨Z3488,Z7156,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1971 u110 110),Z5942,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2927 49),Z6631,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3696,Z7580,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z7637,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R Z4911 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2013,Z5996,Z2013,Z2013⟩,⟨(R u26 Z2983 26),Z6670,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3976 u72 72),Z7822,(R u1 Z211 1)⟩,⟨(R u26 Z1245 26),(R (R Z5151 u36 36) u100 100),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6144,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3175,(R Z6880 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),(R Z4426 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R (R Z5613 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6416,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z7095,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4686,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R (R Z5779 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6544,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,Z7336,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,Z7672,(R u1 Z36 1)⟩,⟨Z934,(R Z4999 u120 120),Z934,Z934⟩,⟨(R Z2054 u38 38),Z6026,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3045 127),Z6708,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4046 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5188,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2344 u110 110),Z6244,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3210,Z6931,Z3210,Z3210⟩⟩,⟨⟨Z512,Z4482,Z512,Z512⟩,⟨Z1500,(R (R Z5670 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6451,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3353,Z7117,Z3353,Z3353⟩⟩,⟨⟨Z689,Z4730,Z689,Z689⟩,⟨Z1871,(R Z5806 u38 38),Z1871,Z1871⟩,⟨(R (R Z2779 u22 22) u38 38),Z6571,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3620,Z7422,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3843,(R Z7714 u110 110),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5025 u38 38),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2110 106),Z6071,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3095 u44 44),Z6739,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4106,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,(R (R Z5463 u87 87) u96 96),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6291,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6997 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4542 u96 96) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5719 u38 38) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),Z6482,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z7139,Z3434,Z3434⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4804 u38 38) u72 72) u87 87),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1922,(R Z5835 u120 120),Z1922,Z1922⟩,⟨Z2860,Z6607,Z2860,Z2860⟩,⟨Z3668,Z7471,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7751,Z141⟩,⟨(R u86 Z1111 86),Z5121,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u63 Z3125 63),Z6828,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4168,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1395 26),(R (R Z5506 u87 87) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2504 u110 110),Z6338,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3259 127),Z7056,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4582 u36 36) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5756 u36 36) u38 38) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6508,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3495,Z7162,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4860 u36 36) u72 72) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1976 u110 110),Z5960,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2935,(R Z6640 u110 110),Z2935,Z2935⟩,⟨Z3703,Z7586,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,Z7642,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4918 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2024,Z6004,Z2024,Z2024⟩,⟨(R u106 Z2997 106),(R Z6691 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4002 u72 72),Z7831,(R u65 Z225 65)⟩,⟨Z1274,(R (R Z5155 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2300,(R Z6156 u110 110),Z2300,Z2300⟩,⟨Z3189,Z6888,Z3189,Z3189⟩⟩,⟨⟨(R u26 Z465 26),(R Z4434 u38 38),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1470,(R Z5621 u38 38),Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6424,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),Z4696,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5783 u36 36) u100 100) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6554 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7351,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,Z7685,(R u1 Z40 1)⟩,⟨(R u84 Z951 84),(R Z5008 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z6032,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3057 127),Z6713,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4072,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5440 u87 87) u120 120),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2352,Z6256,Z2352,Z2352⟩,⟨Z3218,Z6961,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z524 15),Z4500,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1506 26),(R Z5679 u38 38),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2570 113),Z6456,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z7121,Z3375,Z3375⟩⟩,⟨⟨Z693,(R Z4747 u72 72),Z693,Z693⟩,⟨(R Z1893 u38 38),(R Z5810 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2798 86),Z6580,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3637,Z7433,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,Z7722,(R u1 Z102 1)⟩,⟨Z1037,(R Z5044 u120 120),Z1037,Z1037⟩,⟨Z2135,(R Z6088 u110 110),Z2135,Z2135⟩,⟨(R u108 Z3100 108),Z6745,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z317 15),Z4114,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,(R (R (R Z5468 u36 36) u87 87) u100 100),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6307,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z7007,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,(R (R (R Z4556 u36 36) u38 38) u100 100),Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5723 u38 38) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6488,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4812 u72 72) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1954,(R Z5867 u120 120),Z1954,Z1954⟩,⟨Z2873,Z6618,Z2873,Z2873⟩,⟨Z3684,Z7567,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3895 u72 72),(R Z7765 u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5129 u38 38),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2212 u44 44),Z6124,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3136 63),Z6833,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4182,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5588 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u49 Z2514 49),Z6343,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7061,Z3264,Z3264⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4588 u36 36) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5760 u36 36) u38 38) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2682 84),Z6524,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3505,Z7171,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z4865 u36 36) u72 72) u100 100) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1983,Z5972,Z1983,Z1983⟩,⟨(R u113 Z2952 113),Z6646,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3724,Z7595,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,Z7646,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R Z4955 u87 87) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,(R Z6015 u110 110),Z2029,Z2029⟩,⟨(R u106 Z3008 106),(R Z6698 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4014 u38 38) u72 72),(R Z7849 u110 110),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z5161 u38 38),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2304,Z6163,Z2304,Z2304⟩,⟨Z3196,Z6893,Z3196,Z3196⟩⟩,⟨⟨Z486,Z4456,Z486,Z486⟩,⟨Z1479,(R Z5650 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2542 49),Z6438,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z7108,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),Z4706,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,(R (R (R Z5787 u36 36) u100 100) u120 120),Z1809,Z1809⟩,⟨Z2753,Z6559,Z2753,Z2753⟩,⟨Z3602,Z7361,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7693 u110 110),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5013 u36 36) u100 100),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,Z6055,Z2083,Z2083⟩,⟨Z3068,Z6729,Z3068,Z3068⟩⟩,⟨⟨(R u86 Z283 86),(R Z4080 u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5445 u38 38) u87 87),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6268,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3226 u110 110),(R Z6978 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1513 26),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2593 u82 82),Z6463,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3395,Z7126,Z3395,Z3395⟩⟩,⟨⟨Z703,(R (R Z4757 u72 72) u96 96),Z703,Z703⟩,⟨Z1899,(R (R Z5814 u38 38) u120 120),Z1899,Z1899⟩,⟨(R u63 Z2811 63),Z6592,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,Z7441,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,Z7730,(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),Z5053,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2170 106),Z6095,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3109 108),Z6782,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R (R Z5476 u38 38) u87 87),Z1381,Z1381⟩,⟨Z2469,Z6314,Z2469,Z2469⟩,⟨(R u127 Z3251 127),Z7021,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4568 u36 36) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1627 u24 24),(R Z5746 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),Z6492,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,Z7151,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4838 u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1962,Z5914,Z1962,Z1962⟩,⟨(R u49 Z2917 49),Z6624,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3690,Z7575,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z3935 u36 36) u100 100),(R Z7778 u110 110),(R u84 Z181 84)⟩,⟨Z1142,(R (R Z5139 u38 38) u96 96),Z1142,Z1142⟩,⟨(R u108 Z2224 108),Z6131,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),Z6838,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4327 u87 87) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1410 26),(R Z5602 u96 96),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2525 113),Z6348,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z7071,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4606 u38 38),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5765 u36 36) u100 100) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),Z6534,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3525,Z7300,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4871 u38 38) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,Z5984,Z2001,Z2001⟩,⟨(R u113 Z2958 113),Z6651,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3742,Z7617,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7633,(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R Z4897 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2007,Z5991,Z2007,Z2007⟩,⟨Z2976,Z6664,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z200 1),(R Z3963 u120 120),(R Z7814 u110 110),(R u1 Z200 1)⟩,⟨(R u26 Z1238 26),(R Z5147 u96 96),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 Z2278 108),Z6140,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3162 127),(R Z6865 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4363 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1440 84),(R (R Z5609 u36 36) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2530 113),Z6411,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z7079,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4678,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1761 u100 100),(R (R (R Z5776 u36 36) u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2719 49),Z6540,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7331,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,Z7653,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4982 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2050,Z6022,Z2050,Z2050⟩,⟨(R u63 Z3030 63),Z6704,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z247,(R Z4034 u72 72),Z247,Z247⟩,⟨(R u26 Z1292 26),Z5181,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2341,Z6168,Z2341,Z2341⟩,⟨Z3201,Z6899,Z3201,Z3201⟩⟩,⟨⟨(R u106 Z500 106),(R Z4470 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1496,(R (R (R Z5663 u36 36) u38 38) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6446,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z7114 u110 110),Z3328,Z3328⟩⟩,⟨⟨Z684,Z4718,Z684,Z684⟩,⟨(R Z1814 u100 100),(R Z5802 u38 38),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6566,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3617,Z7411,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R Z7708 u110 110),(R u65 Z66 65)⟩,⟨(R u84 Z1006 84),(R (R Z5020 u36 36) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2105 u42 42),Z6064,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,Z6736,Z3086,Z3086⟩⟩,⟨⟨(R Z295 u72 72),Z4100,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1343,(R (R Z5459 u87 87) u96 96),Z1343,Z1343⟩,⟨Z2401,Z6287,Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z6989,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4530 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),Z6471,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7135,Z3418,Z3418⟩⟩,⟨⟨Z714,(R Z4767 u72 72),Z714,Z714⟩,⟨Z1918,(R Z5829 u120 120),Z1918,Z1918⟩,⟨(R u127 Z2846 127),Z6599,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3663,Z7451,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,Z7741,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5100 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6107,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3117 108),Z6817,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z364,(R (R Z4152 u36 36) u100 100),Z364,Z364⟩,⟨Z1392,(R Z5499 u87 87),Z1392,Z1392⟩,⟨(R u108 Z2497 108),Z6328,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3256 127),Z7035,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4578 u36 36) u100 100) u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5751 u96 96) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6503,Z2652,Z2652⟩,⟨Z3489,Z7157,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4855 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1972 u110 110),Z5954,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2929 49),Z6632,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3697,Z7581,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3761,(R Z7639 u110 110),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z763 15),(R Z4912 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,Z5998,Z2015,Z2015⟩,⟨(R Z2986 u42 42),Z6671,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3978 u72 72),(R Z7827 u110 110),(R u1 Z212 1)⟩,⟨Z1247,(R (R Z5152 u36 36) u100 100),Z1247,Z1247⟩,⟨(R u108 Z2287 108),Z6147,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3177,Z6882,Z3177,Z3177⟩⟩,⟨⟨Z455,(R Z4428 u96 96),Z455,Z455⟩,⟨Z1464,(R (R (R Z5614 u36 36) u100 100) u120 120),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6418,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z7096,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1785,(R (R (R Z5780 u36 36) u100 100) u120 120),Z1785,Z1785⟩,⟨(R u113 Z2732 113),Z6546,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,Z7342,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,Z7677,(R u1 Z37 1)⟩,⟨Z935,(R (R (R Z5002 u36 36) u96 96) u100 100),Z935,Z935⟩,⟨Z2058,Z6027,Z2058,Z2058⟩,⟨(R u127 Z3049 127),Z6710,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4052,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1298 26),(R Z5190 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2345 u110 110),Z6246,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3212,Z6943,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z517 15),Z4490,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1501 26),(R (R Z5671 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6452,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3357,Z7118,Z3357,Z3357⟩⟩,⟨⟨Z690,(R Z4733 u72 72),Z690,Z690⟩,⟨Z1885,(R Z5807 u38 38),Z1885,Z1885⟩,⟨(R u86 Z2788 86),Z6572,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3632,Z7423,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3847,Z7715,Z88⟩,⟨(R u84 Z1016 84),(R Z5028 u38 38),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 Z2113 106),Z6079,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3096 u44 44),Z6740,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4108,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1361,(R (R (R (R Z5464 u36 36) u38 38) u87 87) u100 100),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6292,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6999,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z562,(R Z4546 u96 96),Z562,Z562⟩,⟨Z1553,(R (R Z5720 u38 38) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6483,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z7141 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4808 u72 72) u87 87),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨Z2862,Z6608,Z2862,Z2862⟩,⟨Z3670,Z7473,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,Z3883,Z7752,Z146⟩,⟨(R u86 Z1112 86),Z5125,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2203,Z6120,Z2203,Z2203⟩,⟨(R u63 Z3126 63),Z6829,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4170,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1397 26),(R (R Z5507 u87 87) u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2509 49),Z6339,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7057,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4584 u36 36) u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5757 u36 36) u38 38) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6511,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3496,(R Z7168 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4862 u36 36) u72 72) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,Z5967,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6642,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3706,Z7587,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7643,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4919,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2025,Z6007,Z2025,Z2025⟩,⟨Z3002,(R Z6692 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4006 u72 72) u96 96),Z7832,(R u65 Z226 65)⟩,⟨Z1277,(R (R Z5156 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2301,Z6159,Z2301,Z2301⟩,⟨Z3191,Z6889,Z3191,Z3191⟩⟩,⟨⟨(R u26 Z471 26),Z4446,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1471,(R Z5624 u38 38),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z6434 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z7105,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R Z4698 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),(R (R Z5784 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6555 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3594,Z7352,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3816,Z7686,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 Z952 84),(R (R Z5009 u96 96) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6040,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3061 127),Z6720,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4074,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5441 u87 87),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,⟨Z3221,Z6970,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z525 15),(R Z4502 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1507 26),(R Z5705 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2572 113),Z6458,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,Z7122,Z3378,Z3378⟩⟩,⟨⟨Z694,(R Z4749 u72 72),Z694,Z694⟩,⟨(R Z1894 u38 38),(R (R Z5811 u38 38) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2799 86),(R Z6587 u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3639,Z7436,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7727 u110 110),(R u1 Z104 1)⟩,⟨Z1038,Z5047,Z1038,Z1038⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6090,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3105 108),Z6746,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4116,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,(R (R (R Z5469 u36 36) u87 87) u100 100),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6310,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z7008,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z582,(R (R Z4558 u36 36) u100 100),Z582,Z582⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5724 u38 38) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z6489,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7148 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4827 u72 72) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1956,(R Z5869 u120 120),Z1956,Z1956⟩,⟨(R Z2883 u24 24),Z6619,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3686,Z7568,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3903,Z7766,(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1122 86),(R Z5135 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2214 u44 44),Z6127,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6835 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4184,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,Z5592,Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6344,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z7066,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4598 u38 38),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1712,(R (R Z5762 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u84 Z2688 84),Z6527,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3506,Z7172,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4866 u36 36) u72 72) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,Z5978,Z1989,Z1989⟩,⟨(R u113 Z2953 113),Z6647,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,Z7596,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R Z7648 u110 110),(R u65 Z26 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4956 u36 36) u87 87) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2030,(R Z6016 u110 110),Z2030,Z2030⟩,⟨(R Z3013 u90 90),(R Z6699 u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4018 u72 72),(R Z7850 u110 110),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R (R Z5162 u38 38) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2314,Z6164,Z2314,Z2314⟩,⟨Z3197,Z6894,Z3197,Z3197⟩⟩,⟨⟨(R u106 Z489 106),(R Z4458 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1480,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1480,Z1480⟩,⟨(R u49 Z2543 49),Z6440,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z7109,Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4710 u120 120),Z669,Z669⟩,⟨Z1810,(R (R Z5788 u36 36) u100 100),Z1810,Z1810⟩,⟨Z2755,Z6560,Z2755,Z2755⟩,⟨Z3613,Z7369,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3828,Z7694,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5015 u36 36) u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2095,Z6056,Z2095,Z2095⟩,⟨Z3071,Z6730,Z3071,Z3071⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4082 u36 36) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1307 26),(R Z5450 u87 87),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2371 u42 42),Z6271,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3227 u110 110),Z6981,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1516,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1516,Z1516⟩,⟨Z2594,Z6464,Z2594,Z2594⟩,⟨Z3397,Z7127,Z3397,Z3397⟩⟩,⟨⟨Z705,(R (R (R Z4758 u36 36) u72 72) u100 100),Z705,Z705⟩,⟨Z1900,(R (R Z5815 u38 38) u120 120),Z1900,Z1900⟩,⟨(R u63 Z2814 63),Z6594,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,Z7443,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,Z7731,(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R Z5054 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2171 106),Z6098,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u108 Z3111 108),Z6783,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4140,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1382,(R (R Z5477 u38 38) u87 87),Z1382,Z1382⟩,⟨(R Z2475 u44 44),Z6316,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3252 127),Z7026,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4570 u36 36) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1628 u24 24),(R (R Z5747 u96 96) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),Z6494,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z7152,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4840 u38 38) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1963,Z5915,Z1963,Z1963⟩,⟨(R u49 Z2920 49),Z6626,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3691,Z7576,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z3939 u38 38),Z7781,(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1153 u24 24),(R Z5143 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z6132,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z6841,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4330 u36 36) u87 87) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,(R Z5604 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z6402,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z7073,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4610 u38 38) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5766 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2705 49),Z6535,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3536,Z7304,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4872 u38 38) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2002,Z5986,Z2002,Z2002⟩,⟨Z2961,Z6652,Z2961,Z2961⟩,⟨Z3745,Z7622,Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29759 ok29759)
