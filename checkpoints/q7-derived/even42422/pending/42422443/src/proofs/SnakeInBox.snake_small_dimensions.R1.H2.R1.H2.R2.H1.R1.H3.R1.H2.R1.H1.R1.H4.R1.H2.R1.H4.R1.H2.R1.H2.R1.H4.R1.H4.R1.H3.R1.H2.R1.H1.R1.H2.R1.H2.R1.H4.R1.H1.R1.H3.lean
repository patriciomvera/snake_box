import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s10766 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 9076798001593970114710) (lf 119859854393408) (lf 7248412684)) (node (lf 6107389979) (lf 108807751488355205487820872) (lf 900819985864507432) (lf 1044942872938086468)) (node (lf 66524279021593) (lf 16712122600) (lf 1080973869248479296) (lf 66524279021593)) (node (lf 59928551710789) (lf 3227973) (lf 963883578277150798) (lf 59928551710789))) (node (node (lf 13355786375) (lf 68725987057693) (lf 1116976278524985368) (lf 15570108436)) (node (lf 8191210140627507527822) (lf 68726792429645) (lf 136347495432232) (lf 15570141288)) (node (lf 1630403) (lf 2105583) (lf 1080980466318344256) (lf 1630403)) (node (lf 1071978770998051014) (lf 3375457) (lf 9150666042126304673878) (lf 1071978770998051014))) (node (node (lf 11745222795) (lf 1827031) (lf 9150666008041444212760) (lf 1044926380800540710)) (node (lf 126456052433063) (lf 7584194665) (lf 1080983764853276712) (lf 126456052433063)) (node (lf 127007486189767) (lf 3162371) (lf 927851482723237960) (lf 127007486189767)) (node (lf 101553901350691461298487368) (lf 3277173) (lf 1044942872669577284) (lf 101553901350691461298487368))) (node (node (lf 5838921751) (lf 7047258181) (lf 981897974504865820) (lf 120954064437304)) (node (lf 925737) (lf 13724918087124272316500) (lf 8043681231726390607918) (lf 925737)) (node (lf 128106595147913) (lf 3359007) (lf 963886874261880908) (lf 128106595147913)) (node (lf 64327135158293) (lf 95660598951971) (lf 127552476479496) (lf 64327135158293)))) (node (node (node (lf 1204363) (lf 138003542139091) (lf 131954482479168) (lf 884748)) (node (lf 221207) (lf 136905372803273) (lf 100063880069160) (lf 13556645962)) (node (lf 516155) (lf 8255135803) (lf 119852807848000) (lf 516155)) (node (lf 59928551710733) (lf 3162439) (lf 981897976786665550) (lf 59928551710733))) (node (node (lf 2751668233) (lf 68725718491165) (lf 819738703387082776) (lf 91264834273318)) (node (lf 6509830173) (lf 7449731119) (lf 131948912148520) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 9445859000902036996286) (lf 119855089664064) (lf 97926681079912863791333380)) (node (lf 8781650092016033906830) (lf 3514795) (lf 1008926171620704346) (lf 8781650092016033906830))) (node (node (lf 13892968591) (lf 12987084341976450596896) (lf 116553870016540) (lf 13556596786)) (node (lf 7046766631) (lf 16175186152) (lf 123153624596520) (lf 7046766631)) (node (lf 118211393151111) (lf 3293443) (lf 8265105225299742343240) (lf 118211393151111)) (node (lf 102158438020456222141603906) (lf 3506553) (lf 778320) (lf 102158438020456222141603906))) (node (node (lf 14429642899) (lf 7047274535) (lf 95661404307496) (lf 909834882237677636)) (node (lf 93696104730989123407757334) (lf 7986667575) (lf 900819985864589366) (lf 93696104730989123407757334)) (node (lf 50033081294923) (lf 3162411) (lf 1117010363385823308) (lf 50033081294923)) (node (lf 64327135043605) (lf 13086752808) (lf 909834881834975244) (lf 64327135043605)))) (node (node (node (lf 4630618117) (lf 9224371956933029609626) (lf 117660831105100) (lf 11140382740)) (node (lf 1319067) (lf 136355080093896) (lf 8321974312) (lf 14093533264)) (node (lf 1564847) (lf 14020102025499227619420) (lf 8322121792) (lf 1564847)) (node (lf 59928820162573) (lf 3211601) (lf 1080977168588996686) (lf 59928820162573))) (node (node (lf 109961364447366) (lf 15034196180) (lf 1116976278525181976) (lf 107763280150566)) (node (lf 794657) (lf 16175194287) (lf 981897974504865832) (lf 794657)) (node (lf 13423386818) (lf 8658067521) (lf 963880277192048712) (lf 13423386818)) (node (lf 6510223439) (lf 3211625) (lf 9127583752) (lf 6510223439))) (node (node (lf 663561) (lf 140752589668512) (lf 136347495235612) (lf 13153894456)) (node (lf 130854635823270) (lf 7852679251) (lf 900815587818078254) (lf 130854635823270)) (node (lf 44535120453701) (lf 3326229) (lf 8855446071655795523656) (lf 44535120453701)) (node (lf 133605361361107) (lf 3416479) (lf 884831) (lf 133605361361107))) (node (node (lf 10330428900450345598996) (lf 15638257863) (lf 927837185984806952) (lf 990899676335702084)) (node (lf 35737953558553) (lf 16577880279) (lf 9150485880549023481910) (lf 35737953558553)) (node (lf 120410416439435) (lf 3359035) (lf 7896161339924160348238) (lf 120410416439435)) (node (lf 14295908548) (lf 131948911853603) (lf 107759387836428) (lf 14295908548)))) (node (node (node (lf 4765048839) (lf 51133398229021) (lf 783709901133512728) (lf 13153894420)) (node (lf 1269911) (lf 16040943819) (lf 116553870213160) (lf 120953527566416)) (node (lf 581699) (lf 974943) (lf 1080977167783411776) (lf 581699)) (node (lf 59929625468941) (lf 3359067) (lf 9150548947436481200212) (lf 59929625468941))) (node (node (lf 13624270987) (lf 778327) (lf 9150512885654113337368) (lf 127554489745446)) (node (lf 352291) (lf 16040911023) (lf 116556554731560) (lf 352291)) (node (lf 47834057990151) (lf 8657838145) (lf 7896134315027861192776) (lf 47834057990151)) (node (lf 7583965261) (lf 3244397) (lf 778296) (lf 7583965261))) (node (node (lf 10182981044251920580612) (lf 1925351) (lf 119852807749660) (lf 13556596792)) (node (lf 532527) (lf 68727597867123) (lf 963865983540789294) (lf 532527)) (node (lf 57729796874309) (lf 3391773) (lf 981897974504865868) (lf 57729796874309)) (node (lf 8929206034056095482002) (lf 3506559) (lf 9127264264) (lf 8929206034056095482002))) (node (node (lf 10268885128) (lf 66528037642313) (lf 1080959575597105192) (lf 127556503011396)) (node (lf 66524279136281) (lf 66528306077753) (lf 9150593966940080570422) (lf 66524279136281)) (node (lf 44535388921925) (lf 3506497) (lf 8043744299713359953998) (lf 44535388921925)) (node (lf 1108007568553951430) (lf 13086752826) (lf 990902974870536204) (lf 1108007568553951430))))) (node (node (node (node (lf 1138823) (lf 1794139) (lf 123158389325888) (lf 14093533196)) (node (lf 10478164982626875818004) (lf 108807456308923179341512744) (lf 100060658843688) (lf 13288210502)) (node (lf 11585104751532957909018) (lf 17181909224) (lf 1117002666804314176) (lf 11585104751532957909018)) (node (lf 42336231399437) (lf 3260741) (lf 8265123242996786741326) (lf 42336231399437))) (node (node (lf 11208351879) (lf 68725718556749) (lf 83571205537816) (lf 950292)) (node (lf 2214830105) (lf 110016824881924623630630988) (lf 8322023464) (lf 15570206824)) (node (lf 1663171) (lf 2056439) (lf 981902372551442496) (lf 1663171)) (node (lf 999912930287337614) (lf 3408225) (lf 1080981566635507798) (lf 999912930287337614))) (node (node (lf 13892706443) (lf 1827023) (lf 95660598951964) (lf 655402)) (node (lf 126455515504774) (lf 7584194641) (lf 119855089664040) (lf 126455515504774)) (node (lf 113812943986823) (lf 3187075) (lf 7896161336625625464904) (lf 113812943986823)) (node (lf 1728595) (lf 3309941) (lf 107759388057668) (lf 1728595))) (node (node (lf 12282175639) (lf 7852630117) (lf 1117005965339246620) (lf 127550597431352)) (node (lf 925761) (lf 8121147479) (lf 8043708253324154880046) (lf 925761)) (node (lf 128106595131529) (lf 3408159) (lf 981902372551442508) (lf 128106595131529)) (node (lf 64327672045637) (lf 95662008287272) (lf 163852) (lf 64327672045637)))) (node (node (node (lf 106662426919046) (lf 120410684874907) (lf 13087244352) (lf 950284)) (node (lf 778267) (lf 1117024664621465800) (lf 4295442472) (lf 111057922818122)) (node (lf 516151) (lf 16846315739) (lf 123151745384512) (lf 516151)) (node (lf 59928820162629) (lf 3260743) (lf 9150593980134220103758) (lf 59928820162629))) (node (node (lf 4899282953) (lf 105181121531399715726983244) (lf 900803493190172696) (lf 11140530214)) (node (lf 270361) (lf 16175194347) (lf 136347495530536) (lf 270361)) (node (lf 97926681115941660810297348) (lf 8658067577) (lf 1080987063388209216) (lf 97926681115941660810297348)) (node (lf 5436465229) (lf 3539297) (lf 1564767) (lf 5436465229))) (node (node (lf 122889) (lf 140752589668572) (lf 119852807553052) (lf 655410)) (node (lf 7046897705) (lf 17181843694) (lf 1117024657037197352) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 3326211) (lf 8855401035659521736776) (lf 8486430125394151096454)) (node (lf 120410953392339) (lf 3187075) (lf 14093639762) (lf 120410953392339))) (node (node (lf 12282159239) (lf 6912794663) (lf 95661806960680) (lf 111063828348996)) (node (lf 135252682399894) (lf 16712130803) (lf 100060658925622) (lf 135252682399894)) (node (lf 99740291179273090748661770) (lf 3162419) (lf 117656066375756) (lf 99740291179273090748661770)) (node (lf 121510330785989) (lf 109964249595944) (lf 107757508788236) (lf 121510330785989)))) (node (node (node (lf 4630683653) (lf 9224371956382669815962) (lf 131954482479180) (lf 107756703383572)) (node (lf 1319063) (lf 136355549880520) (lf 109955995140136) (lf 15570108496)) (node (lf 11806492703664705568800) (lf 14020102025499227553884) (lf 954876376337989696) (lf 11806492703664705568800)) (node (lf 59929625468997) (lf 3195219) (lf 1117005965608026190) (lf 59929625468997))) (node (node (lf 13423018121) (lf 1826911) (lf 83571205734424) (lf 882796794214907942)) (node (lf 6510092321) (lf 16040943823) (lf 1008919572671741992) (lf 6510092321)) (node (lf 14228693186) (lf 8658034801) (lf 981894675969966152) (lf 14228693186)) (node (lf 7583965263) (lf 3228009) (lf 111057050353676) (lf 7583965263))) (node (node (lf 10035389081661311385608) (lf 942183) (lf 8321826844) (lf 990899676335603768)) (node (lf 130854635823246) (lf 7852679219) (lf 95662612414510) (lf 130854635823246)) (node (lf 57729259987013) (lf 3424537) (lf 9150593976835685220424) (lf 57729259987013)) (node (lf 120410819158163) (lf 3539325) (lf 950367) (lf 120410819158163))) (node (node (lf 10330428900450345598984) (lf 15638257831) (lf 954858784151683112) (lf 107759387934788)) (node (lf 66524816023607) (lf 16577781975) (lf 1116992771199696950) (lf 66524816023607)) (node (lf 129207314768011) (lf 3350935) (lf 8043735292514105196622) (lf 129207314768011)) (node (lf 14765695172) (lf 131948912074792) (lf 13288128524) (lf 14765695172)))) (node (node (node (lf 9597689991) (lf 68725718605853) (lf 819738698689347608) (lf 13556596756)) (node (lf 1269903) (lf 16846250187) (lf 117653516058664) (lf 14093746258)) (node (lf 614467) (lf 115457138689183988937637950) (lf 1117005965339246656) (lf 614467)) (node (lf 44535523139655) (lf 3539291) (lf 8265123246295321624660) (lf 44535523139655))) (node (node (lf 5167620109) (lf 778319) (lf 927825094444171288) (lf 11140956198)) (node (lf 417827) (lf 16040714415) (lf 981902372551442472) (lf 417827)) (node (lf 98530627489893313900199942) (lf 17249018097) (lf 8043708267617806041160) (lf 98530627489893313900199942)) (node (lf 6510223433) (lf 3285391) (lf 7248535608) (lf 6510223433))) (node (node (lf 1237015) (lf 1990887) (lf 131948912050204) (lf 655416)) (node (lf 925743) (lf 66528306159701) (lf 1008901980485582894) (lf 925743)) (node (lf 44535120437257) (lf 3473693) (lf 1008919572671742028) (lf 44535120437257)) (node (lf 1744981) (lf 13086851107) (lf 107761266884616) (lf 1744981))) (node (node (lf 10738671752) (lf 66528037642281) (lf 1116988373152940072) (lf 13154222148)) (node (lf 35737953443865) (lf 13872528070710259417144) (lf 131948912050234) (lf 35737953443865)) (node (lf 59928820162635) (lf 3547567) (lf 8265105228598277226574) (lf 59928820162635)) (node (lf 999917328870719638) (lf 13086851136) (lf 111057922768908) (lf 999917328870719638))))) (node (node (node (node (lf 1204359) (lf 104576584825608357357895706) (lf 131948912050211) (lf 14764703756)) (node (lf 10478164982626875817996) (lf 132506789404873) (lf 1080963973643681832) (lf 115462009143366)) (node (lf 11585104751532957843482) (lf 8389615707) (lf 113254932774976) (lf 11585104751532957843482)) (node (lf 59929625469003) (lf 3293509) (lf 8855419053356566134862) (lf 59929625469003))) (node (node (lf 13356032135) (lf 51132995575837) (lf 819738699360550936) (lf 1044926379994791974)) (node (lf 270365) (lf 13429734148749317144652) (lf 1117002666804314152) (lf 950380)) (node (lf 1728707) (lf 2056431) (lf 1080981565829988416) (lf 1728707)) (node (lf 1071978770998050958) (lf 3440993) (lf 8855446081551400173658) (lf 1071978770998050958))) (node (node (lf 11745222791) (lf 12987084341976450695200) (lf 4295295004) (lf 127550328602674)) (node (lf 126456052375686) (lf 7584161873) (lf 1080987063388209192) (lf 126456052375686)) (node (lf 127008023060679) (lf 3219847) (lf 8265096218100487585864) (lf 127008023060679)) (node (lf 47834460741651) (lf 3252619) (lf 13288333382) (lf 47834460741651))) (node (node (lf 14429659287) (lf 7315693637) (lf 113258019799068) (lf 127551134302264)) (node (lf 11289920813158002606098) (lf 8121147447) (lf 8855392014166615818286) (lf 11289920813158002606098)) (node (lf 127556839325892) (lf 3440927) (lf 1008923970718318668) (lf 127556839325892)) (node (lf 51132995510293) (lf 4295295011) (lf 120952453234700) (lf 51132995510293)))) (node (node (node (lf 1409359877) (lf 8191345281055680184474) (lf 113262784528460) (lf 120953527566348)) (node (lf 778263) (lf 136355549880550) (lf 131948912001064) (lf 13556875338)) (node (lf 516143) (lf 16846250203) (lf 131948912148544) (lf 516143)) (node (lf 44535388872717) (lf 3162443) (lf 1008919574550937678) (lf 44535388872717))) (node (node (lf 10201669766) (lf 123709890978005) (lf 83567984508952) (lf 91266713321510)) (node (lf 4362346521) (lf 16175194343) (lf 8322121768) (lf 4362346521)) (node (lf 97926681115943859833552900) (lf 8658067569) (lf 1117024657037197376) (lf 97926681115943859833552900)) (node (lf 53331750412361) (lf 3162467) (lf 882780300131205128) (lf 53331750412361))) (node (node (lf 106505) (lf 123709958095008) (lf 123151745089564) (lf 15570108466)) (node (lf 10994736874783047434250) (lf 140753663541480) (lf 131949717749800) (lf 10994736874783047434250)) (node (lf 8486466157489704943750) (lf 3457297) (lf 8265123239698251857992) (lf 8486466157489704943750)) (node (lf 133605092925651) (lf 3219847) (lf 14764728412) (lf 133605092925651))) (node (node (lf 14429642887) (lf 16040927463) (lf 900815587817930792) (lf 909834884116725828)) (node (lf 1107989974220062870) (lf 16712130775) (lf 1116992771199598646) (lf 1107989974220062870)) (node (lf 99740291233316286277107722) (lf 3309875) (lf 1008926169741606988) (lf 99740291233316286277107722)) (node (lf 120960574963908) (lf 113262784528424) (lf 13153894412) (lf 120960574963908)))) (node (node (node (lf 1105927) (lf 1810525) (lf 1008919579315667022) (lf 120952453529620)) (node (lf 1319055) (lf 7315742795) (lf 5100797992) (lf 884816)) (node (lf 1597507) (lf 1056863) (lf 981897974504865856) (lf 1597507)) (node (lf 51132458639373) (lf 3277139) (lf 8265105231896812109908) (lf 51132458639373))) (node (node (lf 2885787659) (lf 794719) (lf 8043708241229526974488) (lf 11140726822)) (node (lf 15100813465) (lf 16040943791) (lf 1080977167783411752) (lf 15100813465)) (node (lf 47834058006599) (lf 8658034785) (lf 1008916274136842312) (lf 47834058006599)) (node (lf 5436448841) (lf 3309929) (lf 778252) (lf 5436448841))) (node (node (lf 3422724115) (lf 942187) (lf 5100797980) (lf 1044942872669356088)) (node (lf 1071961176664227982) (lf 16577880275) (lf 927837185984954414) (lf 1071961176664227982)) (node (lf 40136939708425) (lf 3490073) (lf 1008916276016054344) (lf 40136939708425)) (node (lf 133605361377491) (lf 3359103) (lf 127550597431391) (lf 133605361377491))) (node (node (lf 87971199107208) (lf 15503777959) (lf 963865983540641832) (lf 115461874925636)) (node (lf 31339772715033) (lf 16577650871) (lf 8043708257722201391158) (lf 31339772715033)) (node (lf 1053955576127045770) (lf 3408193) (lf 8265096221399022469198) (lf 1053955576127045770)) (node (lf 12618104422856248672278) (lf 136352529055784) (lf 111056043720716) (lf 12618104422856248672278)))) (node (node (node (lf 10134560903) (lf 68725987057741) (lf 83567179005976) (lf 655380)) (node (lf 1237135) (lf 137454927306954) (lf 123151745286184) (lf 14093811794)) (node (lf 680003) (lf 2105595) (lf 113258019799104) (lf 680003)) (node (lf 131405532717255) (lf 3195229) (lf 8265123247394833252438) (lf 131405532717255))) (node (node (lf 385039) (lf 1843423) (lf 7896161310237346398232) (lf 11141021734)) (node (lf 1368103) (lf 1974385) (lf 1008923970718318632) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 17249018081) (lf 8265069196502723313736) (lf 98531217785703672605851654)) (node (lf 7583965257) (lf 3482023) (lf 909834883244310596) (lf 7583965257))) (node (node (lf 3691192343) (lf 1892547) (lf 136347495432220) (lf 127550328799288)) (node (lf 532521) (lf 68727329415253) (lf 1080959575597252654) (lf 532521)) (node (lf 128106595147973) (lf 3490077) (lf 1117005965339246668) (lf 128106595147973)) (node (lf 64327135158341) (lf 107212584779800) (lf 108860778528776) (lf 64327135158341))) (node (node (lf 3959660571) (lf 62129453998121) (lf 95665833492520) (lf 13154287684)) (node (lf 66524816023593) (lf 140754200477928) (lf 981894675969933376) (lf 66524816023593)) (node (lf 44535388921869) (lf 3178821) (lf 8855401038958056620110) (lf 44535388921869)) (node (lf 1108007568553951382) (lf 113262784528448) (lf 655372) (lf 1108007568553951382))))) (node (node (node (node (lf 1597575) (lf 121510733439179) (lf 131948912074816) (lf 15570108428)) (node (lf 778273) (lf 136904835915977) (lf 1116992771199516712) (lf 13288439878)) (node (lf 532543) (lf 8389615675) (lf 117653516156992) (lf 532543)) (node (lf 51132458688525) (lf 3342661) (lf 9150566958536455831630) (lf 51132458688525))) (node (node (lf 1122313) (lf 68725718556701) (lf 9150404799263056248856) (lf 882796790993584166)) (node (lf 4362346525) (lf 7449927727) (lf 123151745384488) (lf 127551134335080)) (node (lf 97926681115943860034904130) (lf 2023663) (lf 1080983764853276736) (lf 97926681115943860034904130)) (node (lf 1071978770998018190) (lf 3490145) (lf 9150593986731289870426) (lf 1071978770998018190))) (node (node (lf 13892706439) (lf 106390194929471084095471648) (lf 5100601372) (lf 13153894450)) (node (lf 3825541159) (lf 140753663541480) (lf 1117015860944044072) (lf 3825541159)) (node (lf 127008023109831) (lf 3285391) (lf 8855392028460266979400) (lf 127008023109831)) (node (lf 50033618214931) (lf 3449251) (lf 1044946171204460618) (lf 50033618214931))) (node (node (lf 12282159251) (lf 7852564549) (lf 963886874261880860) (lf 108864805060676)) (node (lf 1499191) (lf 7986798647) (lf 8855401021365870575662) (lf 1499191)) (node (lf 110514207752328) (lf 3490079) (lf 1080981565829988428) (lf 110514207752328)) (node (lf 64327672045589) (lf 4496818216) (lf 458764) (lf 64327672045589)))) (node (node (node (lf 1409392645) (lf 9224371956933029675162) (lf 116561319460940) (lf 91263223513108)) (node (lf 86441664369572614215221262) (lf 131957033582792) (lf 136347495383080) (lf 13556940874)) (node (lf 1564855) (lf 68727329366109) (lf 136347495530560) (lf 1564855)) (node (lf 59929625501773) (lf 3342667) (lf 9150666037728258162766) (lf 59929625501773))) (node (node (lf 13422895238) (lf 15034196186) (lf 1080947480969347096) (lf 91267250192422)) (node (lf 6509830169) (lf 16175194319) (lf 954876376337989672) (lf 6509830169)) (node (lf 116561655931074) (lf 8658067553) (lf 131949717749824) (lf 116561655931074)) (node (lf 5436465225) (lf 3309923) (lf 909801897895477256) (lf 5436465225))) (node (node (lf 663565) (lf 1153045214564941984) (lf 131948911853596) (lf 950322)) (node (lf 7449468971) (lf 17181843688) (lf 136347764326440) (lf 7449468971)) (node (lf 1646665) (lf 3293461) (lf 8855419050058031251528) (lf 1646665)) (node (lf 118211795902611) (lf 3391869) (lf 15570108511) (lf 118211795902611))) (node (node (lf 14429905047) (lf 16577798375) (lf 95662612267048) (lf 13153992772)) (node (lf 35737953558569) (lf 16712130743) (lf 100063880151094) (lf 35737953558569)) (node (lf 129207314800843) (lf 3522871) (lf 1080983764853276748) (lf 129207314800843)) (node (lf 14765695186) (lf 116561319460904) (lf 990899676335603724) (lf 14765695186)))) (node (node (node (lf 4764803079) (lf 68725718605901) (lf 83567178907672) (lf 7785086996)) (node (lf 1564833) (lf 7315742763) (lf 113254932676648) (lf 950352)) (node (lf 565315) (lf 1007711) (lf 1008919572671742016) (lf 565315)) (node (lf 59928551661581) (lf 3424599) (lf 8855401042256591503444) (lf 59928551661581))) (node (node (lf 5033271307) (lf 778331) (lf 8265069170114444247064) (lf 1044926379995037734)) (node (lf 319523) (lf 16040911055) (lf 1080980466318344232) (lf 319523)) (node (lf 47833655336967) (lf 8658034753) (lf 1117002666804346952) (lf 47833655336967)) (node (lf 6510223437) (lf 3178861) (lf 778260) (lf 6510223437))) (node (node (lf 46731190542357) (lf 106994141370981130044981282) (lf 117653516058652) (lf 107759924707384)) (node (lf 385065) (lf 16846315731) (lf 954858784151830574) (lf 385065)) (node (lf 44535120453641) (lf 3375389) (lf 963883575726948428) (lf 44535120453641)) (node (lf 120410953375891) (lf 3383707) (lf 9126903816) (lf 120410953375891))) (node (node (lf 10738671766) (lf 1908841) (lf 1008901980485435432) (lf 120959433146436)) (node (lf 66524279136297) (lf 2039929) (lf 9150512902146787754038) (lf 66524279136297)) (node (lf 1053962173196812426) (lf 3440961) (lf 8855392031758801862734) (lf 1053962173196812426)) (node (lf 135804116164807) (lf 900827139535339566) (lf 13556596748) (lf 135804116164807)))) (node (node (node (lf 11208302727) (lf 53332555702301) (lf 1080947480969150488) (lf 14093533204)) (node (lf 1564815) (lf 68727060930637) (lf 131948912050216) (lf 14764834908)) (node (lf 1614019) (lf 2105591) (lf 963886874261880896) (lf 1614019)) (node (lf 113813078204559) (lf 3318163) (lf 8855446079352376918102) (lf 113813078204559))) (node (node (lf 647183) (lf 1827035) (lf 8265105198911463276568) (lf 1044926380263669798)) (node (lf 30239724216359) (lf 62129722695761) (lf 117656066375720) (lf 30239724216359)) (node (lf 118211393167559) (lf 17248952545) (lf 9150512912042392404040) (lf 118211393167559)) (node (lf 7584096337) (lf 3178869) (lf 13154115652) (lf 7584096337))) (node (node (lf 5838675991) (lf 133056612319426) (lf 8322023452) (lf 15570108472)) (node (lf 7583834153) (lf 68727597867093) (lf 95665833639982) (lf 7583834153)) (node (lf 110514274869385) (lf 3522845) (lf 113258019799116) (lf 110514274869385)) (node (lf 46734814781461) (lf 13086752796) (lf 9127460872) (lf 46734814781461))) (node (node (lf 6107144219) (lf 66527500509225) (lf 100059853537320) (lf 990899677409542212)) (node (lf 66524816023577) (lf 17181909238) (lf 1008916274136809536) (lf 66524816023577)) (node (lf 51132458688581) (lf 3195205) (lf 9150548944137946316878) (lf 51132458688581)) (node (lf 1108007568553853078) (lf 117660831105088) (lf 120952453726220) (lf 1108007568553853078))))))
set_option maxRecDepth 524288 in
private def p10766 : Prog := (q (q (ReplayFast.packedGroup 6 0x406080842e8187107c24f80f10909009601280c2847b1a4c160869480bb0b9402e831a832702b40c940b381660a9a094c23d0d6e04a2153c339054e04a2102c16100420e2a0a5c021029504b6008812c810302041024129867204a21e4c2f50795055e1e4815b02ae199a1e4c5dd02a2176a1dfc517035e13fa026c04d00a2013c2eb404d8bbe01342fe42438566097a0e3c09b01a504f60f581328273071c09c824280330064135813c877b04041e4412d830604b21c5c27102950b1e16382fc823700dc14a818902350db61de8070869f038c06d84d6857307a415c4347868e0e2a0a6c1db026501661698055029a02ec1b6807b069e0efc02c80ff05c1053607980f102990e1e169805507aa02ec1b6807b069e0efc1c3805887ab03d407b814d80b2053417043d38082034a1e8c03b014a02121d5c09904250b1e19382c6874b0cf417f410380fa0c1c08140e985d20184074436f84520e920c3c36f0755019e03380ea80e703e4039417f82fe061c302866a80e7017403940af839607e2039c335015e01ca1e7c2bb0092043a1e6c1b7037614da1dbc1cb03f90c4e15d83b6860b0c1418943cb80de07fa106c125024608321dbc04901a9084618e83210422026c1ca43a7879602121d2c07d060e0f3404243a182120a6c02d80ea8723026c108434980920d22050c0a100150dd61ac808486d302141aac35d06f10c2604a82ce820b01f408242e780ca07fa153c379074e0922152c0a501720884197816a820b0c1c082425786260e441ba407384920e940394205861205a4102419382260d5403940b9860e01f40848221065e02a411a83a107460d9c1ac8391020a040c041808506260c440c98035052e0b4c02a803b054a0edc1b4807b04ae02e405d82e7054e0d2a1e6c31307970ab41e943c780c603b21e1c14104bd0f0613980c287770c9c0ff43af810a17ac0b5435586aa0de21d6c2b101a50d2615d80d281cb09cc07240a1803600740504245848a0d2218dc08f06350ea6157810e873f000c016439984ce0f0a1bdc13f03fd033618280cc86e70cbc120c22104810ad615880d083270c441318312822304440c94195832a17fa0c3c189030d091e20d82b48393041c2fa40cd846e19c205cc0b9019905ae11a824681d3042c074411b823605aa094c1070d51044e0838112822f045c0944127822e049a096c117025904ee08c813a827b046409e411d823a0722102c23704090dbe1bd836e811f0ea4047435d87520d721aac3a906a900061b98000848b0e7c1224397878e0e5a1c8c3d1079d0d2e1eb834a85370f5c14d437187ae0e621b3c3d706e10d961dd83c086c30f341c842578796095a121c3cb04850c6e1ec831a86970f5418d4257875a095a1a4c3af04ad023e1b3808e86830d94047429b86c2023a000c34b000109161a4800084870d0400041038212040a082c109020907d611c81f482db046c0b64241846a091211ec0b30c19060611e8180847f090433441a9847e0a6a068c11101a1069e12181a88263047c0984133823e04ca097c11f025d068e12181a28343090c0d0410f8486069a076c10f01d9076609281d88403090410041ff848207fa0fec24103f903ae08780ea829704840a54175824605d20bbc12302ed07e612081f883f709040fd4213847e084a107c23f041d083611f820c842308fc108424d847a0932125c23d0495093e11e824e808b0484022463184821ac230fc10f0d650e961d28353878e0d4a1b1c363011d0f0e170812b070a0f0a15cc055057105361a783c2808b009413a814c80830114020800a8257045c095461184ba001c061460d846a0ce412245ef8bde07840ee86188bdf187c0f4867489db18c40f48610890f01942134425814e0d7e03e8082855b0dec1af4249846a0922155c2ad0556097a20dc425090e1074079841a890f03fc07c847e884b040407b80fd08490d4605d807b06f90ae608b801300b20d4409542b585720ad2218c125023e07c2213c24105e605140ff4421816a01da15cc2b901f603c424342b9894203d427642b5884e1084077843084a3001c01640e5803e031205dc0bb01c9030613980c081ab044406a419381a2061615c82b504bd060619f825082ff064c0bf85ef030218320bfc193030a05fc2f84185830a064e2fd85f9032617a2334c06503f9061e0c381830cfd0e161cf8384869f0e7c1a7438782020b821a8c38706e60d42300c2750d5d17d6198811286d7045c0c58265025101ee1e5836a80f301e4049807a8bd70e8c1acc3d106b1065e0cb86730bd619a20cbc1970306060430041978d16065c2fa467180fe08122f5c189030217aa0d2c2430092069214dc30b03a2083a0ccc29b04bd06560cc8673032a18020ccc193033217aa2ffc5ff0d32065c33846b786f20e9e1d483a686070ac4165430186060c7c18046b5852a0a921e2c38107730f141dc46b385ea01bc075438d871a0f2c1be46b185ea01bc0fe43c980be0b8c03982fb077b0d541d483c887630abc16542cf847a0942164c2c906420b3a0d2c2bb0349034e08880d2872b090c0d2438987960e321a1c34307110da61e58368868f0d1c1ca4345868a0ec21a6c3bd069901ae034806d0015019e035806700151abe01280c48d5b0b1416186628c0b1814355c609032a1a7a302c19703261812354c0b30225) (q (ReplayFast.packedGroup 6 0x522037c235047601a429e814b00dd01a601c85d3046608d403481250382072c0ea815b0a8a090c0c081f7028e04ec12f816f072a027c19481990aa206e429a4199846a0cec2aa82df0aa5060612181a1021e05bc04e82d704bd056e03480390382072c0ad812f02ef16fc0a885c482b7073c0e0814700d207dc01c8125046616ac0ad828f05220cec09d832882b70abc0e4406980d207020a4c2710b9d01be09885bf02b616c2034c039022601a41938325033a0eac0fe4069822601bc01c809d072a05c403481490242002a037c113028e048401c81fd06460bc40378395013705bc12f406f8136067c1094039847608dc11c8235007201bc2ce8583022613cc1b0854c822707ec0fc809d064e043a037c11300dd059617a82ed0715044e01c8317047608dc043831502ca07f411f8093049a0bd41678215067e05dc28a84350b0e16242c2855901fe0a7c12b811282ef059401c81fd01260b3c19f81f9046e04fc14c416580720c7c167809303f602d4125821505da0c9c11b8165027e0b2c14c4165847608dc0458087062a14542308559086a161c07f815987a205161aa8112807300e4037c239046e148c06e84ba807308ec0cc85d3027a00e40378145027e08dc2ac823b0332174c09e803900de051409f82370a2a056404a81b90b0a03641d684e282b308ec09f82370a2a06042c280df096105160a28159049a060417a81eb051a05920acc23b046e022c0438093012a02d40ff8481063e0c9c125810f042a156428a8587086a118407f833907a1051611d8237028a024c04a80b503fe1204193810f0ae614542c3843508c2023602b808c828b0bd4167831f064207fc242815880df0b541678321030208ec11b8177084e0514243809d00de043c27a85590a2a162421a858501e20a7c2dd417784b6096411d8237047215e40ec8141001205dc0d042d5847608dc11c8093012a109c2bc8141056e043a0ccc039046e066419f8298839f04f42e741998072073c0928237046608e41678299012e0e4c1c882af05aa0e5408781b50ac607dc0a3819906510e4e11d82370a7613f406c834909c10e4611d8237036a156214cc3910532153a1c8c1b5037a15ba0e7c095059e0cfc0e74159847608dc0ac8572839f08dc0e781bd053306e429941cf846e153c0da856e807308d411b80390a9a08d411b8360807308d411b823b0b0608e42ce812509e60e442cd81cf053206840878039008d0e4611a82370ba615b41c881b90b490e4611d8237046a160c11c859d055e13542d382df0b510d860da856c868f06840d18327013a080218cc239046a167c11c823503721592187c1a103460c941c8411d847608e408e430d8b8e05e42e0430b8372165a17dc5690ad60b7c2b04159847608dc0ac417b82f6170a15fc18d02f216ca115c53f05be150209dc30b061a097a046c0ff0632021c046831505f504762b8857f05be160200bc017023a0d1c09d41c1847208d42b281b50a9106460da8542831f157c16f855c82b3161c16f8588827b17440ac85bf027a0c3c2e882bf0ba608ec11a85cb0b6e078408e839306c207040c885b4827b17440ac85bf0456063c09e422b8ba205642df822b027b04f42e6422b8ba617440ac85bf057e08ec11a822b073a0d840e0830f829e04c2115c4f9045505660ac830f06c20dfc1b580110b69011e023800a89f3079c2db44f3847608dc11c82350b3a04fc2c142fd86760bf2187c23b046a062c15f81c0845708dc11a822a823b08dc11c82d1023908ae187822a89e30cfc12544e785da08fa272c01f005d0ef60558029077910fe05a824c85af0bcc0ff42d585ae0b541944075804e00a403a843e89b30cec18142fd85da0bf226ac2ed094b04fc1bd8485813a043a241c13f079d120617681fe88f3035423c80d9093d035607180db08d501060058041003e035220dc4a101c6132a00dc02f0036008408743d7864a0c7416543bb816a0bd619e82ce8583032c0648626839b0bc40e6427585ea0b02012c275004904e608c813881ef0eec1eb80f70a1d0f5e07780fd09e503de07b84ea81e703cc1eb80f701fa13a21ebc4f101de140a0cbc19707ae062c0c8817b0bd10f1615183c5024d0f6606380cb0c710f5e1eb817d031a19b21ebc5f102f217ea107c099041d0f5607780fd09f10f2e32f80c90c5503ce24984a501e612021ddc4ab092a03cc24143af832205ec2fb4399802607a41cc43778242047c0b3436d83a208c21aec21d02d50d4e058803b043e0eba120c32b048109b61368510869f0d3c29080d909c90926124869683eb02c40fa433986aa08f2162c1bf036e1432161c2c301b6036429242c389b2038c2734299864e0ce4121423d866e044a0abc23d058a0b0c350415582ae05542ef4175853205d20d6c4db035a13520f6c125023e07b2038c0ff00e10bee1b682fa84db086c28441c984da0a3a038c057015a089c0e4837706f20d4c1ae80708717024c0fe4083845a093a038c08300e10ce609f81cc84870adc121433586d2044a18dc125024207e2182c093077507360e681f885cb02d40c041ad835a13420a9c6930cde054c341424985f21a4a0fac3350491018603081f480e700a403942218122083a094c2210251055634181550cdd0b0603780ec854f029c0e4408980fe0e9c18240838112020a0c9c3370325) (ReplayFast.packedGroup 6 0xabc0d0411d823a129a094c0dd0a1503e607c84a88043037406b84d280270084009802e824f0364236411d888e04a42564113892a0364237410188fa036425140f9857a038c05d404381c2010a064c0dd0a5d027e04f841e818f0c4c0ba80d0817702ec24a409f81ba10ba021c41d01c6107a012c41b01c20374296401382c20b24009809f08360094021409f82c20c02043c4b701ba148203dc0e101c61262022c18d0022045a021c161008601ec31f80c7008901ee0b0804300f61904063866480f705840af80f9008619e4043814f002601ec06386370316049c1c1836505c20b4c312407b80f6049c1c1836505c20b4c3224087810e0994131811c810f021c34040438192032c0af8161029e004c16086290c1e027c317862d0d5a01ec021839881f3040408980f909d9044e080811309d90406080811d8c66044e06380c90ca9040631e80f981921a8c0f4862081cf035c06e84d681bf08c4117820703e103060d58516815f038406b80ae8177038428640af81ba1372009c0130143196c027c04f0bcd005e0db8016813f099c130866480f701140c5865d019218a2022c663019218b2009c0a105f2188c050804500260be40658261013e05840a7864f0492015403d836b0d4901ee0a7837d06fe01ec1a2828304a609a405d863d01ce1802050c1610c9a01140b0814f0d46099c1698621002607a402a82b9025603e41a8404582be058433c815f0ca2057c17c867c804b009430083490c3e011204fc16102ad026e06280c10046034a04cc2ef078d021603e80848113086c044409781c2038c251409584b60a42048c5f302a217b2046c1b706a5022e0c586aa810f099413082670d4d01d607e810080df110407d852c80d701ac1d78689031217f2035c6950c1205f4346406984ba0a32023c3c9004a09d2021c25504a6010c14082d905b60f12021c255076a0ecc1c283b9024e0b741514039874e0c4200bc1b90989002e2e980390016005c02382cf01260254021806b00d20e540d18327056e0acc09081fd03aa097a035c0430016011c1678097012a024c01c824b045a005c119806f081e01ac03a8327048607540fe407582760ca41ca82f1013501be021800b008e00e4125822d002e06e40da83b10a8e120c1a74043801600e4023824b045a08ec021851301ba12ba021c00b008e0b3c05a80930496085400b813d0ba608ec02183c90902063c037851d0b261194046843a80df08ec0458087062a0b7c28d8463087213dc0788158808701d42e980390016011c125806f059e025c0498091002e08ec11981210142010c0da822b084e04ec10981d503ee027a021c00b008e00e4125822d002e0bf404c804281430b3c04b824b047608cc0c782ed02ca08240ea809f85560ca203ac00b002e174c11d807505da0e9204cc15d025d010e2e980390016011c125806f008501d604c818e80df081c03740478072002c00b831f00ea011c19f823b013e144c2bb80df095d027e11d85d300160cf4023818f067e02660dc859105be163a03ac22d076e024c1264047802e011c036c321063e1292023c039002e0c7c18d806b00160cfc19e804680d7096c0a38180808f0a2c0e74017801608e400b8047067a0cfc2d081b90ad1011e00580390ba608ec11c824b045a011c08e8557037206d42be853905120b1a023c00b0072092c11680170472011c2cc8561037206442cb82af05120b32023c00b059e025401c85d30472053403681a5072a0abc1614043857e05ec2de4017801600e42e9823b0472010c02382df002e0b3c04a858100d20e5200bc5d3008e0b7c0058239067e005c2b54069829a01b2023c00b007208ec11c80470ae208b4125833f0afa06e42ab40478086002c01c8239008e08b40f6824b049a084419f8091012a05bc0d4810f00d2159c12f81bd028214c2034c239036a06e41e1854a808f002c11c8561008e0cfc18540478472147c0458087062a092c167821508ce02d401d843d01fe0cd2021c2f7001600e42e982390642092c11682fb023a0abc185801785be06e42d1400b80d2002c09e85cf02c201442d8400b80d6174c01c800b002e01b403481a103460c9c157809d06f60c6200bc00b00d601a411c8235002e010c09f81f10b29010e00b806b047208d40898595001607c200bc00b00d601a401c8233047208d4092801702ce02642ca81d303a2090c0d0810f02e2082c04a809f0141005e092800b00d601a401c813d047208d409f81410b2a0744121825f02de0e5404a809d0aca0c340b084bd00ea16bc0bc85ac801701ac0348039047208d408f814d002e011c09f81430b2a074c0e8800b048605c40218394808f047c11c8235013216540e981d103d6090c187810f02e2011a00bc14d00d2053c09e85d3047608e405785cf02ba16c42e580170b8902be0b185ce813307540c0406f8b6e07842e5406d8b7e07740f185cb040e1732035c23b046a01ac2598079086e08ec11a851701f616e2035c23b046a105411c857b00d200e409e806f00da156c03581610b82062c2ea406d827a173c1028239046a08ec2bd857501320194036802c8133174c11c8235047615ec240858b05be1632037c23b046a105411c857b02be04cc035c1cb039a02bc0fd832305e60264035825f02e6084a034c23b046a01a429e806f026205da037c06f027a))) (q (ReplayFast.packedGroup 6 0x4c25f409385de0e92047c22906d20a9a046c24701410026056800881030f3c3008312803f009404084c7067e0c0c00f408188a2123c03e84cf065e02342554073865e0d7200cc29f0031019e051808080bb008c0694013845a004a02ac22d09e101261ba80488017002c02e405180160e82027c00b0681012600583628083002c047402d80160d2a009c041063e0c74009401d8126127406b84da80330cb41b74013876e072c107400f805a0074249400981fe08f2002c019016e02a404e82f70012001407b80f0800b0c7c0278004801302a404e82f7000a037400480f700a2004c024800f00e602e2028c09d05ee03dc2ec80b900a201ca004c00500aa002405b831f00cd01ce05e80b7063e02a404e8601016604a406e84eb00e610b4173850701d2061c0fa40b9856a001205bc303000902a6002833f06050276002801909b212ac06e850e80eb0cfc03a409589be035c2514083867e0ec203ac0b50105000e04e80eb000501b603a813f00da0c240874075827e0c8403a4041845a072c020824f06460882045c08b012900b600e802c808702e4021409f81f2114c10f84c8813702440694099883211ec07f846a812f024404f409584da1152045c0950116117a04ac219045214a2045c21708b1021e04b80c9099901ee221803b08dd01d618282ce80df01bc1138225095901be2298223088d00d601a849a80ab0ac404f401f8942036423d400f803e003a027c2b100ce002404f402f81ea01540274017802e00ba00ac0b9002901ae139809a805b140c13d8500803f06dc060401d803a01ba00dc02d003e0e7c00d8001006e031c035401d84fe0074296406f803a127a02ac0fb01de10a2027c0d501e90086027841f0042127a027c07500dd00ce1ec83ca805f12a40df84a6804303fc265401d84fa09e4250401b8002006200ac0a906e5003e05b850a800b00840894001803a0154164802f0196003c1e3800105ca058c1448231002a006c00280f70116065200ac01500350076164800102c607c400781f305ca0a141eb801d018a01ea00ec0df03e5005633b867d03ce1862007c2c9005e032c016801d00aa03b40008161002a0a240078247009d00be16480550562027c004806701ca0ad200dc0e700361262000c10b0001006e06c8472800300bc00a80330592000406580990036081404a808705960cfc07980fd0cb618ac0668127017d03f601980cb01320814017801501e6044432d40f3801e03cc07e80cc8223037406b81ac81fb03f40dd83be81fb0f5407e83cc80370abc00d400185620004017410b8676015417f40b3894e02cc24a40f581ea10ca06ac0d5084501ee043807a817f124c26880bf09d103e610e80f881eb128c07a84ee81f308a4226404580be0112078c11d092901ee14e807a818b0db41174023864e0c8417f400380460312000c003000103560788488816f06c42824005800a02dc0f281e70cad02de32981e90cc1001630b861303c61852000c0050001015618f8327059500d606c8474801f1a0c31a8119016e09ac34b85fd0c3a1a54321864b006a003c131829700aa0b4c122409981320a4413783c6819b06bc0dd84b280cb02d40328076809301241d4403980fa0c1c01c40a7814e051421240cb803e0f0205dc25b051d028e139828e80c30ba4030409381b2037423b4085814a08a40424041845a093c04983b680030004020409f80020f4a033c00100cd02460008184810f000415540818002044203dc00104bd001e10b800680d3038406a400b8016172202ec10b00b9011607f81928087028c1204037815e11e2018c07b010d006605d80dd01f10046021809e800f05a40664001823e000433e80690122194409d86190c8e04f40078058800301a4091801100021a343478659027610c430d864904c60e1c1f740018002099c13286a4800301a40c1812101960004343869502a2066c022840d06fa04c41a180190c2218ea000c06903060f6c01b8011022a0484091812502561a0c003811b081a0e3c1c4834706fa10440968117038a04dc0004007824204ac341829500d2060c0408007023e0974092812f029e054c09a80310822139c148412f83060f6c01b8011022e0df41c4816d027210440978250825701a40c1812b035e01141c083b903661ad2095c183023610341c4812b06fa104c0de80448197004409081250d0a1a6c348815103360dac1c6811a8123099c131867a80d3048c2fb81210be6032c303809102820bdc0a180690bfa04ac0cd83ec8123048408f80910bf9050e2f380fd0279050608f85ed0c16049430181410732178a065c2770bce0c0430582f901960fd20a0c2d10c1502060a0837707d6037406b808107ed050608f812102a904ee08f81250bde19f431181df0d3904ae0908123025504ce199827b0779020604082b1026502061fc840b010204c41fe83fb02460f7c01d82290bf205a40e3820d0801020609d840307f604cc04080ab0281020610a810902620ff401f823b0242048c09283df00fa02141ab83710536020402d8401038e084c191820107fe017c0a0c2e507b904ee09883fd07f606ac058813b042a0fe4205832f02d60e8c1ac83df010b00ec042413d87f6047c091819682770fec08f812302fd04ce1f480e1081104c615d8121024601240d3412f8242049403281fa8257) (q (ReplayFast.packedGroup 5 0x1400080090022022c0198019006a0094003807f07360ab41e84009800601b40058009016a020403180768017004c00581b90bfa00ec22b845d0266105a005c013003a00cc014803b0036175a000c0150002002c00b863103aa075c04b8008802b0194000c00100230384009400180020044116843e80230064019822900760294018800b06560b7c01c802c8003000c0058001002a0282000c013000204cc00840138946003422284950026122a000c00100810036000800c801f0004007403d80020b12018c0010061002e000800a80230004008403780020a4a01ac0010a3100ce000845a805f0004295402d800213ea012c0010a4d00860008404803f0004203401d800210ba00cc0010a5d005600080208017000c01240098006012c00c801d00fa002c08480a5006e11ac080801508ee020c238803f000a01ec004802f0092026402d8420802b012c005810100d20f8c1f0801d002a0062005c019003a002c06c8094803b012c022401980960062005c04b01b603641f383e50016005400e400b8096036c00682e500fa0c1c05280030096007c19580db001a00f406c83e707ca1074021801d0106125c154800b08fe00b41ab8032805b000c00f832b005a0b8c023803480970004057402d860e04341b3802d019e0412022c44301b2111200cc48b01b211a2001c001006e0c0400c8001008a0a1c02582eb00060172025c091013601ac1778002808b02ec033404181ba0384292400180020132019c085000900be01d808e80471394019401785ee0232006c4cd002e107c055800d096e127c227848d0662015c113807100fa0d7c053801f06ae030c01b834905de12d401f8050802f113c0178023003e127c19b848d014a003425b84cd044e005c01c402f8046007c00684b705be1332011c48d077613141f983f1002a133200bc03b09510036266800d098a02c4254801700e60e8c1ac844f010a1232006c023089e0104260822d099a12a401782a103b600ec01b849f099a0cc4052848d00fa021401c808f06ae0d6c1b3834d0692040c25a85e5007e06ac02c800d00a5010625484cd00fe00dc1e8835706e2001c1a484b4805f12a401d849f0662029404484c1045a1a7a011c0090951006601180d08027029401d8018801300bc04f800908a6085c009844a801300bc11482190012130a017c06f089208a425c4009813e0024009c44501c6015422740098452027c0048075010d0026251820300260854211802f001201f4248402f8846128c01780410126007a020c04b008900be01780a08013017c08380a50082013c1bc83970012007c04981ef0912070c03040138986) (ReplayFast.packedGroup 2 0x20374071800c800300440198003000200bc00f8021005a0a9400c40038002000c01e802e800706e400240018006009c03c80030002004c00380290855001e01580128007000c0008007006e008c0094007800200dc00785e08003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10766 : (runProg 5 (evenMask 217) (s10766,get4 s10766 0) p10766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h44 h72 h82 h86 h88 h90 h94 h102 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u92 := (R u94 (R u90 (R u82 Z1325 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u122 := (R u94 (R u90 (R u82 Z1332 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s10766 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2241,(R Z4536 u96 96),(R (R (R Z7020 u70 70) u104 104) u118 118)⟩,⟨(R u15 Z634 15),Z2668,(R Z5237 u84 84),(R Z7766 u118 118)⟩,⟨Z1414,(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z5714 u96 96),Z1414⟩,⟨Z1930,Z3635,(R Z5827 u126 126),Z1930⟩⟩,⟨⟨(R u65 Z118 65),Z2364,(R Z4935 u84 84),(R (R (R Z7164 u44 44) u74 74) u108 108)⟩,⟨(R u79 Z757 79),Z2770,(R (R Z5266 u84 84) u96 96),(R (R (R Z7846 u44 44) u108 108) u118 118)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u127 Z3250 127),(R Z5735 u96 96),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2024 u104 104),Z3758,Z5860,(R Z2024 u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R u127 (R u79 Z2446 79) 127),Z5054,(R Z7396 u122 122)⟩,⟨(R (R Z965 u81 81) u84 84),(R u24 Z2872 24),(R Z5304 u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1797,Z3317,(R Z5767 u126 126),Z1797⟩,⟨Z2051,Z3847,Z6559,Z2051⟩⟩,⟨⟨(R u15 Z531 15),(R u49 Z2544 49),(R Z5167 u78 78),(R (R Z7684 u92 92) u122 122)⟩,⟨(R u24 (R u8 Z1201 8) 24),(R Z2989 u26 26),Z5468,(R u24 (R u8 Z1201 8) 24)⟩,⟨Z1854,Z3460,(R Z5796 u102 102),Z1854⟩,⟨Z2146,(R Z4193 u84 84),(R (R Z6875 u44 44) u108 108),Z2146⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2327,(R Z4544 u96 96),(R (R (R (R Z7029 u44 44) u70 70) u108 108) u118 118)⟩,⟨(R u15 Z731 15),Z2690,(R (R Z5246 u84 84) u126 126),(R (R (R Z7798 u44 44) u104 104) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u63 Z3140 63),(R (R Z5720 u96 96) u102 102),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z1934,Z3642,(R Z5831 u126 126),Z1934⟩⟩,⟨⟨(R u8 Z158 8),Z2368,(R Z4990 u126 126),(R (R Z7336 u92 92) u104 104)⟩,⟨(R u15 Z762 15),(R u63 Z2826 63),(R (R Z5282 u84 84) u102 102),(R u15 Z762 15)⟩,⟨Z1735,(R u127 Z3263 127),(R (R Z5746 u96 96) u126 126),Z1735⟩,⟨Z2029,Z3763,(R Z5865 u126 126),Z2029⟩⟩,⟨⟨(R u79 Z346 79),(R Z2479 u44 44),(R (R Z5066 u78 78) u84 84),(R (R (R Z7607 u44 44) u89 89) u108 108)⟩,⟨(R u24 Z977 24),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z5309 u84 84) u126 126),(R u24 Z977 24)⟩,⟨Z1809,Z3325,Z5775,Z1809⟩,⟨Z2104,Z3863,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2104⟩⟩,⟨⟨(R u79 Z551 79),(R u49 Z2598 49),(R (R Z5210 u84 84) u93 93),(R Z7741 u104 104)⟩,⟨Z1366,(R u63 Z3037 63),(R Z5598 u96 96),Z1366⟩,⟨Z1873,Z3517,(R Z5805 u102 102),Z1873⟩,⟨Z2156,(R (R Z4212 u84 84) u96 96),(R Z6993 u70 70),Z2156⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2345,(R Z4600 u102 102),(R (R (R Z7063 u44 44) u74 74) u108 108)⟩,⟨(R u79 Z742 79),(R (R Z2697 u84 84) u114 114),(R (R (R Z5257 u84 84) u93 93) u126 126),(R (R (R Z7818 u44 44) u104 104) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z3200 u30 30),(R (R (R Z5724 u96 96) u102 102) u126 126),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z1940,Z3690,(R Z5836 u126 126),Z1940⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z5010 u96 96),(R (R Z7357 u44 44) u108 108)⟩,⟨(R u15 (R u8 Z767 8) 15),(R u127 Z2841 127),(R Z5287 u84 84),(R u15 (R u8 Z767 8) 15)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),(R u63 Z3268 63),(R Z5755 u102 102),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R u8 Z2039 8),Z3794,(R (R Z6011 u44 44) u108 108),(R u8 Z2039 8)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z2505 u104 104) u108 108),(R (R Z5071 u78 78) u84 84),(R (R (R Z7647 u44 44) u92 92) u108 108)⟩,⟨(R (R Z1177 u85 85) u88 88),(R u49 Z2920 49),(R Z5454 u96 96),(R (R Z1177 u85 85) u88 88)⟩,⟨Z1819,Z3420,Z5783,Z1819⟩,⟨Z2115,Z3875,(R (R (R Z6683 u44 44) u108 108) u118 118),Z2115⟩⟩,⟨⟨(R Z588 u44 44),(R u113 Z2623 113),(R Z5214 u84 84),(R Z7750 u104 104)⟩,⟨Z1400,(R u127 Z3056 127),Z5615,Z1400⟩,⟨Z1912,Z3589,Z5817,Z1912⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z4241 u84 84),(R (R Z6999 u70 70) u118 118),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2357,(R Z4922 u84 84),(R (R (R Z7132 u44 44) u74 74) u108 108)⟩,⟨(R u79 Z747 79),(R u113 Z2738 113),(R (R Z5261 u84 84) u96 96),(R (R Z7828 u104 104) u118 118)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 Z3242 63),(R Z5729 u96 96),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z1944,Z3733,Z5841,Z1944⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u15 Z2420 15) 63),Z5034,(R (R Z7389 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u127 Z2850 127),(R (R Z5297 u84 84) u126 126),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,(R u63 Z3274 63),Z5762,Z1783⟩,⟨(R u8 Z2046 8),Z3813,(R (R (R Z6475 u44 44) u92 92) u108 108),(R u8 Z2046 8)⟩⟩,⟨⟨(R Z483 u26 26),(R u113 Z2530 113),(R (R Z5143 u78 78) u96 96),(R (R (R Z7662 u44 44) u92 92) u108 108)⟩,⟨(R u24 (R u8 Z1190 8) 24),Z2966,(R Z5458 u96 96),(R u24 (R u8 Z1190 8) 24)⟩,⟨Z1830,Z3452,(R Z5791 u102 102),Z1830⟩,⟨Z2135,Z3885,(R (R (R Z6824 u44 44) u92 92) u108 108),Z2135⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z2664,(R Z5219 u84 84),(R (R Z7760 u44 44) u108 108)⟩,⟨Z1404,Z3086,Z5648,Z1404⟩,⟨Z1925,Z3618,Z5823,Z1925⟩,⟨(R Z2236 u108 108),(R (R Z4472 u93 93) u96 96),(R Z7012 u70 70),(R Z2236 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2295,(R Z4540 u96 96),(R (R (R Z7022 u44 44) u70 70) u108 108)⟩,⟨(R Z694 u30 30),Z2670,(R (R Z5238 u84 84) u102 102),(R (R (R Z7777 u44 44) u104 104) u108 108)⟩,⟨(R Z1470 u30 30),(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z5715 u96 96),(R Z1470 u30 30)⟩,⟨Z1931,Z3637,Z5828,Z1931⟩⟩,⟨⟨(R u65 Z126 65),Z2365,(R (R Z4936 u84 84) u126 126),(R (R (R (R Z7166 u44 44) u74 74) u108 108) u122 122)⟩,⟨(R u15 Z759 15),Z2774,(R (R (R Z5267 u84 84) u96 96) u126 126),(R (R (R Z7847 u44 44) u108 108) u122 122)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u127 Z3253 127),(R Z5738 u96 96),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2025 u104 104),Z3759,(R Z5861 u126 126),(R Z2025 u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R u127 (R u79 Z2447 79) 127),(R (R Z5058 u78 78) u84 84),(R (R (R (R Z7469 u44 44) u85 85) u104 104) u108 108)⟩,⟨(R (R Z966 u81 81) u84 84),(R u24 Z2875 24),(R (R Z5306 u84 84) u126 126),(R (R Z966 u81 81) u84 84)⟩,⟨Z1798,Z3318,Z5768,Z1798⟩,⟨Z2083,Z3848,(R Z6563 u118 118),Z2083⟩⟩,⟨⟨(R u79 Z544 79),(R u49 Z2546 49),(R Z5170 u78 78),(R (R Z7685 u92 92) u118 118)⟩,⟨(R u24 (R u8 Z1202 8) 24),(R u63 Z3024 63),Z5483,(R u24 (R u8 Z1202 8) 24)⟩,⟨Z1860,Z3462,(R Z5802 u102 102),Z1860⟩,⟨Z2153,(R Z4195 u84 84),(R (R (R (R Z6896 u44 44) u70 70) u74 74) u108 108),Z2153⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2339,(R (R Z4552 u96 96) u126 126),(R (R (R (R Z7030 u44 44) u70 70) u108 108) u122 122)⟩,⟨(R u15 Z734 15),(R Z2694 u114 114),(R (R (R Z5247 u84 84) u93 93) u96 96),(R (R Z7801 u104 104) u118 118)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3162 127),(R (R Z5721 u96 96) u102 102),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z1936,Z3647,Z5833,Z1936⟩⟩,⟨⟨(R u8 Z160 8),Z2369,(R Z5002 u96 96),(R (R (R Z7338 u44 44) u92 92) u108 108)⟩,⟨(R u15 (R u8 Z763 8) 15),(R u127 Z2834 127),(R (R Z5283 u84 84) u102 102),(R u15 (R u8 Z763 8) 15)⟩,⟨Z1736,(R u63 Z3265 63),(R Z5747 u96 96),Z1736⟩,⟨(R u8 Z2034 8),Z3764,(R (R Z5935 u44 44) u108 108),(R u8 Z2034 8)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z2501 u104 104) u108 108),(R (R Z5068 u78 78) u84 84),(R (R (R (R Z7613 u44 44) u89 89) u104 104) u108 108)⟩,⟨(R u24 Z988 24),(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z5310 u84 84),(R u24 Z988 24)⟩,⟨Z1814,Z3327,Z5776,Z1814⟩,⟨Z2110,Z3866,(R (R Z6655 u44 44) u108 108),Z2110⟩⟩,⟨⟨(R u79 Z555 79),(R u49 Z2610 49),(R (R Z5211 u84 84) u96 96),(R (R Z7743 u44 44) u108 108)⟩,⟨(R (R Z1390 u89 89) u92 92),(R u127 Z3045 127),(R (R Z5599 u96 96) u102 102),(R (R Z1390 u89 89) u92 92)⟩,⟨Z1894,Z3553,(R (R Z5806 u102 102) u126 126),Z1894⟩,⟨Z2167,(R Z4216 u84 84),(R (R Z6994 u70 70) u104 104),Z2167⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2347,(R Z4612 u102 102),(R (R Z7108 u74 74) u92 92)⟩,⟨(R u79 Z743 79),(R (R Z2699 u84 84) u114 114),(R (R Z5258 u84 84) u96 96),(R (R (R Z7824 u44 44) u104 104) u108 108)⟩,⟨(R Z1629 u30 30),(R Z3201 u30 30),(R Z5725 u96 96),(R Z1629 u30 30)⟩,⟨Z1941,Z3699,(R Z5837 u126 126),Z1941⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z2401,(R (R Z5011 u96 96) u126 126),(R Z7361 u122 122)⟩,⟨(R u15 Z768 15),(R u127 Z2846 127),(R Z5288 u84 84),(R u15 Z768 15)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R u63 Z3269 63),(R Z5756 u102 102),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u8 Z2040 8),Z3795,(R Z6071 u70 70),(R u8 Z2040 8)⟩⟩,⟨⟨(R u8 Z375 8),(R u49 Z2515 49),(R (R (R Z5072 u78 78) u84 84) u126 126),(R Z7648 u92 92)⟩,⟨(R (R Z1179 u85 85) u88 88),(R u49 Z2921 49),(R (R Z5455 u96 96) u102 102),(R (R Z1179 u85 85) u88 88)⟩,⟨Z1821,Z3434,Z5784,Z1821⟩,⟨Z2116,Z3879,(R (R (R Z6687 u44 44) u108 108) u122 122),Z2116⟩⟩,⟨⟨(R Z590 u44 44),(R u113 Z2624 113),(R Z5215 u84 84),(R (R Z7752 u104 104) u118 118)⟩,⟨Z1401,(R u127 Z3061 127),(R Z5623 u102 102),Z1401⟩,⟨Z1917,Z3613,Z5818,Z1917⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z4243 u84 84),(R (R (R Z7004 u44 44) u70 70) u108 108),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2358,(R Z4924 u84 84),(R (R (R Z7147 u44 44) u74 74) u108 108)⟩,⟨(R u79 Z748 79),(R u113 Z2743 113),(R (R Z5262 u84 84) u96 96),(R (R (R Z7835 u44 44) u108 108) u118 118)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u63 Z3247 63),(R Z5730 u96 96),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z1978,Z3741,Z5843,Z1978⟩⟩,⟨⟨(R u8 Z262 8),(R u63 (R u15 Z2421 15) 63),(R Z5035 u126 126),(R (R (R Z7390 u44 44) u108 108) u118 118)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u127 Z2852 127),(R Z5298 u84 84),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,(R u127 Z3295 127),Z5763,Z1787⟩,⟨(R u8 Z2048 8),Z3823,(R (R Z6487 u92 92) u118 118),(R u8 Z2048 8)⟩⟩,⟨⟨Z512,(R u113 Z2531 113),(R (R Z5145 u78 78) u96 96),(R (R (R (R Z7668 u44 44) u92 92) u104 104) u108 108)⟩,⟨(R u24 (R u8 Z1192 8) 24),Z2968,(R Z5460 u96 96),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z1831,Z3455,(R Z5792 u102 102),Z1831⟩,⟨Z2136,(R Z3938 u102 102),(R (R Z6843 u44 44) u108 108),Z2136⟩⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z2665,(R Z5220 u84 84),(R (R (R Z7761 u44 44) u108 108) u118 118)⟩,⟨Z1411,(R Z3096 u44 44),(R (R Z5660 u93 93) u96 96),Z1411⟩,⟨Z1927,Z3620,Z5824,Z1927⟩,⟨(R Z2237 u108 108),(R (R Z4520 u96 96) u102 102),(R (R Z7014 u70 70) u118 118),(R Z2237 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2319,(R Z4541 u96 96),(R (R (R Z7027 u44 44) u70 70) u108 108)⟩,⟨(R Z695 u30 30),Z2679,(R Z5244 u84 84),(R (R Z7782 u44 44) u108 108)⟩,⟨(R Z1471 u30 30),(R u63 Z3127 63),(R (R Z5717 u96 96) u102 102),(R Z1471 u30 30)⟩,⟨Z1932,Z3639,Z5829,Z1932⟩⟩,⟨⟨(R u65 Z130 65),Z2366,(R Z4980 u96 96),(R Z7329 u89 89)⟩,⟨(R u15 (R u8 Z760 8) 15),(R Z2776 u22 22),(R Z5275 u84 84),(R (R (R (R Z7848 u44 44) u108 108) u118 118) u122 122)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u127 Z3254 127),(R Z5740 u96 96),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2027 u104 104),Z3760,Z5863,(R Z2027 u104 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z2477 u44 44),(R (R (R Z5062 u78 78) u84 84) u96 96),(R (R Z7575 u89 89) u92 92)⟩,⟨(R (R Z967 u81 81) u84 84),(R u24 Z2878 24),(R Z5307 u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1799,Z3320,Z5770,Z1799⟩,⟨Z2087,Z3854,(R (R Z6583 u44 44) u108 108),Z2087⟩⟩,⟨⟨(R u79 Z545 79),(R u49 Z2547 49),(R (R Z5171 u78 78) u126 126),(R (R Z7686 u92 92) u122 122)⟩,⟨(R Z1259 u26 26),(R u63 Z3025 63),Z5491,(R Z1259 u26 26)⟩,⟨(R (R Z1865 u104 104) u108 108),Z3463,(R Z5803 u102 102),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2154,(R (R Z4209 u84 84) u96 96),(R (R Z6897 u70 70) u74 74),Z2154⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2343,(R Z4592 u102 102),(R (R Z7032 u70 70) u118 118)⟩,⟨(R u15 Z737 15),(R (R Z2695 u84 84) u114 114),(R (R Z5255 u84 84) u93 93),(R (R (R Z7810 u44 44) u108 108) u118 118)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 Z3164 127),(R (R Z5722 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z1937,Z3661,(R Z5834 u126 126),Z1937⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z2375,(R (R Z5003 u96 96) u102 102),(R (R Z7341 u92 92) u118 118)⟩,⟨(R u15 Z764 15),(R u127 Z2837 127),(R (R (R Z5284 u84 84) u102 102) u126 126),(R u15 Z764 15)⟩,⟨Z1737,(R u63 Z3266 63),(R Z5750 u96 96),Z1737⟩,⟨Z2035,Z3765,Z5991,Z2035⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z2502 u104 104) u108 108),(R (R Z5069 u78 78) u84 84),(R (R (R Z7624 u44 44) u89 89) u108 108)⟩,⟨(R Z1046 u22 22),(R (R Z2910 u88 88) u104 104),(R (R Z5311 u84 84) u126 126),(R Z1046 u22 22)⟩,⟨Z1817,Z3395,Z5779,Z1817⟩,⟨Z2112,Z3868,(R (R Z6675 u44 44) u108 108),Z2112⟩⟩,⟨⟨(R u79 Z556 79),(R u113 Z2621 113),(R Z5212 u84 84),(R Z7746 u118 118)⟩,⟨(R Z1393 u89 89),(R u127 Z3050 127),(R Z5606 u96 96),(R Z1393 u89 89)⟩,⟨Z1896,Z3560,(R Z5807 u102 102),Z1896⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z4224 u84 84),(R (R (R Z6996 u44 44) u70 70) u108 108),(R (R Z2183 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨Z88,Z2348,Z4636,(R (R Z7114 u74 74) u92 92)⟩,⟨(R u79 Z744 79),(R u49 Z2706 49),(R (R (R Z5259 u84 84) u96 96) u102 102),(R (R (R (R Z7825 u44 44) u104 104) u108 108) u118 118)⟩,⟨Z1659,(R u63 Z3235 63),(R Z5727 u96 96),Z1659⟩,⟨Z1942,Z3703,Z5839,Z1942⟩⟩,⟨⟨(R u1 Z200 1),(R u63 (R u15 Z2411 15) 63),Z5031,(R (R (R Z7378 u44 44) u104 104) u108 108)⟩,⟨(R u79 Z791 79),(R u127 Z2847 127),(R Z5289 u84 84),(R u79 Z791 79)⟩,⟨Z1770,(R u63 Z3270 63),(R Z5757 u102 102),Z1770⟩,⟨(R u8 Z2043 8),Z3799,(R (R (R Z6083 u44 44) u70 70) u108 108),(R u8 Z2043 8)⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2518 49),(R (R (R Z5139 u78 78) u96 96) u102 102),(R Z7649 u92 92)⟩,⟨(R Z1180 u88 88),(R u113 Z2952 113),(R Z5456 u96 96),(R Z1180 u88 88)⟩,⟨Z1822,Z3437,(R Z5785 u126 126),Z1822⟩,⟨Z2121,Z3880,(R Z6703 u118 118),Z2121⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R u113 Z2636 113),(R Z5216 u84 84),(R (R Z7754 u44 44) u108 108)⟩,⟨Z1402,(R u127 Z3063 127),Z5627,Z1402⟩,⟨(R Z1920 u102 102),Z3615,Z5819,(R Z1920 u102 102)⟩,⟨(R Z2212 u44 44),(R Z4248 u84 84),(R (R Z7009 u70 70) u104 104),(R Z2212 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2362,(R (R Z4926 u84 84) u96 96),(R (R (R (R Z7153 u44 44) u74 74) u104 104) u108 108)⟩,⟨(R u79 Z751 79),(R (R Z2750 u85 85) u118 118),(R (R Z5264 u84 84) u96 96),(R (R (R Z7836 u44 44) u108 108) u122 122)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 Z3248 127),(R (R Z5731 u96 96) u126 126),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2015,Z3743,Z5853,Z2015⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R u127 (R u79 Z2437 79) 127),Z5036,(R (R (R Z7391 u44 44) u108 108) u122 122)⟩,⟨Z917,Z2859,(R Z5299 u84 84),Z917⟩,⟨Z1788,(R u127 Z3296 127),Z5764,Z1788⟩,⟨(R u8 Z2049 8),Z3830,Z6539,(R u8 Z2049 8)⟩⟩,⟨⟨(R u15 Z518 15),(R u113 Z2532 113),(R (R Z5146 u78 78) u96 96),(R (R Z7670 u92 92) u104 104)⟩,⟨(R u24 (R u8 Z1199 8) 24),Z2971,(R Z5461 u96 96),(R u24 (R u8 Z1199 8) 24)⟩,⟨Z1847,Z3456,(R Z5794 u102 102),Z1847⟩,⟨Z2144,(R Z4080 u96 96),(R (R Z6851 u44 44) u108 108),Z2144⟩⟩,⟨⟨(R u15 Z621 15),Z2666,(R (R Z5221 u84 84) u126 126),(R (R (R Z7762 u44 44) u108 108) u122 122)⟩,⟨Z1412,(R (R Z3118 u108 108) u122 122),(R Z5712 u96 96),Z1412⟩,⟨Z1928,Z3632,Z5825,Z1928⟩,⟨(R Z2238 u108 108),(R Z4524 u96 96),(R (R (R (R Z7017 u44 44) u70 70) u104 104) u108 108),(R Z2238 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2326,(R Z4543 u96 96),(R (R (R Z7028 u44 44) u70 70) u108 108)⟩,⟨(R u15 Z730 15),Z2681,(R Z5245 u84 84),(R (R (R Z7789 u44 44) u108 108) u118 118)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u63 Z3128 63),(R (R Z5719 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z1933,Z3641,Z5830,Z1933⟩⟩,⟨⟨Z141,Z2367,Z4989,(R Z7333 u92 92)⟩,⟨(R u15 Z761 15),(R u63 Z2824 63),(R (R Z5281 u84 84) u102 102),(R (R Z7852 u118 118) u122 122)⟩,⟨Z1733,(R u127 Z3257 127),(R Z5744 u96 96),Z1733⟩,⟨(R Z2028 u104 104),Z3762,Z5864,(R Z2028 u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z2478,(R (R (R Z5064 u78 78) u84 84) u102 102),(R (R (R Z7592 u44 44) u89 89) u108 108)⟩,⟨(R u24 Z975 24),(R (R Z2907 u88 88) u118 118),(R Z5308 u84 84),(R u24 Z975 24)⟩,⟨Z1808,Z3324,Z5771,Z1808⟩,⟨Z2096,Z3861,Z6619,Z2096⟩⟩,⟨⟨(R u79 Z550 79),(R u49 Z2549 49),(R Z5172 u78 78),(R (R Z7736 u44 44) u108 108)⟩,⟨Z1341,(R u63 Z3036 63),Z5496,Z1341⟩,⟨(R (R Z1866 u104 104) u108 108),Z3465,(R Z5804 u102 102),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2155,(R (R Z4211 u84 84) u96 96),(R (R (R (R Z6977 u44 44) u70 70) u92 92) u108 108),Z2155⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2344,(R Z4596 u102 102),(R (R Z7056 u74 74) u92 92)⟩,⟨(R u15 Z741 15),(R (R Z2696 u84 84) u114 114),(R (R Z5256 u84 84) u93 93),(R (R (R Z7811 u44 44) u108 108) u122 122)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3194,(R (R Z5723 u96 96) u102 102),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z1938,Z3670,Z5835,Z1938⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z5009 u96 96),(R (R Z7342 u92 92) u122 122)⟩,⟨(R u15 Z765 15),(R u127 Z2840 127),(R Z5285 u84 84),(R u15 Z765 15)⟩,⟨(R (R Z1759 u102 102) u114 114),(R u63 Z3267 63),(R (R Z5751 u96 96) u126 126),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u8 Z2037 8),Z3773,Z5999,(R u8 Z2037 8)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z2504 u104 104),(R (R Z5070 u78 78) u84 84),(R (R (R (R Z7626 u44 44) u89 89) u108 108) u122 122)⟩,⟨(R u24 Z1133 24),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z5312 u84 84) u126 126),(R u24 Z1133 24)⟩,⟨Z1818,Z3418,Z5780,Z1818⟩,⟨Z2113,Z3874,(R (R Z6679 u44 44) u108 108),Z2113⟩⟩,⟨⟨(R u79 Z557 79),(R u113 Z2622 113),(R (R Z5213 u84 84) u102 102),(R (R (R Z7749 u44 44) u104 104) u108 108)⟩,⟨Z1399,(R u127 Z3051 127),(R (R Z5607 u96 96) u126 126),Z1399⟩,⟨Z1911,Z3579,(R Z5808 u102 102),Z1911⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z4228 u84 84),(R Z6997 u70 70),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2356,(R (R Z4910 u78 78) u96 96),(R (R (R Z7117 u74 74) u92 92) u122 122)⟩,⟨(R u79 Z745 79),(R u49 Z2707 49),(R (R Z5260 u84 84) u96 96),(R (R (R (R Z7826 u44 44) u104 104) u108 108) u122 122)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u63 Z3239 63),(R Z5728 u96 96),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z1943,Z3719,Z5840,Z1943⟩⟩,⟨⟨(R u1 Z201 1),(R u63 (R u15 Z2417 15) 63),Z5032,(R Z7380 u104 104)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u127 Z2849 127),(R Z5295 u84 84),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1774,(R u63 Z3271 63),(R Z5759 u102 102),Z1774⟩,⟨(R u8 Z2045 8),Z3810,(R (R (R Z6151 u44 44) u74 74) u108 108),(R u8 Z2045 8)⟩⟩,⟨⟨Z472,(R u49 Z2524 49),(R (R Z5142 u78 78) u96 96),(R (R Z7651 u92 92) u122 122)⟩,⟨(R u24 (R u8 Z1188 8) 24),(R u113 Z2955 113),(R Z5457 u96 96),(R u24 (R u8 Z1188 8) 24)⟩,⟨Z1825,Z3451,(R Z5790 u102 102),Z1825⟩,⟨Z2122,Z3881,(R (R (R Z6726 u44 44) u70 70) u108 108),Z2122⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z2647,(R Z5218 u84 84),(R (R Z7759 u44 44) u108 108)⟩,⟨Z1403,Z3071,Z5630,Z1403⟩,⟨(R Z1922 u102 102),Z3616,Z5820,(R Z1922 u102 102)⟩,⟨Z2229,Z4332,(R (R (R Z7011 u44 44) u70 70) u108 108),Z2229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2363,(R Z4934 u84 84),(R (R (R Z7158 u44 44) u74 74) u108 108)⟩,⟨(R u79 Z754 79),Z2767,(R (R Z5265 u84 84) u96 96),(R (R (R Z7844 u44 44) u108 108) u118 118)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u127 Z3249 127),(R Z5732 u96 96),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2016,Z3756,Z5857,Z2016⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R u127 (R u79 Z2443 79) 127),Z5043,(R Z7395 u118 118)⟩,⟨Z922,Z2871,(R (R Z5302 u84 84) u126 126),Z922⟩,⟨Z1796,(R u127 Z3298 127),Z5766,Z1796⟩,⟨(R u8 Z2050 8),Z3842,(R (R Z6551 u44 44) u108 108),(R u8 Z2050 8)⟩⟩,⟨⟨(R u15 Z519 15),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R (R Z5147 u78 78) u96 96) u126 126),(R (R (R Z7679 u44 44) u92 92) u108 108)⟩,⟨(R u24 Z1200 24),Z2977,(R (R Z5463 u96 96) u126 126),(R u24 Z1200 24)⟩,⟨Z1848,Z3458,(R (R Z5795 u102 102) u126 126),Z1848⟩,⟨Z2145,(R (R Z4148 u78 78) u96 96),(R (R (R Z6864 u44 44) u104 104) u108 108),Z2145⟩⟩,⟨⟨(R u15 Z622 15),Z2667,(R (R Z5236 u84 84) u96 96),(R Z7764 u118 118)⟩,⟨Z1413,(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z5713 u96 96),Z1413⟩,⟨Z1929,Z3633,Z5826,Z1929⟩,⟨(R Z2240 u108 108),(R Z4532 u96 96),(R (R Z7018 u70 70) u104 104),(R Z2240 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10766 ok10766)
