import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s20253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 860280998322323492) (lf 57728185999399) (lf 57728185999399)) (node (lf 53332555817045) (lf 891816085681651772) (lf 53332555817045) (lf 53332555817045)) (lf 3293461)) (node (node (lf 1155085) (lf 12482936890) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 122609103093816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040911015) (lf 3178845)) (node (node (lf 1677910023) (lf 8855446067257749012544) (lf 1677910023) (lf 1677910023)) (node (lf 516143) (lf 1099000918718709842) (lf 516143) (lf 516143)) (lf 16443662515) (lf 864786796906020910)) (node (node (lf 1319063) (lf 1004413776705437704) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 909808493555810324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445872513900345131228) (lf 8855401004873196158992))) (node (node (node (lf 2483101701) (lf 8265105201110486532124) (lf 2483101701) (lf 2483101701)) (node (lf 92919873962120) (lf 860280998456541222) (lf 92919873962120) (lf 92919873962120)) (node (lf 16980353243) (lf 990895279094595644) (lf 16980353243) (lf 16980353243)) (lf 3162407)) (node (node (lf 9731956875) (lf 14362001492) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 909835982755938374) (lf 1499191) (lf 1499191)) (lf 15906726091) (lf 3178857)) (node (node (lf 3825410057) (lf 9150566958536455831630) (lf 3825410057) (lf 3825410057)) (node (lf 1630279) (lf 8117197971152999383048) (lf 1630279) (lf 1630279)) (lf 7986798647) (lf 8855121781696298680336)) (node (node (lf 4362346525) (lf 860278797688422412) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 81370840432660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056431) (lf 95667712540696))) (node (node (node (lf 13355835527) (lf 138549740404776) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 105014501376038) (lf 3154468903) (lf 3154468903)) (node (lf 1843297) (lf 1098999263142838352) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 720655664502898824) (lf 138554572243056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 111057050402890) (lf 66524816023577) (lf 66524816023577)) (lf 16980484331) (lf 3309941)) (node (node (lf 14698111123) (lf 1080987063388209236) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 666609714423037964) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 140754200477940) (lf 105562780467216)) (node (node (lf 352291) (lf 1004418175020449804) (lf 352291) (lf 352291)) (node (lf 7852433429) (lf 846766895268331556) (lf 7852433429) (lf 7852433429)) (lf 17249050865) (lf 7896071238244798824472))) (node (node (node (lf 10268844169) (lf 9150666016837537234984) (lf 10268844169) (lf 10268844169)) (node (lf 7583834153) (lf 122606955855914) (lf 7583834153) (lf 7583834153)) (lf 1892515) (lf 3457359)) (node (node (lf 14161240211) (lf 8265069188806141919290) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 120959097602128) (lf 35738222026781) (lf 35738222026781)) (lf 7584194665) (lf 1080943082922860560)) (node (node (lf 121506572230805) (lf 9150666047623862812768) (lf 121506572230805) (lf 121506572230805)) (node (lf 15906611403) (lf 8707709956493916209164) (lf 15906611403) (lf 15906611403)) (lf 2072701) (lf 8855301925681393827856)) (node (node (lf 88859811120682653817520134) (lf 1004406080929234964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8120967253) (lf 990889780731052082) (lf 8120967253) (lf 8120967253)) (lf 3293443) (lf 8265105198911463276568)))) (node (node (node (node (lf 548869) (lf 138548935098396) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 909817291058266148) (lf 7046766629) (lf 7046766629)) (node (lf 51133398294557) (lf 7748542341442337062972) (lf 51133398294557) (lf 51133398294557)) (lf 3522845)) (node (node (lf 1206973497100812292) (lf 138550948364346) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12013838485) (lf 129755190755384) (lf 12013838485) (lf 12013838485)) (lf 1108016365720617126) (lf 3318163)) (node (node (lf 12282175639) (lf 981897974504915022) (lf 12282175639) (lf 12282175639)) (node (lf 1564847) (lf 1062972122370768988) (lf 1564847) (lf 1564847)) (lf 16309182643) (lf 1080977171206242382)) (node (node (lf 1269911) (lf 1004418174752014344) (lf 1269911) (lf 1269911)) (node (lf 62128917192721) (lf 1062930883168108564) (lf 62128917192721) (lf 62128917192721)) (lf 9335178535360133824700) (lf 8855446040869469945872))) (node (node (node (lf 1105927) (lf 9298167905236374257692) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 122606687027238) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 139103322218653) (lf 990900775847329862) (lf 139103322218653) (lf 139103322218653)) (lf 3326251)) (node (node (lf 11745222795) (lf 16643981396) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 122608834707526) (lf 135801968418983) (lf 135801968418983)) (lf 15772246187) (lf 3342697)) (node (node (lf 720660063086346376) (lf 9298167932724164952142) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12027736546106338197510) (lf 738665109437841416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712130743) (lf 8264843985735028801552)) (node (node (lf 10805813401) (lf 1004400582834143244) (lf 10805813401) (lf 10805813401)) (node (lf 133055538446547) (lf 1062930883168501780) (lf 133055538446547) (lf 133055538446547)) (lf 2023647) (lf 113259898847256))) (node (node (node (lf 1122313) (lf 8855301938875533361192) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 1098983323579875366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709958095008) (lf 9003002015344788996178) (lf 123709958095008) (lf 123709958095008)) (lf 3547567)) (node (node (lf 87970662170760) (lf 8855364992568851546158) (lf 87970662170760) (lf 87970662170760)) (node (lf 33539064487979) (lf 1004423676739420234) (lf 33539064487979) (lf 33539064487979)) (lf 7584211023) (lf 3219847)) (node (node (lf 1286173) (lf 1135039055815114836) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 6936714439023520940044) (lf 14698537163) (lf 14698537163)) (lf 17181909236) (lf 119856431841296)) (node (node (lf 1400995) (lf 76972794044428) (lf 1400995) (lf 1400995)) (node (lf 135804116164807) (lf 891802891542118436) (lf 135804116164807) (lf 135804116164807)) (lf 17249018081) (lf 7896134288639582126104))) (node (node (node (lf 1138699) (lf 11677630510) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 891817741525762098) (lf 1466419) (lf 1466419)) (lf 133056612319394) (lf 3260753)) (node (node (lf 15944596496403) (lf 9298167921729048674362) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953559227) (lf 6980100176) (lf 12953559227) (lf 12953559227)) (lf 140753663541484) (lf 783718705078321192)) (node (node (lf 121508719730837) (lf 122610311200831) (lf 121508719730837) (lf 121508719730837)) (node (lf 15906611341) (lf 1062926485121794060) (lf 15906611341) (lf 15906611341)) (lf 68726792364093) (lf 8043708236831480463376)) (node (node (lf 100616656707719) (lf 81370236452884) (lf 100616656707719) (lf 100616656707719)) (node (lf 1549304248956272724) (lf 909830483788398648) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3178761) (lf 9150593950447406153752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265069172313467502620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 1004418176631062564) (lf 3825541129) (lf 3825541129)) (node (lf 68725987057693) (lf 990895278289190972) (lf 68725987057693) (lf 68725987057693)) (lf 3490079)) (node (node (lf 9731940491) (lf 123158187999296) (lf 9731940491) (lf 9731940491)) (node (lf 16443220133) (lf 103360469008444) (lf 16443220133) (lf 16443220133)) (lf 13282196226605860044840) (lf 3514795)) (node (node (lf 12282159239) (lf 1135020364117213262) (lf 12282159239) (lf 12282159239)) (node (lf 106115624304800) (lf 129749620686943) (lf 106115624304800) (lf 106115624304800)) (lf 13724936101522781798484) (lf 1008926174237950042)) (node (node (lf 1237135) (lf 74773770788872) (lf 1237135) (lf 1237135)) (node (lf 1513271053890756624) (lf 846758099175309332) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 1007711) (lf 9298239956233342550032))) (node (node (node (lf 4764917767) (lf 105564391079976) (lf 4764917767) (lf 4764917767)) (node (lf 129204361715851) (lf 909832139229970470) (lf 129204361715851) (lf 129204361715851)) (node (lf 794719) (lf 111057654382666) (lf 794719) (lf 794719)) (lf 3277107)) (node (node (lf 13892968591) (lf 136353804124246) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220062870) (lf 108864469794886) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 68727060930661) (lf 3260781)) (node (node (lf 87971199090824) (lf 1008923970718318676) (lf 87971199090824) (lf 87971199090824)) (node (lf 13893165191) (lf 74773770469384) (lf 13893165191) (lf 13893165191)) (lf 16577781943) (lf 7084306408210998558736)) (node (node (lf 10805780625) (lf 891817738975625228) (lf 10805780625) (lf 10805780625)) (node (lf 1089990970954113170) (lf 747687703466000420) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9445859000902036996286) (lf 123155503644696))) (node (node (node (lf 9740061028098951421956) (lf 963862685006069800) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8781505959233624260750) (lf 1004411579963850794) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 843877) (lf 3260743)) (node (node (lf 5570207763) (lf 8265006136212335362102) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 1062960575552520266) (lf 138001394393259) (lf 138001394393259)) (lf 16175194287) (lf 3539325)) (node (node (lf 51129237020685) (lf 9150566962934502342742) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698504331) (lf 846753699786588172) (lf 14698504331) (lf 14698504331)) (lf 16980599019) (lf 138548129792016)) (node (node (lf 1315106069458231330) (lf 1062972117002059788) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1108007568553853078) (lf 1098968476817162276) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17248821441) (lf 9150512885654113337368))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 122607492530226) (lf 12550856883) (lf 12550856883)) (lf 7852630117) (lf 3195219)) (node (node (lf 10182981044251920580612) (lf 8855365002464456196160) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559197) (lf 129757338239056) (lf 12953559197) (lf 12953559197)) (lf 17181843692) (lf 11677491246)) (node (node (lf 8117414157133615939724) (lf 860277697908342792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 100949364644900102929432590) (lf 738671708118220820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 114852675792886373586534460) (lf 963849490866536464)) (node (node (lf 8486322024707362447522) (lf 81370840555540) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1794139) (lf 1062952873400696888) (lf 1794139) (lf 1794139)) (lf 3326217) (lf 8264898035527627112476)))) (node (node (node (node (lf 1335443) (lf 1008892084881096732) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 122606553202724) (lf 92919941079177) (lf 92919941079177)) (node (lf 12839492374438441861148) (lf 8117513251714218213436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3227941)) (node (node (lf 1171471) (lf 13825114190) (lf 1171471) (lf 1171471)) (node (lf 134153036513444) (lf 122608163815484) (lf 134153036513444) (lf 134153036513444)) (lf 7315742763) (lf 3228003)) (node (node (lf 1253401) (lf 9150548944137946316878) (lf 1253401) (lf 1253401)) (node (lf 140750441922720) (lf 1099008059235991647) (lf 140750441922720) (lf 140750441922720)) (lf 16980582645) (lf 7084234350616960499728)) (node (node (lf 1826959) (lf 1062972116733624328) (lf 1826959) (lf 1826959)) (node (lf 50033618214931) (lf 9002857866071852417044) (lf 50033618214931) (lf 50033618214931)) (lf 2105583) (lf 756688305919426584))) (node (node (node (lf 10134560903) (lf 119858042454056) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981793255562) (lf 945860936248999974) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1843423) (lf 1062964968028782672) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 5435957261) (lf 131956428636256) (lf 5435957261) (lf 5435957261)) (node (lf 31339772715033) (lf 1062972120894373958) (lf 31339772715033) (lf 31339772715033)) (lf 1639378441399517284) (lf 3482023)) (node (node (lf 10537361547) (lf 1008926169741606996) (lf 10537361547) (lf 10537361547)) (node (lf 1630345) (lf 990866690986868744) (lf 1630345) (lf 1630345)) (lf 66528306077753) (lf 8855193839290336739344)) (node (node (lf 15100813457) (lf 1004413776973873164) (lf 15100813457) (lf 15100813457)) (node (lf 64327672045651) (lf 90165322645540) (lf 64327672045651) (lf 64327672045651)) (lf 8658034753) (lf 7600878297068635340824))) (node (node (node (lf 92919001325703) (lf 1134999473396285480) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362461201) (lf 122606955659306) (lf 4362461201) (lf 4362461201)) (lf 942187) (lf 3244363)) (node (node (lf 12013707411) (lf 8043744286519220420662) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 1099000918181838922) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040911023) (lf 927831143100301328)) (node (node (lf 85837127663781805736280076) (lf 9298167937122211463254) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173398212746) (lf 846753701128798220) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16846315707) (lf 8855256889685120040976)) (node (node (lf 11275640994) (lf 860278798225293332) (lf 11275640994) (lf 11275640994)) (node (lf 5839167513) (lf 91266445082662) (lf 5839167513) (lf 5839167513)) (lf 3227907) (lf 1080947480969510936))) (node (node (node (lf 11476787339) (lf 123157516910646) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 1062954527366152242) (lf 16308986035) (lf 16308986035)) (lf 7047274567) (lf 3211609)) (node (node (lf 10537312403) (lf 1080969471202066496) (lf 10537312403) (lf 10537312403)) (node (lf 1135012671898730652) (lf 115455701016658) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7718199347) (lf 15033720928)) (node (node (lf 778273) (lf 860285394489851912) (lf 778273) (lf 778273)) (node (lf 1071978770998051014) (lf 6936741465019331723284) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 141304224719069) (lf 1116971880478834704)) (node (node (lf 2751782949) (lf 1098959680724262932) (lf 2751782949) (lf 2751782949)) (node (lf 9224371956933029675162) (lf 6979977272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453) (lf 102265050841116))))) (node (node (node (node (node (lf 90117) (lf 123155772080156) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 891817740586237988) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725987057755) (lf 7748524327043827548220) (lf 68725987057755) (lf 68725987057755)) (lf 3326229)) (node (node (lf 15944059559947) (lf 123157785346106) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685041829) (lf 6375997496) (lf 12685041829) (lf 12685041829)) (lf 16577781959) (lf 3277149)) (node (node (lf 3691192343) (lf 9150593972437638709312) (lf 3691192343) (lf 3691192343)) (node (lf 1581247) (lf 120953259155548) (lf 1581247) (lf 1581247)) (lf 16577880275) (lf 1080969474624847936)) (node (node (lf 1319055) (lf 105012487913480) (lf 1319055) (lf 1319055)) (node (lf 62128917192783) (lf 81369229623316) (lf 62128917192783) (lf 62128917192783)) (lf 9445872513900345131196) (lf 8265123208911926280208))) (node (node (node (lf 1409392645) (lf 8265123215508996046876) (lf 1409392645) (lf 1409392645)) (node (lf 11342758024) (lf 860285396503117862) (lf 11342758024) (lf 11342758024)) (node (lf 14832853149) (lf 8707854098070271393852) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 9731956871) (lf 14630469716) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 1004413780866187334) (lf 31339772796967) (lf 31339772796967)) (lf 15906726059) (lf 3211625)) (node (node (lf 84122774184073) (lf 9298140911126400680014) (lf 84122774184073) (lf 84122774184073)) (node (lf 47834057990151) (lf 666607515399782408) (lf 47834057990151) (lf 47834057990151)) (lf 16712130803) (lf 85771570872336)) (node (node (lf 6509830173) (lf 1004393985764278284) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 1062930883168305172) (lf 133605361377491) (lf 133605361377491)) (lf 2056415) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 7084333443002902364200) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 122606687420454) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510321745) (lf 129749620686928) (lf 6510321745) (lf 6510321745)) (lf 3375425)) (node (node (lf 720655664502898824) (lf 138555109113976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279021593) (lf 122609103142986) (lf 66524279021593) (lf 66524279021593)) (lf 16980517101) (lf 3342709)) (node (node (lf 12550627467) (lf 1117015860944044116) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 6936642381429482881036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140754200477940) (lf 113259361976336)) (node (node (lf 417827) (lf 990868890211549196) (lf 417827) (lf 417827)) (node (lf 64327672045589) (lf 8117414159328276348964) (lf 64327672045589) (lf 64327672045589)) (lf 17249050849) (lf 8265006119719660945432))) (node (node (node (lf 11342585993) (lf 100067235512366) (lf 11342585993) (lf 11342585993)) (node (lf 7583637521) (lf 1062954526829281322) (lf 7583637521) (lf 7583637521)) (lf 1990891) (lf 3178833)) (node (node (lf 14161436819) (lf 1116994970223018042) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 120952655151184) (lf 68723839311931) (lf 68723839311931)) (lf 7584194641) (lf 10939990040)) (node (node (lf 88521223348365) (lf 9298240000213807661152) (lf 88521223348365) (lf 88521223348365)) (node (lf 1941725) (lf 9002857861673805905932) (lf 1941725) (lf 1941725)) (lf 68727329366109) (lf 9150449830861283524624)) (node (node (lf 100617059377319) (lf 1004411578487455764) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510256153) (lf 97863514849330) (lf 6510256153) (lf 6510256153)) (lf 3318163) (lf 8855401009271242670104)))) (node (node (node (node (lf 90119) (lf 9297996768450533867548) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 105014366961700) (lf 31338833158153) (lf 31338833158153)) (node (lf 68725718605853) (lf 909830485801779260) (lf 68725718605853) (lf 68725718605853)) (lf 3359007)) (node (node (lf 1206980094170578948) (lf 113262583201856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443138213) (lf 129757338239032) (lf 16443138213) (lf 16443138213)) (lf 13282196226605860044900) (lf 3375457)) (node (node (lf 14429659287) (lf 1008919572671791182) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 1098999263142862940) (lf 1581121) (lf 1581121)) (lf 2007157) (lf 119857706909780)) (node (node (lf 1269903) (lf 990866691188293640) (lf 1269903) (lf 1269903)) (node (lf 1513271053890756686) (lf 1098959680723943444) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9445872510601273245884) (lf 9150593946049359642640))) (node (node (node (lf 2617319431) (lf 95668786282536) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 860290894061338662) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16980353181) (lf 1062958370958999622) (lf 16980353181) (lf 16980353181)) (lf 3326257)) (node (node (lf 13892706443) (lf 16912449620) (lf 13892706443) (lf 13892706443)) (node (lf 855784546461073558) (lf 1004418178912763974) (lf 855784546461073558) (lf 855784546461073558)) (lf 9224444023324234301610) (lf 3178861)) (node (node (lf 87971199107220) (lf 9150666037728258162766) (lf 87971199107220) (lf 87971199107220)) (node (lf 12027736550504384708614) (lf 738665112659066888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880279) (lf 8855139796094808195088)) (node (node (lf 10805813393) (lf 105012756152332) (lf 10805813393) (lf 10805813393)) (node (lf 119861130453138) (lf 1098959680724336660) (lf 119861130453138) (lf 119861130453138)) (lf 2023615) (lf 10201235480))) (node (node (node (lf 9740061023700435124228) (lf 9150449844055423057960) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 1099000915765919782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1153045214564941984) (lf 1098999263142936668) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162439)) (node (node (lf 87970662154376) (lf 8855446057362144362542) (lf 87970662154376) (lf 87970662154376)) (node (lf 94905178124558541550665754) (lf 111063493050442) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175194347) (lf 3391869)) (node (node (lf 15944730714125) (lf 1135043453861691476) (lf 15944730714125) (lf 15944730714125)) (node (lf 15772278987) (lf 738667310071709708) (lf 15772278987) (lf 15772278987)) (lf 8389615707) (lf 123154966773776)) (node (node (lf 1466531) (lf 122604942589964) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 990882084149657636) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249018049) (lf 8043708241229526974488))) (node (node (node (lf 2885787659) (lf 123156980039726) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 1004411580500721714) (lf 63225878470707) (lf 63225878470707)) (lf 7315726437) (lf 3293521)) (node (node (lf 15944596496389) (lf 9298276008120105762874) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115557187741) (lf 14966128720) (lf 106115557187741) (lf 106115557187741)) (lf 16175186156) (lf 864783498371137576)) (node (node (lf 6936696433977169445004) (lf 860264503768612872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129757137682572) (lf 990868890815528972) (lf 129757137682572) (lf 129757137682572)) (lf 114852675792889672658288700) (lf 8855364976076177129488)) (node (node (lf 127005875314855) (lf 122605479264276) (lf 127005875314855) (lf 127005875314855)) (node (lf 1549291054145634328) (lf 103359462211640) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3211529) (lf 9150666008041444212760)))) (node (node (node (node (lf 1138823) (lf 8855364982673246896156) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 990882084351082532) (lf 7046897705) (lf 7046897705)) (node (lf 68725718556701) (lf 103361072988220) (lf 68725718556701) (lf 68725718556701)) (lf 3522847)) (node (node (lf 10537246859) (lf 131954281152576) (lf 10537246859) (lf 10537246859)) (node (lf 16443220117) (lf 122608163618876) (lf 16443220117) (lf 16443220117)) (lf 13282196226605860028456) (lf 3539297)) (node (node (lf 14429642887) (lf 8043744299713359953998) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922748) (lf 129757338239080) (lf 140750441922748) (lf 140750441922748)) (lf 139104933028083) (lf 1080987066810892384)) (node (node (lf 1564823) (lf 122604674154504) (lf 1564823) (lf 1564823)) (node (lf 50033618231379) (lf 8117414150532183326740) (lf 50033618231379) (lf 50033618231379)) (lf 115457138689183988937637950) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 113260972589096) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 1004413778718703654) (lf 129205167022219) (lf 129205167022219)) (node (lf 778331) (lf 1062960569982255178) (lf 778331) (lf 778331)) (lf 3309875)) (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 122608834904134) (lf 35737953558569) (lf 35737953558569)) (lf 13429788193594314408036) (lf 3309933)) (node (node (lf 3959660571) (lf 1080981565829988436) (lf 3959660571) (lf 3959660571)) (node (lf 15503909063) (lf 846751502105542664) (lf 15503909063) (lf 15503909063)) (lf 16577650871) (lf 7600815242275805528080)) (node (node (lf 12953329817) (lf 1004411577950584844) (lf 12953329817) (lf 12953329817)) (node (lf 6241820755) (lf 747687705076613156) (lf 6241820755) (lf 6241820755)) (lf 8658067569) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 1008898681950863400) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362461225) (lf 909832139498405930) (lf 4362461225) (lf 4362461225)) (lf 876645) (lf 3342663)) (node (node (lf 5570453523) (lf 8855301946572114755638) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 1062960569982378058) (lf 138001260109995) (lf 138001260109995)) (lf 16040943823) (lf 3359103)) (node (node (lf 51131384569877) (lf 9298140915524447191126) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 76971183112204) (lf 129207314800843) (lf 129207314800843)) (lf 16980599003) (lf 7084333429808762830864)) (node (node (lf 10773348921001831055364) (lf 1098955282677751820) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9076798001593970114710) (lf 9003001990056021557284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371) (lf 963853888913047576))) (node (node (node (lf 10403029131) (lf 105565330604086) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 1004418177570586674) (lf 12282388627) (lf 12282388627)) (lf 7315693605) (lf 3277139)) (node (node (lf 10182981046450943836164) (lf 9150512907644345892928) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123837) (lf 134148203995216) (lf 16980123837) (lf 16980123837)) (lf 1990771) (lf 12886237248)) (node (node (lf 8117414155484147122316) (lf 860278797419986952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405532717255) (lf 9002749779680795328532) (lf 131405532717255) (lf 131405532717255)) (lf 139105067245805) (lf 981863889644453904)) (node (node (lf 8486322021408760414342) (lf 122605479460884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51133398278219) (lf 1098981670956531768) (lf 51133398278219) (lf 51133398278219)) (lf 3178765) (lf 9297915703657241051164)))) (node (node (node (node (lf 89070240874630) (lf 1116978477548601372) (lf 89070240874630) (lf 89070240874630)) (node (lf 92919873962120) (lf 1062954526426628132) (lf 92919873962120) (lf 92919873962120)) (node (lf 12839492374438441811996) (lf 945859282820808764) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3260709)) (node (node (lf 1140973575) (lf 123159127523406) (lf 1140973575) (lf 1140973575)) (node (lf 134153036513428) (lf 1062972120223285308) (lf 134153036513428) (lf 134153036513428)) (lf 7181262891) (lf 3260771)) (node (node (lf 31337759285257) (lf 9298122896727891165262) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 1099008066416705644) (lf 581699) (lf 581699)) (lf 138555110105330) (lf 7600743184681767469072)) (node (node (lf 8191210140627507527822) (lf 1098953083654496264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026183699) (lf 9002902902068126203924) (lf 63228026183699) (lf 63228026183699)) (lf 2105567) (lf 7895963151853741735960))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 1004418176765280294) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1827035) (lf 1098993765584617552) (lf 1827035) (lf 1827035)) (lf 3391803)) (node (node (lf 5435957257) (lf 136354475212896) (lf 5435957257) (lf 5435957257)) (node (lf 66524279136281) (lf 1098987168514957382) (lf 66524279136281) (lf 66524279136281)) (lf 1639378441600868452) (lf 3178869)) (node (node (lf 12550643867) (lf 1080983764853276756) (lf 12550643867) (lf 12550643867)) (node (lf 1622152) (lf 74773770665992) (lf 1622152) (lf 1622152)) (lf 8121131065) (lf 9150341744470226436112)) (node (node (lf 15101075617) (lf 105012756348940) (lf 15101075617) (lf 15101075617)) (node (lf 51132995624981) (lf 90166933258276) (lf 51132995624981) (lf 51132995624981)) (lf 8657969249) (lf 8264961083723387158552))) (node (node (node (lf 10268778631) (lf 8265105207707556298792) (lf 10268778631) (lf 10268778631)) (node (lf 7583834159) (lf 1004418177033715754) (lf 7583834159) (lf 7583834159)) (lf 106994141370981130044981282) (lf 3260747)) (node (node (lf 14161191059) (lf 9150593966940080570422) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 115461539381328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040714415) (lf 1008895936393117712)) (node (node (lf 85837127663780156267462668) (lf 8855446081551400173658) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1810635) (lf 7748479264659274694668) (lf 1810635) (lf 1810635)) (lf 16846250203) (lf 7600923328666862616592)) (node (node (lf 1368103) (lf 1004393986301149204) (lf 1368103) (lf 1368103)) (node (lf 8120967255) (lf 7453331375972059414570) (lf 8120967255) (lf 8120967255)) (lf 3252619) (lf 1116976278525345816))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 1062972119552196658) (lf 16308920467) (lf 16308920467)) (lf 7047274535) (lf 3227993)) (node (node (lf 10537345173) (lf 1116998268757901376) (lf 10537345173) (lf 10537345173)) (node (lf 532543) (lf 122609640210514) (lf 532543) (lf 532543)) (lf 16577896691) (lf 16107044899)) (node (node (lf 778267) (lf 891817738707189768) (lf 778267) (lf 778267)) (node (lf 999912930287337614) (lf 9002776801278559600660) (lf 999912930287337614) (lf 999912930287337614)) (lf 141304224653501) (lf 1134986279256752144)) (node (node (lf 22542605918217) (lf 1099000914557960212) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956933029609626) (lf 129749620490296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221) (lf 105563585773596))))) (node (node (node (node (node (lf 155653) (lf 131951865233436) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 1004411579561197604) (lf 3825541157) (lf 3825541157)) (node (lf 53332555816989) (lf 8707755018878469062716) (lf 53332555816989) (lf 53332555816989)) (lf 3391773)) (node (node (lf 9887580933094851559428) (lf 131953878499386) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685041813) (lf 122610311200824) (lf 12685041813) (lf 12685041813)) (lf 16577781927) (lf 3293533)) (node (node (lf 10268893331) (lf 9150666030031676768320) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 122610311299164) (lf 1564859) (lf 1564859)) (lf 16577880243) (lf 113260637093966)) (node (node (lf 1564833) (lf 74773166686216) (lf 1564833) (lf 1564833)) (node (lf 53331750412305) (lf 990873288056438804) (lf 53331750412305) (lf 53331750412305)) (lf 9445872513900345000124) (lf 8855419019271705673744))) (node (node (node (lf 2483134469) (lf 9298140883638609985564) (lf 2483134469) (lf 2483134469)) (node (lf 11342741640) (lf 1004400584578973734) (lf 11342741640) (lf 11342741640)) (node (lf 16980386013) (lf 1062952873401057340) (lf 16980386013) (lf 16980386013)) (lf 3244331)) (node (node (lf 11745239183) (lf 15033172052) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796951) (lf 108864469598278) (lf 31339772796951) (lf 31339772796951)) (lf 16040943787) (lf 3228009)) (node (node (lf 88520954912905) (lf 8855446074954330406990) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687883271) (lf 6936642379230459625480) (lf 56630687883271) (lf 56630687883271)) (lf 16712130791) (lf 7600761199080276983824)) (node (node (lf 6509830161) (lf 860280996711710732) (lf 6509830161) (lf 6509830161)) (node (lf 120410953375891) (lf 1098959680724140052) (lf 120410953375891) (lf 120410953375891)) (lf 2056383) (lf 102264782405656))) (node (node (node (lf 13355901063) (lf 8855220874082240544808) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 1062954526560845862) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471084095471648) (lf 134148204068944) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408193)) (node (node (lf 79724123619464) (lf 8265006131814288850990) (lf 79724123619464) (lf 79724123619464)) (node (lf 11511308765289750265880) (lf 1004418179181199434) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 138554573168874) (lf 3252619)) (node (node (lf 14698111115) (lf 1135030259721961556) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 666609716033650700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712122612) (lf 9664364560)) (node (node (lf 1351843) (lf 1004423672578670604) (lf 1351843) (lf 1351843)) (node (lf 1761367) (lf 846766896878944292) (lf 1761367) (lf 1761367)) (lf 17249050817) (lf 8855301930079440338968))) (node (node (node (lf 11342651529) (lf 102266258800686) (lf 11342651529) (lf 11342651529)) (node (lf 7583834129) (lf 1062972119015325738) (lf 7583834129) (lf 7583834129)) (lf 1925283) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 8043744288718243676218) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 122610311200848) (lf 68723570860061) (lf 68723570860061)) (lf 7584161873) (lf 1008895937198424092)) (node (node (lf 121506840682645) (lf 122606687084582) (lf 121506840682645) (lf 121506840682645)) (node (lf 1810573) (lf 990868890010124300) (lf 1810573) (lf 1810573)) (lf 68727329366077) (lf 927820693713305616)) (node (node (lf 96218610196615) (lf 1004413777510744084) (lf 96218610196615) (lf 96218610196615)) (node (lf 8120868889) (lf 1062947375842721842) (lf 8120868889) (lf 8120868889)) (lf 3326211) (lf 9150548914451132366872)))) (node (node (node (node (lf 155655) (lf 927827290783072284) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 90166329475108) (lf 57728185999397) (lf 57728185999397)) (node (lf 68725987057749) (lf 8707773033276978577468) (lf 68725987057749) (lf 68725987057749)) (lf 3408159)) (node (node (lf 1206980094371930116) (lf 12885590080) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16443138197) (lf 134148203995192) (lf 16443138197) (lf 16443138197)) (lf 13282160193960349040680) (lf 3408225)) (node (node (lf 12282159251) (lf 1080977167783460942) (lf 12282159251) (lf 12282159251)) (node (lf 4362575929) (lf 1099000919389798492) (lf 4362575929) (lf 4362575929)) (lf 68727597867093) (lf 123156241842260)) (node (node (lf 1564827) (lf 1004423672310235144) (lf 1564827) (lf 1564827)) (node (lf 1513262256791076880) (lf 7305757411287486660628) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1056891) (lf 9298167898639304491024))) (node (node (node (lf 4764803079) (lf 100066832859176) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 891817740720455718) (lf 102816082649227) (lf 102816082649227)) (node (lf 1135030266232520860) (lf 1098987168514834502) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3162419)) (node (node (lf 11745222791) (lf 123159664394326) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161190) (lf 990900776048754758) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1941613) (lf 3195245)) (node (node (lf 84122707067016) (lf 9298239990318203011150) (lf 84122707067016) (lf 84122707067016)) (node (lf 14430101703) (lf 74772159856648) (lf 14430101703) (lf 14430101703)) (lf 16577880247) (lf 92368640737296)) (node (node (lf 12953329821) (lf 122604942196748) (lf 12953329821) (lf 12953329821)) (node (lf 133055269986450) (lf 9003074038853966594068) (lf 133055269986450) (lf 133055269986450)) (lf 1958111) (lf 117657945423896))) (node (node (node (lf 9740061028098481635332) (lf 8265069178910537269288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664260750) (lf 105014769418282) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1153045214564941984) (lf 3211591)) (node (node (lf 1204243) (lf 9150422830154240180278) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 111057654505546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175194343) (lf 3416479)) (node (node (lf 18143888187405) (lf 8265123247394833252438) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893197963) (lf 6936723446222775697420) (lf 13893197963) (lf 13893197963)) (lf 8389615675) (lf 131951059927056)) (node (node (lf 1351717) (lf 1062954524816015372) (lf 1351717) (lf 1351717)) (node (lf 999917328870719638) (lf 90166933454884) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248952545) (lf 8265069170114444247064))) (node (node (node (lf 5033271307) (lf 131953073193006) (lf 5033271307) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 105015306485810) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852597349) (lf 3342673)) (node (node (lf 46731190542357) (lf 8043708263219759530048) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 129755190755408) (lf 12685107357) (lf 12685107357)) (lf 140753663541484) (lf 1080956280485314600)) (node (node (lf 8117288054694580748428) (lf 1004379691844468744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1695823) (lf 9003001976861882023948) (lf 1695823) (lf 1695823)) (lf 114852675792889672121417788) (lf 9150512881256066826256)) (node (node (lf 100617059360903) (lf 1004418175557320724) (lf 100617059360903) (lf 100617059360903)) (node (lf 1549304248956272664) (lf 990895278289027128) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3227913) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 963856087936303132) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 1004423674189283364) (lf 7046766601) (lf 7046766601)) (node (lf 12839492374438441861204) (lf 1062952873400860732) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3178789)) (node (node (lf 10537279629) (lf 136352327729216) (lf 10537279629) (lf 10537279629)) (node (lf 16443023509) (lf 1004418178241675324) (lf 16443023509) (lf 16443023509)) (lf 1925227) (lf 3162467)) (node (node (lf 14429905047) (lf 8265105228598277226574) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 134148204068959) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16712114419) (lf 6198790635077291409424)) (node (node (lf 1826967) (lf 1062954524547579912) (lf 1826967) (lf 1826967)) (node (lf 63227757764691) (lf 846758100785922068) (lf 63227757764691) (lf 63227757764691)) (lf 2105595) (lf 92369177608216))) (node (node (node (lf 79187223900077411688054791) (lf 11274977320) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 837765199679471754) (lf 105014501179430) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 778327) (lf 990907372917112912) (lf 778327) (lf 778327)) (lf 3506487)) (node (node (lf 1140957193) (lf 131956025983066) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558553) (lf 1062958376529264710) (lf 35737953558553) (lf 35737953558553)) (lf 1639371844329750628) (lf 3342701)) (node (node (lf 6107144219) (lf 1117010363385823316) (lf 6107144219) (lf 6107144219)) (node (lf 14430036103) (lf 846751503716155400) (lf 14430036103) (lf 14430036103)) (lf 2039929) (lf 756683907872915472)) (node (node (lf 15100813465) (lf 909832137485139980) (lf 15100813465) (lf 15100813465)) (node (lf 7852433491) (lf 6936741473815424745508) (lf 7852433491) (lf 7852433491)) (lf 8658067553) (lf 136349643374616))) (node (node (node (lf 92918464454791) (lf 1080956277062533160) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154452497) (lf 105014769614890) (lf 3154452497) (lf 3154452497)) (lf 876647) (lf 3162443)) (node (node (lf 10134659219) (lf 9150512902146787754038) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 1062972121162809418) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040943791) (lf 3383707)) (node (node (lf 51131384569869) (lf 8855446079352376918102) (lf 51131384569869) (lf 51131384569869)) (node (lf 129206509461643) (lf 7305757406889440149516) (lf 129206509461643) (lf 129206509461643)) (lf 16980598971) (lf 8264925050528321617936)) (node (node (lf 10773348921001831055364) (lf 1099000914021089292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510272597) (lf 91266444886054) (lf 6510272597) (lf 6510272597)) (lf 3187075) (lf 981868287690965016))) (node (node (node (lf 11476770955) (lf 113261912113206) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 1004423675128807474) (lf 16308953267) (lf 16308953267)) (lf 7852564517) (lf 3293523)) (node (node (lf 86321931657363) (lf 963875879145603136) (lf 86321931657363) (lf 86321931657363)) (node (lf 139101174472861) (lf 134155384815696) (lf 139101174472861) (lf 139101174472861)) (lf 7852679251) (lf 688163)) (node (node (lf 8117414157133615890572) (lf 1004393985495842824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113813078204559) (lf 6936723450620822208532) (lf 113813078204559) (lf 113813078204559)) (lf 139105067180221) (lf 1008885487811330064)) (node (node (lf 8486322024707295297670) (lf 1062954525352886292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224371956933029675210) (lf 108857020432440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149) (lf 95667980976156)))) (node (node (node (node (lf 872488965) (lf 1134992876326518812) (lf 872488965) (lf 872488965)) (node (lf 11342758052) (lf 1062972118612672548) (lf 11342758052) (lf 11342758052)) (node (lf 15101305051) (lf 8707809062073997606972) (lf 15101305051) (lf 15101305051)) (lf 3309861)) (node (node (lf 3154255887) (lf 131955220676686) (lf 3154255887) (lf 3154255887)) (node (lf 134152365310100) (lf 1099000917242314812) (lf 134152365310100) (lf 134152365310100)) (lf 16040960235) (lf 3309923)) (node (node (lf 1677893641) (lf 8265123242996786741326) (lf 1677893641) (lf 1677893641)) (node (lf 614467) (lf 630578718380752904) (lf 614467) (lf 614467)) (lf 8121147447) (lf 7895891089861657165840)) (node (node (lf 2214830105) (lf 1004384090159480844) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020456222141603906) (lf 9002920916466635718676) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105535) (lf 8264898033328603856920))) (node (node (node (lf 13355786375) (lf 131952670539816) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 990896932522786854) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1827031) (lf 120953259130960) (lf 1827031) (lf 1827031)) (lf 3506491)) (node (node (lf 79724190736521) (lf 138553498501216) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953443865) (lf 1099000917913403462) (lf 35737953443865) (lf 35737953443865)) (lf 139104396091627) (lf 3195253)) (node (node (lf 14698127515) (lf 1117012562409111636) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 1062924286098538504) (lf 1663051) (lf 1663051)) (lf 8121032761) (lf 95667175669776)) (node (node (lf 303139) (lf 76972189941772) (lf 303139) (lf 303139)) (node (lf 7852499029) (lf 7305757420083579682852) (lf 7852499029) (lf 7852499029)) (lf 8657838145) (lf 8855256894083166552088))) (node (node (node (lf 11342520455) (lf 8855446054063609479208) (lf 11342520455) (lf 11342520455)) (node (lf 7583686673) (lf 1004423674591936554) (lf 7583686673) (lf 7583686673)) (lf 1925351) (lf 3293515)) (node (node (lf 14161207443) (lf 9150666024534118629430) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 115455096930384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1974385) (lf 1080943082922598416)) (node (node (lf 85837127663781805736230924) (lf 9150593986731289870426) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1941707) (lf 8117414146134136815628) (lf 1941707) (lf 1941707)) (lf 16846250171) (lf 864770298930003984)) (node (node (lf 88859811120685952419553314) (lf 1004396185324437524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6510272537) (lf 990885382684540970) (lf 6510272537) (lf 6510272537)) (lf 3260675) (lf 1134990677303263256))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 1099000916571226162) (lf 133602945163411) (lf 133602945163411)) (lf 6912794663) (lf 3277145)) (node (node (lf 85772108734610) (lf 8043744292016778559552) (lf 85772108734610) (lf 85772108734610)) (node (lf 516155) (lf 1062972121699680338) (lf 516155) (lf 516155)) (lf 16846332147) (lf 16107462768)) (node (node (lf 86441664369572614215221262) (lf 1004411577682149384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998050958) (lf 846758097833099284) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139104664527037) (lf 8043744265628499492880)) (node (node (lf 3825541159) (lf 860278799299035172) (lf 3825541159) (lf 3825541159)) (node (lf 9224371956382669815962) (lf 134148203872312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773) (lf 113260167282716))))) (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 909832139095752740) (lf 2751766537) (lf 2751766537)) (node (lf 68725718605909) (lf 909830484191166524) (lf 68725718605909) (lf 68725718605909)) (lf 3490077)) (node (node (lf 9887580933094851559428) (lf 136351925076026) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443220147) (lf 6980100152) (lf 16443220147) (lf 16443220147)) (lf 15503777959) (lf 3342685)) (node (node (lf 10268893319) (lf 963883575726997582) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 1062970465587028060) (lf 1564855) (lf 1564855)) (lf 16846315731) (lf 1008919577168183374)) (node (node (lf 1826977) (lf 122604673957896) (lf 1826977) (lf 1826977)) (node (lf 62127843434513) (lf 81370840236052) (lf 62127843434513) (lf 62127843434513)) (lf 9445872513899808129212) (lf 9298140877041540218896))) (node (node (node (lf 2483200005) (lf 8855446047466539712540) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 105014500982822) (lf 1400875) (lf 1400875)) (node (lf 15101304989) (lf 1098981670956892220) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 13892722831) (lf 16107044948) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 108858027147334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16846250155) (lf 3309929)) (node (node (lf 720660063086346376) (lf 9150593980134220103758) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12027736550504854511682) (lf 9002677715489687502856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16712130775) (lf 8043483056850111528976)) (node (node (lf 6510092321) (lf 1004396184787566604) (lf 6510092321) (lf 6510092321)) (node (lf 133605092909203) (lf 8117513229723985657876) (lf 133605092909203) (lf 133605092909203)) (lf 2023663) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 864783493069537320) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 1062972118746890278) (lf 131403384971407) (lf 131403384971407)) (node (lf 140752589668572) (lf 1099008059235991632) (lf 140752589668572) (lf 140752589668572)) (lf 3506497)) (node (node (lf 87970662170764) (lf 8855301942174068244526) (lf 87970662170764) (lf 87970662170764)) (node (lf 1531963) (lf 990902975072010314) (lf 1531963) (lf 1531963)) (lf 7584211047) (lf 3187075)) (node (node (lf 14698373275) (lf 1117024657037197396) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 9002677717688710758412) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 17181909238) (lf 117657408552976)) (node (node (lf 1368227) (lf 105012756545548) (lf 1368227) (lf 1368227)) (node (lf 5839151175) (lf 8707709969688055742500) (lf 5839151175) (lf 5839151175)) (lf 17249018097) (lf 927825091759816728))) (node (node (node (lf 756688309946753158) (lf 105564793733166) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1369155863667130408) (lf 1099000916034355242) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 1990819) (lf 3244369)) (node (node (lf 1220629) (lf 9298140900131284402234) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 12818645072) (lf 68723839311901) (lf 68723839311901)) (lf 140753663541484) (lf 11275624488)) (node (node (lf 103914386137229) (lf 122608834625599) (lf 103914386137229) (lf 103914386137229)) (node (lf 1941645) (lf 76972793921548) (lf 1941645) (lf 1941645)) (lf 68727329235005) (lf 7896134284241535614992)) (node (node (lf 127005338443943) (lf 105013293219860) (lf 127005338443943) (lf 127005338443943)) (node (lf 8120967193) (lf 891816085010481208) (lf 8120967193) (lf 8120967193)) (lf 3457287) (lf 8855446045267516456984)))) (node (node (node (node (lf 155659) (lf 8043708243428550230044) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 122606553006116) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332555767837) (lf 945859281344397372) (lf 53332555767837) (lf 53332555767837)) (lf 3473695)) (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684927125) (lf 1004411581171810364) (lf 12684927125) (lf 12684927125)) (lf 13282196222757368004648) (lf 3473761)) (node (node (lf 14429642899) (lf 1117005965339295822) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 129755190755432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13724918087124272316500) (lf 1008923975214694486)) (node (node (lf 1826971) (lf 105012488110088) (lf 1826971) (lf 1826971)) (node (lf 1513271052884099088) (lf 7453331363877431509012) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1056863) (lf 9150666003643397701648))) (node (node (node (lf 4764852231) (lf 102265856147496) (lf 4764852231) (lf 4764852231)) (node (lf 129205167055019) (lf 1004411579695415334) (lf 129205167055019) (lf 129205167055019)) (node (lf 1826911) (lf 990902974870585418) (lf 1826911) (lf 1826911)) (lf 3227955)) (node (node (lf 13892706439) (lf 131955757547606) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220161174) (lf 1004423676470984774) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 68727060930667) (lf 3244397)) (node (node (lf 87971199107208) (lf 981902372551442516) (lf 87971199107208) (lf 87971199107208)) (node (lf 15503843527) (lf 990866690986672136) (lf 15503843527) (lf 15503843527)) (lf 16577781975) (lf 6420223621556246741008)) (node (node (lf 15100813469) (lf 1004406080392364044) (lf 15100813469) (lf 15100813469)) (node (lf 133055538421906) (lf 747687701855387684) (lf 133055538421906) (lf 133055538421906)) (lf 1958079) (lf 119856968712216))) (node (node (node (lf 9740061028098951421958) (lf 8855364989270316662824) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1071961176664227982) (lf 891817740988891178) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140752589668512) (lf 3227975)) (node (node (lf 3422724115) (lf 7600923349557583544374) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 122609103339594) (lf 103916399648939) (lf 103916399648939)) (lf 16175194319) (lf 3506557)) (node (node (lf 33537050976269) (lf 8855419057754612645974) (lf 33537050976269) (lf 33537050976269)) (node (lf 15772377291) (lf 6936777489418304241676) (lf 15772377291) (lf 15772377291)) (lf 16980599027) (lf 136349106503696)) (node (node (lf 1315073083908046852) (lf 1062926485121916940) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1108007568553951382) (lf 1062939679261327396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248952513) (lf 8855364980474223640600))) (node (node (node (lf 5033517067) (lf 136351119769646) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 97862910869554) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7047258149) (lf 3162451)) (node (node (lf 10182728842672787832836) (lf 8265069192104676802624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091067) (lf 129749620613200) (lf 16980091067) (lf 16980091067)) (lf 17181843694) (lf 11677319203)) (node (node (lf 8117414157133615939732) (lf 1004384089891045384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535523139655) (lf 6936714443421567451156) (lf 44535523139655) (lf 44535523139655)) (lf 114852565098911132447113276) (lf 9298086833846011674640)) (node (node (lf 6715398561535624495238) (lf 1004423673115541524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1549304248956256280) (lf 103361072824376) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 3293449) (lf 756690504942682140)))) (node (node (node (node (lf 1204363) (lf 981870486714220572) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 105014367158308) (lf 57728185999369) (lf 57728185999369)) (node (lf 12839366271999406669852) (lf 1098981670956695612) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3195173)) (node (node (lf 85771571798154) (lf 138551351017536) (lf 85771571798154) (lf 85771571798154)) (node (lf 103366039732372) (lf 1004423675799896124) (lf 103366039732372) (lf 103366039732372)) (lf 7315742795) (lf 3195235)) (node (node (lf 7896026202252887867526) (lf 8855401038958056620110) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231151776) (lf 134155384815720) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16980549875) (lf 83572547584016)) (node (node (lf 1564815) (lf 1062924286098661384) (lf 1564815) (lf 1564815)) (node (lf 63228026216531) (lf 8707709960891962720276) (lf 63228026216531) (lf 63228026216531)) (lf 2105591) (lf 7084306412609045069848))) (node (node (node (lf 9597689991) (lf 117659019165736) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422562) (lf 122606687223846) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 778319) (lf 115455700910160) (lf 778319) (lf 778319)) (lf 3277113)) (node (node (lf 44531361882121) (lf 138553095848026) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 1062958370959122502) (lf 66524816023607) (lf 66524816023607)) (lf 1639378441600868458) (lf 3285391)) (node (node (lf 10537361555) (lf 1135024762163740756) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442438) (lf 8707709954294892953608) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121131113) (lf 8264898028930557345808)) (node (node (lf 12953329809) (lf 909804096918732812) (lf 12953329809) (lf 12953329809)) (node (lf 5704933397) (lf 801730898994544676) (lf 5704933397) (lf 5704933397)) (lf 8658067521) (lf 138548666662936))) (node (node (node (lf 9731907719) (lf 1116985074618368040) (lf 9731907719) (lf 9731907719)) (node (lf 7583686697) (lf 93464864358442) (lf 7583686697) (lf 7583686697)) (lf 942183) (lf 3195211)) (node (node (lf 10403094675) (lf 1116992771199762486) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 1098989367538212938) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040911055) (lf 10939924496)) (node (node (lf 85837127663781805736280084) (lf 9150593984532266614870) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314768011) (lf 7453331359479384997900) (lf 129207314768011) (lf 129207314768011)) (lf 16846315739) (lf 8855220860888101011472)) (node (node (lf 1315106069256880132) (lf 1004392886789505044) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8120885333) (lf 990883183661285414) (lf 8120885333) (lf 8120885333)) (lf 3219847) (lf 1008889885857841176))) (node (node (node (lf 13624254603) (lf 12214501430) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 122607492726834) (lf 12550824083) (lf 12550824083)) (lf 1892455) (lf 3178841)) (node (node (lf 10268876947) (lf 1008911876090396736) (lf 10268876947) (lf 10268876947)) (node (lf 16980091037) (lf 1004423677276291154) (lf 16980091037) (lf 16980091037)) (lf 7852679219) (lf 688195)) (node (node (lf 270363) (lf 860280996443275272) (lf 270363) (lf 270363)) (node (lf 131405532684431) (lf 9002758786880050085908) (lf 131405532684431) (lf 131405532684431)) (lf 141304224719085) (lf 1080943082922999824)) (node (node (lf 1384489) (lf 1062972117538930708) (lf 1384489) (lf 1384489)) (node (lf 8191345281055680184474) (lf 120952453726264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3244301) (lf 100066027552796)))) (node (node (node (node (lf 1409359877) (lf 8043744272225569259548) (lf 1409359877) (lf 1409359877)) (node (lf 92919873962120) (lf 1099000915631702052) (lf 92919873962120) (lf 92919873962120)) (node (lf 139103322218715) (lf 9002956967253887303740) (lf 139103322218715) (lf 139103322218715)) (lf 3326245)) (node (node (lf 5301739535) (lf 136353267253326) (lf 5301739535) (lf 5301739535)) (node (lf 134153036398740) (lf 909835989198389318) (lf 134153036398740) (lf 134153036398740)) (lf 16846266603) (lf 3342691)) (node (node (lf 3825410069) (lf 8855419053356566134862) (lf 3825410069) (lf 3825410069)) (node (lf 680003) (lf 6936606350433440595976) (lf 680003) (lf 680003)) (lf 7986896951) (lf 8264825971336519286800)) (node (node (lf 2214830097) (lf 860277698176778252) (lf 2214830097) (lf 2214830097)) (node (lf 102157552558725185994768402) (lf 990873288056635412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056439) (lf 8855193843688383250456))) (node (node (node (lf 11208351879) (lf 136350717116456) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1004423674323501094) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 1062970465587003472) (lf 1827023) (lf 1827023)) (lf 3522875)) (node (node (lf 88520417976457) (lf 136355548954736) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023593) (lf 111063492853834) (lf 66524816023593) (lf 66524816023593)) (lf 16175177963) (lf 3277173)) (node (node (lf 12550627475) (lf 1135026961187029076) (lf 12550627475) (lf 12550627475)) (node (lf 50033081278475) (lf 1062924286098735112) (lf 50033081278475) (lf 50033081278475)) (lf 140754200477940) (lf 100065222246416)) (node (node (lf 319523) (lf 122604942393356) (lf 319523) (lf 319523)) (node (lf 6241820693) (lf 7453331372673524531236) (lf 6241820693) (lf 6241820693)) (lf 17249050873) (lf 7600923333064909127704))) (node (node (node (lf 92919001391241) (lf 9298167911833444024360) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362412049) (lf 105014769811498) (lf 4362412049) (lf 4362412049)) (lf 1990887) (lf 3342667)) (node (node (lf 12013756563) (lf 9150449853951027707962) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 122609640030288) (lf 1548349) (lf 1548349)) (lf 62129722695761) (lf 1080953530431176720)) (node (node (lf 86322065875085) (lf 9298167939321234718810) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663117) (lf 846753702739410956) (lf 1663117) (lf 1663117)) (lf 16846119099) (lf 8265006115321614434320)) (node (node (lf 88859811084653856798556166) (lf 1004400583371014164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8120885273) (lf 945853783786258482) (lf 8120885273) (lf 8120885273)) (lf 3285391) (lf 8043744270026546003992))) (node (node (node (lf 7453250302387237781643) (lf 105565599039546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 122608834625592) (lf 133603213598867) (lf 133603213598867)) (lf 16040911047) (lf 3293529)) (node (node (lf 1677910035) (lf 8265105220901695832128) (lf 1677910035) (lf 1677910035)) (node (lf 516151) (lf 1098993765584724050) (lf 516151) (lf 516151)) (lf 16443662547) (lf 16644333688)) (node (node (lf 1319067) (lf 909832137216704520) (lf 1319067) (lf 1319067)) (node (lf 1071978770998018190) (lf 891794094777892884) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104664395965) (lf 8265105194513416765456)) (node (node (lf 7046766631) (lf 1004393987374891044) (lf 7046766631) (lf 7046766631)) (node (lf 1810525) (lf 129749620686904) (lf 1810525) (lf 1810525)) (lf 3277077) (lf 10469670940))))))
set_option maxRecDepth 524288 in
private def p20253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ba187c2fb061d0e8618f83a086530c6c194439d863e0e721cfc31f073d179e32485e68c7f192431f417d8d2205f2303c6910c0d004632080108c571904315461f8c82187a2fdc6410bf517c632085f08bc31a242f046858d121a1233fc6890cfd19ae344866a8bf31a242fc46758d1219d201ac6b90069198635c86608d331b34365463b8d9a18ea2c9c6d50b25179636a85e48c731b5431c46978d6e1afa341c6b70d0519f635b867c8c6f1adc31b46678d8a199a32cc6c50cb117de36285f68cf31b2433c46658d921992308c6c70c21174e36385d28cdf1b1c33745938da6164a22dc69b08b51a5634c845a8c271a5c22d46118d2a116a307c69d08b505f6308817c8c17183c0be45e78c2605f22f2c60b02f900d62f380348023179400845e18bc200422eec5dd002117662ec80108ba7174c00842cb85fa0b2a166c2fd05990dc621b837086870c741a14347863a0d1a1a0c31d0681113e21c844e9a03086434f4cd7838e335a660c43d1981339e0e48ce68aab0c142aa4cb3834a32ca65fc49b197d32e60db8cb8995714246554cff88e631f264dc31b1935319e1848c66800f0c14003424b8612092a128c30904a10e0621f8380846b072411a4239839208e211bc1c9046d0fd621d83f486f710fc1bd4379887e0de21bfc43f06fd0ab618382ac85630c1c15842dd860a0b7216bc30505ad0b5618282d483e7071c0f941f1838e07c20fac1c703e908ee0e4823a83df071c0f743d3887a0f4a1e8c43d07a10f3e21e83ce85570c1c15542af860e0aba175c30505d50a060e58280847b072411e43cb887a0f2a1e6c43d07990c4e181831286230c0c18843fd88760ff21fcc43b07f10fde21d83f687f710ec1fd444988721122223c439088d113621c844c999b072466642f5835a0bd2640c3071901120626884ee849b07bc0f9848104991836306817c99fb06c40644cfb83660c5a67cc6010d811216242854099ef011c243833699eb02b4054801a99e7132c2734cf18266055a677c1a30d26055c304c6490c1133b611782d6899b0f941f083d70fc1132e26684cb08d133a62848ce899cb33944034ceb887a14bc19983d098b710f462d8cd70a5e0f42674c0e30759339e254846899cb22541708886889710e40da85c308950b6618282d88d3f00ec0334629893201ac22d82290d3e19043144ce3830e065409348fb91f606a40c4816e989b315c626839312ad338606d83ae99bf03f466ec01500cd336e50a83b314213366140801b045a050c16d4cd7807607ca66ac43b087a0ea2669c485090216c2136c1c304d923ee0d4812691c7206c47182e111f5334606d83ac98330efc60c45558aaa0b6260cc3b7183117be34485ee999f06c40974315860606cc179831485b70c1416d4ccd895201f411d424f8612093a665c303035a0c42664c72f0e62096c39c4cc78496331626c84d508d108ae0e0806b0455113e2e6844e963b02e405d8b1c9987167c2ca85469983042c1e74cbf838201bc1154cbd82fe06240974cbb8bfe03c2300c6890c01180e320860298b7121c62d41bb8ba206ec18b4cb9814a031a17ac2f5196f171418b4cb58b6e0c3a659c4310b760e242224c6f88e231ba658c54f0b7e16c2657c43f087a0cda656c1b9193d04c62e881308c5b01bc11440cb8d8e18b2062c0cb030603123a9c25704c21d4a098c4390376113a096c12d030204c2655c0e3076109f600d8c5f04fa0aba654c43d0226006c09b819a994f06140cb80c2994b1a34302c6cd0c09328e0d98551821604ba2a7c5510a9e11a2650c1b7193f029406441d9838a076262dc1c718b50c6618185cb06313276181831886fb10fc058837c82eb035c00d417382e605fc0ba4c8f88b6323c25c41d588de075264dc47d00660caa64cc1d30096325e30b85eb8d9217aa2a4c4d109d915162a485970a89325635786189927158c25c4c91803a02dc0444c8f8d561b1c34a45db8bb61862646c563078614420e8c1bd03a131f60de8c7c9917137c644c4970969075e0de81d6990f025c0af816303351abe36286ae990b11e4641c4e1091932062998115055d31fe05a80888bb7176c357812498fb00940eb412589c212d2091c1250246066a63dc0f30bff186c35b85fe8cab195436385f298f3060c0c0824f0b4e0ac263bc4a308d1319e268824e89e301d404b44bb8872113a25bc4bb08a612da275c4eb0b3213c22f1c4970971175e23685eb0bde175c2f186bd0d4e143c22b848e800f157416b4005800e001463b40d781ae03540cd437d89b60df22c5c309049916262c485950b150026004800318cd31de27b826c98eb04240934c73887e0df2325c6c70ca917562ea864a8c471b1c3114c718c9a195a637c565097119ce085819a8bbf177c3394c6d80120004635c479065131a624786a38bae1a8a318c5df0c6119362eb864c98cf125c1a24c658972318e32a86c70d55092618482488cbb178c32e46218d8e1882317c62f0c4b1b143124c6188f6123a089c10f0226006a62fc111021a006a62ec107020a006a18bc303062d316e02381f298b310ec1a4837c85d70bac0d6831680ab015400d4c5787c60f841ea87e497ff13942718bfe98ab06040c4817083a706f40e94c538b3a165409d82d898a3138c2728c24989f00fc021819a989b31341f083d7129931364ae83d512a1) (ReplayFast.packedGroup 6 0x9c46f8d83147a288c30e860101e2289e08f8a26944700144fe80271446075a6c1c8df000a27f40138da112e6360c30e860101e2046c5134d8392e600144fe82071b0536861ff80e70b5e065c2ce8185031a0ce42268a2d146a0dfc221890b06de28c41af89a102da054440c4d9d8a6e0f04287487f85ca21fa520c61d0bf2022a511c47306c62912510c4ff0a35237e06880cf1472288c182830711a7038c2848280919b12646d28a2090fb00144fe81cf040a289a3fccda301111fde48282bb11a500163fb87f91442289c182859d060e16ac1818a41000a276414a8289051e29242a08a23145614e467282c9119a03ec46f82b50f690016513887d000a0a441868a2a800b21f40738a41144e064c2ce81850b5629242a0846d0a7207640028973024e046c3da4005944e0c241e0830d14560a0c51184f71b5a143c35d80cb000a0ad43da886f00be09643a7487d90fa07646d08d9d0fee1fe45108a27060a167418385ab060621fc43982bb112a150414582911b56288a6d0c5af0b3a0c24181805f10ce1d0412e84ef1125367618187a690fb039c5138193030a0c0c4b9812702361e9a3fcc305061236823fbc7f7051e0a445248a270326061418387f91b6a290429c887d1b660acc3da8d9d107d36d61488a49144e0c0c44a853914811fe63fb82910b3a16ac2a047f79342289c1828185031a0c1c1818a2b1b6a0a544ec816b029e1fdc3fc87fb056e0b8c6728519101136d64d08a2b144e06140c683031b6a27640b5814f061a1fea6daca49144e16742d58a410a8214e4182830319ca36cc07d87b49b670c1c1818db1912a0ad443e4daf860a0c246934dad89ee033c6d6826d0c66032c30086bb01e20b042874dad856e0ad40788cf90a1d36ae1648a2a9b5311ac0924da780d6022a6d2c3050612125424b823d00fa28c2115c4990455368e2fb86189b4301d411a45ff81e217fc0ea4d9f804e03c42ff81d29b3b01940934d9b80ca04ba6ccc4f901a60e826cbc1d70a1e1a5c30d4d9589ee143a6c9c4ff19c1364618383091b1f00ec0f7459385fa15342c94d8d8392071c1254d8b874e0f4a6c4c5cf0ea5361e2e384e89b0b15342b64d83804e073a6c0c59707a135fe2cc84ba9afb06e42274d7b8b2e169c2744d79812a06ac0b84d7783660c426bac04d192f325c0e94d73828e157c1fc4d718b92150a68ec133059715341654cd7837212ea65cc1b706310bae1278d1d0b320baa650c1b7014a32846b84b31882205623d4c3830f512166208885896532ca410a820717752ca65988209165132860db80a5197201d466b8245039232840f68c9d0b2e346e62f801b04e60aba66bc24f0b320c5c1748d1c9943346c65c8075039202940db8d73062e16542cc824f194200ec66b801b08ba08ec09f827705b135ce68d8cb900ea02941748d1d0476117466b8ca082eb01d40e481748a3b102c2048944854f0aec081851d054d03861ef83e51261037607080dd033535c62c58599193934f61798d3c9adf04f41a783fa9adb16542774d6b921e0e143bc478b812a03123b6c76d12c21e3c1c2892a8edb1db41c48387124d1db63c583830ed935a626d80b106fd35966b288be9a0f04e40558d069acf0ce41124d6591760e243a74d6380c603226acc4a3047107b605681ed049d1a3e26d8d588c7b18f40ab46618cc21a3a6b0c11507a1357e08583d09abb098c41f4c798b6a31e26adccf5049d3566058824e99270df46668c929aaf0d440a283fa9aab0d242ca85991aa70fec0c58c729aa332742cb85991a8d18f6303863c9a9f18242b54d4d82161b4a6a5c18b07f5352635186129a8b078c12582490b4e35126a3c1e3049e35160c882b0992702c464946278bc2189a626cc4d0035350e19683789a8331340334631831603222eec33106f50406084812a81ff040407f826d0c621772166c133059934fe09b813900350b3617282cc9a7b06dc65b4d3b8b2e167c2c34d398bf61ad269bc52b0b6134d60d685cf062d34ce2478d318d46185a697c55d05b534b620885b5088934ae2e28cfa9a53168416d42cd8a9a0b32693c4a3046d19ce21e86729a4b173c2774d238d32191207ac0f5003510a62e184289a4317443a94d0b827a342a68fc6a30d593476124824f09aa08ea68dc0631941346602f8d1783620302368c109055d09fe2ac813f04fe0b72304c6090da1345603180c49a27060c0c881289a23018467e4c7998f21112214c1af08521132687c13d07f534360c580c29a170d241fd4d0988e633fc64a84b89a0f0d3403f4c6b835e31aa682c1470abe0fea681c32d06f533b6076815699b302942c54cc78aa60fea65ac4d10b15324e26d858a991b06440974c798ada1a643464c77836a12ea635c4270899316e0d68c9c989b00dc01c819a8ea706cc64e46d58026019a22dc69708b51b4e19683d08d9b1344125463f8c7e1a4a365c56b08e215b2364c1cb19b118a60e0862884fb0c1c13e424d838e0932363c4cd18991b161848cc68d7f071c62d46b9839231da35bc47119191a762388c928d370c24676469184c61d4a344c2fb196918b624d862c8c93061463c4641863631aa0eac1bd03a9073e0de81ce84530704114444588621112193c31b064d0cae18d832a854f0bfc15341e1837e07820eec1bf03b9077e0df81de868b0c741a2426f8386)) (q (ReplayFast.packedGroup 6 0x1fe422989708ff3271c1c08b0f131e233424a87f914be126c1ae8aca8ff307bc0108305061208f40348207016a1fe40e94971800a21f4558802d08a20d745738acb06de01b46dd8328919b0e0458789c703de263c01081d7000a21f455886150c960d745738acb06de01b41a24381938e263c1c08acb00da233430e85f919222b9a466ccff03dd0e060f789c708e6263c0108a4114be0e0410381d2870301ac30e85f918fd0cf624c849714be290456541ef800a07bc19e8381142e271c6d0801d131d0e061c08005119a36844b88499092e36d24b8c005119a36841c08d9110fa280c0fb8d1f1415233619e81ef119a25c400e899e919b07bc19e8381000a21f4466801d136211e44d582171b7e1a943578a079b52126424b8dc8919b0cf44b58381095a16bc0cb859d030a03042748dc6867b0e0450388cd032e0614064833d03b100261b7800918e231b2503c1ef0002001443e8a17140636f452948cd870207bc001800510fa0c1c1848d91007636840fb81f5142e280c23b835f1416281c24b836f1b7e0d1432c86a4870307bc466838103de23346648a1a919b00146d088cd14c600146d0887d0b5e16741ae8ca709de2a244c78dad12d52a26002887d003a370a531c9cd003a2652466c003000a21f41af836715da2b445878ab506de31b43278659068a126c0778a6283df23340f78381000a36842d781970b3a06141b384e715da0324587899509ca280605d874c87030d9c50d41ef919a07bc0028197030a0e046d080c906790e0646681ef03ee001443e8a1714060d7c5058a07092e347a19ec5af0b3a12b427480051b420cf427083810e9a125c1af8abf017625fa19ec33d06be2b2a1c0c0051b4216bc2ce84ad09d207dc43e846b09c21d3425a86ad0d46370455280bb12f50cf62d7800510fa065c19e83810b3a12b42748ab1131e2b9c271836f01761daa466c1ef000a16bc0cb859d030a23345008da1018213a4544898f161e271c05a874d190b138c57345eb8bea17ac0254a898b5e167400284e9032e06146d080c103ee2a246428499092e37246e3c4e11b8d37264d28a411369371e0028da10e9a02d405c8982951316bc2ce84e9032e0614060800510fa2ad44ca8a89139a11e401680b5009617c4354875909ca2bb23acc307060612443b082b70eb132166428da89b8311e46dfc46b190532160028da103ee21f435986ad0bf21a8c6428dbf08d613846e08dc5800a21f44bd8a4f016a2904044806d153d32162358c851361370623c848c9b7f1acc2fc86ab0c4601ac11480890606138412c8892940323342d7859d06120c0c50b899f143611ac6d78a01093213a4270886d112612d412c8dc50d6536be07780049a3f11ac23c84df091a347c25a48cd800a36fc4668a5381de2802466c00510fa16bc0cb859d030a36846d780c114be25dc52789a5016a0d741bf8a5509de23345294dbf83de001443e8cc91b4236fc558898f138e0d7405a806b15ce2b2c524836f093617cc32583449b7f0d740028da103ee36fc6e04dc58bf229226e0c197030a0304002887d1b8225ac6e1c9bb017625ca6e0c5af0b3a13bc002887d1b5a02d402585ed0bee29226dfc0051b42065c0c280c110fa0d746df896b005a26c26dfc5af0b3a00142778da110fa36b401680b5154a13943a64dad832e16bc1bf897b130625fc27280b906de1daa664c00510fa16bc0cb859d030a285c501899f06ba0dfc5058a0706de190627780c709ca02e43b541ef800a21f41828307061207bc0f880290026117411e81d9142e280c5008dbd133e01ac664835d1416281c1b7849b0c8133261828309000a0c1c0f8845d03de004c11e81d9140200a450b887d140636446de8971142e16bc0cb859d030a36b406084e9199136f61af83671416281c50d849706de01bc320c6411b7731c41a24db98bf2369a664c309060608546644db7856a1cfa6daca011482281a6d9c4ff08d136b605a899e9b57128c11e4da585760b0443940ef860a0c1c184823701de08d26d0c2191b21360e4158259106134ce182830718cb0364140404d805a0132570c4ff19a129260358088948b21f4183830908ee11e40fa803b12f529061828309147b12a403e823c947300840ea4a359a621232518c4990c2128b624d834494570dbc57083f315b5279e570815113cd27f60fa845f050127661f3894c934311bc69981d492bb0f744ae49738b5e1674277819706fe271c4d889b5119b0dbc272876a90fb0c1c18485ff890e011c0fa45e3804e046c2ff40ef88ba004c0fa4005800a27f42f1802513420d9c5228473119a03bc632800513fa178c01289a106ce2914466835f146200844b98003146a0d141b783391459178e51a85e3148a0d9c1ae89a1146201b443e861d0bf202e404445e3800a27f452089a106be28c4077847303ae32542f140ef947228f407789d90ac628aa520c8cd000a27f42398a39147a03bc4ec8cff0c321abc25c869d145715a45158293149128e651a800513fa0d8c1ad8365148a28c44d08473119a009467f806d144f185430e86190c9617e4357834501120e1c25a4a2380da290246fc479064d03be6c180ef07822922077cd8301de0efc51e40ef91be289c00289fd004e288c30e860101de360c2ce85ab076e28e41b284ff1342053c515857f0a8e146a6c1c00513fa) (q (ReplayFast.packedGroup 6 0x103c489881f143602543be838515d5286e21e8b05080210ec207881f030e063c07d816c942f10e421e843b0fbe10043f049f5852a28624e3caeb087210f43b389c711591d9e21e843f0ecd279e2d6859b087a10fc1b2836315d6139c4d8876793ce1d9c48b89f5070a1e024d8c439087a10fc3e487e107061f8a3e9c43d0fa626c4582843d087624bc21c8931080a20540cc818715d61dc404a89cc936310f421c8931087e241c50b89b11265285e21e8439126216b40cc859b030e2bac273877106d22732505c4c309d11dc621e843f120e0e143b84a078b5a166c2744a03932a2bea4fec5f70bd927d60cc818713991d9e0cc843d030e10fc1c18389139a1d9a4f3c199087210f40c3843f122a25541c3877f139b018406149c795d6110c1b28b04937710e421e843b087e25344a78383122526d62d6859b09dd26c61c18aea9357007405a8c9700a1269606d83b0933f10f421d898e932b13fc66a498f81b60eaa4c1c9b319ee268a4bfc81d102f100c40b497b838e071410e455585de15524bcc5c70a8d25de10a8c8292e705fc686467588da3672163c2c7047508ae137862f0455182e0368497144d00d601a860a8c6719d431948e9859e08ea473c53707d1075e0a78c7b03ad2226235896b10fb34c40e9408d816e0232405c06d01110d16036849706891fe623c848e8eb332ec67f45a581a609bc2d281d68c5b11d427b81d304da16960658614867b239c474840510150c161738888847b118c28d41f1805607ec6ba41ef8a72143a0e7c30d1091063624c869c800b25cc19e818d03de073c2378005060e0c2411e830515da29b40e886150c3a17542fc81f10b4a260c01d81f508be34cc1b383631376279c6d345a5867a0c1457681ef039e11bc00281d10c2a17540f886170d4618742f7862310fa2a9423c823d037a00b4246804b06ba09743168abe860b08f419e81ef039e11bc18285a50042074c30a861d0c2e17542f786a30eb1169619e81ef039e11bc2d280270ff207c42d586528ff306340028307061229e44ca89f5007634cc22f81f48b4b073c19e823d060a07bc23785a503a50c160f781cf08de001443e8ab503a2185430e86170baa17e435181f1060a29142294305800a21f41b389b1016e292211ec33d03de073c237800510fa08f4024802103a6185430e86170baa17bc2fc86a3060a1d6455a83671b8a26c23acc479005a1234025838706510c160f78021067a001443e8aa515da00b41b3804b016a26ea11ec18d000a0c1418383090ff225dc3ac8a6d130608f452a49778ff20634002887d060a0c1c1848a6912f608f452747f9831a001418283070612117423181f5002a00ec14089788eb307bc0e7846f03a2169630b86a30ff108f611e803b002e27f219ec1ef039e11bc002887d12e61694520833d12ee12643ac8a4e92ef073c26f81ef08de25c219ec9730b4a290452a8499067916960f781cf08de001443e85a5154a2a7c26f849712e30744464cc95096916960f781cf08de16943acc96b0bb71aa42d5c61f03a1169655f8497067b073c0f7846f0bb607420c6c1ef039e11bc0de800510fa064c2d2818d0b560cf43ac835f06ca0fec4b8831b08f225cc0e986150c2e1a8c464896b157e125c30884f309f22b6c1e883a8919307bc19e81cf08de25cc0e986170d4625c43ac8367119125c63ac835f06ce0cf40f781cf08de001443e8ab5154a2a7c26f8497096a1ad430f81d303ee083c6c8897a8eb30cf40f781cf08de001443e875912e6074c4b886190d5e36a424c8497149e290454f4973839e08240f74971839e11e43ac833d03de11bc0e986170d46320a4b5c479119b137c24647598eb2001443e8ab5067a07bc0e7846f0412074c30b86a311932bb43fcc47908a51d660e7800510fa16bc0cb859d030a0c24181835d06fe031c2778759136226ec4da897309ca0dbc478825911911d660cb8185018e0d741b1833d03de073c237800510fa071c0c687f90092364401d8a4503ee074c30a861d0c2e192c2fc86a31b5e01fc00d875900d629246d380b9154a2afc4f3849b01b60d1c51583448eb316bc2ce84ef039e295452680b909ca1d623fcc5af0b3a13bc0cb8185018e0d7419e81ef039e11bc002887d060a0c246d6820f016a074c30e85f9149202243fc80691b551fe619e81ef039e11bc002887d134a293c4bb8a55005a083c05b8c9888a71394246433d83de00940e7846f067a07c4329861f03a208341b389aa83e300140e781ef00422914012800110fa0d9c1ae89b1137607c44da433d800a073c0f7846f08a636440fb833d03a1114e0f78021004a073c002887d12d625ec4ca835f130600244bf433d83de00940e786190d5e0cf450389cc867b185c35186150baa073c0f78209000a0084522846f06be320c00281cf03de0084522800110fa2ad45768ad103e30dbc19441cf83de00140f88d9103ee073c5878473067a074430c86af190a12d21c0c11f01e1073e0e781ef004a114a0e7c00503e236440fb81ef039e0e04229c367138d0e066d78a5f00d607bc012861d0bf2022405c8ae683e30e04229833d07021fe4002887d1562263c01681ef00420d7c5738acb06de36bc52f806f068a07bc00283070612197c32b861f0c9a074c19481f708ee07c23fcc1ef08e6114e1b38b0e8703263c4e38381161e) (ReplayFast.packedGroup 6 0x11f44cf8439087a10ec3938b0107661b1a393c537011911f64cf847c8e3b10f421f847b08f228cc67b8aa28d8f0fcc49c83db125d17de21e843f149633dc55e45f3887a10ec4d24325810e2c34046899f15ee2b241da83248bdb10f421f847b08f2176651f8cf7155d0e6625184c4810f2654040808d087210f421f836b08fa021c57b8ae5064a0e642ec8339155e0f1c1b789148bb32b940408199087210f40c3843b0186263405b878307261dfa1cccae5010206640ca843d030e0f8c1ea83e107322abc19c80c3131a02dc097871c8733166c21e85a9087e0dbc2a38918864b2b94036831d087a10fc19283990be62aba1cccae50102066421e8187087610fc67b8339147e030c4c681bf0056080c3b8801d016e012c3b985e90732174a192cae50102066421c843d030e24c41e38aaf0672030c4a2898c810f2654040808d033210e40c3843f0afe2b7c221808712160dbc5558339018625144c4408795be01b40408199087a061c21f85d906de2aac67b83391476030c4c4802b0406007405b804b064a17b420485f7010d176621c8187031e10ec21f891d0812101c40889290afa05c22bfc3b30afd0c9621c843b064a103c3c1457f87e610e421d8939087a24bc2cd85a907b6151c49e447d8102066421c843d030e2b145648ac30766110c49883c715460ce4061894513010c9621c8187031e10ec393878302e210342be878683f711bc63e408d95d617644ca8afb064a166c2d4808d160a0ecc2a3865c811b0c944ae857f153217644ca8afb023210f421f836513960d6c567847d0d8e052434e8ab319ee0ce4521899303f600ac00e80b70bd6023234ec3c706de1a7232ec95d087210f432e89348d8f166c21c843d030e063c21d842d051a14642aa83170d8e238a4aec439087a03861f380e088fb272c2bf8a990bb2265457d8325087210f40c3818f13e605ac0a783b708f91a7621c843d087e24541f189068aff17642bf8b050d3a0a4c4f94945816e1dd234ec5d9132a2bec1928439087a0eec08e899306722acc1e38aeb088624c22bfc5d9132a2bec1928439087a10ec21f857f085a05a41ad89f315d62b3c1db811d13260ce455985f3878e0dbc483447d902a0f7440c4329806611f419445d98bb20d9458285f3162e16b42d1859b087210fc5758367162616042738563128a24441c189488bb317cc192859b087216a429f85d907be19761ee89428bb32c5c2f985d90b52166c29f865d159e168c21c843d06b60d745828aeb16261604221856312b1197619c8ab3064a10f421f8aeb06de243c1ef89068bb3272c2f98b170b4606642cd8187132617645678aeb01860d6c1ae80b7160a2c4c2c085630ef5176632e8993139617cc0cc818715d6030c05b85d90d3a2c142d6859b08721dd41c1836309ce1dda3e9c43d08760eac66a801508be32ba34ec3f315f60c944cf811d13e519762f98993139606640c3843f15d6030c05b87648be72c5c2f983c113e5183e32c83448be72c5c4cf83b515f51766192859b087210f42d4843b0a7e17644ae89508bb310e421e843b07be276201ec03d195d0c962ec83650b5a1a74256859b09ce2bac1928afb0fa6183c1c985f3159e066421c8187087e1974485894106de0e1c5598a410ee919762d6869d095a166c2738aeb064a2bec3e9860f072617cc5678a1b0332061c32e836f07060e145598a410eed19760cc8187087e24341c489cd0ec9183e1928afb14062c5c34e84ad076a10fc21d8909087224e42d6859b15d6139c51345d9864a2bec5018b170d3a12b42f98acf0b46166c21d8b050b020ee41f98563127d0c964cf89f30be62b3c21e843b0756335400a845f195e2acc1928a2b14062c5c34e84ad0be62b3c2d1859b087e0d144e58365160a16041e1856312210c9621d843d0756005466a845f195e2acc5018b17133e27cc6558a77019e13dc0e1869d08e217cc5678497063a1f4c32d865d0cb21a5c30786b7064a2c141b289cb00da008c2ec4a039406286c3e98195030e0f1c55989f5867204ba0fdc1fb13e9289e1c1893a8d3b2c4c5138363160a17cc4ca8afb07661a72513cb13144e0d8c5824a27944e17cc58b899f15f60ee434ecacf07e610e421d893908862baa2f9c5f315f61a744cf89f28d3b1a741ae8b128d3b0d7c4e5802314a6298403585f315f612641ad8b0502a2022c2fd86b50d3a265458b45f38be60d7c4e54a45887210ec40e893f080a25122f9ca1b148a27cc07d8a4513e60d7458985f306b62c1452687d3087629541478a9894ab15a40aa881d07262092526ca4513e60d741ad85f30b46166c50cc28f0b0d17ce50c802506ba2c4c2398a5314c201ac24c8a4d0be617ec2fc86230d6a187411484b504ae074a529c43b087e293e03e84a906b129360128a49149a264c05b8aea949b1f4c1e38339156529160738a27944e286a515c36f15d5286e5158a030b52166c2a38a1a9457166c2d48a2b0a7e27cc50d899f15f5290619c80c28f8f10e421f87d70f8e0e0c3ec4a1b8fa610e421e843b0d8e286a515cb170fa6166c21c85a90a7e0f0450dc7db07b61f5a50bc43d087632aa4f3ccf90a21271e15782b104ea07ac23447d38b5a166c21c843d08761f4c4f38b05142e286c4a68a27133e2bec1f98acf06ba139c4e34a27832a061c0954a1b960a10f421d843f0802)))) (q (q (ReplayFast.packedGroup 6 0x11ec23c86410d8e04941cd820d0a7a16a42cd85470efd17b61b285ec8eff06540c3865d0fb6366c42b471d8d8e267c0e046fb94d633dc51246c7832a061c073812b08f211ec320811f0b52166c2a3853d08721fa421e87e507aa1f6a35ac43d087e28ec67b8aaa8d6710f421f897d19ee25d2320c43d087e29fc67b8a288bf7083c51c457f887a10fc4c1439b887a10fc1cd44b980ea08e225bc909081a248a229c1c1133e021c1b1835d06ce27144dc857f138110b6104808c8383021c4ce81c106ce27da1cbc46f0412114a0e0c087133a07041af89e4838304944eb81bd072e02342378087133a27ac21686c713f6070418e86950d5e137c259856306ca27ba1acc43b087e01dc1ac442d892e12644f28a5313b90e5e25b84ad010e267404685ad0b3610e421d836513de0d7c4f283f309ce27ac195c4df0886256a0e0c43d087613d427b89ed1956277a092c12506ca0702115c6a1091507060928087133a02340ca859b0b5226b40e082b113460a542a089d50a720a544ea899f13820ed446b82a3051226a20e0c43f087a33dc4d989ad06c6274404685ad0b3616a410984e909c2070410c82950a82275429c88608383138423c846b133e270418f896d005a25dc35085d5065608ac0e089a714a626e424b86fb0c2108ae4cf89c108760e5c1ca893a838307042358a30824b168c2cd8125045628641158125085a0a5425c8b1b161a15a435a44b98972158c2b3894489732c242b2828f152d10b611581250b5a166c274808d0b520a542a088c109c22c6c545853911850cf656a83f315f908ae4f7812513ee08ac4fd85630b46166c2c089f7011a16b42cd84e909c22302115c08d024a27dc23589ef0d8e168c2cd8439030e063c21d828b0522277c16c816f13c2161c0e18569132a0cf44f682c9063e13e44ee8a5313ca125c6474125810e04940438367133904962d685a30b360a3c09284a3052a161427784c4824b08ac147818f0b460b6c046859b0b520a5414485410b0a0d9c4d389af13aa26a409289ac84570d9c4e241258ace0b2429c88ea810f021c1ae822b024a021c04685a30b3616a421689fb0a7e14dc1ad89ef0b02158c1de894a885b021c1ad822b085a12de4ca89ec885b08ac4f783b3024a08ac04685ad0b3610e4273842d13d508ae09280c3010e02342d6859b087208ac1ad8a15133e336c2738a0f085b137c2218940845704940438295133e294c040808d0b5a168c2cd8439030e063c21d835b0b02139c147828905b605c411584b7038212642168a9515ee29cc2b282c9067910b6235831f09ea10b463785650d62323c34b85ed07721442216ca93085a2a5a115ca6716022a7453e84f901a608aa25bca5b14ba2964216c5630772137c4a44125810e27dc0618a1d14a602041ad8b0914ca168c2cd8439030e063c21d829516361604147828905b62a6c0b88a7b0592159c19e40c3810e0d740438a530b5a166c274808d03f61864357861d0bf20094237835b0186299425c8a48818710e421d84e1024a12dc45c88b50932100c52e4087811a021c061802506c607ec30e85f9085a2b540368089097302e4578442d811a11bc01281fb0c2e1a8c10484e104061c742464203892e01b425c40c3810e030c2168363011a16b42cd84e9003a267c040864104062b144c483391556002456f42038bf6061c0cc8081018e11ac00e8001087210f424b86b3130e138419c8125155211e41e3820312a91ace26f80b9087a10ec3bf4641933e2b5457e899906722bc455c8641078e1d9a216c0c3133e02342d6859b0b5210b4359850b11c613a457e853f0a6e0ed44a384e515e125161478a9a91c70d8c043432986de0ca2359c087018610b41b186b28d6b0a3c54e46b3943a0a5458d442d818602342d6859b095a13a4216899f0d6a138435946b594220a5458046b3887a10ec45388af072622d2216c5ad0b3612b4274808d010e030c4cf842d158a17ee2708081033210f40c3843b1586031c05c877e885b142c046846b092e10b42fd86b5024910b6036859b095a267c2d184390876022c0a4842d0b060a3c359481b88d62bd42fb87c999161dc61b786ab0c960d12359c08d08d616b42cd8a0f09ce322c3b886b30d56192c1a2836f0672281225cc4390876187430c85f90d5e022c25c878182921584216422b859208aa3bfc7770f0a0e4c3c0477180da11ac6458d3919211ace2358439087a26044c4898700da125c26f8c8b0d561acc32585f9068a0d1c405838512820e4c4aa4641933e2bf421e843f06722ae434e836f078e1f2223ec4a304750e6e23d8479064b27fc67b8a048187279406189eb06de27ac040808d0b5a06642cd8187087e1902101c6ab0d5a1754351832b07b6122a061c9e5010e02344f180c304060d8c4fb4203887e10f467b89db067225bc0158203003a1f4c4f681bf00da0c74363846b092e0c9435088cd13d50c962e9839b0c21030e4f1833912de020404685ad0332166c0c3843b06c627ac06189f709ce02dc26f8784810f02040c3818f010e0c944f7816d08f91b1e21e843f08f611e44ed8cf713c511f64fd808d0b3610e42d4853f0a6e0ef423e8943080a206a23ec43b12790c96043832508fa1b1c4cf859b0b5210ec29f877107e60ecc49e477188722c041de894308862b7a393c98906722aaa363c325010e) (ReplayFast.packedGroup 6 0x1d14132888c92ff0644060497d836e32724bbc89504c220fa4bac89512e309943a7496f8e9e25b612e886e92d725ac12e825b0e8125ae43382650e79259e132875092cb0e1444e495d92ba1d04130872c92bb098c132883092af304c2b28c4492970294124494984b221b24a2c0a50356032249dc0b90e99123623d848c925706ac060492584be224a486c07b047123ae23989708b4b13e42d248e38b4235b232ec52b0cb907be23681ee91af11cc64548cd804a222240dc20713551fa623588cc83af00940eb47e588d625da35ac1a31661133635a86d6876313341d842c7880a0b1a3e4c02503a51f1e235896a8eff11ac645451d880a147224ac11109291d9e2958d8a8eb30b9468e471d884635ba37dc1a31a591b1e2118d0a8d37157434d43158b8a0c5235ac2550dcd1ace37982530dcd1a76594820504262caa330c06b093208a232ec4670226006c19a83d08c830d34055837a8c2314cc6b045fd80ea01c42c54371888a19841b845f78b7e151a2f9c4eb0bdb0d9c06245e3827a0fe22bfc1af0891126e0c4818102d90106020819a892b07a4158446184222ca20efc47b03bd0fce218843512ad0ec662b87e918ae0f644ab439589a611a21c0c41d06923554226817f03060fec2d08c7286b3140428d433d8b3216842c0432b8b7e14fa192c5cb0ea50c760dc80c6858f04d40d18158839b09943a54129856e0ad43f440f189ee09b201ac1cd132a00d42d6859b087e04a407889c115ee021c1ad8363007a2b1457e84e715be0dbc26f890c81e304a401a81cd078e03c4073808708a62714503835b137226fc34e8767136103c601a83c7087210f421f81c1007a03440788363120e24c450389330706138457840f1838200f41cd8035039a04a421e8187031e27140b68815029e2a5c1488a1501e2047c54240f180461d640788b090bfa0d742ea8ac915ca0dbc1934129806a073409483b3078e0ffc21c843d030e063c163881502da039c0438931088626fa163c3b3078e10e421e82c7080a24c2094c3ff039a265421c8187031e2704043815101ce00f40b6812915bd07364ca803506ca0d7c2d6859b087a10fc1b384e7039a2b9457b8ac916120c5e26f836f078e245a0e6c5ad0b36139c21c843f062e0cf418e8ac5039a2b7a18ec43d078e0ecc1f9893309be2b0a18bc2c70b5a166c273843908762bf41958ade858f10f421d83c7054b0ecc497420392fe20620e7c90d12820e143bb41cd8886137c1b789248253110c40c403d806a00f41b1836506b604a40e683c1076e073c4ca8ad913aa206c58d41cf88de27045628adf0f922bf2094c5ad0b3600f41b184e706b6039c01a8195087210f40c385a9087e04a44ca83b715be04ac2a384cd158a0dbc49584df15f904a609483c10186292a0e6c3b714220f044ca8a1e807b00f44ca83bf07822c32094c03506420cea01ec3bf076e2bda01ac03d039a00d40e78124806b04a401e81cd024a00d435980e7136a338c55487c702361902094c03d039a04940e78035087e10f467b80e70d6616b40ca859b0872061c0948a37023a1f5c22187c7147e0d8c27341cd887a10fc192403d807a00d4359820f0406114c0e6843d087e0a9467b833a854b16b42cd84e9043e291c2708854807b073c01a86b3041e00f42f186408407021c2bf81c1133e1ad421f843d08de0a9467b831f006a1acc010820f037a0e6c1b3835f04062ae45518a0707e62aa424b89bb119a0e546a442a58382267c35a80870afe0d941d98a3e84072abc1b2835b06c615fc5518ab90406074a01ec0d1019e00f435a85090df5073e1e083b70d8d00d619c8aa9067228bc2d6859b030e13bc2728035151e0c5c1528a050432190410981ce854b13941cd846f041228d40e84035867200d41488a0507360a4c0e080270e3900f621e843b019a03441d886b4806b17dc01e8339006908ee21c843f0cba250c3ed80611ad500f621e843b09ea13dc35a8cab0df500d601e8a05037a28bc01d85f708da00d4230845f08ba0e6c11d82a5010e07042bf85f306b21ad4551831f0c22126c52880750036033406c82c70df50a9601e877f140908ee350820908da0e6c29b848e807b030c5174035807a28bc01a8a05018708640ec4035806a1bec320820d08de06f450b86b5063e00f41cd831d14a2030c2bf835f1546126c15281c1051a17dc27a86110c2a0742061c0350df61904106846f142e1ad4061802504750c7601a86fb007a28bc01d81c7054a021c0e0857f01b201d400d42a5806a1bec50b86b50c82009c106846f0477074c30e8601029b03441db8380806b00f4517803b009217b41cd85ad0332065421785a9038609a432082af03e607d40fb8219140a162c2378a5315460c7446b85f70476033c01381d30c2a187406585f9132a1ad427c826d04de0b1c152857f00da174c04580890266053404d8034858f294c551831d00ea032c0e1861104de1254163423b945e0864502846f03ee09a40e1839b010e07042bf899f00ea1ad427c87e500ea294c551831d0b46063c16c81d10c2a184424a823a91af28bc10c850b053a0a6407380870afe01d43f2c16700c6025a3bfc02707362aa438ec46f041221f41cb46fb887a10fc37d46c78bee265435a45ed887a10fc4b38cf712c90e6e23c847b0d8e021c2bf871d0d6a0e6c1d985ec8737)) (q (ReplayFast.packedGroup 6 0x1c02523c29f148e0a62524c3650b011ee62d085990b06145c2654509856e1ee2071c50901c5269653387a691b7071400d48cf8576233a3ddca67134a1ed2094c12911b60b043dd4a4781b203f2520c09118bd271e4bb89c68c13153409986090ad918fe37d863f0599236e09488da93c706240c8807f18b924065a980b51659232e2098cec918b33ac23443af97f214dc5fe40e381c60eba3c4c9e309750dc62da8370889b05fc22647558eaa232c13288c48eab1d543c448cb9202096446548c584ba23123aac75504b61d7a2dcc04706750c3e2dc830e947f036c07e4a37946e13942708b3c946f2cec2718b3e91bb029c1bd47bd8f7a0adc3e247f791ba1fda4d4c4951a3525fe0c0897e92df06044b7495d834625724d3c5af0b4216b42cc8cd303e923ee62e89a9003504de0d480fb11f605bc02c81370272006c0e281cb052d18c600b80fc89b305fc31842b18302269a0e6c4a5046d017e531805f147e166463b405f947e073415884d900be28dc4ce405f89b20ac451f81cd00be0f845158a37946e26b61b384ea935303dc0934551838e071410d405f839a22944d489f70362017c1ed8551114113664d68a3e85630ac426c4a3f947e0ac43d98753039a27946be89a2947f073451f82b1117e1d4c4f28d7d133928fe2cc81cd13ca1d4c66b8a0f87ca27da4d4c9a9106927de446886904b21d124f2c1310ea526ee0c083ce867b10ac261833c921b0b5c48682d89353290444649a78322031a4d1ca2f0e2d267651f88948ea729845248a5b11490ac62cc8753056125be0c880c8856307344b782b114c607344b7896b07c226723a9ccd70ea5264e19683ca92fb1274262413b82760bb413882d892ef071c0e582ac92eb2eac2728ba492df1d4c2cc897c8feb096c3fa496b90d2096c446475394c61d4c0e6813112d51d4e0e6896f0b3225ac3a98a0f134d0e5626b8394839b13440e688a712ee073426889930b4e1bf44ba8cc4932713440e68599132631dc3d9499984f20b624c9c4d1039a0f9445f4981900a0b9c4604977839a25dc26886fd132525de26884d982ba22e20e6c977039a1d1c26c49758a2a35c226cc1cd09b204c44cc44d992ee073426c874780c632b226cc4d9039a16643a38c7713111d1e26c89f712e9136609881cc89ab078c52841cd89aa13643a389a9148e1d1c4bb8a5f1122073403180a5130233f43d849818e8e22ec1f288a48e8f298c4f28a5f12ee26043a380a513761ed44d18cfc937702941ed89bb0f59294613a82ac937706c402f80c88e8f25d41ed888f04ca1d1a4c0c9e514be25dc26a84d9130202944a584691376296c3da498192ea0f844c049bb836226ec68c499989aa13642cc85a714a2266413286f308d1279653189e494cf36946d84a658396142423446499aa2078c3244a5f94be298e2cc85a70a8d297e52f85990ea629863da89e51175297e29a85990ea6297c52488a494bf16643a98a5b949227943d549a98df211a24c3c275055d25de2688987124a26a44bb49bb8b5e169c6608673074e01cc32e497789a2261c49289bb12ed29661f3883e94ab0f8c45c497792ee13444c389251296264e5238cc492ef13444b08a4d130e264c130897707ca2232528c5150a81293641d883507c61e52134c0e704d2142c14d494b8392071c4a549879942261a525c11307a129261f283e10f61261e4c389ad8b321d4a4c3c131130d266636b8468930f13444c389ad09a20f8c4cc4a478a2a28624ccc9990f6526c61798312930f26c445c469d930e22fa230c4610d3926b64d688a6948706d42274a4184a621a251fc74f04b221ba515ca2b0e9528e621083fa946f01840624a3580f208e22a5c54b026a15ac304c60902ad28ce1738802946328c45e681f917b128c610481ff176128be3d082590f4d28ae448825910d51cb6515872d0e82094c39e472d8e5a28ae6c1825f04aa219a514c2711901289e1788d34941f0f9c5074a2599de111250ec3891439287e4b2874c943b0e0c3a14a1b87ce1d2a140c2e905020a7250cc5990b4e1502507c74b04ba21aa502c3e3114d280e20e844693ff05fc1fc48dd85820ad446e49f787ca26021d6c3fb07ea05041d649e1883e0fea4a4c96b0e9a2524449498393c2260c449825310d927ce3d387a104b61eca4f7c479134124ce1ee8932822f035c08b49ed80c608924f2c3e307ce22a206fc0df03350ac6448825b10d5045608a82b091d7125c47549e383020f42070c0e1135d1a260d082e70d1127864c1883c82ef00945248da303a5057645383e1117d056e0ad817702b9277e4ef8c511825277e27084e51829257620886fb194a0572415c82b107a1d3412a886c924b257441e89250e991cce39c87330e6f0e0c39b49dd97fe2fec2708bf892c3272c3f5894707c62582478c8f1070a24024e5c9cb0fce0f843ec49d993b2276e27284e3175127665d184e11741275e2708bac939b0f9c45f49cb87ce22e24ddc59919ad26d63d883db0f5926c63a58263107526be3da88bb07ba22c24d6c8351357098c3a2482b9056095c131873c90571cb412e882a9353029468849a78e2e09743d0499d933a22524d2c2b70f45268e4ba805f0f69267612d886e93331c5c131879493271e5413087a693131e9c1328716930f35743a749839306096c130882a930720c412b88669303) (q (ReplayFast.packedGroup 6 0x107c0c18c59123514ae10883f30a1a02dc1c68437086a170c33443f3886e10d448383c9816e0e041c64353816e0e342cc8a02816f02dc1c6843508620f241f98353065a24c21a9c435086224c41d1870d06a50fce11583c9042210d42188af9073a19c433c83e90a762a1a1e4c52b04220e3405b83c904560fcc32ac3c113e10fce1a484350862036c1f9866d065a0cc4387801b0ab6355a1f9c435086210842118a3f0caa2564286854507e519561968d4d0b4e0de2295c21104561c2a1e4c0b7071a0cbc26b834906f102de21b843104560f24295890b0422264456683bd16060d941b189c9162202dc00e86548e170ed457c452b886e10c4295890a8283050400d452b879210dc2188707086a24541c6822b04220cec1da833506660d5c57c434f869e11a21abc3a5074611a41ab801a87930e341158211086e10c421a89150672242c1de83c1076a2c0c4f88af90842108c51f89290216013c286892686a70e541bc837f06a60644545846886eb062c1ba83fc871b10dc219843508620f241c6894d123a27fc1e683cb0322169c1bf438d886610d4490838d12a614ac4a885c90ad914ae21a843312420e344a9877d04210e3649083c9042214ac405870b065a0e32385ca690a4e26ea295c52b07920f3c0c08a6907962484108832d136d14ae21b84330b2e169c25d81830a5631cc484452b8a5e149c2958921042210cc4db870b11cd0f262198435132e0f244a7892112a5253e21a83c9086608444cb856d0b9225443bec50d125d15b60988435086623f42c8858f088e335c63583ff0efa207c17389c30c0e1b3c2b68265095a13ac4a749c3886610d463b87df02f605e4465892e8793265c108880b065a0f244e18d71136d270e4cb89218b861094223491f84ca247a405c4370866202c0c08183036a0f4402785a706fe242449083e50f95202e53484bb0b2e16642e183d1101626de21b8433071a24224cbc431086610dc48e89ff086a253438886410226262e54586d30b4e14ac1bc88e7869611a233dc37906f6169c1e9c19107a519b61bc837b0b42352a305c60b19fd19a61c0891a889b170c226438d886e10cc1c6444d883e11344f0455b8aae156c2344667814e0dfa276c05f06fd006600c80fc882b1704276438d92421434491422b84220e3426f8437086210544fc8669045619b446f86670c9d19b61ad8aa08cd3137c21b8431071619a434183bd054908ae236822b1559199e333838a882b08441c684df08da10dc2188537071619a4335867d0d4e239c24983bd03ee0ce40ec8415131619b45094415842211b41c684df086e10c41c585370cd61a9c24981f713f207641b2835b141219ec4db438d842210dc21889c3082a0ef4583836506b6273c56983430cae193433288df071a2adc05b8339132d270e1b3836306ba084421b8431082a0ef44e18ac70686195c326866511be0e3455680b70672262a20ac211086e10c420a88e6951b128423449ff886e10cc21a8431129a0cb448e44b3892e0d0463184b28cdb137c21b8431071619b430f85fa93f310dc21883410716199432b499b802a03f2473c4350862239a115c47911be14dc2ea822a8cf710dc21884df071619b4331c61f19fd105633d866713fd0d0e21b843306850a96219843105490e76219843509ea0e72152c5630829084658a82110cc6266a108c43708622a6c54682a513f2046c33685f1017608440004341886e10cc24b8340953702ec1c646639536198c2ea88df06722aea46fc437086a237a54dca9b16290d0e036834293a7054420b46818686192c34042a5962a0a9456b89d30cc62a6e21b843113ff13941c549d3886e10cc32583410686125c0368b1906ce274a152c35b05490d4606d801a854b2c2c21b843508620a941a8834f069227fc383890b122a044c1d98aff074623124ffc447152a15fc2248595147e27fa152cb0b086610d454d8447152a15fc2248597147e060457f83cf05492a6e1ae8b19086610c458a84df09d6256a54cc5cd088d28f633386a484db13e413645c58b8a0c4a029c053199d16ee24b8346888b16ec22241cd839a28f46394a95836a1122549c2f70b112a3e62781f4951714bc1e84a8988ea365a31ec1330c7a0b32283c013015207cc63345038a0e140c2d844fb89fa13ec2d8486181f233d2291c5250a4611a2424c5cb18b521162938843865a1b4c405c19106fd19564058655068901462e684ee809f149c1e8400180a2000402747398b92111a397c72f108a1ce412c88488e63120c2d8472f8e62099412d872e8e63210c12e87309097363400d8cf50076093a39dc84b0e76099443041f983f208145ea4251838e0942542c23d098929fe27f83a894f71d144468265114d29e6213857e94ef11742624a6d893e1312535c5a10b2a13b201ac035011929a62e484ba94cf171c27749e18aa627824d8c5c51361261e296898689ab14b426a49b588e61f22299c5c919ad045629981148ecf043c3b3471d8ab61c7207fc10301fd26be14b857d053903864d780e1136929863d588a507ba22823d6c3d507c61eb23ecc7d91281296641d8a590f291f6649987d90fc70f543f1493387c624ca42dc3d910b528b64188795058220fa037c06f1459297e1db83bf1891296e1e083bd076a2e9a528c88d0ffe0b84440470185e632da12bc25704c2) (ReplayFast.packedGroup 6 0x14a42e485468a97167c2c244f9814a0e82164c2e519e1055e20281a30b6a152a069c4f901a504d60d0813502ad09be29482ac81a7034c164826f0c5e32fa365c02108e623240e946c78b960c4a153c271055a0aac2cf82a68d87167c2c146b58b8e1502348c2e51b0919e626783788ce310440d18c788cd31bb4374825b0dd519562e38a6309dd127e1998db30a91127624e849f0b6118ee4c189250c6b017c20f45e18bc2098c13087188c5b09843ae4629998a11a4251858a8bd317a43cf46198e9a259445c45ab864a249225dc84f070a2172087c10f087a03742d584ba8c1b112422381830b32162a305c7b3126622e2300c5c918d517ae1f189548bd31c8412f87c48bc31c543cb82650f3d1766087854886ab02ac1aa45d38a2a11a2289c51308d1174607b812a833b172c0ce45ab8b2e0f3a2c9c73b0b26098c13087628b271e3c12f89048b2322544b888be8b1f15143a942358eee215412f88f88453098c132884683f708e411a84a705b1077e1cb8d3103f5002e120849903be002c1144579852a15122a4c527079d07f60ec81f98af207f40fc8bb283fb07f42a445798426152203cc4a300f10956348857904aa094c3b045798eae097c463435986b20a5a2b6c333021e0f3c1d384688a9307e45d781ff177507e610481f88a571734108452187ca1eca28fc0b9072114462cb85a709dd13b64bd86e680f311f411b8079049d0d561aa8c72885f17f4425442d870a1f3a20fc0a5049d0f4e2e085488793017c27443a183c6093a0acc13305ca05621c0c5cb19f5073611a80ab03990cfe2d586c2864710f469b42f18b82130c2a442e38b82282a166c6390822153409982cd05ca164c6c286cb0d6a147c2908628859f1fdc3f542a783120b62136c5cf062509462ac89988457173c108c05f09dd075e1788cca837b14642a2419d8a52151a092c47302490666069826c822f045c0cd4177869e0a620a5c0e31b260a6200fc01f13490496012860a81bf072412840898612173426885b080970c1c08680df006314a4157402f84e60aaa016c065025900ae15a87b2803f0c2c3dd4009803e26340468ae5001228542d681990b3610e40c3843f09de1394015821900c6093c64e8a1f0ea900ae00481d91429007e0048a15024a007c0158049042202341cd8ae50b5a06642cd8187087610fc27780c909ca085405d876b0dba1b8402587850bd217c42e986a9067e1f940168ac880132b940468009155e0ce44c685fb0c321abc017835f15921dfc1714009885a0234017835f15920d9c5848ae500122222017c42d138a00bc564835d161226d430c86af14a6297424c8473096a138c572402f805e11bc046402f938a01b4044898d06722abc18d8025037a074c30e808704221784019803102ee00bc5864031807a0232017c22b004a074c30d86970c3a180430a866f0c4601b418d81bd12d210e4217843f042217840eb8d9f01e614445448033006200bc54b819d029618340be863b0c6a0f9c153862d14ea1d6450b8cbf15ee29741d082cf064623820bbc61d06722abc18d8087042217840198034811327140128207016a05dc564806d011200ac2f5417794a629740bb8473005b0d74584402b887a10fc015802d0bb10dd61b7874285c70d9c584421181a2033c108422b89ee13d4108ca75142e2bda0d7c527079505ee26584ee82f30a4c0954145836e358a05bc2e3016e05e420e83750892111c0bf85c9144205120bcc0b705c608442c88437086605ec0bc858f086a244c1c08909026223b42858425084e248c40781af045612ec53487cb0b2e146c27f8cc0835f06d43e581af101e08ac4844381886e084421982e3026223b422484470372173448f876886eb170c20f8446828b0fe42ca8446828305140a042e3842210dc218889a842308441f9838107920b8c10885990b2a02dc285859102f605e42c78435086235541a486c70af231cc1ba88210a362564498818303222b842e5812b11fe08ac3f0438187020f221e8c1b706210f261088433086a10c41e483f312990f2610885c3079214d4171851b016d0f2610883c9086610d4218894d0b9225421e4c3f304210c3e0dc844885c708441e985d10b8617241e880b70a02165c2858591086605e42c784350792254c47e895109da2a541ff82e3061e0adc36888d885c710cc21a82df05ce0b8c40f8c5311c90c3e2b58d23061d13b621a843312a21f7c21a843307ca24ba1e4c211016e13fc2cc859707910f4e1e880b709fe08442cc8597086610d4218894d07930cb41e443d1816e13fc10885990b2a0d241bac37906ea31ca1e4c3d306fd0e8e1a48d52871b0cbc336437789fa13fc2f14147828e157c16c421184220ddc21a843111590dde1088433086a111c1c0856d084a254a115c2e704550d4e29386d284230d4c1088191086610c41bb8711065a262a1bbc21106af060c25d435386a60d246a14353842206442d3837707a10d3e233851a8457104c6a788ca84230cb427640b7871a02dc5018353016e0e341158211086e165c2ca83c90a562a542bf844902fe06041fd83f919d60f441d18335069e0d5c00c8654869f1c141a7452b871a107405b43f38b32165c4214353816e0e3421b843506a60fcc2e4838112310fce05b8a0307190d4e05b838d042210dc21a835307e6143429584470976))))) (q (q (q (ReplayFast.packedGroup 6 0x3e325866f0b76003c1cf44f389c623aa273c113079912de5fb8beb0ad22fea24ecbcf179615a45e0447f8ab60fea22dc14308a704fc00d443f8d46114221ec01d18fd10ee22484470302360221cc30702120232217c0f70b19101611681431a52162a021c043007e02321e3c3830e3d0eae10b81210a7a11fa1cdc46d18c10c7e1b7838a82df00e402b803702dd0c5e0af808c8083149c2a340098012010211dc0091a81081e004842e8383002424e41178012045a025c009009506fe00485028337002427d419580122a3a091c009024505d6004817481bb002406e4187801231320b7c009190d04960048cd281af002465840d18012035a066c0090b610236004819a810f1f0c1ea87c0807b00f4043885307ba2142043c3e310b500f63cc879b07aa1e7201ac4e3040d00ce00481c70ae615dc2608cd308d10046236843b0a1d00260b7800906c6004401983b5030e00d41d5859b0b52023429f8537047500ce008818702de00241ad83ab067200d42d6859b087a10fc55e8b1b15b20f1c1b7808d09ce137c48b4011830e05bc004835b06ca0eac19c803501a22af458d89d515b22c0418d836f00da267c50b8345010e27ec53e80cd0cbe008c0e1808d002200cc01e40d1830e00d41d5859b0b5203444cf808d038214fc29b83c1047503460c3816f00120d6c1b283ab15fa2b144e08125142203440618a3a830f05bc004835b006a2bd45788ac308e2125c0ca818715bd065601a8af507560ce455483c7076a023401a8af50b3610f42d485370a7e24d20c3c3ab06722aa418d899f142e27ac25b8a71038602341cd845b0ce905361c4884c810f0eac2cd8439087a16a421f890712160f6c2a1823a806b05bc004899507560ce41b2836306b6023401a8a07062e021c068c3ab00921c9c5628adf15fa0ca41b7860f0c9d021e1d5816f0012265419c836506c60d6c0468a07062e021c0738195087210f40c383b701a22aa455c84df02561f62068c3ab02de00244ca833906ca0d8c1ad808d140e0c5c04380d1063e008c01a81bf080a00cc32980110c0601b40a68a80862f10f421f89d1137226fc4e0831713650eae0ca859b087210f40c385a9025e0eaa0f8c02103e110ee63486bc881709442344207840e1b2a202c3c719350ffe0128a88877317c4485416f82de06542cd8439087a061c2d4812b0757151c070416f81ce0eac0b783ff0b46166c14984530b0d0eae0b783ff0b46166c2c0835d077105be0b7840507562912202c439087617a42028401080e20a2202c43b087217a4412840d10450ee60b7840508160ee438286ff08121c1a1dccad9077213ca383c439087610fc407840f12391c161b783b30e0913ce562899f09e51c161de8b010fa62af237fc439087610fc4088401101d102e2058adf133e2bd4279c3c30381102e1dc8af4880b05bc3ff843b0e0e101445143ab82de10e421d83ab102e20621d5c439087610442058938819b10f421d80cd01a20eac58044b789e613d427b8cd514e505be0b78439096e1bfc382840705ee22f2382c7090dff12dc0b7843b05ee063a25bc43b114612dc45582f702dd12de21c8403114905be21d86ff02de063c1c9c8ab0806228a0c7c40d080222da0b7c16f087210f421d88ad11660e4c452416f896e0ffc0c3818f02de267c56f44b78dfe0ffc0c3818f02e235e421c84b70e121c144524709887210ec4594705887210fc20389290f1a0e1c38289628e0f10e4452470586ce281a25bc43f096e10042018911070a1dea25bc43b087e1c0c1c284b68e071dcc20687868dff0ffc0c3818f02e2168c2cd83670b0d13560f184d5005e33146ad46f9897e11a2379c4c10a4517c61c28387128113364bd84cc808b29843d687b107b222b2020c045008108e603e84a90471124e057801a89230e1c39b433f88ea083419f81ee88ff139405d80010be21aa4228c49308a21242217c47f0e61031e21780c684fb119c13e46ed8aa628e2029c10700a5022621c8088805f0434017435589a60d5205bc0b713d11bae05b89848dd302dc57446e7816e2b8a371c0b714dd1b8605b8a828dbf02dc52b46dd816e283236dc0b713791b6605b8aee8daf02dc56046b3816e2b72334c0b715e5182605b8aa68b1b08fc0588cf48ae30b94304456f8346289207fc1c301fd09f6296827c84b30f0452f421f814e31ca10dc56f043e07140e380630435087e05882590de505de0bb8571038a071c10f80b100c6096612c86d682ef05dc3794257816e2a42129c58d04a61c0c058823f04ad1636058823f0cd1094e12980b08ae305dc2b7c6b3016113b60e581c704dd05de276817703761bfc37183e70df1133626680b089db212427641778396071418a817689db072c0e2838100320a5a06fc10b009d02c6276856f038e0724366856f0162252c2b8858d01be1b7c1c287088b1b071c0e28a308ae315bc4a585710e26098c36d40df8ae215bc058858d01be1b6a2c6c5710ade02c41c483870e0d037e1c186d8816302c426d80de8ae315bc6c681c7039209240c18d7e88cb1194262456f838a071c2b7821d0dd115be0e281c703f112e62b8858d0add129e16c82d5094e12e2316c5c719e5149629284888bd31024209840f12bd09565ac8c1102a22e4211ac2550e5d08a611a82290c5a1cd22f0c5e10bd11b4e2d085848c5f) (ReplayFast.packedGroup 6 0x1fb4173841102ae15c441c828d028e20ba0e4c2930a89064e25f8542830b1004084c83f10760f8441a4107820e176418a85f30bb206cc02984650e69041e08484cd0bb206cc097810700a6178465e831511f606141ae842c830b0d9c02941099b121762029c5d9025a014c2a282930211014e2ec8185032607240294193830a13ac49241858bb21004651883b107e0f6c41b410989d617646bb8193124a014e27585d9030a17840298ccf0212093431d41938bb235dc27585ea830b06140c9812e8bd724940e4c1c90bc2345c667807518b917860c18c8c8bb3100452645478b96151c29380448b271ec43d487b28a672c7448044ab945233da230c2e904d9114e38582ac885b0e6403f440183b211821fcc395043d0f7e1ca8378845b0b5c16c822d08a50f762f4840d0801043e3b183dd021d0f1e23184c485730ae41e3878d070e24a21e3c38307121dba18ec8030266220a183c737176d034e61a8bdd185e034c5f042b39156223417387fe821f24dc201892e81bb0e1444540c7831218a205fc229071210b200cc17702ce006201ec2b3021e031c01e80bf0631031e159804b0be618d44c140578ab60fe2025c10f007a00ec03380bf0632364401e803b00ce02fc05e85f31306017c06380dd021e14cc2ec83670096015c4ee860a821f279415985f30c76364401e82b3017a02fc2f9898300be0afc063836713ba1ecc45f89cb07be043c45742eb8b4e12aa15cc79112c60e1449642b38d3e00f403380370076337436a809705660bac3dc42b1838215cc2624205842608145e6425388de21f211ac6bd177108a639083c70e3507f62df858481430c1c397408998222d940a78b9e810f14a43d64057810e1dea01ec08900ae00f465c80a0807b0ce402b8a630112094c11a82b10a6600f202bc1fd00ad028636a8cdd0565015e044822900ae028431d42298bc2164c1f2822883fb04c452c861103fa028601d831d00cd015e02b80a10c210ace02f884b105500f601e86be810f0acc43982b90f4d00f6043803d04c217ac3f187e68bd70f642f546bf8fb21c7c130803c8cdf1ecc45783d9114d0ac6293804f14960ac436a42358daa33744258234897716fc337449190261cac1c28826829b1ccc25d87330922053218ec2b11b1e1afc052831d01c1028666b831d0b2e02843d6469f81122492308c3390c2107e64528745070a2262044c69f0a22238c27581d9097e17cc36a86cd1ab202c404481f914b11b3634f86cd0f7317cc02f8d250e5918a60c0816a82df004c0b742438f6a18a2077c24301dd1e5e6c68d5a8d8b1ed436245598ab21e5a202c0a908091be637c85f309991ed64a584cc83b7017403184cd003504960ed8124893f127c027463d85ca18f23d6c9771a351a7e2f9869e8f3f223441a825f0e891e7613a8296860b0c1444a42bf857e28b23c7c5010f1d1e6e157897718bd197632e81c705551e661098c128d7b08245fc412982521af23cbc27905ad1e5626c82da85ab09dc16a44bd8582227a191c7b111760b0444840058b82076c00281c70979033619180cc8f1f13fc07247858f0a22422f9c5f300c21e3a337c5230cde15cc06647738ee61e9a3c7cd7d0caa1d4a3c3c86f10d60f9c3d042b3857a0acc3d14305900e0b9c46142e185c20c12171c5c105c6130c2c3c5a10b0d1e1651988bc8eef03e400d47738f6e0b9c3c943d78ee61ddc45d83d711591dde3bb83d511611dce454877311491df607b801a857f0afc44a82bd0f690afe15f82c30f4d1dee4188795056a20b2092c00502491dde1f0877387b6228219ac407116505c60bb8d3f02e10cce19983350e111dae0a083f68ed321643f74765831201fc62f41179a7e045a3b1c7d50fae100c3ee475d81a203f23abc40f081a1fca3aaca4112fd1d0e03f8d3f02860be2200c40110490b7617c827105b9184630880e08e77317400d80d102551cde27b8bd0897b07ac25e854f0e5d197638582ae8adb19742b687668e6b33f405180a111f518ce3198d988957167c2554485890a150429481f4811f023c65444ab89561c2a22ec28305ba050c09f88da875b172c020434d869a31ca077c0ef030611721d4c3ad0751117651a845d03291cc60c1842f18e91cbe38580cc807f00fc0f945a9802616a2058c4d1047e02c418485c70a460332297c28f04490c8e191852f08d11c9e0f384688e3f1eac47a83dd11ed021e04383e307b223fa35ec8d10d7a240a381c7030802100c3bd45138a26286238cc76507061dd238ac0b500011c4e1b28d148e1b35a4527470b8a6214b423447098ab61c1e0a083fa8b6301e41254245847e02c418484a3048a16c2382c5750af6033237fc28905b11af615d87c2824f060c0c8842f024d065e0c281970191194e329853d0a76309a079c9e701e519d62e385d30cdf148c2a0465397e614dc5f7440b85b6157420546038c062d622d6c5ad0b3e17da307c073012d180e05c80b5166517c60bb818b030621840b545bb8af200b2274c1770b821ee427445398a722d7a2d8c0d7098916b628c85bf0b0508be117840b82ee102a2d4c0151095168e2cf85950a81035e29180d68b3715dc0cd4581977e0dbc5de456796ae2d541b78b588a7314e45b145438a4625e229fc18b03220392281c14107f10b3e3fb87bd059d13ee47982b511a90e7e2b48567188d)) (q (ReplayFast.packedGroup 6 0x16aa0e4c35b0391091e1bc824706f508861108052832f018c0cb42fb85fe0bec439408b99fe18742fc86150c96009424b806d068e342404583f10f010bbe31483ca8257060c0c8812a85a70c3c22188b884a7094c1cb42d1947a0e3a124c465133900ae2f9802a845b15341728670836306c420a41c986f231cc19c8d1281a7034c60841bf8b2e1b0a0c4c21d007903ce0128a230f9102c60e4829904ee0b4c364408d844a014a02cc5a706ad005e02f8d871291005600a805f0b6100563da830903b2092400a85990b42331407982470a2e09e417785850aaa08b40c4829b011a016465e40158492128c0ec83090f2e093c09f8017032215541cc8015051e0b4407280b106421be40df83a70b9a088c03280e086431e5c1248017027e07642aa8399044613bc19c8488802b09243cb813f0aaa0e6400a87b511c608b2079c4d112f9027e07987ff013e200c098871681e71ffc1f98793013e290c401409f87e61e4c03087230882027c07983891009027e1f9879300c21c8c0d2844107c20f5440388010a4e037c085835306421ff404f83851012153c1b884c912f220121c2c5270bed03ce2f9805f0ec20e12067c4f7019e03ca1f9c3f310060f8c3ff43f380be04c4028871686af0cb41f9835706fd1c5e40287fb0e2e099413087230e8e1fb22d3c32d0b32169c3c4476190061d841ae87ff0eca01843918389100a361c1f088068ecb1ffc1f187928ec3200c1bc832d10020f543ff455b8692354c09c855a8eaf018468a803d018900ae44980610be600ac43d44f588ea074430d86970a1e365427a8bde8d3f052451f45878b32161a2ecc5d90d3d1afe0108d748927062c24945c38b86109435f474391160e0c44945bd82ee170c2de472b86ce2922066c57b0aea033200bc01704ee11f212dc871112e096c46047259302224a38bc7170ff5160e2f985828b2701842f985928e3321fc44b45d180c217cc4f941e188f607822c1c05f111a229c20f825b10d106c62cc85a10b0504be1d983bd1875041608285d080c301840d8896f025d1c5e3fa88048a9f153c207840d101115664b588a685030a0414f454f917a104c40141fd82ee153c0fe4007800e1562158c59f0b2a0ac2175c2eb0da115662ac84688837054420d44938322039424943a180be0e844a446fd8dfa1d3a066c4c101991bf64b688be8da70cb41ef427f84fe23c41c486d28d9b093c05686cc807f32d401f824a8d9b08b42d840dd81ba224235ac74b07c21d3a31ac7170e8914264d588a68663005419842358a121efa102c2050469176639585d910bd1776366804e824b04940fa43c98a520f22244c5970911176e46981eb14c913ee3ab872489ab148c35a44a5964a2e541078b6e86b3060c0c8842f025505ae1ac829e80ff05ac03f448f88de176c2474491921e1de41c3894688171d8427d400b83fe002a1fdc7b509a902be05785dc87bb024c68340418b920102077c18b01dd091e2528246879f13342f986fc859b16d4166401380261d0a117c22f0815080e10183dd0c690c4e01e805284f70f7c1bd827b092506161b1831302620614070431386c612443a9892108920e640c1854a830b17141888313078e1314536817f0302165c25083cf07f633840c243b98802258412e8786839f073c1dc8718869b0cc41a64763912e259c46047618582233a198c33107f91c2e1ef837b0ece124a30cc619143a1d2c1c3889a8d9b06240c886cc8c231c2c1e4454b8b162522248c54b12f905862488611071212440b086108ebf21ec132887287730e241dc425594ee0f1c121408984aa02223adcb7d17da05445a84757817602e459043c987920aba38bc74f07ca1c5a39bc05f0496252239ac74b117209944484247848e28d21d7c3af0e6714ec29e8c448e5f1c2c4e344d793c604ba09cc32f09ae0de203fc13900fd1ca61ca8c728e430edc1e08c1e8e071c0c011802716951c0e5b880251689095639782548dab263c09e87208d8b1c0c3944171835a05c21fec49306fd05060a083fc869b006c249834c84ff1b543b0406380c6018401e42498d8a09fc12446d58daa1d7a397c15302aa2d12395c7570d3d09262c682488e531ca43ba4403880624f2394c78d080e1e0a392cb65016a2ce2046c08d13351c86668898f08be11fa0b5c18b030605aa38fc2650ee91c6e2c6858a8dab0e0c1c4875a8da70e1c477422984521f341c387e6892702ac249454b8b321b4a244c599091105962cb854a82c30e0c392408d82ca058404646cd80fe044a35fc54f0b091af60a78b6a8d3f1da442946298b2e18a231dc13d07ed18d64148407104518a62cf85a7019901be5df806f176918462488729070e2042301cbc316de05445a443fd8ab60ff22f5c22303b1176620987f08b3b167427744998932125c5ed45bd8a9e160a2b8c603017202ec58f446590ce0adc431442d885a1c5a22ec7b111220ad443c442d9b6e1d021c2c8030e460e143fe44018e2e286c3a743c983221d9218ac7410e9e0b0438b42e7870a20ca126c45d05f1072614c8c65053d0616071829a80a7014c0c28157020e07240294107820e03120e4c131124906160298131030a24946568982830b17341e4415786c62a62083c1b906ca1122029c5d9025a039c2008053095a041c0c285450a16072441d88310b7a069c0de884101f6) (q (ReplayFast.packedGroup 6 0x20440a78cff04ae0a4436e40a786b601f40a08d03065a029c1bc867b099a13fc1ca414186b602bc09c807d016e10cc21a843112622534410870f028203b427f87e1072a0722085c07d086610d420e810b00b224bc53f83b70d65042e03e8437086610d44078909122603b40a787cb04ae042c0da81788047008c21b8433086a10c41ad8423084e1c4448e894d13fe1c2a011c1490db602dc011807d0dce05cc14882ed0dba05541ae86d7077e0e120aac6db0db20dac67f8ccd0c3a36e436f413d8db604f419c86eb0dd2007406786dd041e10d421881d50dc2187429e81210cfe0fb209ec60900fa1ba446f86510c9e1a0c32c838d06861b6436b835b0dce04f41498256827b10cc21881550ad21062067c29500f900e632c8340806f00e401b82cc80fb033c03e83650db5033e37383870db219a42b1847100fa1b6c374835f0dae1384259407d8cd20d1437383bd0cd20e1c36c83450dce158c03e80b7054a1b740e2843708660a3c12b858902aa244449f813d103901f61e183850dae158c218841b0d061ac40c686df00fa12a434286c102a2008c23886b7019e11643718c6f11d2095a152c3bd06ea0a921a2c669070e1b6421b843508620d6c36b8497068a196c325867d0d560e3c36e8c6f04ae0a3c05b83c107d214ec370438f886e0d14331865e86eb0dd467f438580da10dc219868107090e361ae83430dad0e1e1b38669086610d421886db06ba0d8c36b86e706860ef432d85df0cfa1a0c1ce83eb070a105c35981190d3e02da1c2c4330862274a1bac61f0d0d0dc637985f686d31c84005430b80ca0cea184c0630f150bbe00d83a50a05098617783090be6229c1308834811f023c495430985de0c2403085f30616078c453835306af099c4ee430b8616160a1a9c877056a1eaa18fc51301ad0c26177830b0be61562177c88d194221a2170c0dd0e81096602f854a80f3096452d8078833f027c0d0819f0e810ae626783a2832f065c3ae42b1832e0bba066c1970199045e0cb8116811f065c0474283832e0ac2123c1970e0908ee0cb84ba8473065c2cd40d7832e035a109c1970475081e0cb82068383065c0e0419b832e066a0cac1970329057e0cb86728247065c09140d1832e0342004c19702be1ddc0b180088407080c28e85e9127e104449c41a38822068c37d8ca502b100ce0cb803283ff086400a40bd813e02e61708718812b065c39d403599ce092411c402b9ad208e4123400b972a2e440058b6f00562c942fd800b0056129404a8b97164a2dbc26f86170d461fa422a86ca8057002c5b78095172e2e44015835b06ca2e3c5a188d70d56192c19c80b9068900ae01a8b911726110c19c8b8d012a2e5c26f800b16de23343e38b430d4e0d7c335831f171d002e5ca8b910056084c5ba81ff012a2e5c270846b091a1a8435286230c421abc005877f16f22e3c02f8ccd04721e5c19c8277061100ae04a84eb172e138401580bc842702542758b9709c200ac06180bd94022c9201ac21316f900ae5c88095172e018c592802b16de031401a849706be2e3a015c06300c217cc04a8b9703b22df406283d109c600ac44987b30582024415c88be812b0d8c04a40b986de2e3204ac26717262e4404a8b2506722e3402f836706ba2d0c5c780a386f202e41ba409581760d9c1ae8173013e1d14204840f08261d243a5844d0ea100c604a828306a600c41b2818308920cd2018c1d90522028c05e80a5032200c411180ef090a168c2df824c86a7060c18c8131066b01843a94235881608d43e843278e2a27f421e4085816a021218bc3651845054e18b815302a22d7a18bc6bd1841082e235820a861b018c0334309999a08e40a3870c85d70d6412742d588c60baa15cc4ed057105be0cb816e82eb065c0ba413f827e0b52181c097059b058c0cb831684f710c4166411781f6045a087c441021d072e0e5827a811f06ac04742eb88ce15b215cc52913510ab60318cac84cf018c2f6425386d21d5a125c09f0a9e22ac20888a484931a3c2438d68827b04f41a4838d08fd09060e782b9081a101c362891d070e256a105c4df06de1dfc10486ac80f3082c03c8b2684172e945d583ab1715082623c864d0d461994193848b07b60e2a0eec12104161afa03cc20903ee077435085d517560ce45cd8479174a01e45b981df04a62d1c636836f06be2e72104cbab06722e6c23c8ba500f22dcc10484e503be20f44d68b4683bb2eac19c8b9b08f22e9403c839716e501e60ec805f038a2eac10c8b8b16ee01e45bd824b0482019403182ad12ea21b427584bf1a4a299c1418453049101e65d5821916ee11ec5c581f700c6019403c82eb175a11ac270848d0f661a8435486a50c4218ac3578c89173a08e411f81dd056a099a175c219073200544d8894880f301945c5821900be071427580790946118426a801f04e2114a156cb8b17320c34433826d0d8e21b40c289d68557022404f416d8316060c0b6418799ee0ab2021c043012e01dc03882890c1e13c426681970c62048c1b382eb030e0cec2ff805f0bf9061e021809700e2183c0cb8631024603e611180528087065c0af8163099a03e4049801b0086061c2f5411182220aaa0c3c15f01f2058c26681970126061a0cbc335032e0c241818948866b16bc2ce418f831e0cd445e43218b9a120217fc02d00c2) (ReplayFast.packedGroup 6 0x114435086a90c96187c1a3800303a500365af800116922d442858539041a0cfc22b848e80032d7c5a8850b0a72003400583c100022c7c0618b4d0402047c1cd86a10d4e0ce42ea867f16b22d541f7832908862d5c1ad8b5c8003002c1e08b51023e142c5af85390092085c2eb8571000100365a8800d01ea2c7a006c29516c60a245a784f7038606345a88b5f08da00341de833916ba2d541b1835b16b20c6c23c8b6116ae159c26f84970412184a006cb5f052a2d8c29d8289169e13dc0bb81ef0d761b0433f800d169a0864025803b0672018c08c877d16b20fbc3208d6a801b032c31082a3040203c400681e0831b15e45a8800b023e151414581d9169e063458f80c3169a09bc151802d0f4506365a880f596be0eac5ac4093812603d20c3cbeb0a7a304a0bec53d13dd05e60318d0082ab15f42e2815482cf04bc27d815082c706040c88c55032d057e201894282af05dc1b841559ad225220a8c6b50e8902fe05f8228800f02f403f80070d36116c0fd411599d2045446940c980620322037c58100dd029e14185770336029a0a1c52b1242050a0a7c0650071050e0a18a79029e1514098839914da0544046833b01f2011c1b1824d152a06120a8c36302a200ec0a18a6d073229dc53c814f0a8a04c454a84490c1a06140bf82dd03e905460a18150829f055c0a18921029e054609883990e6d053e490815103b2086419d8047029d0546046803b029f053c1e381510b92146a0a8c363088d053e0a184cd0a22014422785cd0642070426589a70302140432e414384a60c3a09dc065197904be0c78393114904460978c35076a3102086c563182104262718a0081bb18cc0cc40bb83ee00e2051c4eb1275025e1048656807f00fc5918b83170e0ce40318b7f012e02ec5c4836706ba2d045c0805f014502ee27287c704161a9c5c0866b06b60d7c5c28b410886147a04bcb87170613940fb8096807f03742758b87170602ec272803f0e9903765c38b8301760854272836706ba2d045c0806d087a0c9c2fa86a30cca11441f38390807f2e1c5c184e500c603145c185f306ca0b4c5c240398072037409d8109021a137401f869d0276098c3a583e10a11043604b8039045620f204bc097013e075c01c409780be0524088810d028620ac2fe8096821b04340a1c22b007104360888039021a1a740a187b3029e22e41f088a6829f348401c414382221d3401c810d0d3a0464161803d0a6504462f98111117204ee0988038822317cc03087b3007204344e64039807200fe03083128073249427589250e5a0bc4396803f049211dc22f81430222053c170803903b20d8c1b3813b0f3e146c3a8874f081a14345b68bd303be312a0a7c52b124904ee12f82e6807f017c492803f0e5a07b40a7835d0b2e1be41be813a807f1cb4492805f007e128c283814304360c84288846905aa0f5a09dc2750da204ec01e833a829f084449241438caa249209bc40d09f504460ec892500be299c3968321040a20fc41d83e10f3d04360fb80dd864a0c4a03fc0bd0286094423482331a5d004e5138655026e08442e6807f002604341fd85f3133a0c5451782c10e66044406e413b99020cdc241818682230fec2f984cd039a14441ee89a8821b01fc471813a8027004c03fc655144e007a009c655026e17cc266801900260a4c146823d02221ddc275865d01260d8c62a401389d601fc176813707f6349c0a88287029e089451385f3099a006425f865d0322043424d83610026076a0a8c1370be613340498511135101fe09b814f043a17cc2668297055201fc04989a880ff053c09b821d0f3a07ac2f984cd00fe2a34275407f826e053c14b827107f6195400c807f047a08da03fc14f052e09cc09b822500fe076a0a7c14f1af614c429686f8829f0a2c14882af0f36024c063414190c2090a09bc655026d04f661f8565188104de51382be824b29e4070411183d2044208ec0650b760232085c7710efd0406260831e819f06cc08040b7848e061203eccf7008e0bba011cc1517822d640458c0680330c24011801880ef0874112803b02490026004817c80e700242f240718012179a011c0230a3201c4214875280e30bdc2158136804710ac549830900e2008c17b813702ca17dc0c240718b820cf450540398e96097c41d40238612006617a892505e21cb2007c1ff03b1002601c86090012008c21a843106ca1b9c1df83390dd604741f5867706ce0d7c32586d906821b5a004c0b70046042c004817f02c6003c31881b5004601dc1b286e713fe1bb4125400f8046058c0858433086a006451f836506720d9c1af86eb0dce1b5c36c86b30766003c06786e90c2a17ec36e40198046060c0c08061060500260048061099a006462e89f502150066011807d00e201dc039815f15c20d94219843508620fdc224894c8013008c00480930c6100260858023001228fc1b2835f089227fc00c899b0ed50026085802302ce05dc004410b8c1200e601186e911be0d9c1af864f0db200e436b40a78aee13041038468810b046407e401d803a021202cc2b1035e08f2011c13d0db602dc01180a70dce054421b8433086a10c402c88110dca208c4108349066619b202cc6e700fa10dc21a87391242288435983bb101a016440a40a786b61b5c1a1865f0c3e0d8c36c807d016e10dc218810b014e)))) (q (q (ReplayFast.packedGroup 6 0x5dc0f2805b03ce128c0bb80070cea017c0288752800b00e400383fb00be039c0bb82950086003c00a81e703ca002423184d5000a162c113802701f61df404f819f080a130c03f8653118622a402a8886804f001c0bb846309aa007c02f80510a660542002c01500720fec21780ef0009002601c801503ce1ae4121842f0009001e4a48033078e29dc003800f0732090c0938004800f00cc53b83c7129205dc0a0803314ee0f1c3b18949007212b40bb809f033e013c285828d0506090c35c846905ae0264056842f1a8a001c00d82fb004e29ec081841309721b3c004814307c60c72027c033078e252401c805f0532036438d858d0f2e0e840f280b08067013c4a4805f02ee019c14685170ae600cc366406780ce055c0c24067929200e402f817701ee10bc38d879703ca016e3be807b02460892027c9490072017c0bb8295002a079c02780f70e3629ec12285c30b220f8439a404f8072252400a81e7052a00141228184800b017c0ec829500860014027894904b21cdc38d85f103ce04fc53d805b06c607f40c2405b813e1d8c05e841306c62fb2027c29502ee12fc26a805f00a200140098043001e14cc2004013809e2672002c04300be0764144829502ee016c250800512921cdc2628d4503ce035c00f40058942017c0bb801309aa007c18a84530cba001410c81eb18be01fc2b8405b80860764144829502ee019c25f805a80cf0a544a48d450a8a007a02dc61109aa007a02ac4130c79013e50789a28097178c4cd8502808b13fc1d44037825208d41c182ce804f1d7c39f401b93121eca00cc0390e8e017c01c84f90036018400c8d3d003e099c2f9823f13ba1ecc45c83e304c1006e00c80390b7e14642d1872b1a29006600c82ad0669006600c8061055a1ec43db823f04c2103401c8cb90f4e069c02f8cd9044e107c0f287b500c613644b78945018a1dcc04085fd0036011403087b10be61ecc01388450b25009e04f84450c7e257434687a501ce181413b80e5058e0e943d740198072017c20f81e5014a13e43da8027003206ac08b8063011d0066031805f007232e411f82610f6a029466c841f03ca009c0308631006e06e400c817f013e00e402f841f03ce099c112828f045e02e44ef403781a205d402a80c0804f08fc130826700c62514656809f01da276400cc5f314a9002e0b982aa8007002c001836306ce0ce40a18019029e058c011c04f008900660a1814f0ea5000e00c80370046000c5a440238096008c00c800b0672018c0bb835f02de277c275802709e201d453c809306a2139c305402793be11ac24c805b004e12d4106853d087e1ab202dc46b177a2f042c0806f09be025a025c0370046006419c8bc717e2301460a8b61062e11bc106853d0ff20d7c22186a7181a19ac1b789df071500de01180190672012c01b8bc11802061c078802513dd012e5e38bf1180a0834012817c806f008c03184df0145008e0318c1300462d7c4ef80a28047053c6128c1300322f14005835f1816008c0fb84f28047018c66f803700cd00664ef84eb00160a54329800d8a8a22fa005c01906ce003427589df06be002c19c81d900ca009c08f87b280330034005833900320d8c0a1835d02e60764032805f013e1d4c533837901121514661805a8033003400c836b0672018c0ec80c309d6277c032802312c210ec33740238a8a1454363804b19ce1cda00cc00d0672006414d8023124213ac0ec89df00ca031c020866e818f05dc51080590cdd009e0138bea804700344ef84eb0046182c024c06503b1009e5f88bef17ce082c5f440238672053c27589df00c605e44b08a630d8e013c0c8824f002d0066006835b0672018c0e5828b0ca615140118019083a038c1b484eb0921008e006828b0a8a194c0058beb182e047c1e087db00ca1e6442b401989d61db2006c00b0672018c0bb800d053e05ac4908027003210841b1836506b6031c0118049076e13a40e7402381c60a5a00cc339053e00340b5892102ee0064063835d1a76161c011899306fe04ac07040c787be0dec27f85010925006600680190672002c013816b1242031c1b38d3b01ea008e0b5817700460a5a013c187004d008e0718ce90aa6355c525401985c605aa006c00b067205dc29a8a63001a1ce4013801906ce0d741bc8193018d006619c800b0a6a009c00687390a8a330c53180631b0e008c1af837900b60bfc00c8d0f017e090408f8bec804f304c5e08c0101e2009c4f7405b80c605dc07a8161039e03b405f805b01be1c1c53f402394c6361c39c85450a6a05dc0b9836b0046031c1bf833107fa156c1a5818b032204ac18685230f1e07dc2fb8469040611dc610848f1785031e0b9800b00c605840e780ed0eb6180c0a980bf041a01940a6402398262f0460080f10e0627ba006c54514c6002c19c806306c60d941ad8d8706f200343008423018e013c53f804900460edc0e7400d8672298c1ad837906c6361c1b2800b052e277c453809f113a03b42b387b3076e003406f8ce8821708ec26240f580c630640e740f198262f041068bea8197058407680be8097298c292404996b6003660e8c1b1806303c0858c0880072d7c5a8820d06722d5429e8479091d00065af800116922d44106850b053e11b429c800d077a0ed45ae8b5b06c60d6c0a58b6116b22d5c1f8849709be) (q (ReplayFast.packedGroup 6 0x95429f871a804700e40168021811a14444bc83390286130c51080e1047a0d3c158401d801200340078039003a1c4c2c4401d8012003400785c5037e0cac0d883af0b21003e007801d09860d8c0b28267065606146958006803b003c1d785451185003e1b1800f04ce130c2e28006801b007400480bb000a008c00680250ad20a5425b80210a7a30f2010c4b70ad2127423981d10c2e1a8c0108b39067230f43fc8c28804311cc0e8861b0c6e18742f78569024200840ee81f1009a0b140148bd718520a842438d6703e500960028023001a0a54001808c801b00340868c16800b1584007854506ba0094144800502ee0ebc110833b00d6121c38480e3022222a2002c02505120d9c2b0800f04ce00e402e8065148e05c400240258ac2003c14c85450ac2003c009836704ce050c1d788bb115204dc3a7400f86ba099c1468367004a003c1e34025828605dc28d8cc3004a0fd4025812f01a5012e2518543073100f619c822100d6121c67b837d03e900960bb8d9315c2051c6ab833308fa1772011c56102ee3054006828d096e008c28d862d004a364c570814700a628fc1c080bc804b30fc60a8c390766009415983d100ed009661f8c3907661ce40bb80fb0f56048459e833900c600f402e8cc300b201fc281810e804700341468be5187e158422f84ff0a2a13f461c83b3004603ec2bf8377024a1eac0af83c505760372011c02302620aca011c5d90406015c09d804a803b002405d8363004600741b2835b16d230cc0368b6900262cf4193812117f500761b1808f01160d8c5e7846f182a15841b28b69004a01b400e8c47051a2f9407982e50b4a024c61c401d88de1f2430b86a30c3a17e401285370ff22684615845706720ffc59e804f1036007406d808481270a346c98ae11442108c0a383ad0179008e05d800901160d8c011408b86c6310c4ab829506b60a341b28c1318622d9c5f18bcd08e60094079808b05ca10742d28d93186d023e1ad8c32801b0e7c09e400981760034004406b807616e2006c293075e0032008cd6700710036006852f00710036009800d052631145e8848f08f20ce4616400d8076004c0e38039001a2f3423a828503a22f8c035861b09ee0d4434b850f077a024c61e400d8a16004425684e109d60032008c0390076004c0e3808f00220ef40278351012a11e42478bcf06c62f2a04ac093067230a2049c16900ca18c2027c3b5009e0d8c61c408f8a16115c2478013050a0c1a008c013011e004423c83391791023e236833f17f6023c3e4836716a5023e23686170d461fe419c8bf480130a3c004406b986e0ed427a406780d6189c33040498be600ba011c4eb00cd00662f9801904b5005624987288027018c024805f011e00540098948802b076406180490672023c02f801507f6093c2758183032200bc4ee801f14d2008a047c1310ea6151414886c6810b05240424089805e0e0c3a184bd0b250206231834b0da501fe01780770e3e23da03bc0770262229203bc0390e8a00bc1c48849013e097443486c70c920b7c17982e9110222ac2a681330df619c40d1863f0d161a3437a86f710ee12bc25886610c72181434c827b0c4a0b2c263826b0d29014e211871d093e044c6618d56808f04c413384cd00ee0c4464e85970b32172c2e7808905260a14023814f007a014c1578d4701aa0d3403f4053808e01dc64e85cb0b9e26c453b831101120a4c0a7803d00ba0a3c17481d704ce04c4256818903ea027c0298c930101014e6b28887118608b445d4047808e014a044c077136232742e783c70b96022401680cf020a0764542828080f3038c03c408980ee32742e589e4810318641d7407783660c4c0c181811362099c2668081011209b42e7817b11c61204148898700ed0226542828304aa1b1c2e5819d052201da040c1b30262163a023c9b1026202041ae836706c60224023826c811303142a88a85073202240238184811306cc26b4047818a154404680f906760a3c24380471362075c0968709040613ec31a40818d8e1514148808c80ff18641d786fc80f7176c08a40758316060c095821280df17fc185406789c200ba02ac061003d00be02a88b900ce04c4037803900be01841d0894901521cc40f1802f109501be453806f0a4222fa037c055117218bc033c87b00aa22e401c805f079e04c4449806f0f66009c0da894900ce0adc45f82eb06b207940f38259012a08c42e9854480cf015445c813100de009c4a4874d00ce229c03d8075084a015445c8067026201bc013874d12921ecc453807b089601d6073809f00aa22e4098889300be0f3c460872508261a2432386430c8a181c31c869900ea04d40ad88b5016a10742af8b2f1ae6355c2d4835080f701bc3d9802d007101d604f88c10826224c2db87250342221417c854d05921d64134856a80df015445c8131112621ec15a811900ce027c45380ed007e28fc07e80d5114e04641f2866f0a9222fa033c05514f222e202dc11d007101560ae8039023a28143d940518daa18ea027c3bd076a30d2019c195044500060008b628027299c009401b8036009e00c85d0801f09b40024009843a00e2002c009000e00142e385cd145626741f089f68013084400340058072001c0bb83fb000a00242c68861044a087426180ef027e02f4001400980be162c01c8005049e) (ReplayFast.packedGroup 5 0xa6048808680330f4400a80250031009e1e88015004a02f40138029003212ac153402980520f440308773004a1e141f383048053005401383d1017a05dc014859f0b2a15742a0832f0ba500a61e880bd005600540138029043e018c01a87948057018c231825104f205fc64f890c805305dc2d0837309a6136c486827907f1009e1e880bd004e018c46e866700560d7c2d0897305b5009e01283d1017a009c1388018804f00e41e880bd02ee018c3ab84d904a20b6425385a10aba1c9c20f402580c6041a007c00f166e00140018b3309ca00ba011c00900c217cc04483228033002403085f3005e00642c9845d056a1d0a00ec267002a007400480630be60a3c01789db146e046c013401d80c606dc0648756803321e41c18874801b0d2c1fc40098012018c046400980120054024806303b203141b38a3713b2046c01383d100620512004c009001a008c00e83d10031008e0318021852a023200ac3570091004e0a180470e690046005802e8007002c0018b350022304c00981091849004e0028014801f12b4005800e8023099c2f9800f93be00ba005c4eb000b1954005836706c6130c1ae84bf0be613340a1800500763414009800302d609b405e8d0f18aa01442ab88c480170d8c1ae84bf0be613340a18543000a341401d801300520024008803900ba01ec3b5400586c617cc01c8033002601940108005005200241d780231151001601c803300ca0d7419c86790a220d9c1b180250016001400740258be607e401283b0807700e4019c36706c6130c25f85f3099a050c2a1816711c60cec1b185f3099a0ae46ab807d044500a600a84bf099a150c0a1808d0a220ce41eb80259abe1d4a011c0790021005602f801509820d74266802500260764011837d015e04e463980ab08d2062c0c1827d0065009600a8921099a009405381550c31009600a835d1242009419c83790c31009600a84c1099a0d7401282990aea15ec06680a1007a0cea012c4cd004a03641a68022804b00541ae8921004a31cc30c402580220054260836306ce0d7449084cd031606440b68cc701c6009419c8075079a00b408580e0804b13042668d13004a117c11c8505020202da012cd13099a11a409c81cf017e032c01f8025044a09fc15e814c804b060c380401586c60f1c2628a6d12fa0d742668023015e02041bc8c7306aa050c1d483390bc200945428087007a0a541458014804b1514070402382861862008c29d04ce1334011835d050626bc542839906c60d9c1e48011007a011419d802504ce0e6402387368023008c4d7826706ce2a141cc835d099a00442ee4025873225f453b803b03ea))) (q (ReplayFast.packedGroup 4 0x1a3434c86050d1618e434983890b6a0bf43488759026605642a6863f010615ac27b80ff002601cc04d80668007006c000c0390006017c17581e503ce016c08c8065000a00b409d8021044a03ec1478027001235dc1178069000202f46728a5107a616f41f08028800300e40fb8001064e003a00ac00b0031000e02f8039002a05fc0da81b30352000c00c8017004a10545358065007204b4112828f052a194c37f80bc802b00e40a785e1197a088c21c806e800f00ac44640058286000e0028003008e0052001c003006200e42a280050046011c003802c806300c401c80330a5e00b2019c0030b1d00c601c80030a8a01943a9400380720084002804700060f8c00d4021805a019401040138602027403840038006004a017c003077100ae0018076800f000c003402980061cd2013c00300850026004877c802f000c00b402580062672011c00303090076001842c8033000c4a44015800629ea006c0030e79002626680038072000c00e89ec80070c24006826700060f4400a8025001201842f985ad00be00dc3ab835f043d000e001800d07a2015400a400d803205dc01c80630eaa261c006872e800714d4013801904ce0db401c81f70012000c628800901660b4422840198032005401c8063018a008c29484950051008e1e880250045) (q (ReplayFast.packedGroup 3 0x243178041003a001c0018265002500260068009003a001c22e83e3002209943d3400987f60022006c23f00290026006801900120ba40dd400d802e219c00482e9002e219c363800f10d5002600487a1064a00243d0800f1a4221aa004c00910e20034490886a801b003c0de8871001304c4004886b035a0c640074009813e2194098801110d60b9437886ef0012003200bc017002100660088867002f0994006400f88820004007400786a6001a004c1330b660e24208800901d215ba004ccb30d1a18140d2800901d60b22009c3d9111d002e00f83fb0029001e0058006801f002c01740038016000a004c4111966) (ReplayFast.packedGroup 0 0x81310005000600087530a8e000e01c8001002200144ee800b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20253 : (runProg 6 (evenMask 217) (s20253,get4 s20253 0) p20253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h92 h98 h100 h102 h104 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5082 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z6174,Z979,Z979⟩,⟨Z2349,(R Z7698 u104 104),Z2349,Z2349⟩,Z3418⟩,⟨⟨Z247,(R (R (R Z5356 u22 22) u86 86) u106 106),Z247,Z247⟩,⟨Z1287,(R Z6464 u92 92),Z1287,Z1287⟩,(R u113 Z2633 113),Z3742⟩,⟨⟨(R u15 Z517 15),Z5747,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6672,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2947 113),Z4326⟩,⟨⟨(R u79 Z743 79),Z6000,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,(R Z7110 u92 92),Z2029,Z2029⟩,Z3224,Z4891⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5179,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6234,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u102 Z2382 102),(R Z7727 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3498⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z6571,Z1341,Z1341⟩,(R u113 Z2732 113),Z3793⟩,⟨⟨(R u44 Z585 44),Z5830,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1765,Z6727,Z1765,Z1765⟩,(R u63 Z3036 63),Z4748⟩,⟨⟨(R u15 Z761 15),Z6038,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,(R (R Z7155 u104 104) u116 116),Z2107,Z2107⟩,(R u127 Z3254 127),(R (R Z4937 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5207 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),(R Z6282 u116 116),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2454,(R Z7829 u104 104),Z2454,Z2454⟩,Z3613⟩,⟨⟨(R Z400 u88 88),(R (R Z5416 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1413,(R Z6603 u104 104),Z1413,Z1413⟩,(R u102 Z2787 102),Z3848⟩,⟨⟨(R u79 Z657 79),(R Z5847 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),(R Z6889 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R (R Z3119 u92 92) u116 116),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6080,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2152 44),(R Z7241 u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3292 127),Z5006⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5310,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1200 24),(R Z6340 u116 116),(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u113 Z2533 113),Z3684⟩,⟨⟨(R u65 Z450 65),Z5683,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R Z6638 u104 104),Z1503,Z1503⟩,(R u24 Z2872 24),Z4039⟩,⟨⟨Z704,Z5869,Z704,Z704⟩,⟨(R u102 Z1958 102),Z6990,(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3177,Z4856⟩,⟨⟨Z941,Z6128,Z941,Z941⟩,⟨(R u44 Z2254 44),(R Z7614 u104 104),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3325,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5087 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z983 24),Z6203,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2355,Z7706,Z2355,Z2355⟩,Z3458⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5362 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1322 90),(R Z6486 u92 92),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R Z2645 u116 116),Z3756⟩,⟨⟨(R u79 Z544 79),(R Z5818 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6696,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2958 113),Z4638⟩,⟨⟨(R u79 Z747 79),Z6008,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2050,(R Z7116 u92 92),Z2050,Z2050⟩,Z3228,Z4898⟩⟩,⟨⟨⟨Z88,Z5189,Z88,Z88⟩,⟨(R Z1046 u22 22),(R Z6248 u92 92),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2390,(R Z7778 u104 104),Z2390,Z2390⟩,Z3525⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z6576 u104 104),Z1382,Z1382⟩,(R u113 Z2745 113),Z3800⟩,⟨⟨(R Z613 u108 108),Z5834,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1788 u36 36),(R Z6752 u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3051 127),Z4764⟩,⟨⟨(R u79 Z785 79),Z6052,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7170 u116 116),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3258 127),(R (R Z4944 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,Z5265,Z141,Z141⟩,⟨(R Z1176 u88 88),Z6290,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2502 u104 104) u108 108),Z7839,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3620⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5485,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1452,Z6616,Z1452,Z1452⟩,(R u63 Z2814 63),Z3868⟩,⟨⟨Z671,(R Z5851 u106 106),Z671,Z671⟩,⟨(R u102 Z1899 102),Z6906,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6091 u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2229,(R Z7258 u104 104),Z2229,Z2229⟩,(R u127 Z3296 127),Z5030⟩⟩,⟨⟨⟨Z194,(R (R (R Z5320 u22 22) u86 86) u106 106),Z194,Z194⟩,⟨Z1235,Z6414,Z1235,Z1235⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3692⟩,⟨⟨Z460,Z5704,Z460,Z460⟩,⟨(R u90 Z1527 90),(R (R Z6643 u104 104) u116 116),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R (R Z2907 u88 88) u116 116),Z4194⟩,⟨⟨Z716,Z5938,Z716,Z716⟩,⟨(R u102 Z1970 102),(R Z7020 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3197,Z4878⟩,⟨⟨Z951,(R Z6143 u104 104),Z951,Z951⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z7635 u92 92),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3351,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5168,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z987 24),Z6212,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2364,(R Z7714 u104 104),Z2364,Z2364⟩,Z3465⟩,⟨⟨(R u102 Z277 102),(R (R Z5369 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1332 90),(R Z6507 u104 104),(R u90 Z1332 90),(R u90 Z1332 90)⟩,(R Z2672 u36 36),Z3763⟩,⟨⟨(R u79 Z555 79),(R Z5822 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6703 u116 116),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R Z2990 u26 26),Z4694⟩,⟨⟨(R u79 Z751 79),(R Z6019 u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7121 u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u63 Z3239 63),Z4902⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5197 u22 22) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1065,Z6262,Z1065,Z1065⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7800 u104 104) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3559⟩,⟨⟨(R u79 Z346 79),(R (R Z5406 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1392 u92 92),(R Z6590 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2764,Z3814⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z5839 u106 106),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u100 Z1798 100),(R (R Z6826 u92 92) u116 116),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z3062 127),Z4773⟩,⟨⟨(R u79 Z789 79),Z6066,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2135 u97 97),(R Z7181 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3263 127),(R (R Z4948 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5292 u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1181,Z6316,Z1181,Z1181⟩,(R u49 Z2509 49),Z3647⟩,⟨⟨(R u1 Z415 1),Z5604,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,Z6622,Z1482,Z1482⟩,(R u127 Z2841 127),Z3879⟩,⟨⟨Z689,Z5855,Z689,Z689⟩,⟨(R u102 Z1906 102),(R Z6971 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3152 127),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6096,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2240 u108 108),(R Z7277 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3300 127),Z5034⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5326 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),(R Z6424 u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2546 49),Z3699⟩,⟨⟨(R Z483 u26 26),Z5729,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1538 90),(R Z6648 u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z4255 u22 22) u86 86)⟩,⟨⟨Z721,Z5962,Z721,Z721⟩,⟨Z2002,(R Z7046 u104 104),Z2002,Z2002⟩,Z3203,(R Z4883 u106 106)⟩,⟨⟨Z965,(R Z6159 u116 116),Z965,Z965⟩,⟨Z2295,(R Z7641 u92 92),Z2295,Z2295⟩,Z3359,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5174 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z6224 u116 116),Z999,Z999⟩,⟨(R Z2372 u38 38),Z7719,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3491⟩,⟨⟨Z300,(R (R (R Z5390 u22 22) u86 86) u106 106),Z300,Z300⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z6524 u116 116),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,(R u49 Z2707 49),Z3769⟩,⟨⟨Z565,Z5826,Z565,Z565⟩,⟨(R (R Z1657 u88 88) u92 92),Z6711,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u90 Z3004 90),Z4740⟩,⟨⟨(R u79 Z755 79),Z6024,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2096,Z7127,Z2096,Z2096⟩,(R u127 Z3250 127),(R Z4930 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5203 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1072 u86 86),Z6270,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7821 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3589⟩,⟨⟨(R u24 Z369 24),(R (R Z5412 u22 22) u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1402,Z6596,Z1402,Z1402⟩,(R (R Z2778 u22 22) u38 38),Z3830⟩,⟨⟨(R u79 Z646 79),(R Z5843 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z6865 u104 104),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,Z3086,Z4781⟩,⟨⟨(R u79 Z793 79),Z6072,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2142,(R (R Z7231 u92 92) u104 104),Z2142,Z2142⟩,(R u63 Z3271 63),Z4983⟩⟩,⟨⟨⟨Z175,(R Z5297 u106 106),Z175,Z175⟩,⟨(R u24 Z1190 24),(R Z6324 u104 104),(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u49 Z2518 49),Z3665⟩,⟨⟨(R u65 Z440 65),Z5638,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,Z6628,Z1496,Z1496⟩,(R u127 Z2850 127),Z4018⟩,⟨⟨Z695,Z5859,Z695,Z695⟩,⟨(R Z1923 u97 97),(R Z6985 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3163 127),Z4835⟩,⟨⟨(R (R (R Z913 u66 66) u86 86) u114 114),Z6106,(R (R (R Z913 u66 66) u86 86) u114 114),(R (R (R Z913 u66 66) u86 86) u114 114)⟩,⟨(R u44 Z2246 44),(R (R Z7380 u104 104) u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3321,(R Z5039 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5348 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),Z6442,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2597 49),Z3726⟩,⟨⟨(R u90 Z491 90),(R Z5735 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1550 u86 86),(R Z6663 u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2932 49),(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R u15 Z730 15),Z5978,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2024 u104 104),Z7071,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3215,(R Z4887 u106 106)⟩,⟨⟨(R u24 Z971 24),Z6167,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2344,(R (R (R Z7670 u92 92) u104 104) u116 116),Z2344,Z2344⟩,Z3378,(R (R Z5076 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5084 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z6198,Z980,Z980⟩,⟨Z2351,Z7699,Z2351,Z2351⟩,Z3420⟩,⟨⟨Z249,(R (R Z5359 u22 22) u86 86),Z249,Z249⟩,⟨(R u90 Z1319 90),(R (R Z6467 u92 92) u104 104),(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u113 Z2634 113),Z3746⟩,⟨⟨(R u15 Z518 15),Z5748,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6691 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2952 113),Z4542⟩,⟨⟨(R u79 Z744 79),(R Z6002 u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2038,(R (R Z7111 u92 92) u104 104),Z2038,Z2038⟩,Z3225,Z4894⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5183,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z6242,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R u102 Z2383 102),Z7728,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3517⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,Z6572,Z1343,Z1343⟩,(R u113 Z2733 113),Z3794⟩,⟨⟨Z593,Z5831,Z593,Z593⟩,⟨Z1783,(R Z6736 u92 92),Z1783,Z1783⟩,(R u127 Z3045 127),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R u15 Z762 15),Z6040,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,(R Z7156 u104 104),Z2121,Z2121⟩,(R u127 Z3255 127),(R (R Z4939 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5211,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z6284 u116 116),Z1167,Z1167⟩,⟨(R u44 Z2465 44),(R (R Z7830 u104 104) u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3614⟩,⟨⟨(R Z401 u104 104),(R (R Z5417 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1414,(R Z6604 u104 104),Z1414,Z1414⟩,(R u102 Z2793 102),Z3849⟩,⟨⟨(R u79 Z658 79),(R Z5848 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),Z6890,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3120 u92 92) u108 108),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6087,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2155,Z7244,Z2155,Z2155⟩,(R u127 Z3293 127),Z5008⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5314 u22 22) u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1201 24),Z6342,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u113 Z2534 113),Z3689⟩,⟨⟨(R u65 Z452 65),(R Z5691 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,(R Z6639 u104 104),Z1504,Z1504⟩,(R u24 Z2875 24),(R (R Z4058 u22 22) u86 86)⟩,⟨⟨Z708,Z5870,Z708,Z708⟩,⟨(R u102 (R u98 Z1967 98) 102),Z6991,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,Z3194,Z4857⟩,⟨⟨Z948,Z6136,Z948,Z948⟩,⟨(R u44 Z2255 44),(R (R Z7615 u104 104) u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3326,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5137,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,(R Z6206 u104 104),Z984,Z984⟩,⟨Z2358,(R Z7709 u116 116),Z2358,Z2358⟩,Z3460⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5365 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1323 90),(R Z6488 u92 92),(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R Z2668 u36 36),Z3758⟩,⟨⟨(R u79 Z545 79),(R Z5819 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1606,Z6699,Z1606,Z1606⟩,Z2965,(R Z4654 u106 106)⟩,⟨⟨(R u79 Z748 79),Z6015,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7117 u92 92),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z3229,Z4899⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5193 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),Z6250,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z2394 102),(R Z7780 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3551⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1388 u92 92),Z6580,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2750,Z3810⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5835,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1789 u36 36),(R Z6761 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3056 127),Z4765⟩,⟨⟨(R u79 Z786 79),(R Z6054 u92 92),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7171 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3259 127),(R (R (R Z4945 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5266,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1177 u88 88),Z6292,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2503 u108 108),(R Z7850 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3642⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5503,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1470,(R Z6618 u116 116),Z1470,Z1470⟩,(R u127 Z2834 127),Z3874⟩,⟨⟨Z676,(R Z5852 u106 106),Z676,Z676⟩,⟨(R u102 Z1900 102),(R Z6910 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3127 63),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6092 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2236 u108 108),(R Z7274 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3297 127),Z5031⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5323 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1248,Z6416,Z1248,Z1248⟩,(R u49 Z2542 49),Z3694⟩,⟨⟨Z470,Z5707,Z470,Z470⟩,⟨Z1529,(R (R Z6644 u104 104) u116 116),Z1529,Z1529⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z4210⟩,⟨⟨Z718,Z5954,Z718,Z718⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7031 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3200,Z4880⟩,⟨⟨Z952,(R Z6144 u104 104),Z952,Z952⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7636 u92 92) u104 104),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3352,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5169,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z988 24),Z6219,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2367,(R (R Z7715 u104 104) u116 116),Z2367,Z2367⟩,Z3467⟩,⟨⟨(R u102 Z282 102),(R (R Z5370 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1333 90),(R Z6508 u104 104),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R Z2673 u36 36),Z3764⟩,⟨⟨(R u79 Z556 79),Z5823,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6704 u116 116),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2992,Z4710⟩,⟨⟨(R u79 Z752 79),(R Z6020 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2084,Z7124,Z2084,Z2084⟩,(R u63 Z3247 63),(R (R Z4905 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5200 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,Z6264,Z1069,Z1069⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7801 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3560⟩,⟨⟨Z353,(R (R Z5408 u22 22) u86 86),Z353,Z353⟩,⟨Z1399,(R Z6592 u116 116),Z1399,Z1399⟩,(R Z2774 u38 38),Z3816⟩,⟨⟨(R u15 Z621 15),(R Z5840 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1799 100),(R Z6832 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3063 127),Z4776⟩,⟨⟨(R u79 Z790 79),Z6068,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 Z2137 44),(R Z7185 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u63 Z3266 63),(R (R Z4949 u22 22) u86 86)⟩⟩,⟨⟨⟨Z172,(R Z5294 u106 106),Z172,Z172⟩,⟨(R u24 Z1187 24),Z6318,(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u49 Z2510 49),Z3651⟩,⟨⟨(R u1 Z426 1),Z5605,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,Z6623,Z1491,Z1491⟩,(R u127 Z2846 127),Z3880⟩,⟨⟨Z690,Z5856,Z690,Z690⟩,⟨Z1911,(R (R Z6975 u92 92) u104 104),Z1911,Z1911⟩,(R u127 Z3153 127),Z4802⟩,⟨⟨(R Z887 u22 22),Z6099,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2241,Z7289,Z2241,Z2241⟩,Z3317,(R Z5036 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5341 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z6428,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2548 49),Z3703⟩,⟨⟨(R Z484 u26 26),Z5730,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1539 90),(R Z6651 u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2912,(R (R Z4270 u22 22) u86 86)⟩,⟨⟨Z722,Z5966,Z722,Z722⟩,⟨Z2015,Z7052,Z2015,Z2015⟩,Z3208,(R Z4884 u106 106)⟩,⟨⟨Z967,(R Z6160 u116 116),Z967,Z967⟩,⟨Z2300,(R Z7642 u92 92),Z2300,Z2300⟩,Z3372,Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z5176 u106 106),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z1017 u88 88) u92 92),Z6226,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2374 u38 38),(R Z7720 u116 116),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3493⟩,⟨⟨(R u15 Z305 15),(R (R Z5393 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6528,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,(R u49 Z2719 49),Z3771⟩,⟨⟨Z579,Z5827,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z3012 u106 106) u114 114),Z4743⟩,⟨⟨(R u79 Z757 79),Z6027,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2102,Z7144,Z2102,Z2102⟩,(R u127 Z3251 127),Z4931⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5204 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),Z6272,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7822 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3591⟩,⟨⟨(R u24 Z372 24),(R (R Z5413 u22 22) u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1404,Z6599,Z1404,Z1404⟩,(R (R Z2779 u22 22) u38 38),Z3842⟩,⟨⟨(R u79 Z647 79),(R Z5844 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R Z6866 u104 104) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,(R u44 Z3087 44),Z4782⟩,⟨⟨(R u79 Z794 79),(R Z6074 u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2143,(R (R Z7235 u92 92) u116 116),Z2143,Z2143⟩,(R u63 Z3272 63),Z4987⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5299,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1191 24),Z6328,(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u49 Z2524 49),Z3666⟩,⟨⟨(R u65 Z441 65),Z5648,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1497,(R Z6630 u104 104),Z1497,Z1497⟩,(R u127 Z2852 127),Z4034⟩,⟨⟨Z696,Z5863,Z696,Z696⟩,⟨(R u102 (R u98 Z1955 98) 102),Z6986,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,(R u127 Z3164 127),Z4851⟩,⟨⟨Z917,Z6108,Z917,Z917⟩,⟨(R u44 Z2248 44),Z7436,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3322,(R Z5040 u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5349 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1271 90),Z6444,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 Z2598 49),Z3727⟩,⟨⟨(R u90 Z497 90),(R Z5736 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6664 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2940 113),(R (R Z4301 u22 22) u86 86)⟩,⟨⟨(R u15 Z734 15),Z5994,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2025 u104 104),Z7081,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3218,(R Z4888 u106 106)⟩,⟨⟨Z973,Z6168,Z973,Z973⟩,⟨Z2345,(R (R Z7671 u92 92) u104 104),Z2345,Z2345⟩,Z3380,(R (R Z5077 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5085 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z981 24),Z6200,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2352,Z7703,Z2352,Z2352⟩,Z3452⟩,⟨⟨(R Z268 u22 22),(R (R Z5360 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1320 90),(R Z6480 u92 92),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2635 113),Z3747⟩,⟨⟨(R u79 Z539 79),Z5750,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6692 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2953 113),(R Z4622 u106 106)⟩,⟨⟨(R u79 Z745 79),(R Z6003 u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2039,(R Z7114 u92 92),Z2039,Z2039⟩,Z3226,Z4895⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5186,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z6244,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨(R u102 Z2388 102),(R Z7730 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3521⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1344,(R Z6574 u104 104),Z1344,Z1344⟩,(R u113 Z2739 113),Z3795⟩,⟨⟨Z602,Z5832,Z602,Z602⟩,⟨Z1785,Z6737,Z1785,Z1785⟩,(R u127 Z3049 127),Z4760⟩,⟨⟨(R u15 Z767 15),Z6042,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2122,(R Z7157 u104 104),Z2122,Z2122⟩,(R u127 Z3256 127),(R (R Z4940 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5219,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z6286,Z1168,Z1168⟩,⟨Z2478,(R (R Z7831 u104 104) u116 116),Z2478,Z2478⟩,Z3615⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5460,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1418 u26 26),Z6608,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R (R Z2801 u86 86) u114 114),Z3854⟩,⟨⟨(R u79 Z659 79),(R Z5849 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),(R Z6894 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z4792 u22 22) u86 86) u106 106)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6088,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2189,(R Z7245 u116 116),Z2189,Z2189⟩,(R u127 Z3294 127),Z5009⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5315 u22 22) u86 86),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u24 Z1202 24),Z6344,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u113 Z2536 113),Z3690⟩,⟨⟨Z455,Z5693,Z455,Z455⟩,⟨Z1510,(R Z6640 u104 104),Z1510,Z1510⟩,(R u24 Z2878 24),Z4174⟩,⟨⟨Z710,Z5890,Z710,Z710⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z7018 u104 104),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,Z3195,(R Z4876 u106 106)⟩,⟨⟨Z949,Z6140,Z949,Z949⟩,⟨(R u44 Z2258 44),(R Z7616 u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3327,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5165 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z6207 u104 104),Z985,Z985⟩,⟨Z2360,Z7710,Z2360,Z2360⟩,Z3462⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z5366 u22 22) u86 86) u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1324 90),(R Z6491 u92 92),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R Z2670 u36 36),Z3759⟩,⟨⟨(R u79 Z550 79),(R Z5820 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u24 Z1617 24),Z6700,(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z2977,(R Z4658 u106 106)⟩,⟨⟨(R u79 Z749 79),Z6016,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z7119,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u63 Z3232 63),Z4900⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5195 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,Z6258,Z1063,Z1063⟩,⟨(R Z2397 u106 106),(R Z7781 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3553⟩,⟨⟨(R u79 Z343 79),(R (R Z5404 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1389 u92 92),Z6587,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2753,Z3811⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5836,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u100 Z1796 100),(R (R Z6822 u92 92) u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3057 127),(R (R Z4768 u22 22) u86 86)⟩,⟨⟨(R u79 Z787 79),(R Z6056 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7172,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3260 127),(R (R Z4946 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5288,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1179 u88 88),(R Z6302 u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2504 u104 104),Z3644⟩,⟨⟨Z406,Z5596,Z406,Z406⟩,⟨Z1471,(R Z6619 u116 116),Z1471,Z1471⟩,(R u127 Z2837 127),Z3875⟩,⟨⟨Z682,Z5853,Z682,Z682⟩,⟨(R u102 Z1901 102),Z6921,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3128 63),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨Z864,Z6094,Z864,Z864⟩,⟨(R Z2237 u108 108),(R (R Z7275 u104 104) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3298 127),Z5032⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5324 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),(R Z6422 u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2543 49),Z3696⟩,⟨⟨Z472,Z5727,Z472,Z472⟩,⟨(R u90 Z1532 90),(R Z6646 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R (R Z2909 u88 88) u104 104),Z4242⟩,⟨⟨Z719,Z5956,Z719,Z719⟩,⟨Z1977,Z7033,Z1977,Z1977⟩,Z3201,Z4881⟩,⟨⟨Z960,Z6148,Z960,Z960⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z7639 u92 92),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3353,(R (R Z5057 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5172 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z989 24),Z6220,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2369 u38 38),(R Z7716 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3488⟩,⟨⟨(R u102 Z288 102),(R (R Z5371 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1334 90),Z6512,(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2700,Z3765⟩,⟨⟨(R u79 Z557 79),Z5824,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u92 92),(R Z6707 u116 116),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u90 Z2995 90),Z4734⟩,⟨⟨(R u79 Z753 79),Z6022,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2086,(R Z7125 u116 116),Z2086,Z2086⟩,(R u127 Z3248 127),(R (R Z4921 u22 22) u86 86)⟩⟩,⟨⟨⟨Z113,(R (R (R Z5201 u22 22) u86 86) u106 106),Z113,Z113⟩,⟨(R Z1070 u86 86),(R Z6266 u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7819 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3578⟩,⟨⟨(R u24 Z365 24),(R (R Z5409 u22 22) u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1400,Z6594,Z1400,Z1400⟩,(R (R Z2776 u22 22) u38 38),Z3817⟩,⟨⟨(R u15 Z622 15),(R Z5841 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1800 100),(R Z6836 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3071,(R Z4777 u106 106)⟩,⟨⟨(R u79 Z791 79),Z6070,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 Z2139 44),Z7191,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u63 Z3267 63),(R (R Z4950 u22 22) u86 86)⟩⟩,⟨⟨⟨Z173,(R Z5295 u106 106),Z173,Z173⟩,⟨(R u24 Z1188 24),(R Z6322 u104 104),(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u49 Z2514 49),Z3661⟩,⟨⟨(R u65 Z434 65),Z5630,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,Z6624,Z1494,Z1494⟩,(R u127 Z2847 127),Z3881⟩,⟨⟨Z691,Z5857,Z691,Z691⟩,⟨Z1913,Z6983,Z1913,Z1913⟩,(R u127 Z3154 127),Z4809⟩,⟨⟨(R Z888 u26 26),Z6100,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 Z2243 44),(R (R Z7340 u92 92) u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3318,(R Z5037 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5344 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z6436,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 Z2550 49),Z3704⟩,⟨⟨Z486,(R Z5732 u106 106),Z486,Z486⟩,⟨Z1542,(R Z6652 u104 104),Z1542,Z1542⟩,(R u49 Z2920 49),(R (R (R Z4285 u22 22) u86 86) u106 106)⟩,⟨⟨Z723,Z5968,Z723,Z723⟩,⟨Z2016,Z7057,Z2016,Z2016⟩,Z3212,(R Z4885 u106 106)⟩,⟨⟨Z969,Z6162,Z969,Z969⟩,⟨Z2342,(R (R Z7653 u92 92) u104 104),Z2342,Z2342⟩,Z3373,(R (R Z5073 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5177 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z6228,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u102 Z2376 102),Z7721,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3495⟩,⟨⟨(R u15 Z308 15),(R (R Z5394 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u90 Z1338 90) u92 92),Z6532,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R u113 Z2727 113),Z3773⟩,⟨⟨(R u44 Z580 44),Z5828,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6719 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3025 63),Z4745⟩,⟨⟨(R u15 Z759 15),Z6032,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2104,Z7151,Z2104,Z2104⟩,(R u127 Z3252 127),Z4933⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5205 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,Z6278,Z1075,Z1075⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7827 u104 104) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3595⟩,⟨⟨Z380,(R (R Z5414 u22 22) u86 86),Z380,Z380⟩,⟨Z1411,Z6600,Z1411,Z1411⟩,Z2781,Z3843⟩,⟨⟨(R u79 Z648 79),(R Z5845 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R Z6867 u104 104),Z1871,Z1871⟩,(R u44 Z3091 44),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6075 u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z2148 44),Z7239,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3274 63),Z4988⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5307,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 Z1192 24),Z6336,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u113 Z2530 113),Z3668⟩,⟨⟨(R u65 Z447 65),Z5650,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z6631 u104 104),Z1499,Z1499⟩,Z2859,Z4037⟩,⟨⟨Z697,Z5864,Z697,Z697⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6988,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,(R u127 Z3165 127),(R Z4852 u106 106)⟩,⟨⟨Z939,Z6112,Z939,Z939⟩,⟨(R u44 Z2249 44),(R Z7470 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3323,(R Z5041 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5350 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z6448,Z1277,Z1277⟩,(R u49 Z2610 49),Z3729⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z5738,(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6668,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2943 113),(R (R Z4302 u22 22) u86 86)⟩,⟨⟨(R u15 Z741 15),Z5996,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2027 u104 104),(R Z7107 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3221,Z4889⟩,⟨⟨(R u24 Z975 24),Z6170,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2347,(R (R Z7672 u92 92) u104 104),Z2347,Z2347⟩,Z3412,(R (R Z5080 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5086 u22 22) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z982 24),Z6202,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2354,(R Z7705 u104 104),Z2354,Z2354⟩,Z3456⟩,⟨⟨(R Z269 u38 38),(R (R Z5361 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1321 90),(R (R Z6483 u92 92) u116 116),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2636 113),Z3749⟩,⟨⟨(R u79 Z543 79),(R Z5817 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6695,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2955 113),Z4634⟩,⟨⟨(R u79 Z746 79),(R Z6004 u104 104),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2040,(R (R Z7115 u92 92) u116 116),Z2040,Z2040⟩,Z3227,Z4897⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5187,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z6246 u92 92),Z1023,Z1023⟩,⟨(R u102 Z2389 102),(R Z7731 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3524⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z6575 u104 104),Z1366,Z1366⟩,(R u113 Z2744 113),Z3799⟩,⟨⟨(R Z612 u92 92),Z5833,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1786 u36 36),Z6747,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3050 127),Z4763⟩,⟨⟨(R u15 Z768 15),Z6044,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2125,Z7159,Z2125,Z2125⟩,(R u127 Z3257 127),(R (R Z4941 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5261 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z6288,Z1171,Z1171⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7832 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3618⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5461,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1447,Z6615,Z1447,Z1447⟩,(R u63 Z2811 63),Z3866⟩,⟨⟨(R u79 Z660 79),(R Z5850 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),Z6900,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z4793 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6090 u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2191 44),Z7246,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3295 127),(R Z5029 u106 106)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z5316 u22 22) u86 86),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z6348,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,(R u113 Z2538 113),Z3691⟩,⟨⟨Z459,Z5701,Z459,Z459⟩,⟨Z1516,(R (R Z6642 u104 104) u116 116),Z1516,Z1516⟩,(R (R Z2906 u104 104) u116 116),(R (R Z4190 u22 22) u86 86)⟩,⟨⟨Z714,Z5918,Z714,Z714⟩,⟨(R u102 (R u98 Z1969 98) 102),(R (R Z7019 u104 104) u116 116),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3196,Z4877⟩,⟨⟨Z950,(R Z6142 u104 104),Z950,Z950⟩,⟨(R u44 Z2261 44),(R Z7634 u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3345,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5167,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,(R Z6208 u104 104),Z986,Z986⟩,⟨Z2361,(R Z7712 u104 104),Z2361,Z2361⟩,Z3464⟩,⟨⟨Z275,(R (R Z5367 u22 22) u86 86),Z275,Z275⟩,⟨(R u90 Z1331 90),Z6500,(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R Z2671 u36 36),Z3761⟩,⟨⟨(R u79 Z551 79),(R Z5821 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,(R Z6702 u116 116),Z1629,Z1629⟩,(R Z2989 u26 26),Z4678⟩,⟨⟨(R u79 Z750 79),(R Z6018 u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7120,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3235 63),Z4901⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5196 u22 22) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1064,Z6260,Z1064,Z1064⟩,⟨Z2401,(R Z7799 u104 104),Z2401,Z2401⟩,Z3557⟩,⟨⟨(R u79 Z344 79),(R (R Z5405 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1390 u92 92),Z6588,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2755,Z3813⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5838 u106 106),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u100 Z1797 100),(R Z6825 u92 92),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z3061 127),Z4769⟩,⟨⟨(R u79 Z788 79),Z6060,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7176 u92 92),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3261 127),(R (R Z4947 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5289,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1180 u88 88),Z6314,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R (R Z2505 u104 104) u108 108),Z3645⟩,⟨⟨(R u1 Z414 1),Z5600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,(R Z6620 u116 116),Z1478,Z1478⟩,(R u127 Z2840 127),Z3878⟩,⟨⟨Z688,Z5854,Z688,Z688⟩,⟨(R u102 Z1905 102),Z6960,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3151 127),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6095,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2238 u108 108),(R Z7276 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3299 127),Z5033⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5325 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),(R Z6423 u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2545 49),Z3697⟩,⟨⟨(R Z480 u26 26),Z5728,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1533 90),(R Z6647 u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z4253 u22 22) u86 86)⟩,⟨⟨Z720,Z5960,Z720,Z720⟩,⟨Z1978,Z7042,Z1978,Z1978⟩,Z3202,Z4882⟩,⟨⟨Z964,Z6156,Z964,Z964⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z7640 u92 92) u116 116),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,Z3357,(R Z5066 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5173 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z6222 u116 116),Z990,Z990⟩,⟨(R Z2370 u38 38),(R Z7717 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3489⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z5372 u22 22) u86 86),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R (R u90 Z1335 90) u92 92),Z6520,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,(R u49 Z2706 49),Z3767⟩,⟨⟨Z562,Z5825,Z562,Z562⟩,⟨(R Z1656 u88 88),(R Z6708 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u90 Z2998 90),(R (R Z4735 u22 22) u86 86)⟩,⟨⟨(R u79 Z754 79),Z6023,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2095,Z7126,Z2095,Z2095⟩,(R u127 Z3249 127),Z4926⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5202 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1071 u86 86),(R Z6268 u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7820 u104 104) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3585⟩,⟨⟨Z366,(R (R Z5411 u22 22) u86 86),Z366,Z366⟩,⟨Z1401,Z6595,Z1401,Z1401⟩,(R (R Z2777 u22 22) u38 38),Z3823⟩,⟨⟨(R u79 Z645 79),(R Z5842 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u97 97),Z6837,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u44 Z3085 44),Z4780⟩,⟨⟨(R u79 Z792 79),Z6071,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z2140 44),(R Z7220 u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u63 Z3268 63),(R (R Z4951 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5296 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1189 24),(R Z6323 u104 104),(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u49 Z2515 49),Z3663⟩,⟨⟨(R u65 Z437 65),(R Z5636 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,Z6627,Z1495,Z1495⟩,(R u127 Z2849 127),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z694,Z5858,Z694,Z694⟩,⟨Z1917,Z6984,Z1917,Z1917⟩,(R u127 Z3162 127),Z4810⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6104,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u44 Z2245 44),(R Z7379 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3320,(R Z5038 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),(R Z6440 u116 116),(R u90 Z1267 90),(R u90 Z1267 90)⟩,Z2594,Z3725⟩,⟨⟨(R u90 Z488 90),(R Z5734 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1545 90),Z6660,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2921 49),(R (R (R Z4287 u22 22) u86 86) u106 106)⟩,⟨⟨(R u15 Z726 15),Z5970,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2022,Z7067,Z2022,Z2022⟩,Z3214,(R Z4886 u106 106)⟩,⟨⟨Z970,Z6164,Z970,Z970⟩,⟨Z2343,(R (R Z7669 u92 92) u104 104),Z2343,Z2343⟩,Z3375,(R (R Z5075 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5178,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z6232,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2377,Z7722,Z2377,Z2377⟩,Z3496⟩,⟨⟨(R u15 Z309 15),(R (R Z5395 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 Z1340 90) u92 92),Z6570,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,(R u113 Z2731 113),Z3774⟩,⟨⟨(R u44 Z581 44),Z5829,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6720,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3031 63),Z4747⟩,⟨⟨(R u15 Z760 15),Z6034,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2105,(R Z7154 u104 104),Z2105,Z2105⟩,(R u127 Z3253 127),Z4934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5206 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z6280,Z1129,Z1129⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7828 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3596⟩,⟨⟨Z390,(R (R Z5415 u22 22) u86 86),Z390,Z390⟩,⟨Z1412,(R Z6602 u104 104),Z1412,Z1412⟩,(R u102 Z2782 102),Z3847⟩,⟨⟨(R u79 Z656 79),(R Z5846 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1886,(R Z6881 u116 116),Z1886,Z1886⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6076 u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2149 44),Z7240,(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3291 127),Z5004⟩⟩,⟨⟨⟨Z184,Z5309,Z184,Z184⟩,⟨(R u24 Z1199 24),(R Z6338 u116 116),(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u113 Z2531 113),Z3670⟩,⟨⟨(R u65 Z449 65),Z5661,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R Z6632 u104 104),Z1500,Z1500⟩,Z2871,Z4038⟩,⟨⟨Z702,Z5865,Z702,Z702⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6989 u116 116),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u127 Z3166 127),Z4855⟩,⟨⟨Z940,Z6120,Z940,Z940⟩,⟨(R u44 Z2252 44),(R Z7612 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3324,Z5042⟩⟩,⟨⟨⟨Z244,(R (R Z5352 u22 22) u86 86),Z244,Z244⟩,⟨Z1280,(R Z6460 u92 92),Z1280,Z1280⟩,(R u113 Z2632 113),Z3730⟩,⟨⟨(R u15 Z513 15),Z5739,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6671,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2946 113),(R (R Z4306 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),Z5998,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2028 u104 104),(R Z7109 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3222,Z4890⟩,⟨⟨(R u24 Z977 24),Z6172,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2348,(R (R Z7685 u92 92) u116 116),Z2348,Z2348⟩,Z3417,(R (R (R Z5081 u22 22) u86 86) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20253 ok20253)
