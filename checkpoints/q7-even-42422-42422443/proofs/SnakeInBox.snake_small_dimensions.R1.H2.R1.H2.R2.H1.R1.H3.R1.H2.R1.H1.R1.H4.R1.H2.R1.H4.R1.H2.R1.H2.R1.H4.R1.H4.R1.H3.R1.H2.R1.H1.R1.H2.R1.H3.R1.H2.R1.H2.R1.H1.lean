import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s30677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139104664395965) (lf 6567806583544469602324) (lf 90117)) (node (lf 1564833) (lf 981877088682983464) (lf 990899677141106756) (lf 1564833)) (node (lf 1581247) (lf 102259682132012) (lf 1581247) (lf 1581247)) (node (lf 68725718605853) (lf 14093639762) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1138699) (lf 3260685) (lf 111061680865316) (lf 1138699)) (node (lf 31338833174565) (lf 138549404860492) (lf 31338833174565) (lf 31338833174565)) (node (lf 860169) (lf 1135009369000869946) (lf 860169) (lf 860169)) (node (lf 16443613413) (lf 1099000918718709842) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697043081) (lf 3440961) (lf 108863060230186) (lf 114908697043081)) (node (lf 32439284424723) (lf 9150539902853831098384) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465169) (lf 9150566961834990714964) (lf 5436465169) (lf 5436465169)) (node (lf 16175194319) (lf 114358336749576) (lf 16175194319) (lf 16175194319))) (node (node (lf 101165808402580) (lf 3178869) (lf 129757136912476) (lf 101165808402580)) (node (lf 1405189058732695592) (lf 9298239962830412316700) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 121510330671253) (lf 1004410478438940684) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 738667311682322444) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 909407) (lf 7453286327881157722132) (lf 1335443)) (node (lf 4362346513) (lf 131952334995500) (lf 990906274210873424) (lf 4362346513)) (node (lf 581699) (lf 138546787221548) (lf 581699) (lf 581699)) (node (lf 121510733455517) (lf 1004413779926663224) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 24740152582155) (lf 3522845) (lf 828752498369429540) (lf 24740152582155)) (node (lf 101716168319113) (lf 119857706958938) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108016365720617126) (lf 7748263089678137262088) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 3457357) (lf 103366038880306) (lf 10134659219)) (node (lf 12685041829) (lf 9150341751067296202780) (lf 12685041829) (lf 12685041829)) (node (lf 14027440272) (lf 9298276025712291807322) (lf 14027440272) (lf 14027440272)) (node (lf 1153054011731837136) (lf 9002839845076273135624) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12550627467) (lf 3473789) (lf 7748569357542543196210) (lf 12550627467)) (node (lf 16711688377) (lf 7084369471799921393704) (lf 16711688377) (lf 16711688377)) (node (lf 135804116066455) (lf 882786897200971796) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 7674611223571009454092) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 9445859000902036996286) (lf 909808495569223700) (lf 10000375941)) (node (lf 1400995) (lf 864791194952532022) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 954858784151928878) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 990899676537126980) (lf 1827023) (lf 1827023))) (node (node (lf 85771571798154) (lf 3260715) (lf 93469628776486) (lf 85771571798154)) (node (lf 102816082649227) (lf 7084306408210998558736) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468997) (lf 963886874261880908) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 666607518621007880) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312403) (lf 3539291) (lf 107764756545596) (lf 10537312403)) (node (lf 846777896962130068) (lf 7822257242551085383708) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8043744303020015894674) (lf 1004393985495842824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914386186389) (lf 756694357259911184) (lf 8707746009480191049784) (lf 103914386186389)) (node (lf 7010609527555859234970) (lf 9298023796645367906344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1549304248956272724) (lf 945846088077295652) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980599027) (lf 7305739392490930634764) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355835527) (lf 17248952513) (lf 6789149506826970382372) (lf 13355835527)) (node (lf 30239321546759) (lf 107215269232704) (lf 30239321546759) (lf 30239321546759)) (node (lf 4765294601) (lf 100062001201206) (lf 4765294601) (lf 4765294601)) (node (lf 1925315) (lf 945866978798223434) (lf 1925315) (lf 1925315))) (node (node (lf 13892706443) (lf 3424567) (lf 7231952430489609371686) (lf 13892706443)) (node (lf 11068316684945203691532) (lf 9150404794865009737744) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912858267791) (lf 138546787385420) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824868412175078228012) (lf 6789149491433807593480) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237139) (lf 3309923) (lf 13288407110) (lf 1237139)) (node (lf 93696104730988573316399126) (lf 1080949679992700956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852499029) (lf 990866691188293640) (lf 7852499029) (lf 7852499029)) (node (lf 139104664576213) (lf 1098953083654569992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414157133615939732) (lf 89620667007004) (lf 1098979471933636664) (lf 8117414157133615939732)) (node (lf 11658900734477227884572) (lf 981877084186689576) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 138003407855771) (lf 12819300408) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 8707800028486463782924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345000124) (lf 97866467393556) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 1134999476013858856) (lf 1098986069003403332) (lf 1564827)) (node (lf 1581121) (lf 1135009369000722476) (lf 1581121) (lf 1581121)) (node (lf 68725987057741) (lf 1564776) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 5033517067) (lf 3408145) (lf 11006705700) (lf 5033517067)) (node (lf 57728185999399) (lf 1135020366734786638) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385855918146) (lf 981886979791339578) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443547813) (lf 129749620686943) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674566190327676371080) (lf 3547567) (lf 11409358890) (lf 7674566190327676371080)) (node (lf 12550856883) (lf 1080943082923098128) (lf 12550856883) (lf 12550856883)) (node (lf 6510223437) (lf 1135023662652194900) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 134149546344456) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 3342709) (lf 134156257230956) (lf 1269787)) (node (lf 16711622839) (lf 864783491727196200) (lf 16711622839) (lf 16711622839)) (node (lf 990909030104334484) (lf 1004417075508805644) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130803) (lf 91268860657676) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409359877) (lf 2105583) (lf 7231970434992514236436) (lf 1409359877)) (node (lf 10805813393) (lf 819750800632234030) (lf 1098993765584797778) (lf 10805813393)) (node (lf 1630403) (lf 1117009263874179116) (lf 1630403) (lf 1630403)) (node (lf 121510666338460) (lf 1004413780195098684) (lf 121510666338460) (lf 121510666338460))) (node (node (lf 42333143965709) (lf 3195173) (lf 7674728330355460833316) (lf 42333143965709)) (node (lf 828755251310133384) (lf 131952334995552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458688581) (lf 1080969471202164800) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121098345) (lf 9002641686692668473352) (lf 8121098345) (lf 8121098345))) (node (node (lf 12013723795) (lf 3490127) (lf 120958225186866) (lf 12013723795)) (node (lf 16443138213) (lf 954848888547016732) (lf 16443138213) (lf 16443138213)) (node (lf 16107839632) (lf 107764958093380) (lf 16107839632) (lf 16107839632)) (node (lf 140753663541456) (lf 7674692286165279014920) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1286173) (lf 3408255) (lf 945853785262669874) (lf 1286173)) (node (lf 32439015923739) (lf 8855256902879259574312) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553853078) (lf 936830092729516052) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 101164465455116) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221666949) (lf 8658067521) (lf 936830093333495828) (lf 13221666949)) (node (lf 55528357437477) (lf 100066497658934) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883271) (lf 7896161322331974303790) (lf 56630687883271) (lf 56630687883271)) (node (lf 942187) (lf 1062972120760156228) (lf 942187) (lf 942187))) (node (node (lf 1140973579) (lf 3391789) (lf 8707628905994274553894) (lf 1140973579)) (node (lf 1053944578863022218) (lf 756683908678221840) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344237589254090412032012) (lf 1117009263874179148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 6272631650169745866760) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537312389) (lf 3293533) (lf 115461338054716) (lf 10537312389)) (node (lf 1098981675118133396) (lf 9297996768450533867548) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1744981) (lf 860285394489851912) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 891787499989942280) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730843) (lf 837759150552727568) (lf 8707755016679445807160) (lf 121508719730843)) (node (lf 9224227823600260169882) (lf 92365419806760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398212635) (lf 90166933577764) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 828739304229896204) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1122313) (lf 3219847) (lf 8707610890496253411364) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 981890282822516800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860231) (lf 9150548930943806783542) (lf 860231) (lf 860231)) (node (lf 8929278100447367282850) (lf 1062972121162809418) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600842263877932630150) (lf 3277113) (lf 7674728331454972461094) (lf 7600842263877932630150)) (node (lf 61026049810471) (lf 864770299735310352) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 954876377143345230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 6936741458422261956616) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12282159251) (lf 3178861) (lf 13556842570) (lf 12282159251)) (node (lf 135801968418983) (lf 954848889352650780) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852433429) (lf 1062924286098661384) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028053) (lf 6567707499954620760076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270363) (lf 864780749122306076) (lf 936852083566051388) (lf 270363)) (node (lf 12685107357) (lf 1116985074618466344) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 13154115652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 1098955282677825548) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1335429) (lf 1056891) (lf 111060607123476) (lf 1335429)) (node (lf 1826967) (lf 105564055535660) (lf 990900776652734534) (lf 1826967)) (node (lf 11806492703664705601568) (lf 1080969471201902636) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 51132995575837) (lf 15838576735) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 13624254603) (lf 3522833) (lf 7453286336677250744356) (lf 13624254603)) (node (lf 57727112224777) (lf 116559172075604) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 9298239979323086733370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274535) (lf 5460866824533992112136) (lf 7047274535) (lf 7047274535))) (node (node (lf 936836693155217544) (lf 3293509) (lf 8707691958588081111082) (lf 936836693155217544)) (node (lf 16308986035) (lf 6715371533333206204444) (lf 16308986035) (lf 16308986035)) (node (lf 53331750395921) (lf 9150566962934502342742) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 7748434226463977652232) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 3424633) (lf 8117459203021131530290) (lf 3959644171)) (node (lf 16711622839) (lf 981877083783659560) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653250196) (lf 105012756545548) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 747674510937079820) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630618117) (lf 2056431) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 12953329809) (lf 927837191689322542) (lf 12953329809) (lf 12953329809)) (node (lf 5704884293) (lf 1117012562409111596) (lf 5704884293) (lf 5704884293)) (node (lf 138553297895580) (lf 891820491177246788) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 80999653353768227677749252) (lf 3326245) (lf 9002893903664964468772) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 6198808649475800924176) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688525) (lf 9298239982621621616704) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751488355205487820840) (lf 6567707497755597504520) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14161436819) (lf 3227987) (lf 107764488110136) (lf 14161436819)) (node (lf 16443220153) (lf 1134992876326191132) (lf 16443220153) (lf 16443220153)) (node (lf 102158438002440724053245970) (lf 1004379691844468744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 8707709954294892953608) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537050976269) (lf 89620667195420) (lf 1062947375842918450) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 837761896110571560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120885333) (lf 105013293416468) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284664) (lf 114358605185036) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764803079) (lf 8657969249) (lf 9002956945263654748180) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 102265520750650) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575865442498) (lf 9298113871936450363438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990885) (lf 990900776048754758) (lf 1990885) (lf 1990885))) (node (node (lf 3154239499) (lf 3457327) (lf 107763280150566) (lf 3154239499)) (node (lf 59926403964965) (lf 79169937834000) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 1117010363385823308) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 6936714436824497684488) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295408773) (lf 3408225) (lf 108864805060676) (lf 14295408773)) (node (lf 31339772796951) (lf 8855301932278463594524) (lf 31339772796951) (lf 31339772796951)) (node (lf 5704933397) (lf 891817738707189768) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 936823496263729160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121506840682637) (lf 954852740864573456) (lf 8707773031077955321912) (lf 121506840682637)) (node (lf 68723839311931) (lf 927833888658145320) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825607806998102042) (lf 801734198536060970) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846119099) (lf 8117450174931155845132) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9731907719) (lf 3318163) (lf 7231889378995314442276) (lf 9731907719)) (node (lf 127005875314855) (lf 1080969474624847936) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094341) (lf 7822284280641524072506) (lf 7047094341) (lf 7047094341)) (node (lf 7047258181) (lf 990906273606893648) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389073414974177288) (lf 3440955) (lf 945847188192903206) (lf 10035389073414974177288)) (node (lf 96218744414351) (lf 954842291477512208) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 8855401038958056620110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573168868) (lf 8707628889501600137224) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14429905047) (lf 3342701) (lf 13959495760) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 9150548916650155622428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1098953083654496264) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 8707529812508821061644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 221199) (lf 89620667432988) (lf 8707755023276515573828) (lf 221199)) (node (lf 16980123837) (lf 95662612267052) (lf 16980123837) (lf 16980123837)) (node (lf 53332555817037) (lf 14966898758) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067049149) (lf 7231862348601457147924) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1335431) (lf 1007727) (lf 129752305074196) (lf 1335431)) (node (lf 1318945) (lf 117658683621420) (lf 8707800062571324244042) (lf 1318945)) (node (lf 9445602264933595545760) (lf 119852807847980) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105180088500219139439820828) (lf 891817741525762098) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 13624369291) (lf 3326229) (lf 7231952429390097743908) (lf 13624369291)) (node (lf 10920940896786378424328) (lf 117660831187030) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 981897982089117834) (lf 105559559340096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 6936606350433440595976) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 3260747) (lf 936842187961401386) (lf 3422724115)) (node (lf 12685090995) (lf 7822176177757792567324) (lf 12685090995) (lf 12685090995)) (node (lf 7583965201) (lf 9298276023513268551766) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323242064) (lf 9002812823478508863496) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12550643867) (lf 3219847) (lf 7748542335944778924082) (lf 12550643867)) (node (lf 1515689) (lf 1134999473395957800) (lf 1515689) (lf 1515689)) (node (lf 5839052823) (lf 738671709124853780) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 6567806579146423091212) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9463472261) (lf 2023647) (lf 9002893894868871446548) (lf 9463472261)) (node (lf 352291) (lf 1080959579020197934) (lf 352291) (lf 352291)) (node (lf 116561454579844) (lf 138546787385388) (lf 116561454579844) (lf 116561454579844)) (node (lf 778327) (lf 1004413780731969604) (lf 778327) (lf 778327))) (node (node (lf 86321394720901) (lf 3457321) (lf 990882084955062308) (lf 86321394720901)) (node (lf 58827831894059) (lf 702640713149677584) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 113256140750924) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 7305577260705321746440) (lf 7449960523) (lf 7449960523))) (node (node (lf 1243039678521843730) (lf 3424599) (lf 120958627840056) (lf 1243039678521843730)) (node (lf 12684927125) (lf 7084369465202851627036) (lf 12684927125) (lf 12684927125)) (node (lf 118211795902611) (lf 1004384089891045384) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 7674728314962298044424) (lf 16577896691) (lf 16577896691))) (node (node (lf 85835946946058649289785356) (lf 105564055560256) (lf 7453367412465659838520) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 7822284270745919422504) (lf 138001394393259) (lf 138001394393259)) (node (lf 794709) (lf 882795693293994020) (lf 794709) (lf 794709)) (node (lf 2056315) (lf 134149814779916) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134560903) (lf 17249050865) (lf 1098959680724336660) (lf 10134560903)) (node (lf 1026913085091496068) (lf 102265520914490) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 7822284278442500816950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887))) (node (node (lf 9731956871) (lf 3277107) (lf 11140923430) (lf 9731956871)) (node (lf 33538124849165) (lf 1116971880478507024) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300615) (lf 1117012562409111628) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 738665112659066888) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 3539297) (lf 13154189380) (lf 1237015)) (node (lf 65424633258007) (lf 954848888547278876) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 1004413776705437704) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 9002956938666584981512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 121508719730837) (lf 79171280199696) (lf 8707809059874974351416) (lf 121508719730837)) (node (lf 35738221912093) (lf 9298113868637915480104) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003542139083) (lf 1004413778987139114) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 7674755338759085572108) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 92918464454789) (lf 3457287) (lf 101166076067876) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 116553870311459) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7046995977) (lf 9298023806540972556346) (lf 7046995977) (lf 7046995977)) (node (lf 7315693605) (lf 990907373118521426) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724190736521) (lf 3277117) (lf 97867943788586) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 7822347307946563190800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 9150666037728258162766) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 103363220307976) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416360585) (lf 3457393) (lf 14093713490) (lf 12416360585)) (node (lf 66524816023607) (lf 1080949679992864796) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470319301) (lf 12818939916) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 90169349013516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572614215221262) (lf 819747502097350696) (lf 936856481612562500) (lf 86441664369572614215221262)) (node (lf 532543) (lf 100060658843692) (lf 532543) (lf 532543)) (node (lf 68725718605909) (lf 13959299135) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 7231871355800711905300) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 155653) (lf 139104127525053) (lf 7231889370199221420052) (lf 155653)) (node (lf 1826977) (lf 92369916264488) (lf 8707854102468317904964) (lf 1826977)) (node (lf 1564859) (lf 954865381221548076) (lf 1564859) (lf 1564859)) (node (lf 53332555767885) (lf 14966997074) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 2885787659) (lf 3293453) (lf 114360215797796) (lf 2885787659)) (node (lf 22542605918217) (lf 981897979403911246) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 954865382027067450) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 120959097700444) (lf 15906676933) (lf 15906676933))) (node (node (lf 114909770817677) (lf 3473729) (lf 114360618450986) (lf 114909770817677)) (node (lf 63225878470707) (lf 963849491537641488) (lf 63225878470707) (lf 63225878470707)) (node (lf 62128917192783) (lf 9298140914424935563348) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 120955406614536) (lf 16175194287) (lf 16175194287))) (node (node (lf 101165137297544) (lf 3228021) (lf 134155183489116) (lf 101165137297544)) (node (lf 12953526455) (lf 9298275991627431346204) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206549) (lf 891817738975625228) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798679) (lf 8707601870102859120652) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 115457138689183988937637950) (lf 7674647256766074994708) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 136350381572140) (lf 1062963868517335120) (lf 6509830161)) (node (lf 614467) (lf 113256140750892) (lf 614467) (lf 614467)) (node (lf 139103053766813) (lf 1004418177973239864) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 42333143932939) (lf 3359007) (lf 8707691955289546227748) (lf 42333143932939)) (node (lf 828755251310133384) (lf 119859854442586) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132727140427) (lf 963875879816708160) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528037642343) (lf 8117197971152999383048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403094675) (lf 3359055) (lf 107764085456946) (lf 10403094675)) (node (lf 12685041813) (lf 9297915703657241051164) (lf 12685041813) (lf 12685041813)) (node (lf 131955422773392) (lf 1117024657037197408) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663541484) (lf 7231970428395444469768) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14698111115) (lf 3539325) (lf 8117504239017405317170) (lf 14698111115)) (node (lf 16711622825) (lf 819747496258879528) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 891817739512496148) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 765688909446594572) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11074117765) (lf 8658067577) (lf 8707773011286746021908) (lf 11074117765)) (node (lf 1466531) (lf 100066497495094) (lf 1466531) (lf 1466531)) (node (lf 5839118407) (lf 981880382318805038) (lf 5839118407) (lf 5839118407)) (node (lf 106390194929471084095471648) (lf 107764958167108) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 85771370446980) (lf 3309867) (lf 6567806593440074252326) (lf 85771370446980)) (node (lf 837765199679471754) (lf 756683907336044560) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458639373) (lf 981901273039798348) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 8707529810309797806088) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220755) (lf 3178845) (lf 108864268189756) (lf 1220755)) (node (lf 1098981675520901284) (lf 837755299040804892) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8929188018558074372242) (lf 860280996443275272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572230805) (lf 89619861700624) (lf 7674737348549831868472) (lf 121506572230805)) (node (lf 9224227824150620029098) (lf 954855485617045544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 990896932388569124) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 7453313345080875483148) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 1157563659344281792) (lf 6936723459416915230756) (lf 11208417415)) (node (lf 56628540153895) (lf 927847087293972544) (lf 56628540153895) (lf 56628540153895)) (node (lf 663623) (lf 1116992771199696950) (lf 663623) (lf 663623)) (node (lf 1925283) (lf 990902975072010314) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3473719) (lf 828753597881057318) (lf 11745222791)) (node (lf 11068532865973856059404) (lf 7084387473004291375120) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131405532717255) (lf 1117024657037197388) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 747672311913824264) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237127) (lf 3342691) (lf 129755660517446) (lf 1237127)) (node (lf 101717107859607) (lf 1116978477548535836) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820693) (lf 1004423672310235144) (lf 6241820693) (lf 6241820693)) (node (lf 16980549875) (lf 9003074032256896827400) (lf 16980549875) (lf 16980549875))) (node (node (lf 8117414157133615939724) (lf 783715955829489692) (lf 882808888037507132) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 9150566937645734903848) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675210) (lf 12819333180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 945832894541742092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1106053) (lf 9445872513899808129212) (lf 101165002326036) (lf 1106053)) (node (lf 1826971) (lf 95668450738220) (lf 9003074065242245660740) (lf 1826971)) (node (lf 11806208975238779568160) (lf 105558217064492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 53332555702301) (lf 852063) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 9597722763) (lf 3440913) (lf 129753378816036) (lf 9597722763)) (node (lf 57727112241161) (lf 963886881576763476) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 1080966172667281466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369543845) (lf 134153237332072) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 3178821) (lf 129753781469226) (lf 936828446616682632)) (node (lf 12282388627) (lf 1116971880478933008) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 9150666041026793046100) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 6936777487219280986120) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959660571) (lf 3252619) (lf 882803390479368242) (lf 3959660571)) (node (lf 12953526455) (lf 92364077367336) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364884) (lf 945832893937762316) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 6567788564747913576460) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 2105567) (lf 7305757411287486660628) (lf 2483101701)) (node (lf 12953329821) (lf 837765199141748782) (lf 1099008059235991656) (lf 12953329821)) (node (lf 1663171) (lf 117654187327532) (lf 1663171) (lf 1663171)) (node (lf 1135028616763703452) (lf 936852082962071612) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 42334217707533) (lf 3227941) (lf 8117450188125295378468) (lf 42334217707533)) (node (lf 101166412513416) (lf 136350381572192) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928551710789) (lf 1116998268757999680) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 6051198663690790535176) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3539279) (lf 11946229810) (lf 14161207443)) (node (lf 16443138197) (lf 981870486713892892) (lf 16443138197) (lf 16443138197)) (node (lf 1728595) (lf 129755190755423) (lf 1728595) (lf 1728595)) (node (lf 140753663525072) (lf 7748479262460251439112) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 15944730714125) (lf 3473791) (lf 9002956961756329164850) (lf 15944730714125)) (node (lf 67623924949035) (lf 9150404808059149271080) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798001593970114710) (lf 945837291984273428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 103363488743436) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13221798021) (lf 8658034801) (lf 9002947938064399990804) (lf 13221798021)) (node (lf 10773096719422698307588) (lf 1080963977066709046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821735768159698950) (lf 954858784957300782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140973575) (lf 3457325) (lf 97867675353126) (lf 1140973575)) (node (lf 8633913991695749628042) (lf 8855193839290336739344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1135023662652096588) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 90169080578056) (lf 15772246187) (lf 15772246187))) (node (node (lf 1286293) (lf 3342685) (lf 120958896275516) (lf 1286293)) (node (lf 1098981675520786580) (lf 864776895462899740) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6241820755) (lf 860290892048072712) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 88521223348365) (lf 864780748316999696) (lf 7748542339243313807416) (lf 88521223348365)) (node (lf 1548349) (lf 1080956277062467624) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 765703202493775910) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 8707691942095406694412) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1140924423) (lf 3260675) (lf 93469494558756) (lf 1140924423)) (node (lf 96218610196615) (lf 105559559241763) (lf 96218610196615) (lf 96218610196615)) (node (lf 581641) (lf 981884780768084022) (lf 581641) (lf 581641)) (node (lf 1876069) (lf 1099000918181838922) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3326265) (lf 8117450189224807006246) (lf 1187857)) (node (lf 11142112669538808283150) (lf 9150449830861283524624) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191291231262545068174) (lf 8855392031758801862734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302051044) (lf 7231889363602151653384) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14429642899) (lf 3244397) (lf 129755928952906) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 9298113862040845713436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 1062972116733624328) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 7231790286609372577804) (lf 16980582645) (lf 16980582645))) (node (node (lf 270351) (lf 89620667269148) (lf 945859282820808764) (lf 270351)) (node (lf 16980091067) (lf 1134999473396383784) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 14966882372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 6125057704176870785044) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1597573) (lf 1056879) (lf 114359142055956) (lf 1597573)) (node (lf 1564815) (lf 10939367468) (lf 1062958370959196230) (lf 1564815)) (node (lf 11806492703664705568800) (lf 1116998268757737516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718556701) (lf 15839518828) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11476787339) (lf 3178773) (lf 7674647265562168016932) (lf 11476787339)) (node (lf 57728185999369) (lf 116554675683395) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 9298276008120105762874) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798631) (lf 6051162634893771505672) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3342661) (lf 7453367404769078444074) (lf 1204243)) (node (lf 102816619585683) (lf 6862945485923151052828) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843418129) (lf 1080981565830070358) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 8117369107938839773192) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6107389979) (lf 3449251) (lf 891810589734125618) (lf 6107389979)) (node (lf 12953526441) (lf 92365419544616) (lf 12953526441) (lf 12953526441)) (node (lf 1761367) (lf 76972794044428) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 8707610877302113878028) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 8117450179329202356244) (lf 2483200005)) (node (lf 1335331) (lf 954858789453594670) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 1135026961187029036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826911) (lf 891820484734795844) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 891802893152731172) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 7084252365015470014480) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928551710733) (lf 9298276011418640646208) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 111063023042616) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 783712102170083356) (lf 12416491669) (lf 12416491669)) (node (lf 102158438020455122562727954) (lf 666607515869544456) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 9002857859474782650376) (lf 7986896947) (lf 7986896947))) (node (node (lf 51129237020685) (lf 92369916026920) (lf 1098976173398753330) (lf 51129237020685)) (node (lf 103916399648939) (lf 9150422822457658785832) (lf 103916399648939) (lf 103916399648939)) (node (lf 794711) (lf 81370840555540) (lf 794711) (lf 794711)) (node (lf 136905708437688) (lf 120955675049996) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4765048839) (lf 8657969217) (lf 8707854076080038838292) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 927843788759089210) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 963883583311200390) (lf 1116988373153349678) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876163) (lf 1004423676470984774) (lf 1876163) (lf 1876163))) (node (node (lf 3154239495) (lf 3506479) (lf 114360350015526) (lf 3154239495)) (node (lf 33538124898317) (lf 927820693310373904) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556239) (lf 1135024762163740748) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930661) (lf 7305649318299359805448) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1745045) (lf 3473761) (lf 111063828348996) (lf 1745045)) (node (lf 31339772698647) (lf 9150449837458353291292) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995625029) (lf 891787499385962504) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681444) (lf 9002947931467330224136) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 121508719763613) (lf 963859940119330832) (lf 936849884542795832) (lf 121508719763613)) (node (lf 33539064438813) (lf 954855486422417448) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733439179) (lf 828755796300333098) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 882782499758440460) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 92918464454791) (lf 3326211) (lf 7674611236765148987428) (lf 92918464454791)) (node (lf 127004935774343) (lf 1116998271643877440) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436383241) (lf 864793389479493690) (lf 5436383241) (lf 5436383241)) (node (lf 7047258149) (lf 114356189388880) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389081661512728588) (lf 3473723) (lf 8707809049979369701414) (lf 10035389081661512728588)) (node (lf 131403384971431) (lf 79171280273424) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 981897974907617358) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 9002776794681489833992) (lf 1957999) (lf 1957999))) (node (node (lf 10134659209) (lf 3285391) (lf 129756331606096) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 981870487116922908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 1099000913752653832) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549861) (lf 9002677717688710758412) (lf 16980549861) (lf 16980549861))) (node (node (lf 778267) (lf 1116982328255512604) (lf 7674755369545411149892) (lf 778267)) (node (lf 139101174472861) (lf 954858784151683116) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057755) (lf 13557555274) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 738671709728833556) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204363) (lf 1007711) (lf 134150351650836) (lf 1204363)) (node (lf 2214830097) (lf 119857706909740) (lf 8707854105766852788298) (lf 2214830097)) (node (lf 1153027620231151776) (lf 6443073580) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 105181121531399715726983196) (lf 936846585403932722) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 13624500363) (lf 3391773) (lf 7305739405685070168100) (lf 13624500363)) (node (lf 101716168335525) (lf 1080981569252753494) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053955576127045770) (lf 1116998268757835840) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 7231754255613330292744) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 3293515) (lf 8707800044979138199594) (lf 5570207763)) (node (lf 12416606373) (lf 8043537106642709839900) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192721) (lf 1080983764853325914) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323209296) (lf 7305739390291907379208) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14698127515) (lf 3375485) (lf 8117477217419641045042) (lf 14698127515)) (node (lf 16711622825) (lf 783718700582027304) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 12819005460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150697582724241866934) (lf 6789167508031340363788) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10000343173) (lf 2023615) (lf 891794097059708948) (lf 10000343173)) (node (lf 417827) (lf 1116988376039227438) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 1117024657037197356) (lf 125357547602052) (lf 125357547602052)) (node (lf 778319) (lf 936856481008582724) (lf 778319) (lf 778319))) (node (node (lf 702640716170477700) (lf 3506473) (lf 1062939679261524004) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 9150287701274697891856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625501773) (lf 1080977167783411788) (lf 59929625501773) (lf 59929625501773)) (node (lf 7181262891) (lf 7453151213295266594824) (lf 7181262891) (lf 7181262891))) (node (node (lf 1243039678052057092) (lf 3211609) (lf 12348883000) (lf 1243039678052057092)) (node (lf 16443220133) (lf 9150404801462079504412) (lf 16443220133) (lf 16443220133)) (node (lf 133605361361107) (lf 860277697908342792) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 7748515291257270468616) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127663781805736280084) (lf 119857706909763) (lf 7674728341350577111096) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 864783493874843688) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967253) (lf 891817740586237988) (lf 8120967253) (lf 8120967253)) (node (lf 8389615707) (lf 7231925394598193938444) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208302727) (lf 17249050817) (lf 9003074038853966594068) (lf 11208302727)) (node (lf 1368103) (lf 1080966176089964602) (lf 1368103) (lf 1368103)) (node (lf 5436399685) (lf 864791190456238134) (lf 5436399685) (lf 5436399685)) (node (lf 1892547) (lf 1099000917913403462) (lf 1892547) (lf 1892547))) (node (node (lf 11745239183) (lf 3309875) (lf 129753513033766) (lf 11745239183)) (node (lf 59927477723173) (lf 7822203192758487072784) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967755) (lf 1135026961187029068) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792233005) (lf 8707601867903835865096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691175955) (lf 3162467) (lf 129755526299716) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 963856087936237596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 945830694914506760) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 8707854069482969071624) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 121508719730829) (lf 1080953530431176720) (lf 990893080071340088) (lf 121508719730829)) (node (lf 68723839311917) (lf 963862685677174824) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733373595) (lf 936842187357421610) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 8117477196528920117260) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11342520453) (lf 3211529) (lf 103365099356196) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 117653516156963) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 860241) (lf 981886979388571706) (lf 860241) (lf 860241)) (node (lf 7852564549) (lf 115461539561554) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059469) (lf 3350935) (lf 101166478721066) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 927820694518611984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523155985) (lf 963886874932985940) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 107761266884616) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458889) (lf 3482023) (lf 129756465823826) (lf 12416458889)) (node (lf 66524279136297) (lf 1116978477548699676) (lf 66524279136297) (lf 66524279136297)) (node (lf 117112149942421) (lf 9396019212) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 6789140486433576091660) (lf 2023543) (lf 2023543))) (node (node (lf 1319067) (lf 837761900606865448) (lf 8707800059272789360708) (lf 1319067)) (node (lf 516155) (lf 954863182198259756) (lf 516155) (lf 516155)) (node (lf 51133398294557) (lf 13960208464) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224522429) (lf 747678908983590932) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 286725) (lf 9445872513900345131228) (lf 7453250299084138692628) (lf 286725)) (node (lf 1269911) (lf 1080956280485314600) (lf 9003002007648207601732) (lf 1269911)) (node (lf 1564855) (lf 102261024309292) (lf 1564855) (lf 1564855)) (node (lf 68725987057749) (lf 14765514844) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 5033271307) (lf 3326221) (lf 115459727441956) (lf 5033271307)) (node (lf 57727112241189) (lf 113260637192270) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 963872581281824826) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676901) (lf 120953259155548) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817673) (lf 3506497) (lf 115460130095146) (lf 114909770817673)) (node (lf 11289920813158002606098) (lf 9150548910053085855760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412305) (lf 1080980466318442580) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 9127657480) (lf 16040943823) (lf 16040943823))) (node (node (lf 101165808402568) (lf 3277173) (lf 15838576744) (lf 101165808402568)) (node (lf 12416639145) (lf 819747494782402600) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 1004411577950584844) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798647) (lf 9002749775282748817420) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1089541) (lf 2105595) (lf 801722104512135188) (lf 1089541)) (node (lf 6510092321) (lf 136352529055788) (lf 1098992666073170000) (lf 6510092321)) (node (lf 680003) (lf 963886874261880876) (lf 680003) (lf 680003)) (node (lf 139103053717661) (lf 990893079467360312) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 15944059559941) (lf 3490079) (lf 7231970443788607258660) (lf 15944059559941)) (node (lf 101166412513444) (lf 1080983768276009050) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928820162635) (lf 9150548936441364922432) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121032807) (lf 630578721601978376) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013707411) (lf 3408207) (lf 114361155321906) (lf 12013707411)) (node (lf 16443220147) (lf 864776894657429532) (lf 16443220147) (lf 16443220147)) (node (lf 131955422773392) (lf 1135039055815114848) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507124990160) (lf 7305757404690416893960) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14698373275) (lf 3359103) (lf 936846586007912498) (lf 14698373275)) (node (lf 1531963) (lf 7822239234749645635624) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 1004411578487455764) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 8707628891700623392780) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221601413) (lf 8658067569) (lf 9002920916466635718676) (lf 13221601413)) (node (lf 1351717) (lf 927841589735833654) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 95663954690094) (lf 6912925767) (lf 6912925767)) (node (lf 942181) (lf 107759119622212) (lf 942181) (lf 942181))) (node (node (lf 85771571798148) (lf 3326251) (lf 6789167522324991524902) (lf 85771571798148)) (node (lf 1053944579064422562) (lf 7600815242275805528080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551661581) (lf 116554675683404) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3244381) (lf 111063291478076) (lf 14295408787)) (node (lf 1098981675520901268) (lf 8855274910680699322396) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8929206032956583854226) (lf 12818907144) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 7453376393276635529224) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914386186381) (lf 783715955024183312) (lf 7748524324844804292664) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 963862685006004264) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278219) (lf 990882084351082532) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7674674273965792755724) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 7231871364596804927524) (lf 13355901063)) (node (lf 56628003266567) (lf 954868685058244672) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047094343) (lf 954863183003811894) (lf 7047094343) (lf 7047094343)) (node (lf 1990851) (lf 111057654505546) (lf 1990851) (lf 1990851))) (node (node (lf 13892706439) (lf 3506487) (lf 8707691956389057855526) (lf 13892706439)) (node (lf 1433647) (lf 837748701971038224) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1135039055815114828) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 93467615510536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1499287) (lf 3211625) (lf 114362765934666) (lf 1499287)) (node (lf 135802102669479) (lf 1134992876326453276) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433477) (lf 105012488110088) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 6124985642184786214924) (lf 16443662549) (lf 16443662549))) (node (node (lf 8117414155484147122316) (lf 819744752848519196) (lf 8707746011679214305340) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 9298140890235679752232) (lf 106115557187741) (lf 106115557187741)) (node (lf 8191345281055680184474) (lf 12617244732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 8707854071681992327180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138821) (lf 9335178535360133824700) (lf 103364025614356) (lf 1138821)) (node (lf 1237135) (lf 100066497314860) (lf 936857581124190278) (lf 1237135)) (node (lf 11806492703664705601592) (lf 954868679756480556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68725987057693) (lf 1826920) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10403029131) (lf 3457297) (lf 134151425392676) (lf 10403029131)) (node (lf 31338833158153) (lf 981901277938794580) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291179273090748661770) (lf 1116994970223116346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 134148204068959) (lf 1892455) (lf 1892455))) (node (node (lf 936836693155233932) (lf 3227973) (lf 134151828045866) (lf 936836693155233932)) (node (lf 16308953267) (lf 1134986279256850448) (lf 16308953267) (lf 16308953267)) (node (lf 5436448785) (lf 9298276022413756923988) (lf 5436448785) (lf 5436448785)) (node (lf 16040714415) (lf 7231925392399170682888) (lf 16040714415) (lf 16040714415))) (node (node (lf 6107144219) (lf 3375481) (lf 8707746006181656166450) (lf 6107144219)) (node (lf 12416639145) (lf 954855485616783400) (lf 12416639145) (lf 12416639145)) (node (lf 1098995421161226388) (lf 1004418175020449804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 7231871351402665394188) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 2105535) (lf 846758100785922068) (lf 1409392645)) (node (lf 1319057) (lf 864786796906020910) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 1117010363385823276) (lf 1728707) (lf 1728707)) (node (lf 138553297944732) (lf 1004418178241675324) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 24740957888517) (lf 3260709) (lf 882795693897973796) (lf 24740957888517)) (node (lf 101166412497032) (lf 136352529055840) (lf 101166412497032) (lf 101166412497032)) (node (lf 42336231399437) (lf 1135012667535917120) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161833) (lf 6272559592575707807752) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013756563) (lf 3162451) (lf 129754318340146) (lf 12013756563)) (node (lf 12685090981) (lf 85768349777948) (lf 12685090981) (lf 12685090981)) (node (lf 102158438020456222141603906) (lf 860264503768612872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986913395) (lf 8117414143935113560072) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143888187405) (lf 3506559) (lf 990889781536456754) (lf 18143888187405)) (node (lf 94902964506261946789871642) (lf 7084387486198430908456) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510272597) (lf 990896931314827284) (lf 6510272597) (lf 6510272597)) (node (lf 140754200477940) (lf 107761535320076) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 1105927) (lf 8658034785) (lf 8117513229723985657876) (lf 1105927)) (node (lf 10773348923201055662114) (lf 1135007172595253302) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127008023109831) (lf 8855392014166615818286) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 1004417079401119814) (lf 1892581) (lf 1892581))) (node (node (lf 3154255887) (lf 3359023) (lf 101166210285606) (lf 3154255887)) (node (lf 33538124898341) (lf 9150341744470226436112) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139655) (lf 981902372551442508) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 6567779555349635563528) (lf 1941613) (lf 1941613))) (node (node (lf 14295474325) (lf 3318163) (lf 12617318460) (lf 14295474325)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 882780300131205128) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867123) (lf 8707773004689676255240) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 121506840682645) (lf 89619861962768) (lf 8117477220718175928376) (lf 121506840682645)) (node (lf 35738222026797) (lf 1116985074618302504) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357961242) (lf 12819152934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 7453367388276404027404) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2751602697) (lf 3285391) (lf 6567806592340562624548) (lf 2751602697)) (node (lf 127005338443943) (lf 105564055797824) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047012361) (lf 1116992771199860790) (lf 7047012361) (lf 7047012361)) (node (lf 7315726437) (lf 945870277333106768) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3359035) (lf 882796793409601574) (lf 44531361882121)) (node (lf 11142328850567594852366) (lf 9298023783451228373008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092566125297806) (lf 9150539936938691559502) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554573168874) (lf 7305676339897124077576) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12282159239) (lf 3260781) (lf 115462680232016) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 8043744272225569259548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 1098953083654234120) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 7453151215494289850380) (lf 16712114405) (lf 16712114405))) (node (node (lf 778273) (lf 927831143905607708) (lf 7674737355146901635140) (lf 778273)) (node (lf 139100906021021) (lf 9150666016837537234984) (lf 139100906021021) (lf 139100906021021)) (node (lf 1810525) (lf 13289119814) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 90169885884436) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1138823) (lf 1056863) (lf 120956211920916) (lf 1138823)) (node (lf 1826959) (lf 113260637044780) (lf 1098987168515031110) (lf 1826959)) (node (lf 869299194305118368) (lf 1135012667535654956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68725718491165) (lf 16376127604) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 13624270987) (lf 3277077) (lf 7748434241857140441124) (lf 13624270987)) (node (lf 10920724715757726105608) (lf 116561319559252) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 120410416439435) (lf 954868679756578880) (lf 120410416439435) (lf 120410416439435)) (node (lf 6912794663) (lf 6272523563778688778248) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 3162439) (lf 8707746001783609655338) (lf 1543675923)) (node (lf 133603213598867) (lf 7084306414808068325404) (lf 133603213598867) (lf 133603213598867)) (node (lf 7584096337) (lf 1117010363385905238) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991999184976) (lf 801715507442368520) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537361555) (lf 3539321) (lf 9002902918560800620594) (lf 10537361555)) (node (lf 1581241) (lf 1080956277062205480) (lf 1581241) (lf 1581241)) (node (lf 5839151175) (lf 122604942589964) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 9002758782482003574796) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630683653) (lf 2056383) (lf 882786897804951572) (lf 4630683653)) (node (lf 303139) (lf 981880387217866798) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 131948912312364) (lf 125908377182341) (lf 125908377182341)) (node (lf 794719) (lf 1004411581708681284) (lf 794719) (lf 794719))) (node (node (lf 81000834017453136196747268) (lf 3326247) (lf 936838889426518052) (lf 81000834017453136196747268)) (node (lf 32438613270539) (lf 702640711807500304) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132727140421) (lf 954876376337989708) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742795) (lf 6936642379230459625480) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 3293523) (lf 114361557975096) (lf 1220629)) (node (lf 16443187365) (lf 7822203199355556839452) (lf 16443187365) (lf 16443187365)) (node (lf 120410953392339) (lf 860268901815189512) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332435) (lf 7305793433487435923464) (lf 8255332435) (lf 8255332435))) (node (node (lf 51131384569877) (lf 10939293740) (lf 846777891995222072) (lf 51131384569877)) (node (lf 138001394393267) (lf 9297996775047603634216) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120967255) (lf 12819136548) (lf 8120967255) (lf 8120967255)) (node (lf 140754200477880) (lf 9396092940) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 79187223900077411688054791) (lf 8657838145) (lf 9003001981259928535060) (lf 79187223900077411688054791)) (node (lf 11342749829) (lf 954865386523361338) (lf 11342749829) (lf 11342749829)) (node (lf 1035941177349128326) (lf 7084387493895012302902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876131) (lf 108864469794886) (lf 1876131) (lf 1876131))) (node (node (lf 5301985295) (lf 3162419) (lf 115459861659686) (lf 5301985295)) (node (lf 59927477723179) (lf 79171280011280) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 119853210615884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 7453223270889304653832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537312389) (lf 3490145) (lf 114362363281476) (lf 10537312389)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045651) (lf 1004411577682149384) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 945830695518486536) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 103914386137229) (lf 981874338628845584) (lf 8707800052675719594040) (lf 103914386137229)) (node (lf 68723570860077) (lf 8855392010868080934952) (lf 68723570860077) (lf 68723570860077)) (node (lf 138003542139091) (lf 1004406082405629994) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 8707745985290935238668) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11342520455) (lf 3350935) (lf 765702103586127908) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 1135012670153392192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 860229) (lf 8855301948771138011194) (lf 860229) (lf 860229)) (node (lf 7852630117) (lf 1062963868517261392) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389081661512728584) (lf 3506491) (lf 1062940778773151782) (lf 10035389081661512728584)) (node (lf 855780147877691534) (lf 1080943082922934288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436465229) (lf 1080977167783559246) (lf 5436465229) (lf 5436465229)) (node (lf 7584211023) (lf 97865662087176) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416376969) (lf 3375473) (lf 134154378182736) (lf 12416376969)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 134705007206611) (lf 666609717040283660) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549845) (lf 6125057699778824273932) (lf 16980549845) (lf 16980549845))) (node (node (lf 188431) (lf 1134996726765027356) (lf 8117477227315245695044) (lf 188431)) (node (lf 16980091037) (lf 95663954444332) (lf 16980091037) (lf 16980091037)) (node (lf 53332555816989) (lf 13556768842) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 9002749779680795328532) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1335435) (lf 974959) (lf 7231925398996240449556) (lf 1335435)) (node (lf 4362346525) (lf 10939531308) (lf 1062960569982451786) (lf 4362346525)) (node (lf 1153027620231119008) (lf 131948912148524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 105181121531399715324264476) (lf 990896933328093234) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 7453250302387237781643) (lf 3473693) (lf 7453313358275015016484) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 1117010366271782998) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173196812426) (lf 1135012667535753280) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 7305541231908302716936) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570256915) (lf 3342667) (lf 1062942977796407338) (lf 5570256915)) (node (lf 12416606357) (lf 756690505747988508) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595473) (lf 1117012562409160794) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 7674674271766769500168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550627475) (lf 3391869) (lf 909824988243640370) (lf 12550627475)) (node (lf 2039993) (lf 9150368779262130241576) (lf 2039993) (lf 2039993)) (node (lf 135804116164807) (lf 9932890132) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 7231889365801174908940) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 1958111) (lf 9002902902068126203924) (lf 11074084997)) (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 1135043453861691436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827035) (lf 1004417079266902084) (lf 1827035) (lf 1827035))) (node (node (lf 702640716170477700) (lf 3162411) (lf 1098968476817358884) (lf 702640716170477700)) (node (lf 90068884532266470469812234) (lf 756683905188560912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132727140365) (lf 1117005965339246668) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040960235) (lf 7748299118475156291592) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046450943836164) (lf 3391835) (lf 129754720993336) (lf 10182981046450943836164)) (node (lf 16443220117) (lf 7084387479601361141788) (lf 16443220117) (lf 16443220117)) (node (lf 120410819158163) (lf 738665112055087112) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 8117450172732132589576) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736280076) (lf 138549404860483) (lf 8117450199120411656248) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 8855301938875533361192) (lf 138001260109995) (lf 138001260109995)) (node (lf 991317) (lf 909817291058266148) (lf 991317) (lf 991317)) (node (lf 8389615675) (lf 801717706465624076) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 17249018097) (lf 6272640672762163413028) (lf 13355786375)) (node (lf 30239724216359) (lf 1135009371618508858) (lf 30239724216359) (lf 30239724216359)) (node (lf 581701) (lf 9150449851752004452406) (lf 581701) (lf 581701)) (node (lf 1892515) (lf 936859779543466058) (lf 1892515) (lf 1892515))) (node (node (lf 13892722831) (lf 3326259) (lf 134151559610406) (lf 13892722831)) (node (lf 59926403915789) (lf 7084369458605781860368) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 131948912312396) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 9002749773083725561864) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838659591) (lf 3228003) (lf 134153572876356) (lf 5838659591)) (node (lf 93696104730989123407855638) (lf 981870486714155036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 1004418174752014344) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 9003001974662858768392) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6936696433977169445004) (lf 1134996725959720976) (lf 8707854095871248138296) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 9150548923247225389096) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407855819) (lf 1004418177033715754) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 8707773006888699510796) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11342585993) (lf 3178765) (lf 107763145932836) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 10939531340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 663561) (lf 102261024456762) (lf 663561) (lf 663561)) (node (lf 7852564517) (lf 115455701016658) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059465) (lf 3375425) (lf 103365502009386) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 954842292282884112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223439) (lf 9150548947436481200212) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 108860778528776) (lf 16175194347) (lf 16175194347))) (node (node (lf 828750302433935496) (lf 3506545) (lf 134154512400466) (lf 828750302433935496)) (node (lf 66524816023593) (lf 1134992876326617116) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704470319253) (lf 1004406080392364044) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147495) (lf 7231862344203410636812) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319063) (lf 864783498371137576) (lf 8117513256112264724548) (lf 1319063)) (node (lf 516151) (lf 1116992771199516716) (lf 516151) (lf 516151)) (node (lf 68725718605901) (lf 13959422032) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527069) (lf 8707610881700160389140) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 155659) (lf 9445872513900345131196) (lf 765693307493105684) (lf 155659)) (node (lf 1269903) (lf 1116985077504344104) (lf 1062957271447568452) (lf 1269903)) (node (lf 1564847) (lf 1116994970222805036) (lf 1564847) (lf 1564847)) (node (lf 53332555767837) (lf 14764728412) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 2885902347) (lf 3375377) (lf 120957285662756) (lf 2885902347)) (node (lf 31338833174537) (lf 1080977171206242382) (lf 31338833174537) (lf 31338833174537)) (node (lf 50032947060747) (lf 9150548933142830039098) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443547845) (lf 1062970465587028060) (lf 16443547845) (lf 16443547845))) (node (node (lf 720655664502898824) (lf 3522881) (lf 120957688315946) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 981863890047156240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843434513) (lf 1117009263874277460) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 129751499767816) (lf 16040943791) (lf 16040943791))) (node (node (lf 101165808386184) (lf 3309941) (lf 16375513192) (lf 101165808386184)) (node (lf 1515703) (lf 837761893560320040) (lf 1515703) (lf 1515703)) (node (lf 1098999269653364932) (lf 1004413776973873164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 2105591) (lf 828743702276407316) (lf 872488965)) (node (lf 1319069) (lf 138549404860460) (lf 9003002015344788996178) (lf 1319069)) (node (lf 1614019) (lf 116554675683372) (lf 1614019) (lf 1614019)) (node (lf 138553297944788) (lf 882808887433527356) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 24740957921293) (lf 3178789) (lf 846766896878944292) (lf 24740957921293)) (node (lf 92919873962120) (lf 1135026963804553306) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388921869) (lf 981890278326222912) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 8707493781512778776584) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3457359) (lf 115460666966066) (lf 14161191059)) (node (lf 12013838485) (lf 85767007600668) (lf 12013838485) (lf 12013838485)) (node (lf 131955422773392) (lf 1135043453861691488) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731837136) (lf 7453331357280361742344) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 8043618171440365453450) (lf 3383707) (lf 9002947954557074407474) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 819747497601056808) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553951382) (lf 909808494965243924) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 9002776796880513089548) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074183301) (lf 8658067553) (lf 8117504222524730900500) (lf 11074183301)) (node (lf 24741763391493) (lf 981884785264377910) (lf 24741763391493) (lf 24741763391493)) (node (lf 5839052807) (lf 1116988373153185838) (lf 5839052807) (lf 5839052807)) (node (lf 942183) (lf 1062957271447494724) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3375405) (lf 6936741474914936373286) (lf 1171471)) (node (lf 1053937981793255562) (lf 7822176171160722800656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468941) (lf 1080980466318344268) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 3277149) (lf 114361826410556) (lf 10537312403)) (node (lf 1098979476094877844) (lf 9150422815860589019164) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8929206034056095482002) (lf 9127583752) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 7674737322161552801800) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506572230797) (lf 819744752043212816) (lf 891813888269008952) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 981877083783921704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626206978123) (lf 105014367158308) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 7748461250260765179916) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 747687705076613156) (lf 13356032135)) (node (lf 56628540137479) (lf 963875884313002048) (lf 56628540137479) (lf 56628540137479)) (node (lf 5436399625) (lf 9150539923744552026166) (lf 5436399625) (lf 5436399625)) (node (lf 1990819) (lf 1062960569982378058) (lf 1990819) (lf 1990819))) (node (node (lf 13892968591) (lf 3211577) (lf 7231970444888118886438) (lf 13892968591)) (node (lf 25841409253391) (lf 9297996761853464100880) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 1135043453861691468) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416036) (lf 6567806576947399835656) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1761431) (lf 3260777) (lf 120959835799626) (lf 1761431)) (node (lf 100617327796375) (lf 8855364982673246896156) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 74773770788872) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028069) (lf 81373255860236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117414157133615890572) (lf 837759151358033948) (lf 891816087292264508) (lf 8117414157133615890572)) (node (lf 139101174472891) (lf 1080956277062631464) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 13154902084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1062926485121990668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204357) (lf 9445872510601273245884) (lf 107762072190996) (lf 1204357)) (node (lf 1564823) (lf 102265520603180) (lf 945864780378947654) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 105559559241772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556749) (lf 15839256684) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 11476770955) (lf 3490065) (lf 7305712384087305895972) (lf 11476770955)) (node (lf 57728185999397) (lf 116554675683363) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233316286277107722) (lf 1135009369001033786) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047274567) (lf 1099008066416705644) (lf 7047274567) (lf 7047274567))) (node (node (lf 936836693155233928) (lf 3260741) (lf 6789203553321033809962) (lf 936836693155233928)) (node (lf 12550824083) (lf 756690502258327580) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 981902372954128470) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 7453286321284087955464) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3959644179) (lf 3408249) (lf 7748524321546269409330) (lf 3959644179)) (node (lf 136901614297257) (lf 963862685005742120) (lf 136901614297257) (lf 136901614297257)) (node (lf 9003002017000365523092) (lf 990868890211549196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 7748380185467472363532) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483134469) (lf 2056439) (lf 7453367392674450538516) (lf 2483134469)) (node (lf 1581217) (lf 95668450983982) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 119853210615852) (lf 1613893) (lf 1613893)) (node (lf 1135028616763703452) (lf 990895278490615868) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 42334217805837) (lf 3309861) (lf 8707745998485074772004) (lf 42334217805837)) (node (lf 1400875) (lf 138549404860512) (lf 1400875) (lf 1400875)) (node (lf 59929625469003) (lf 9150666030031676768320) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121032745) (lf 81372987424776) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161240211) (lf 3195219) (lf 103366441533496) (lf 14161240211)) (node (lf 12685090965) (lf 1116978477548273692) (lf 12685090965) (lf 12685090965)) (node (lf 102157552558725185994768402) (lf 630578720997998600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 846751503716155400) (lf 7852679251) (lf 7852679251))) (node (node (lf 51129505521685) (lf 89619861889040) (lf 9003001997752602951730) (lf 51129505521685)) (node (lf 94905178124558541550665754) (lf 7822257249148155150376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 712789) (lf 990873288258060308) (lf 712789) (lf 712789)) (node (lf 1153058410315284664) (lf 111060070252556) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2617319431) (lf 8658034753) (lf 945837292588253204) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 864793393975787578) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151111) (lf 9150539919346505515054) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349))) (node (node (lf 5301739535) (lf 3408175) (lf 103365233573926) (lf 5301739535)) (node (lf 24741897609229) (lf 864770297587662864) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806795) (lf 117654187327564) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930667) (lf 6789140484234552836104) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220741) (lf 3375457) (lf 129754989428796) (lf 1220741)) (node (lf 31339772796967) (lf 864776896805077020) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433491) (lf 1004410478170505224) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 9002920909869565952008) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914654638221) (lf 927831143100301328) (lf 909828286778523704) (lf 103914654638221)) (node (lf 35738222026781) (lf 1134999473396219944) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608357357895706) (lf 12819185706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 7674728317161321299980) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740061023700435124228) (lf 3293443) (lf 6789167521225479897124) (lf 9740061023700435124228)) (node (lf 100616656707719) (lf 105559559266368) (lf 100616656707719) (lf 100616656707719)) (node (lf 663621) (lf 864793388137316410) (lf 663621) (lf 663621)) (node (lf 7852597349) (lf 1004418179583852624) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035172900632860393480) (lf 3391803) (lf 8707745999584586399782) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 927820693310636048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125265038) (lf 963883576398102606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371817700) (lf 7453250292487068925960) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429642887) (lf 3309933) (lf 120960238452816) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 963856088607408156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045589) (lf 1098983321566609416) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114389) (lf 666609717644263436) (lf 16712114389) (lf 16712114389))) (node (node (lf 221207) (lf 981874339434151964) (lf 891820485338775620) (lf 221207)) (node (lf 12953559197) (lf 9298275998224501112872) (lf 12953559197) (lf 12953559197)) (node (lf 53332555817045) (lf 13288333382) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180221) (lf 6789140490831622602772) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204359) (lf 1007735) (lf 9932963860) (lf 1204359)) (node (lf 8191210140627507527822) (lf 116559171977260) (lf 8117504252211544850506) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 113254932774956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 105181121531399715726983244) (lf 16375513183) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 11476885643) (lf 3293461) (lf 801730900605157412) (lf 11476885643)) (node (lf 10920940896786378440712) (lf 117658683703382) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1053962173398212802) (lf 981890277923455040) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 3162443) (lf 8707755008982864412714) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 756690504405811228) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223377) (lf 1135024762163822678) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132323242088) (lf 8707664918298619166728) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537361547) (lf 3187075) (lf 7674755359649806499890) (lf 10537361547)) (node (lf 16711688377) (lf 1116985074618040360) (lf 16711688377) (lf 16711688377)) (node (lf 7986667591) (lf 1062972117002059788) (lf 7986667591) (lf 7986667591)) (node (lf 16577781943) (lf 93467883945996) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 2023663) (lf 8707745989688981749780) (lf 4630814725)) (node (lf 319523) (lf 95668451147822) (lf 319523) (lf 319523)) (node (lf 125358554259650) (lf 136347495694380) (lf 125358554259650) (lf 125358554259650)) (node (lf 778331) (lf 909834883244310596) (lf 778331) (lf 778331))) (node (node (lf 86321394720907) (lf 3424553) (lf 945846088681275428) (lf 86321394720907)) (node (lf 58827831877675) (lf 7822122127965194256400) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 981897974504865868) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 7231790284410349322248) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243008891726479364) (lf 3342675) (lf 115461069619256) (lf 1243008891726479364)) (node (lf 16443187349) (lf 783712103512260636) (lf 16443187349) (lf 16443187349)) (node (lf 133605092925651) (lf 666607518017028104) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 7453367386077380771848) (lf 7718199347) (lf 7718199347))) (node (node (lf 51131384569869) (lf 102265520676922) (lf 7305793459875714990136) (lf 51131384569869)) (node (lf 103916399583387) (lf 864783492532666408) (lf 103916399583387) (lf 103916399583387)) (node (lf 991319) (lf 860288694903832612) (lf 991319) (lf 991319)) (node (lf 140754200461496) (lf 129751768203276) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 9597689991) (lf 17249050873) (lf 1062930883168501780) (lf 9597689991)) (node (lf 15369314469) (lf 981886984287633466) (lf 15369314469) (lf 15369314469)) (node (lf 1035945575395639430) (lf 864791189114060854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 108858631249990) (lf 1925351) (lf 1925351))) (node (node (lf 9731956875) (lf 3227955) (lf 120957419880486) (lf 9731956875)) (node (lf 59926403964941) (lf 1080943082922672144) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 1080983764853276748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 8117306057544056471560) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295474325) (lf 3514795) (lf 120959433146436) (lf 14295474325)) (node (lf 65424633258023) (lf 927827290380402716) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995624981) (lf 909801897895477256) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 8707809033486695284744) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121506572181645) (lf 89619862126608) (lf 945857083797553208) (lf 121506572181645)) (node (lf 68723570860061) (lf 9150539916047970631720) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 891817740988891178) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019293) (lf 891789699013197836) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 9731907717) (lf 3408135) (lf 97867541135396) (lf 9731907717)) (node (lf 8486322024707362447522) (lf 113260637044812) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565257) (lf 9150449853951027707962) (lf 565257) (lf 565257)) (node (lf 7315693637) (lf 1062972121565462608) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389081661512712200) (lf 3178813) (lf 1098969576328986662) (lf 10035389081661512712200)) (node (lf 1071961176664260774) (lf 1116971880478769168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 1117005965339394126) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 101164197019656) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805747849) (lf 3408241) (lf 120960372670546) (lf 10805747849)) (node (lf 35737953558569) (lf 9298140883638609985564) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330785941) (lf 765688908842614796) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 6272631652368769122316) (lf 16443547861) (lf 16443547861))) (node (node (lf 778263) (lf 92369915838504) (lf 8707773037675025088580) (lf 778263)) (node (lf 1135012671898730652) (lf 864791188308672556) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398294605) (lf 14966931530) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224653533) (lf 91269397528596) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597579) (lf 974943) (lf 7305712375291212873748) (lf 1597579)) (node (lf 6509830173) (lf 13087014956) (lf 945870277937086544) (lf 6509830173)) (node (lf 565315) (lf 136347495530540) (lf 565315) (lf 565315)) (node (lf 139103053766869) (lf 990889780932476978) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1155085) (lf 3490077) (lf 8117396144929766834212) (lf 1155085)) (node (lf 101716168335497) (lf 1117010368419266646) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 954868680561950784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570453523) (lf 3375437) (lf 101167015591986) (lf 5570453523)) (node (lf 16443187379) (lf 8855193845887406506012) (lf 16443187379) (lf 16443187379)) (node (lf 16107839694) (lf 1135026961187078234) (lf 16107839694) (lf 16107839694)) (node (lf 141303419347153) (lf 828737105206640648) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698111123) (lf 3416479) (lf 9002920932959310135346) (lf 14698111123)) (node (lf 12953526441) (lf 6863008542915004121128) (lf 12953526441) (lf 12953526441)) (node (lf 118211661586583) (lf 860285395295158292) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 7453250294686092181516) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221568645) (lf 1958079) (lf 8117477200926966628372) (lf 13221568645)) (node (lf 1368227) (lf 837769597188259894) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 7822257252446690033710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827031) (lf 945863680263340100) (lf 1827031) (lf 1827031))) (node (node (lf 79174300680324) (lf 3244331) (lf 9003074047650059616292) (lf 79174300680324)) (node (lf 90068884532267569981440010) (lf 6715371526736136437776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162573) (lf 1135020364117164108) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 8117233999950018412552) (lf 16846266603) (lf 16846266603))) (node (node (lf 1243039678521843716) (lf 3490139) (lf 134152767569976) (lf 1243039678521843716)) (node (lf 16443023509) (lf 837755297698627612) (lf 16443023509) (lf 16443023509)) (node (lf 8929206034056162730178) (lf 1004392885984198664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 882780300735184904) (lf 16443662515) (lf 16443662515))) (node (node (lf 86322065875085) (lf 734172510832263184) (lf 882806689014251576) (lf 86322065875085)) (node (lf 138001260109979) (lf 9150449844055423057960) (lf 138001260109979) (lf 138001260109979)) (node (lf 991329) (lf 936838888822538276) (lf 991329) (lf 991329)) (node (lf 8255135803) (lf 7231952416195958210572) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208351879) (lf 17249018049) (lf 91270471270436) (lf 11208351879)) (node (lf 56628003282983) (lf 105564055633984) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047012421) (lf 954863182198439990) (lf 7047012421) (lf 7047012421)) (node (lf 1990891) (lf 1004417079669555274) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 3359031) (lf 8707664934791293583398) (lf 11745222795)) (node (lf 59927477723149) (lf 819734303461523472) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967751) (lf 136347495694412) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016382146554406048989228) (lf 91268592222216) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838921751) (lf 3260771) (lf 114362497499206) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 85768350040092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820741) (lf 990896930509520904) (lf 6241820741) (lf 6241820741)) (node (lf 16712114419) (lf 1062924286098735112) (lf 16712114419) (lf 16712114419))) (node (node (lf 8117288054694580748428) (lf 756694358065217564) (lf 1062950674377801784) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 9298122875837170237480) (lf 68723570745373) (lf 68723570745373)) (node (lf 120410684874907) (lf 12819251250) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 936825695286984716) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 756683911430455428) (lf 3244301) (lf 108862657576996) (lf 756683911430455428)) (node (lf 1384489) (lf 131952334995532) (lf 1384489) (lf 1384489)) (node (lf 7047094281) (lf 1116994970222952506) (lf 7047094281) (lf 7047094281)) (node (lf 6778560549) (lf 1062972121699680338) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417976457) (lf 3408193) (lf 107763548586026) (lf 88520417976457)) (node (lf 1466419) (lf 8855391997673941401616) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 981901273442500692) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 111059801817096) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970997764232) (lf 3539313) (lf 14764802140) (lf 87970997764232)) (node (lf 1405189058262908968) (lf 9150666010240467468316) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 134705007206597) (lf 882782499154460684) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319055) (lf 954855490918711336) (lf 9002956971651933814852) (lf 1319055)) (node (lf 516143) (lf 864793387331960876) (lf 516143) (lf 516143)) (node (lf 51133398229021) (lf 14094426194) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664527037) (lf 93468420816916) (lf 139104664527037) (lf 139104664527037)))))))
set_option maxRecDepth 524288 in
private def p30677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dae115841aa6d308bc20d5367a60a261a9b2c683087d4d8e37186e50cd149ee0d1927aa6c3019c34f8458a6bf090c3e387c1062d4d7607180df00454d6e202878f02ca0dba9acd015229606c47d953578a9e15a42b29030a6ab1f143118808a6a7101c06d927ca6a315748fe534f8346035c10b48a1921222829a6c22d02f94d2e3e383c2887b00fc21e53498dfe1bf43345347880a05941b54991932626429a2d345268e06d40db8e90a68f3afc0d88ea2a68b3ad474c81b31e594bfe34592fea6874154902855b244d4cae9958b53168e0f3459753418c7e3f8499887950b5145f68ae901b0ab645f299fd33f16f6180c5b1533f8c0e184466f533d88561b2c334532ba656304c1e78c06878b100c1e2533b83f608140be48c591f62312996d32d2673089c10281e0a66f049c2a25335a65e4cc2999c31700460b040d083c6a663016c13d532f8d3a1a64420430584760c12996c22702f94cae1e983d918ed4ca616f8f788a8710b40938542a64f1f1c1e252c590b24b1220cc85b08314c962168542a47f20ec41c923ea647100411783f108311cce06682ee8d271a4c39983570c9609a443a8962878f100c1e3532188061f1c1e3531f8d96026c16442fb880e0bea98ec4010456105298dcf971f560b547db531985ee3f9638587070cd13f6e11c808305793f467ed93191fa212ac7f253199fb64c642548fd4a63312bc7edcfdd1fb613047e65317905e20943da4ce599ae33942f98cdca62b059c2d3525f88461aec92f930ea40712c42569202a62700c4986531183f608140bf530f8472022415e530d8cee10ca488c94d12214c2e0fd820503094c2608d80330aba4a24983d28302754c164a68896a607107c26181b3251a4b0c980c913113323ec44c52ff809603127f0c69f1fc14bf637b83ff019a0bb24bbc99d133e25da97dc0db02194be61f992f790b6106a97ac6f70dae1c62979c849081d4bc631a88510a36190a977c23108354af633a802b25794bb633a87db0dc14bae33c86b70472020c94b82bb25d349a445352e78e6215a408c813b060a4b960c38892a5c715a409d48d581120aea0c3c99711a9044608886d70db23382088cc1b0daa30e2085c11103fe042a0c1c18303fa061a970c1530b214b7e098854686bb0ff41ae52cb87f24b2a96ec04301894b6e0488498a5b318fc3788023032a085a96bc8fd119b269c466526392a2226e4cf889aa49b08bc90cc167030947ee42886350dea135c38d91f3a4c6248a12cc7c30f8219a2062c23d04b10306060800d018909e611f82789fc308fc9264fd9a2e612ac8b24fcf9fb247ec7e791f29fb33f6425684ab1fc13f6690c84c51fb11076200841c9f9f12cc2558fcea5ab1bdc38d44ed8c82039c27652d381221272968c7c90a76179a967c635044a4b2c32192cd920a25564ab8954a597089420952c98082048401152c78f7e064c1d752c58dfa210221dc0490875079e06d8231020d07960f281fb03cd4a8e32592a30dc14b0e2b88119027909463398250a58308b40c2487b9152266443d52bf820201fa95ec23525770b6c12952b9820202f295bc1a90c5d4ad62e187d50c5d1ede3e388408f671edc41387b2a567076c06152b190b22012957c23504a14ab64b588aaa5570a4412752a98fb2131c37040ed804e12fc07680b2a54f200c37652a58ca6193422a52a392d2265c4ad52a18fb215bc3ac5297846a00bc94b529f846a0b34129529d817606fc0e5821692d7262c4b5529b839e03fc05d52998fb61d62436c86d130a1d6294bc2dd04a5245e3cc817106dd242e48b899712154a563888522a527245c4cb88a6a523007c006843aa51f05dc0b98216a51b19ec01a8571086519963328651087d4a2e2ae811b02794a2633e8252a50f1e640b885a6a50b04f4941c8ad112b25cc44a5281816a245c4cb887ca4ff011421d47278e021c9a93ec70305f549ee3e285e6a4ef023c05d472b885649da392c72510521caa93cc6b5095e1b8293bc6cb0136126a93ac7cf078504860918121042d49ce2d0879aa4e323544cb8980a4df109c341843a89db1c34276526d884e136421d864f093549ae20382f8901f190438684f0901b2034412880ea4b705941c3817c916b1904276487590ea22d245ed25b1179498e4d38974922b265c48b486790ce2452002c0050006498a490c97b124149662139258a4d3265c45e5267895e455a932c167042d23ae43a88ea92cb1adc35a9112926721b4499486990d22592931c3a70e620c1a46cc86d11b14986213868b0875497e246887111854976370891724b7265c4b452598d0e161421f42f5880e0bd248dc427087521c6438891a91af235c45fc98b117d495e4a9888d92f62232378c16b02de008a376c6f10c9e1bb292ac16d02d2008a929c16302c2008a20dc401083549463e2819b0bcd493e06680f4a49b019c13d441191da269c4cd407987f21042039c07300f2008a925c0a701dd49267cb82dd2215491e7bc908b05ae41aa922c2dd1f71490e0cb819b0939490692091d1098a46e2920c4b3095a470291fc1c3039a085a127c235049d48f6416882503320f1291cd2392477142c28a84ff197148e657d8cdd0a2e2bd257dc5090a1a13d457d523780be018c10b5235808a10fa919c54d0abe4132918c2df05aa3e5a917c2d505b641aa916c225081d) (ReplayFast.packedGroup 6 0x4fb628d93a8a7d705941b753a58dea4e929f4c0cf09ae11b438d53e7819a4f8a9f2c04101794f8e03c93b501e50c563e5819d062a0f224d1c6f7277625fc38c48a19142268a7d0c2dd1f414f860c987bf07614f7e14180eea7bb07fc106817ea7b705941b853d980b609e29ebc8470c121b6c9a7d34f0c854f563418436a7a7066c2f453d180da03d29e7c69f08ad4f361038108a797063430087bb0b9d4f263ff8590a78f4ab43705263843e498a9e2c227029a077a9e1c2cf07614e563de92890dee0ac44ba88cd11da4e5417653c192fa1c6a9dfc1a50fa217a29dec3b1055e49aa9ddc21d2773214c03c53b781ba04329dac88f12094ece31f853524a14ec606d926aa75f215403c53ad8366405a931d2f124c606f29d5c0db271d4ea642a8079259b4b3432153a782ca06029d2c0cf09a94e8e4bc871aa74300e49cfc09101854e7625b8faca73706f49318642a7331f142f45397902201e24bfc90712fd4e560f883b0a7274ca403f53918c8625544be538f8e0649aa9c6c70d24d54d5e37d82eea2fb4d5c8be489d911a22729c5c933121d4e264b1886aa70f1eec2e6497792ee1f9a9bcc20d03094d3e3f3897312a14d06978925701e94cd61459088918b2314451533384561072994c05700b2085a43cc86f10f14c66117841ca62707e44af530d81e61c64448897ea6131c042775303819e03d297ac7010e514bce4bc8718a5d71c0c17b52e7855e0ec2971c7e50cea1f9a967c24326654a76020929c85f308fc17c52c5847e4de2349c2370d254b0e2039318a55308fc99a52a184764b9a94fc23f26814a6e01492e2a513211497a525f8cea4a82927c67d2531492e33a92a8a45b0fe496751fb8a0647ea901c21b249526b631e934e935712cc90149a9898a4c4a4d3c7c325892696044925e933f0b6c994473387fe1cca4cec3f925e5266611a9308932f107c986499385ba4baa4c5c0352605235635d88d4930b00cc944497b8cfa4a7a128c23504a1255e01c929a929b00d4961424b846a092a209c3f908250bb61ff82ec857b08e415e42bf84720afa15dc239057512462118490927f088492746438c6a190a1afc3fd06bd09a611b826885df0ffc17742eb87fe0baa246c42309190d861fe836086b70ff41ad424d846a0932129c23504a50c1e11d830692130fe4916440f87f2103a206c3f90819102e1fc840a8867107c2194531884a14c2225c421089514b6212852c8a5f109429745cf8c6e173a26ac63b09a9172e31b85ca920f24244834891921222420fcc95703f1227e4ab889e9253255c49448fb92ae24fa447c957111d002647d8008916323ec458488591f6221246ec8fb11b921be4a6886e929325344a44883929a220a49ac94d126921ce4bd887292f325ec4bc492792f6249a468c97b11a1232e4bd88ca917325ec45c4939932624e24b9c99f133924f64cf893c91df267c47748c9933e23224aec9a712b921de4d388769247269c49148ed934e23b246fc9a711bd258e4b98984928f25cc4a348f992e623e2474c97311d125164c5894490ff262c43f493b933224ea473c99911cd22964cb88a490cb265c432492d932e24b2411c9ab104525864d4882292bf26b4411495d934a208a325c95f0c95256e4ae864a914b256c32548a392c6192a43cc9610c9507e645281f890ef228c0fc405590ee0152439c87900a90026439800890df21bc004486b90d60022432c86500114aee11a867525754e160248581087d0eb61fd83ac875f0fec1d743b187f60ec22e8c6370ba1173631b85cc8b3718e42cd44d78c76135a245c4230915123e211848e8913108c2444533884a14ca919c56724654d962139364a4f718f493d534b88064d2a21ec427087910662008418a66308fc9985235884e48d298ac63f26294cf6120933ca64f100c9935337885a4cda9c1c39526454bc611192f0a5972154965530f8d764c3a97dc23125f54b6e21592daa5bf1d2496f52d388564b4a946c41f25194a5e33c9296a703017495252c787f64b1a332c0450cc910ee213843aa4ff109c93f52d18c7a4b4293ec40724f949d62019274a4a3188c92842f7880e0bda17ec40705f913c632084f08587090416142c784820b1a162c2410589178e31e85e28873109c21c443f884e10fa21bc427086d127e215849e893310ac24c44978856125a275c64109d513a632084e889df1904277436d880a0db21b8c40506e10dce20283728a7f10b429f43c988060f221e1c40307850f0620183c084f708fc13d4277847e09da13ec23f04f90b2612082c88a8f10b42a34541885a150213ac23f04e9115e21484568b5718fc2d545a98c7e16a22d3c63f0b4d0dae202836a86df10141b7431784860c5a165c24105951166214845888ab10a422a445188521142229c42908a5126e215849a893b10ac24e4545885a15122d1c63f0b45169631f85a4882f100420b4415880210522f5c63d0bd5179e31e85e68bcb18f42f245e98c7a17a2921c42b24854d862149360a6b70e449ad537f8d0a4b7298fc241263d4be611592f8a50f18fc9434917880a245a92cc04924b14df63818728a6f7043c02f827885f309d413d869905f1225e4a68897027522de4c988b6a6f3059c9a0817e91c3264c470537780be085a9bad27106094dce3818722a6e308b4087536f833207729b6c911130d)) (q (ReplayFast.packedGroup 6 0x1cae26c872aaa8301242c08438aa7f012421c553d8ba64b4aa9dc05d08ad54e604486bb091d54de3438436aa6b1a1ca8255338f3e15a43ab552d8d0e54b25ffc3d717fd54c6019813aaa5f1cf43bc552d8afe48d2a95c403080a54a60988749062d549e3d18756aa4b000400182bd11ae0c1aa91c403080e5452a90c04b0d1610faa0dc403080e506aa8fd3670275547609d93670ead546e4b880b4aa33020c05a5517874e1adc7ed487f90fe22aaa8ac08f0585544e09d928304a15446019950f82764a0c957550d905a20ec3da550b8e6e047c29847b1905a20ec3d8550984a61d5ca83c9631159541601f891aaa071a1c21e55018e621d5aa7fc73d266d53f61078201030153ee416883b0f5953e61ce94f782a60602a7ac405080e53ce02d8274a613147498454f187f61ef44ae54ef90a64f8e11093e2a9db090411f82f6a7e721849f954eb90ba1c8aa1bc747286d53a63de87e6a9cf1a1c93f543b81aa50eaa72c16702fd538e98a94e1904e20dc3914415845e105243dc87b255d537e0d287d10bcd537642b87690f61536e06b80d90045535e0cb819529ab01dc0388022a76b4ed420954c383161ef41d754bf908e17cc32152178be2121427b9216a8bb088c282945c86bf1e1c0af835ea83b0f7c158941c83cf08c420080db03ce52fc93582f51052106c20e83ef0726530aa5fc395297d534e1469088a97f079c120808f29a608c406d94d7083a209c20a83e30592195c33094db07de20aca6a8401259252fc13d54db8072016c92a9330a97f0594a5f54d99dee44ec1489078a4ab4954011830b06dd535e17d882908360f8c38354d58016030a964c08f04824b22598c08f0185044659881111869534e1188393082a079c04783ef00fa030ca68c0430559079e06d93f103cd34967da82dd211130ce7d482dd20f12cc60888d250db63372595cb2b186617d45984b2b8be6183459554cf8b7e16cc68885f31a3153263dd934ea43706540ee51f59fa226ac8fa84c5243504ae097812b042d2dde304860b0be22dda97dc5350b451c2e0ab81dc83cf079c11880db0e164bec98f83e3072a105297dc39525f54b3e09692cea5f7532497d886101b620a417d88270462105428f84f11fc253369f5816506460602a65c6090c16180c5b554c984620e5420e470ba4d60bd4414870b083a0e4c1c19330a98f0b243619372a98b0fc497b54c387060be4a60c00b002a030aa5fc39502f952f60cc83e903b952ee42487bb0bfa504aa5cc4030332085aa5bc199078d52d64128728a96705340bf4cf999f2348a9d7c22511fa4ebaa58c70d01ce13baa57c2cf1b6952b683d8fab059e43f2a3fc15f28fd52ae1e694a985624f82a53c3b1294601e2a52c2b1079a1efc0c993af0762528e47788fea943023c465c6c3058d231e37b83cd05620b8c46388cb119a240c17681eb27714b5e96b82eca8970fb4a25549f844a4ebaa4ec2b1079a0b8c46388cb119a240c176881300f1526e28a8cf999c613dc67c549983324c9aa4bc0a71ef14bce30a86d5108a087c287942125e64d3aa4ac21b108a02a4a2b5257a842495c079545b90a2088ca2d4151828a05440115493807202eaa48c5350b4d520e3869482a91f0bd41068372a91b1b24164548ba9162dec30a8cdea91718343048b62924f249c4a9548982e216a29a7c847269d521e9ae82faa90b20bc2f353bd8de64ef2a41c0e705f552060cc81e0a8ff1e1c1ae530d908a086c36b80a7261951f60cf8216a8f7209441494798bd251de10388b4a5e7254c40c92f2a8eb010493b5473840e17a2a38c535250d4e36073938ca8df01149b25439880650e2a36c03b2652008aa35c207021d51a601f8438a8cf0f64a3054658d36115a9d4c22527513f667ec9154a23741cc16d911aa8c724f44a8546180f206f4a2fc89f1209517606780f2a8b71bd4067930ca8b345cc16d9082a8af1b54a1347438e861e6a977c86125dd4b6605c92d8a8ab06540cb8022a8a7067410b545182ce16a2a27c4690e354bde11892f6a89b24f4492544b83324c82a24c827105e202a4b8c88512e1511e7d98fad09523ebaa22c92309a9510e15890fca88312b48ad543f8f222102a1ec48528771bec26a54398f960f14a1bc743108150d61158861083550ce37d82eca86321a4454542fa85e130c2589152a85f455c2569166a85b1f3c1e3542b844e0612a14c5350bce20bc2d35427819a1bdc986542587ba212403c4785843650841eb8784a847033407954218c1a507e4238642a5ab254c4bc888d129e233406686f725aa1ccc14580f4a83b062c3de83b0a8371b0c16254198d0e10fa932c63f24c9505e4249412a82b2184394541380f21f9ca08c97311fd503e11080ab27c550360a481410045502e15883b0a77b031c0f893bca81314d498a5407814e500aa02c04508711c1e17a82fb0e0e0b22a01c0cd056203cc97e9401919a221a9ffc07d045a4fc49fec20d02f94fee3df84850b9d4fe692a8370a7ef035426b52638c1a498a9fac7d10bd54fce117839f873e1072931c21f0a36029c978926312a607c444680f2a5c717ac2f485350c611e163de818b07f61834423821f0c6a253c4a888ed113625cc1d883af037606f43f387e525c6020c35b8731023202a436f896924d2061c45282bb060a1e1437c895ca7e301f49f7c22d020d) (ReplayFast.packedGroup 6 0x12c76e823500923b1408d8d6d1ae23afc2a480ed004a0034212852b0d8212742e18d3b24d224b429995710a5e19243228f191d223ccc7fa904b1de6020c7ed82bb10ca034c0ae8f611d2622bc982813d035a06ac0fc88f50e6934ee75f803f00963b740248ec5023603b401288a71126152409e81b31eba34ec82d4f53807e0124762804b1dba3afc2a480ed004a3d4c7b190bf1eba41647b050bf810a046c0d984b10b8a04f44498915125a123c3248532a0b3046c69d93071d251cd639a8737075d3d4e01f804b1dba009416e8679217e4a5c25988a71156416448a896b01663d4a85fc2dd110622bc82dce931ec1416604286b52a89412e16e82cf1ec63bcc3618f849d230b647484881912a2202823d285252d41162298ed29d73115c75c503d85b2094a7fac6c31ee6537c1644f8587660b227b9c8031d453afe07684369d6706c49454ea98f8a178a751c6c30ddd3a7636186ea9a770b3c69d86c31de53a4e33982529d2306c494282529a931b0424d4d3b85b21bbc4018f328dbf1b2c24e46a791624a5a076c045007e012c0248025001a1a1c3418435088e154407640b38d6a12cc24680b31a761b7a059c085096602ca076d58701da153c76240ed8c9e19ac35380ed0a9e411424d846d207a136423f904a94f3189c0cd863090f3189c31886d1833617aa076c0ed0a9e416a317c2911a9103b6076854f1fe903b625986b5010a0a4416e824f114e22bc4558915110625ac246848f01da02cc05a86df0dc2132c2e185f901d606a438887d50a4618bc82346a78a9e3dca223c025001a416422384810d4d123604286b509191a9e327866b1d863aac7628e9105ba1cbc94b88a7115e22b4496888312c61d643ab924f0faa1f643d08eb51d7e3acc18c8eb12ae2170c24e862f1d7606a404284b30169111e327866b0c9a0094006800b02363aa43978f850d4e3b6c7498447125a260485f4447884a14c429985930b86115c24e8ed31daa1a3c04286b5096629e422388788d4f1cbc08d8425046a563c75386a70a6214cc2c985c308ae127474e8e9f0d1e1ad42e2864b1d46258c44a875925161f5495b46a7846a24dc499892d1162260412889850eb21d5c35386d10c95563e397958f126e24b4458898104a21abc3ab558fab1e1cbc08d85310b26115c2ca8f4aab1f1cbc94b88ad12c654ca7c2c66b0e5e3e144c395329f0b046c7c25551a53206c44c393052515543e35b82d71fb542fe39795329f0b4c1494d4f2191324a6a754c66b004a3c84754811b1f0a0a44a874f21823619ac0128f21217e3d8c148950f217d3c8608d864f0cd6009400684811dba0b7494b88a7115e22ac496930512d604f40d481b31eba3c8478c95710b8612743178f4f0faa1ad425986e09e43046c76e9297115e4c1409e81b11e660c64790828f1dba0b741568b8c891b12cc24650598cd61934012800b2aa2415c82c8ff31ede563c2c984570b2a40eaac7c72f252e229c456892d12c614c43ab924f023e1e8c81690250632409aaa8d55108ae164caca95932b1e48aaacad58f1fd1564e08d958f217a56469839296ab1f046c39785312b1b24dcac5c89902755546aa88fd72166484c90a958985ba2662aa8c11b0b2a11ac7af8f611db23a94397823505ba14c4aa88984ab0f15442a79058ab0b20bc41395838ee6201aac0c64f0c9a136422a80150935497604286b50966497424642b7823e0c1c15b8252aaff00cc1d38119057a230493488d9114e0c1c3228252aafb006c061557b8ba64cdaabcc307129a0f5c3ac42b7830e229a15ac2b7056a098aabbc3310301098e11b826104c621e2a30c21d28c155d621989131162094aab4c7ff2ad155c608f9570aae719fc01b8252aae31cdc299556f89561ad4370556d869e0dfaab5c007060d55a634086c10ddd559e4838994aacb061c47b5563909e104a604c3dd181155869728304aabf191c182555d8352030aaadc865112555662a8813aaa27544c70455578036003c05f5555802a02faaa9c00f003602f2aa7d54f04954a662ae872f2531553e1408de0aa4b1e843ab551388ea379aa18c2dd049d492e35b924aa55b4ab436f5295874e549272ac8c311065462721c11b0275231635d88c5261d028e05188649c63195c3774dcd801603126b2c6570dcd092e6e6824b1ac9386632686570dd5375e1bb8c669b771a043fe87789b4750c43584d659aca368c7214db1801602fa6d1d54f08ba39526b2d54f08ea11a47184d518d96026c165424b9b9a092c20384050c9a09f402d954f1aa211ac2408e549aa335442348d649b231aec2464d838cae126a125cdcd086e092c48d4d6f8232357c9b3929a9abf19bc6c14d49805609426a1c67d255d34d631d80d503f134b608c951284971524aa78403080a101c005800d001e0094024803f0096011413a827d04fe195c32c82cb062e34b41258e551bae368c6dd8e190ce60b3c08c9307049d092e1258db108da34d269dc4cb01d64a52125c403080a0c5c20382cb0a9211ac69d8d431aca352416786730232092c45788ad260a258c09e81b31abe15fc6b78d838e6254ca696cd911b0611b46965551926a22baaa7c405080e553634f806704f9552e341843aaa93054ca345547802a02f2aa2c8a7115e22ac48a888312d6123405985070dbd517ea2f81baaa87021445788830169))) (q (q (ReplayFast.packedGroup 6 0x133465d4f1980663c6296fc7310609333631f863d0c1617d46664b6d8c7e18f45ad8b6d0be22dba96bc92d0a614b1e0ea9474a56f1cf42a34ceb8cae0b1257fcceb1a0a141457f429d853a01fa955c4691a814a2e3008b6e9e1751bc7854df182321cc49ba8d5e9a8337c42408d409be33bcc6f85285853a00f40625281a60a498608d9558a49715743ab50bfa4d609f26aad507255d350631f86411aaa4d846a0505b853e4cc282cc65f0ca21bba825c08f058d225e44b8d809a7334e47064e218b8a3882690c5f11a411d463ec8750a08b147c71e4ff58a3e397a7edce0d08ea37aa7b9c91509193d4e19f8339100d394e33992aa93271b0c164495b8aee256a313c63d0afe189c4c94d85907a20ac3208d849b4b2d8c2fa8cde9a7312042348d391de636922e4c5c90b8e4c4a6b1ce0d0902358c77984691ca517ee31e85fb0c0e33527a7c28f04a13d1623a8e0c932754b4101820b0c7a49644c946279002189a78cc72f1d5e4a2a6c2c5211b0a147a78bd281091d3c2e419882b0c7a189c31481db100d3bce31f864110e521b6436890e9c6319347184eed8d0649fa773c68327093b7625684329db716d466c4ed785ae492a76ac63f0c7a190424c849700363b4e32f85469da3562c4894ecd80964982764c3f5100d3b0e40986429d7718fc31e89349d73130c2194eb382763abe9b387589d5b202c19888049d57055c0f04e9386de0dc418682710cd13a463ba883310560fd44044d6d81aa50ca669c63f0c7a33342f98cd299e335b428a8cf09b2b035437d92d69b0b1c8c6b8c21504061a0ca82927f020d33c6320863f19e213f46894d6d8c7e190467784ff1a2534ee9d189029a6750443f24a7b8016193448d4897912e36524adc63f0c7a256a4c9c1dd0c51256e0938540926b10b496f48c38c7a190445fc6c1092d225e31f864108f2117c6988d8510e7017422948718fa206941e347b790921eeca094783a85e511a3bec22f0742107239ac23f047a0a92224c067279d0aee1f5932684cb21743da41ad90b21eda0d5c1190e6204ec08ed2e5060d01560fd93cc804b04740d58ebf00aa012c01f80491d56046c3978549001a002c0128edb035a24d443885330a62170c2c9849d1daa12342ca84cb2089009601281ad930e012c01f80491d561cbc76c811f8cde54ca012c04b007e0124755811b0e5e15240129305126a3acc94585331da206a40d985c31dae200c316411d9d7e047408f81ad0a920094ac841ad835a009408e81ab0cfa3afc2a4811f1d22015439780ed007e0034132867d115e261c3ac87d50dde230c7c28f3084cb152444b41ad804a04740d58ebf023e0154076803f009200344cc82dd059e19f42a48e910e5e14ac2c58897115e236c4c387590faa06b4377830711860e9416441ad9e163c5c7b98ee6823f00fc0248eae823b01540d58ebf001a012401f811b023e3ac408e867d0e5e152401281ad04a5047616c82cf1d6a3e14756405583561cbc75f8549007e012c024802500aa046c755867d023a06b645689630eae1e7c760411d8cfa06b202acebf035604743978549007e012c0248025001601547558ebb046a19f40428265114e06b2132c6570d66109449688a510ca14c42c984491d7106b694b82531d860b3c3618eac80ab3afc0d586570e5e00fc025805504ca06b449689811abe3b62132cebf0a920094ac881ab133200fc1678f07007e1b0c77240558e6a0aec33e804b007e015413286b30e5e15242128937114614c4222800b0cae164c22b803f1e961b0c77682cf13311cd601285492b150aee32b872f0a920094ac681ad8a9200fc025800b035a14c2132c23504723b6c3618ec880ab047432f8657007e012c012800f001614ac33a955100aa099411a8ed51d923b3476884b307660c5c94381ad14f5099633a86b30e5e109413282bb11491be616e89848577009408e86570e5e152401f804b0016109449685310b26115c15d88650892564476942bb810a11147a24055804a19d4aa886b30e5e1524212823905ae0aec02a88a485770b5c11c88a7130a1be202ac083047249a47ed805505750476359872f0a9200fc0258049004a002c21286c10d9621cc17f811d1d563b6c764811b0cea0b5c11c80832aa21cd47ed82bb0df2015445246f9809600fc0248eab04cb1524012815d912604ea02ac425125a2194299853102ba034c1328449258e23bc02a411d90e60bfc0128049007e152436586c10d661cbc21282350cfa1e0c461811b023a229c4568d371a663b0c7569269114a258c16e924f13263f6c3ac87570df21ef4421877d12c223bc1d74873807e012445f8783023e046c75847838a9219f40058025007e1cbc36086cb118622b44b187570eb2210c11a86b3084a229c452892d0cae14cc29886370b261eec22b895b0f06165477647838f0608d4041899310ca0ffc37c815d01a6099422488731045256e7788f4b0106112443248c3a52e094c1678ef0917f002c0128049009600fc2a486cb0d82195c359872f084a3aac76d8ec91d9a046c33a82d70472020c39a82bb05ca06b4298893712662374004864b060a09941a6827d1d8d06b62c9859503591cd632b86b3084a230c45f893510de256c2988593089206b622b8ed2835700fc01280491d8a046c0258edd1d7e15240d595911ec506ae01f8f531e9e) (ReplayFast.packedGroup 6 0x18543008cd48cb7196c3305669907e20c441e88292cd11b16362849aaceb20fc41e9673811a022c10b4ac5959213f4562567180c21152b0ec08d2c3959be36382c6acdb182c5e14bdd97d216cc5ee55c1ab365702b35c097042d59a6997827cac8b494cb228022accf0c841e456658296030a0cbc22702960e6499681e100f601d40ca8197004608f41218340acc3592c03e822d07321bfc3819661055a0aac12a827d002a058c0be966501b24fc2b32c83f107a03ec10b9663837e030ab30c07d0732597e9b8820d258159763338544a8d707eca355323a6461632b2dc20707915966120824314d2572c527563b83fa58eab2bc01508a959560ac8372aca71b1c16256518e0658b2ad5c3e92b55593e18c8321055956ae18895aaa91f090411f8243291d2b4e28b8ad2ac9b042c93f8f34ac9701f40b2838d258159263fe86eeac8f591c61b85b91851591e2de9642ac8b050c0be42a3847e08f415156438b7e309a968c61f25a15596ab283e0ac834b74062803d021558e60cc9638ac7f0684163563d841a043ab1dc20d0219228630988a08cc31984387563990620fa4a5b963103b958de26f85a8ac6b1af4374563383320fa418483c486db08fc121836cac631b1c825562f906220a4b174ec9906220a4764562f900e58b635e86eaa8cf1c24a33401f86220f12009c013003e030ab15c199057558a619a8806ac4f0cbc403562582a6060ab11c5a70b4605bc22a5621885a10a42d15323848610b43a4866887270e4c9914a25944628943344a1f943a287c334561f870e4faab0ec1c70185586eb0b8c372c3316cc61656178b7e16dc61555b78d5256dab0ac241047e56a229bc5372629584e1ce87aeac23066c0ef55d38732574a559c21f1565583e0b38f4895a713f4569560d87da201ab05c093058d51366118c1b180a30bc9fdd3fb289a50f2b04c5eb040a16aab03c7bb031a22863f281bb914206eab02c00b002a08a4061560384b60a92b00c6810f5957fe82582c70126041aafec3dd16594dee9ec937aabf7188c9e955f995a62b4427b8ad4abef0ecc16255f5984613ec60d417182e20dcaaf9c3ef286957c61ca9318ab7356e438355ef80d20a9aaf6c5bf183557ae1028372abd316f45c652cd90aa4b34484487bab7e071c404406f90f601baaf3c347061e0fdaaf2c3bb042d578e0968216a48311a48e44fc3a4823f2c7df84ab1f8557862b295df8956265aaeec17106e1576e1cc82ac872f0e5cad9499d843a0f744ce52938a3e042a8f8c93d11fd3d2e8f88f4b08ba3d028f8c47708d647c2247d293091d560e41888292b054dae1f7936aabb3115407182f4abaf0ecc1a355d5845a04325d4cbbd06f22ea2ae9c25705595746031827aab8b0234ae255cf812202faae6c0392b7d572e0d283c8ab93019c13c436380c60d8aadcc0df2b71571e41488370f69551e0059546ab8b071405d55c3801656fa1b1c36304f557060ba85a8ab7f02340e280c2ab7b16fc60755bb876e0b22adcc08f05e956de3578b94ab6b083408355b384621072ad8c1db018156be41488370f5956b60a9834aab5706641e255a981b60bd2ad3cb8917320f445c355a5811e02faad1cc2118020f44605555baab604f2ad0c1fb040e041aacfc101007202faacecbc107aa2eb2acdc05d08a956660c38306ab2f1cc408c8306ab2b137c9c0559397820f7c58a53e982324b7a28cc51927d10ade39b82b6a08f00bc8235591805e5642462c4231189563e41894b4aa4b19bca9247518cea1d42aa8c6752aa153262f994c89a5b00cc6964d259a4a4612a2dc50728b553361c394cca92b144ca4a49a390a6268a9cac3d527294f9e11093e6a55353d495454118cfe5042983c5f5260d50c60179430ab1700cc9574edd80623b720d6c40303591be611a86f89d7300c475c556f8cee55ba69ac3ff1a69545e16a9516a87b0354a1e53fb83264fea931c3df24c54fb611193ec84df218420e416d82da09ba729c02b1ca517ee30885faa9870f5ca615425843a5092a10c21f284126a620f89a891ab08e446a4985846a2612484c855121153fe2be94fea6130374984538390b64e0a928c63d24a1561e1c983f6aaeb07ec103810c9e33157478c556d8ba61272aacc707058552263cc9488a9a70a04ab654b38f020d728f7c08f011649aa493c643124e135a8f6c01b001e040c0e880bc9ea3066c2f34f49844e52ca7a3c06508a52c2634b845495f7018410b4aef95f62bbc579850119712bbe28b84fd15dd2bd658485170a2a142457a4b099e8e2c242858af29e8f14642868cdc84df09bc1b84f3f8526534a79cc22901b2085a79acf351e723d442368f489e733cd47a38f3908ca3cfa79acf351ea247b47a44f359e8e3cd28f6cf5108fe47b27a4cf4923f13d46239847908c248327a4c47f08ce47ba7a3cf491ea2117c7a34f4988e2116c7a45545a65e48dc13d55338c82037410b547d928a24c2a3ac6cb0136188c24e53e98dea033c4828903111e24a44bc93e901e9519e3828668a88f20c445a5433843e2154a33522d90aa48b2a17c0cf0a0e1bd426b54138e7e1de22edc0990bb61272a08c0372ae94ffe04782c8a79f215c3d653cd845a26b4a6a863d28f91df642f877ca7471dbc3d95375844e4ffc03e80b9016e494c0be5361985a0e740c05307831a087c0de52e5894a)) (q (ReplayFast.packedGroup 6 0x438ea288bda9ea73bdc89d828b21990bceb6282f32c523d4c0878cb1269941be83782d71ef53e865cb85bf17250bce0878cb105e64b027bfcf7f05a23e827bfcf7f05ae41ca179d4c52da2438c94996c519160dd408787d52c0a0bccb6c84f30bda2f7435690891f6a147c33c84cb09b649748b442f385e61b1ab68d0e309e6004c94996c5191617b41ba96d0a527438cb62810f1e0e4614236916309be4a4a5dbcb89172e0de45c24ba3979a2edc1bc8ba2abff08b408380db2bfd44468518fcb059e4442b68d6d32da21b645de922d17cd5b6ea6296d32db3491c1689248ad2753147db908b22160b3cb695629906220a419696288d8f20c441486c72ca60facb499326adaf3c1c148908aadab0464ac856d3971248b45c956d1976e48b45e444f989f233dab67ccb125815b3611696cb996205fab64cbbb163a0f645c9497f92fe4ee2b63ccab06f6316ab4ccbbb174e0de45f44d0b8d5e1ab4685497f92fe5a626c8c0891b215b0683882d31ef95afe6068b29079e300a9ddd27b1a914b3e9678348a1c7043c0855067846210661f88418a0c31a0cb164f59a4a64d32771c67b21792fde1be837b17ed0a361468ede9d9f08b40bf4ec78cfa462275bcf591d6e3b6476382891d9d3ade75b828f05023b8a75bceb71e3d3d667ac8293050e0a348334f599eb2418414590a09eb30a4414190e29dc319dc33890ba9d8b19cc33c867f240d3af616693ba84f31a6413c4eb7850a3b822adc55b1d6e3af42ac8ec48ab75afc2b8855b1eb15afe7a1855d1e7559e63988758ac9b45742b4900eac0b4cd478296051d954cd6b26933520bd5936148828321b15866782828f1d9555f6007957cac0b0a441428edea89b1cbc3ac4ca99e0e3b2c1688ee4966f45cc1689102821f5814087872509e61c0c3808013166e58c44188829106e5acc93f94e7280a4bfcac188050c3e15cc1f585ed279e168cb608ca9289a585cb0c4ca9ad6211a48804b378e025afc58483f52981231e19b817e821f5814a628013021e13cc04f883110521bcc41b964d2d6649fca7394052b063b2440285730b020f2c1f585ed0a3e4f3c2d1870d17b6060c1ba96c1118e48b42df9678918f231c6078c990db232a2463c8c7166e1ab45b356c1a30a1204783564d89be147a087c47324fe08b40875605907e5b1437f87010e3a1b94b2696c12c0a2c22b62d62d0d065acab61d109229a0b34844447388e63c048b8847922a911ce239847108fe3bea239cf0508e64562087d63d28d620fc087953301b631d2b60d63d28d6043ca999670ad7f1c042148b09003230464188829100e560c3b1934897532ea45f64a7f9822142428a8a7e982329f42858aa897bb30449168c3497b72f742db85bf17b55af63b593cead771abc3568ce2ad730b3c88e566f85e659bab4bc2432d2d5a4e18f8806a78f0b749e355d38e925a4a917c679255d3d4e41888291ea52de60808724966f2cdc5bc4013873201f411695d3030a32c41cc8183055608fcb48814b07320ab40098339245d5ade84182dd1f615ad6acd939ba736458422e9158a73711a423a9150a45f20c441488072b064e6a69dd22f1a755aceb598f0508ee4562b58d6b121115ace24084751df55ac688482d123095abe25284b722a55a3687f82d120f9440683f82d12201116eb57968d22b2116c8b056afa2aa457c22f9170a45f48bc88582cd21155ab687e82d7229d48c6169923122154eee044957e9d5b5304ad04d3ba1fa453c168907a991720c44148eac96cf214c69d93ba89ff2d9c28584ff16ad2d9e5b084f516cd2cde66e8c35015e2cda5a1c5f51985231e4638b5e966f348c645884f03165182463cb3716f22d0c4638b2cad5708f412a8022ad171c24b3a809102ce5a2ab1cc8311052201c1a08763291523ce47988d11ad95136a268bf4a93358e41959498ad530f3c1ec8c00ad4f0f4c63748c78db2231ab52c011003a030ab51c6a90e354136826855920655a8619682aaad3f095c375569d90a6104ab4dcfb50f423ee2b4cc8530e31598689d84752261574eb3095d2ad1b11942389150aba71af403e95d30dd558fe44f81b88e2f214c38b897f27713a4e1c2836d1d254c9e9a5963f264d04260fe820d0211323e64783d107ba2d0a647cc8f079e2df23f3c1310b1906ee3de818b03761f9aa45d68d062d4e6e3b18fe4a67f52443164c93a9164cfc6864b4799260f441ee8b4699272e0c1e78c92a3eb0814106809d24a507be0f783ae9fa3088c9cd49ab9fa247d44d584c7098647da9cdc0a90c164e6a029c05304d1210e4278842ad2f5a34011567f855a0a9403a827ca6ef20fc41e967f26ee09f2b4ad25303095a4e0988544ad230594b3f5609906220dcb044843908632b2b47c6810dcd5a3641f883d0252578ab43d1df1f9213148df4d219a425a1ab45c45709d51c3e32e86630e1d103e427840e8cb710a432d5689969e31cc1eb8cacad0f522c6934d21a916339ca458d20ad0b1dd43b1853ead071dd44045681895a40da32dc42b0cb60374275567f80c659a2b3bc16d24a93cbe797847509023c8a797d1e308ee3cbaadac69708a132c60fe95b498eb1934b3b4b5199622d441eb8c74ac7b07f4b1e53238e7e4c8ab3ed67b2cfa2ab2b3dc5bf2cf52dc62d98b70acfb16cc54f567b8b6e2a62b3cc5b3194959de327870e8cc3) (q (ReplayFast.packedGroup 6 0xf7c05381bcadd70884b74c3db00f14f46110850127a15b9e11083cd00f15b9642b87b4a6af03549ab56e38df6097439947898f161e2433456e190ba4d8c3c4875d0f5d5b7e37a85070e314ed611093b4ada30e449ed53b5a76a03d2b60c769279d5af624a84f0ad73215c40256b587e64bbab54c01d09395a8e28e87012d2f216439456938b3e019422b568b8f1a16a2b44c8610e02147439456758cf625343988eaea48f0fa4a5b5183a306157c8ae4da59b4a491c147828920bd59c634d8840accb1efc9db55b588920bec38695b4ac9b53b4011935d00b60beab1cd179202e461c4cc9088ac5308fc17e5627844225fa95bc591256e1622b0bc22100f1146611088530a3201e2afdc84b2d4557760b2817cab9300cc95795aba50604da29fc73d0a7d565632c9670aaa35b448ab91830ae240526b2c64d1ac9529e03f805700ba13baa52c50729dd369689d8da520f1526602e807ea8db2f5c3548bd4a8af1afc37441ef920223f447088ed03de0d72a18c62510194fde41888250e454ede1e682b110a61bdc9db82ed03d607c4a5353b7919e233447788fd076207a49dc53ad9ada50ec49488d2a5574aac706413f90ba1ca209cc13f000604e2589c3d116254d860d981b720192f069d68fb4975b2c545e083d717592e061e88b80991f323cb4452cf9f6a0b3c8845299a2b23ed42569168a49346ec23a91d29e3319f478c523b8cea4a628fbc02d2aa1418611294a49dc319fc7704843909a210a1c9c85b07253c2e37d93f698c719e4a184c57aa5a3c2a3b9c7cb2b551c3e3e295fa8a6f1e4429b465b8f3257722e4c69f2b9113fe31b85c8821f144ca2b40138cb613fc0878013045a47dc63192ff0e1e03f4a82946902a61dca387cc63084e08b462b865b09fe043c41f883d0e4a58ecaba810d030254cc06b80db02861c3ca364c63a0c2318a8fbc831105220dc9f58165299a06041958806a0c348ec0874c63821e01c462b822d20c1315e32d84ff021e004c07c80ff18ae4bfc41b927f28d2560c0a994cd0ee5315e08780710202196c07f80f909fe004c62b968b0ca6116a62bc03901860fd4764814b2b06060406281652c7247dc386949897472e8c6318c571935318e1bb837d18c5315e1bd8c56a48f43641409088a0c3043422d80dd1611196e087865b0e3a418491dc0711f9a4e6a32dc4ff021e48ec32d86ff0e025ad232dc10f09fe48ec11691f7276e004c08784ff18ea48ec8fb870d0cb601c403b822d01f25a2cb4b96651f8948ee1168eed0d0610f47e7d63b29ed3f3626f8b089f8b0d043ff83468ee719443b9834b068e0faca454da5850a433267ad13d226213147d44c8b9f9e33d425b84bf094a3f325eecbdd191612dc25f8fbe99173f1426291ba97bb47548e084b91f9521ee6d28cd88d8f1e8c3d2918689ff13fc37f810f0e02566c36387730eea10f49cd46c7906e5af427f810f17ba21ec41b87010dfe57040ba822d0e061b1cb139629241a585c9b085b3186d31d601e96da97bb13fc372871d021e541437f870116cf566c22d487b821e20fc418883d105200e407c80ff02ea59d410b887b018513fe27f962918ea1c3438287090d8e0e745b387730ec60cc469d8a1f0b7e28925b3c013073a31d4116883f021e05d4a9988290e1a4e0c27f86c7191617b4b14837510621bcc41b88071d920f2c91d84f30202137cb49920d28a22d9c5ee523b80ee08b406e95bf0219483692396d924920b3c7db4cbb850a436a63ac10f18ea1dcc3ba843d23ed31d608784ff002620c441e8829100e0fac906822d070e4aa408795050a3e31d406d8cba96cf585c3568b671825483608791f78ca64e6a838d64d0aca159c80d4bfb97f609745f94b67a45a2d9c5964f7d9efa0b7416b90709efb3e741688f7ca1d70a5c45b8900997732ec0864c0b98165aa45934fdda1765ae47f34cf599ea129c25c91f699eb3f542508fdc9977036cadc44fda1d648ec67a84fd1975194e02e8b0889ff58b432a8653021e20fc41e84ff04524b3c06e920ca59f08a432a8653107e20f463a80db241b535c8f1c175042d13feb1686850ee6194c328810f107e20f427f80dd23c608b403b817902ea0e1c03882170692522c0d09696a3c713fc08780dd2c5a1a0c41f883d045a01dc0ba82172b7e55d4aca939a89ff58b434287730ca61944087883f106220f463a80db09fe08b403b817902ea0e1c03892cf042d13feb168c7501b6043c326959b0d0a1a0c41b80132d7a20fc418883d1052200c197851f045a01dcae08175070e085c95495bf17b613fc22e847508de4832875d23b19ea3372874c50b17cd33d691d850909ea33d2873c6832a0909e602d8278a157185c486c945121942a62ff860b19fd3fc604c85df034d13fe85590eb21523fc40d984fea14b5b0416682d91f393fe687390a5050a478a7f8cff11ff20a1481a50a9a15243a414291f8a1d73e347be82851fa542ae87590ab050a4802b6ecfb5050a3e22179c2f322995b6e34280c4ada35b4480d856b201d5b462b7856d22b941be8419171050a434a179d07b050a433a087c10f19620bcc9604ecfa0de4442179c10f05e632c4b638ecf2c4f20c441483372c4d5b1e38e810aad275b6cb494ba586f22e92b62d6c706ee0df463653918d3209da949c85127221c6292ec5732a412e7e5cf83cf1621) (ReplayFast.packedGroup 6 0x209c273962109e607dc27188292eaa176453f8669092622d406e8af48bb310ac41384e703ee138c72194090b55139ebad86390c6a138c2158e43199e139cbb885ab90ba21643bc44e78c7218d421597331a26216421586390c6a333c2d581f709e651ec4128e4309ce5a240cd8f5102ae15e40f095691a55139ebad8e43085618e431a8ccf0b5607dc279947b09265ccc68984e729be15e43778d2a8b5716ac72144e78c6a10ac4308c8f0c722dbc6c78d1683ef07dc1ba86370c7218d468785d909ce31ac48b95d3250d176631a8637085618e468788271c864c542bc8e4489cf18d431b84e703ee0de440f8ca683ef139c21586370c6a1ce40fb8d1f10b6216465385d91a3507de273873b132a241c4c688df0856209431b81ed03ee18d440f8ca70e0a103a40fc42b0c6e18d4430972a8e73139c39d842b1c861d2c40d863703ee205431a972b10b2218468f8739194d1cee721874b103e205423d87a68e7320944c6898f11be25cc3f1870587960f741e88b73191248f4b1982ff296631aa2ecce430e96207c0f688150e26559a273c42b0c6e18d468e885d2e55138e72187652ecd10ae72184f32e6a10ac39e873909c6139ca2385a689cf390c39e86332e825d72271ce4308561cf4b9a863309e65d74271974288575d6c279973509ce10ac31985d925ea29fa215c42d085610a4b9845d9a8ce5d54ba587c90cd2124c45a82132e722102273c4e72ed2390c31b863519fe16ae2bf8e4489cf5cd472186370c6618d427984e7154216ac2ec844d09c65d74746975e8bb35cd472184f30bb21cf4ba145d989e618dc31a84e715462a84b9a976919fe1764a3384ef041a16ac7219743291a15e47468d2b19a9176672186872e9116ae27386372ed218d467f8e430eca139c2ec86350c6e2a8455194670b55176631b86352eae33522d5c63509ce18dc279973c89cf5cd472184f309ce51dca39842d0e7a14d42ce844d0bb216ac45a45d99c861c14bb18e4489cf5cd4bb48e430c6618d42ec82070426139c27296ef0b5620bc3ca85e70a6a2a44ba28cc48bb3124cb9a8e430c6a13ccbb09727105e20c439d87c52e6e004432a8a7d12361bbc2ec573788565d1c72157278c66390cb9a972709e65d84249842b2e6e5d1ebac8668ae6f004432a9746ae4f1cf42f3820504125c9cb7757338c6a18e4b9956898c6a18e411497369b1f363c31c86352ee638ba6c7c1a90faa18e431a8c2b07ee333cb448615015e03046c757738c2a333ab9ad73509e64bd2b9ac6390c6a5cd2bb8c50b1a255dbe34086eeaedb06943e883c4aed70e8420b57698a925d9e72195371c89559e20995670f4d5d162158e4309e65d9cba55739905e1674ba245ab81ba084c106863309e621042d58429089a390c31a84f32e721f24340872115e916ae2d585dd09d15d9e74686871a555d9632a86670ef134aebb28d2a9a532b242898be68bb318ccbb28d2910821764695ce41096e3a1a694cd29096e34aabb2c4b50976391abb1c687087e004433457618e121134277575f99aa142c3938d1a9d1b10ac3408e8caebb5bbc39e8739041e169abadce432eb31a1c72257579c861a0434397571cce12847235757894a12dc71b57558cb21974226974aaea715a46d957518a925cb2ba7c19f00455c7e2b0971eae9b15942b0854f1c82174c71f574ba8ce13a42778493041a5234334574988c611bc7195447840a0834a2385ea9c8711ec7218e452a0a11f46b3574792363912ba2c20709ca17aaba1c5a50b46083441b84eeae8318dc31a86391a1e20dc98a56a9ad5219a2b9fd50502155cf645a80dd160e143466a573b841a16aaa39c4e909d620c4a3954778bc617944189476a7eb06949fa573993ae143453e57379606143466757359a265cce2858cceae63582427447c98f921f34334572f8e0222d2b96c049087d5cae66a850b1a355ca604c849cae4f20dc27185aaae4b158472057238876162ab90c5691a6d5c7e2b48dae9d1b1b043344e439d1a39143418e4308f63a22721c68b0c9a11ec6e4847d08c6359c72b953b08fa359c31b863528d2390c73e85730a6a3a1425d8cd49c871524b8f852d1d0a24dc2c088991b6600cc721570f89125c3ca3e571f8976185a245c63b0c6e122ab8cc577266d55ee2bb957aa8fb18dc31a97188a5b18dc31c872f0a593916237847b1c89185e31b86390e5e155430b947d0a595c7613f824c8c2f18dc31a87d90aaa185ab8dc09100454e2e04780228ab318dc31c85590e5e4e2c4cb57198fb2185a9c5d38b0a595c5e04580911169122631d86370d6a1222245c08509153a3623d8e8cae2b152421c571383661862297c6370c72046c297571189165c3e48a8942ae1b049c011570b8f1a4c52043d269010e0af40c78864ae1301c496057078c1a0f749f652cd90a2190a36ec7db0cea1b723b3c22525990a7601e805b05391d763ae876728cd5c16202878f10811b7e04d86deae07147406d927d2df7019cb7d570187ea2032b7fc78d0f5d5bf6008801d017d48de91b827cadf71a7c22a52e9a5d2094aa46c7950b510ee61dc948cade31c0c93e96f105ed5be622e8efcaa1319f4a845053a0a640dc254904281bf005406f827b24f95bde3a2874110815bd63c888410e8a16aab79c57327a95bc606f82c8882310441d856ef8e761ce442056ed8436))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb42c84b518d7a1b0c9d84b4596a22e045a283dd19212e061e78b809d8b3b1477090af0cda42b28cbd0390ac240ca8cac24100ba10a401c938aa327170cab84fdfa3f23f9c8fc8fdf23f212dc7e9519190ba1c128c7c6310c5a174c2c6506d8d8641b2185c30b122d425ea098340a12b0fbc98e5093a3de030a560c73d1d192afe5608379157d2e9e5dd8379174d424641388370e51423e1d3956b057941b64c982c501260bea811d3010271407e3fe968e87070e0c11794cd08293dfe06d82fa9d7f3afc21c4f1381ba1c0428e88b49e231e342d34e558d864ffa2e6c7bf0b99322642c9372933f0f2c918931a8d1f267c84582d91f6d05c63cc81708c973954a874025898a0094891444789b23d1a21ac689018910863d286b0833f1364b7d40ed812a137424c4025898e12cc012842101da11ac0cf40ed81da40942c091ac884311a40cfc025097e12cc263819f0842028c8d195412045108680f95412321067e8cd95412041028eac084d91236002c0068d8308a9009625f84b3004a0034051819f1236464c8d295812339067e26384b3097e111c012800d0146067c2a4802d013e3b3448d8687086a026c3259581234e424c7bf84208c9715247899689211d10d6016971b212110863cf872f2a11067e48d819f0ae6463c8d095812331067e0cf91a28147028c7668420814710d422380a30ae60b7423489992351108621a8675088e028c2b98421004a152425990952122046c3978595013614c4836893304721adc325868f212d10d622380a30afe11a48d944258d0e246a051c4c708d246b2012c447097e12cc26380a30cae009421285732336468c7888c88884b028c32b84b3086a10948cc9195231e3c46788926ca32b11ac0124425804a028c3278657088e12cc26384251236002c2358f1308aa13648cd857f233d3c4e8c8857f23291096012811b0146111c2a4802d09661cbcac88f131d9a424484786cb20da08e404184249e27193c32b8ecd12364244788c00b09b2115221ac4470a9212fc8d0811b2b223b348494425884a01442ca8009126e14c2012c447098e028c32784350ae615fca828f11004a246a21ad5051e25028e22384c7014610d4a8291971e2615cc7885197886a111c8d58573098e12cc25f91972332126c26c846b231d46ae26384b3097e10d48cb919b093613646444435814612fc25984c7086a466c8d1849b2a0a13647898c8988d64642299d58d0a6510d6223811b0a9212fc76684352b22424a21ac4470afe3b34051891b004a11ac25984352b12467c6449194886b4244644908e814712fc25986870146467c8d391b32b025c32051c447097e12cc26380a3232e10d42b991ad08d2067a21ad199235256048d7419fa33656048c840a3884e111c21a8655033e008c026868b0a9212fc25980a32122424cac096d08147046c212802d046a1be482380a3114d067e22386870d1619342a4802d0966131c8d5819f233242448ce971ba33e5a2639782dd0f3e54220cfc017022604d424e85c3033e05ac22b96d12d1246ccb86c46923295b4684b8469211d5a2637c88a7125a14cc8d491af88d2463a8d5c5730a7a12748cd4447888e003c21c4447a35646bcb4480692a4204d4366809f086e54dc21c8447090246a28d7d1af2da25a242598f0f090246728d7d689098e12048d651abada212cc26385690aa246ac8d78f0f2a6e467a8d7d537235d46aea9b91aaada3194421b5197a346465cab691a0ad1312cc26380ec9e1f174c2a240ed886e51a421c864f1e263c3c00680ed2ada3c42b35c78f2da1518e303922ca59b086c0549426917b0b5437088bd261d113e380844f09dd217e42f976a8b9b087c2fa92cd28c6173296fc56b1d71099e2e994fe846f061c11b873102322294432826725bd50fe31f943ea69f18249a7565da86e0c5ab19c6510dcd58a634086eaac431a1415655e38b2255b42c6551d8e5e046ca8e503d8cfa40f2acfd0fb223e0e9c89741eb8452078207bc03b2e1903c607881eb01ed55de100820f02fd5186424818d0c025182a52c0cf294955a62f884850c86518c2e752678956499a40bc817075d105e4308416803f1f2c00f4fd18a223f42ab3c8612b65521616180932cd50a3614690cca8f71dac3d954078436501a530ca6114be008a911c673049947e68fc84b9098a488a8fcd207097e47e2a3bc83704f20dc2a39c6c10939320633186550ddd0d0ebb283429803320461083d1180132061ed83cd1901511e120920d14254d8608692ad841a0602915c12f2cba5152771c6770ce219ec915487f8ce23b8a058c02f04a621fc0584f7d8cc619543734f518c9a115a722c2412c51390ea4485c90cb50e3e42e838f0f6905a620281692bc61e3c1b74d8fa8aa07726aad3490e4534ae7be9115215e0b3c7ea4cf3805a06c405a4cef8cf24ab46314c8989b2126a635c377154709748664a7f8d6e1b824cad3611ece06d47d5498f96b2332c3068cc4931b023cacf48df8cfa3554a26481f8a1e4b3239dc11b0aba14ce3978532833f067c099473990c21c8a382d3490e51176619e957689cf15fca9b41f783465d3a084c0392e35015672284e70c6a07dc31d975b0c7233bc31b8cf31c8613cc29a857f15de541493f810900aa5214a4844e7aa6e390a271c1670857089c0bf432986520f120fbd75b0856) (ReplayFast.packedGroup 6 0x271227fc38506d5135e1218241224a0e9c88144d5874a102454190e5140a278c0678223047e0904a7682f5106e1bcc4188207041a523c52584d506ea1cd226ac85507f224243b389050bda24a426b84d50882120c2d485e915362a943c3815f09fd27161379313138a090c11f824129da4bac17a88312cb6296a541c84b047e09049758a86938b212c12189c5275214645299747150617d42f989ed2c562a224e2c84b079627145298a0f047a0904a61945b05aa0b6c83954c3847a090416982d920e54c4e137884b150a28e450190e515521bd431d8243047e0904b0a94ed05ea275c5188837105220c4063820703fe523c1e48a4914b24b5c1cf8a6ca5af0ff4121823f0482214c11091252206434c1d4835787560d541ab9312a1cb08fc12092ea947309bc11f824125d628e2722c3f52d110dce3bd8372947b2124b754a3b94b25d1c5504a3984de212cb0a8a39147628c44ed8505150d28ee11f823d20dd28e61379615047a08fc5548a3120dd28de06793b4946309bc4258a371462275a51bc26f1096146c2838a84946b052c1a04a33a7da4ea4518c503139d28be30693a8945b43948ef8285214528ae1e88a0e9417282c4f083cf141d282e1e683d913cd278e5108a71079a296a4e2c24304820f041e1820710623912490c3d12c2d212e073870d1c8909be1378a36902f198c32a86eb047a0904b7e920c84df09bc5168817147228bc42589210e9e143c4f193a90c120fd451e4817945e24841378a2d102e271451b93a90bda182c30185f113c628cc51a819b2789271640b892104de28b451b93a92d4a5bf451b8a2f003a198c30485f1147a28d4b51849b0e1d205e2138a2f1242282c1378a2d0cce1954331865d138a5bf451b822509ee28c478996a32d5228f4ba386db0c12205c51549c5945e28ec6408a370a2213dc4e296a3146128ee505823d04824832425c921141608f41208a29109634ea514c23d048252b2425c6550cc6212c3754921941609bc51683cd07b628acbb58a3c909709bc5168243003a198c42589e3145e3204b7e93272d4628ac51b8a310936215411284f70e1e28d40c987bf2ad1212e0d496a4902f1ef4a0b47e38c024b5a3a7c50f0c164ea2137c243047e09bc1c58a2884df1df440b8a3b045e0e541378a3910961d3c4908a2b270628f43de8a0b0dae1f8c4cd88ed0caa198c3749775298644f2bbac243047a052c1f78340a9872484515823f13c6530c1a790da902f24845158a0b07aa0f4c51e92f913c51d3e3a7938314790d7640b835c8e9f1df43a7577382a60d1a3a7c74b048608f451d874f1466054c1ca83469243090c12083e3078207ec49083c2aee332049065747834a5d1abb5c24304820fac9a55765873a5d92bb4c84f27695d9e42a93b4aec72124206576199be32f42818cf8aebf0f141e086c920955d7638e871f2ddd5d6e22491af27b55d6633f867121115d5e1428d2caeab261401995aaae9f146c2878ad0ae971e2c3505359aa7e05fa8fec03f00fd34ce4248d330819157e2b2854f23f9152e2b0855f0a9647fa4cac99526b15d2610f821d04362ba2ba3c24304821f441e45745843a086c4e557438bd617943e28630ae83109c10680e101ca061407b8180ae7b3ebc8a984c522d5509e28d94269f833f2422f8fc0ae73240c2055737814e499e1588f9691cf239c4545167a302499c8b34411905e20220f4c1e908213dfe0098f7eae6b004c391567ba1f641e4168913cac0f43ec83c82cf1f51520603e934c953f0fa4a404a958bea087c4239606951748cc819855123f910a62a59030884f10a421385b308522a52213d67b153e109c5455733844e0774b98c205030159f606e84f0953321249da4a95acfa2a642138a94ae570e746d2444388863c2ab6cc8530e3510b60a983950681109e213842d0ede5b62b93ccb103092a2e54c8a8aa59b144c966545fa8be585a77ac2831de94b5e3dd88490fc9000e4c0800325ad528ea5194c2ae37082c42048d7874e0c1c46b930eadb3054c2c652b983b64ae29d8c01327610e3e3c7838e80a71a5402953fb86760cfc0f2493d905e201a492c09f123f1b34b6c45cb8be24fea264c5f7287a12144928923123e24f44a784c90c86153440885caae1b02ec9065307911a254c321489d913a4c1a761c32d24192486412841a923f247c490892312a63b0c26a4429885210b4556c1670b492a6621685b90b7a16bc556970b15315b46158969689d31c042745697a8ba50046b6480f81ce203ab44c22702960782b08c64d0cb235520cac195028e0782115c22b07de0782949c50f0daa4a4aaf2cfe12905575eaeb834a974f16fc5d355bd8b7e2e5aac6c22729715606ade8c12aad716fc57b5453844e5842309c61316bd504ea098be90b7a2f4aa09c5bf0b722f5a584d48316120bea9c5c7f70fda210299fd33f0c6149b63b687b28b9b062c2e6523190c257c28fcd6f70a8946ce28e8724a35f1a6c3cc953aa35b1fbc718438b87164d1a8d5cc990b7e326a8d4c3d129d1469e06e851d021946960b394f6a34716fc62551a1a5c618b28cfc69b0f1a54ea3e9c5d50fa54676304860317b1466e38086528d7b1af435f8840a3331cf41a450af8c122f32770c7032d2d0bc6178945313250e0e1c38383045e209c20e4c919fca19a4361926a86cf0d9caf24b818fd2)) (q (ReplayFast.packedGroup 6 0x149a583430e66090c1208005269629641378243048200149a5834314b62a0c52786f714a20354112897f0db2283a1a1c243048200149a58a5101aa0ba400e86632d465ad452c849b1046293c3878a570be24ea206ac243048200149a5834301aa135c1ad83cd0e665a8c411435b8f060d0c00280d506b629b452f96a309ee298a411ca5914a613dc528478395060d0a26bca13000a035450e83430a1e13dc51096a3142903563c18243048200149a58a0f068608f411f84d714160e9c06a810112823b94835828313c503562138243048200149a58783141e282c1d38a130cc6195406a87110dd60ba41a182290cce197400888230c4a188c21f8a172d5210c47ce91150966444a505c7831426198c32a80d50e221bac121800505d20d0c11480111416208c312843f142e10c48c680251f75282e26b8243048200149a58783141e0d0c11e823f020241dc4a08ef513c70a9c4fb44d784860904002934b0f06135c507478381aa1c44264c23d0caa198c12084c88b9708f4120906a89931bac69d40d586860ba41218241000a4d2c00e866313c6282c26496a32d6a035424d870f0b96293c1128a58899309bc11e86550cc6090452d86eb0562446a06aca0b05d200144f183430f06027c1218241269609bc00e86632d465ad424d870f0b9629645298a5114ae035490b84c91469278e1a1878302021954008891b2d651e0e1a18243048200149a58a0b0f064bdc4f1478386860ba41218241000a4d2c11e8655003a198c00896a32d6a246c24d90a50e1e172c52884310f0628d63128a548b9709bc1e68a5f14da298c2e58a6894170d0c1748243048200149a5826f003a198c5078a212d46287450a849b14261c3c2e58a1a904707940f1924313564964406481d81ba22d2399ca5b14a2143c52c435b94e2297c2878a6c868728e41ad8343079a208c4fb434386b60d0c41189fc86b70d0c51c826f06b61ccc5528a408e670e1c3998a3904860904acf435b86b61cce1ba82e9048608f451a435b9472291413780cd047a08fc54392cb120223f447088cd06b6282c52285111096290a1adc0cd04ba0bac39983a7103a0d6a552c25d12812a6e1108887111a233448187331026104a543ca39079a2872522c3431472272c1e689c29473090c12080052696272411e8a0f14a25bf40558a259f2e0b347bc4a0ba66a5d9a411c2e9048608f40a58a2486b3234c46881f906b2208a35dca4f031627a2174ca3904860904002934b04de08fc5438a0f13c228740c5821f1416286486783ab05d20b9c5228a0d0d76284442d9368948b09bc17382e90c6a0ffc12e835713ee21545224a0b84860904002934b14164e0c50846bb8c6a09bc1ff8243047e2154a4f890511fa07e435d895c950f28e41218241000a4d2c13782b113ce08f400e8011150e0f6416682d3149e531405d8f78950f5a945144a458726284251cc005003a00445228a3925ee270c05d89e104823e5c525c0a9142528e65228243048200149a58a39142129161218241000a4d2c5258a87148a293a543c243048200149a5801d00222a0c05d839f1f2d292e1208a4b07a643f2541d2f70009292e0028a83079a292a541c24121f9292e9c189e8948b090c1208005269628e650590fc800b001411e8241190234ea0f4c7bd109246a40f49416946328e43068a30947327bc2f989f0946318045504a2b8f721eec3de9658875f2124b0b9425137d0ae61d782b9076100165158399000928ae39a8004944b0e641a04a19848644824e2c0551c5500161a1800514212506121823f048243041d390ca800b09bc4fb80050686199c121823d0caa198c11f865d0482289c50789411092433c6f2907b21fa09741748281141a10340b888fd143253c43bf966b144925ee2428a14928328ac5084909833618849e246bb8ef65952349c60914bd173e1138eaa885b13ec54040058686090c120974707860f0421687b9031206643498a751412293455389f506ee001435d85cf118317fc54046bb9282241c9658aae800b1a4c504842d149a0e94137825d068629d4121823d047e090463590cf20be4304865930f0d760224abf88c124d23fdc46c88a7066e001486e4693848609041e081990d262782002c00512f51cde01895188d270d0c34983dd14210ade39b9295056d1a4e13789090d2609744fb4909885a2832349c23f047a418c1218241218e0f040cc83c30f725d1c1d283430d25217e10e94168d2728444fb8a1b13c20ddc300821d28c234cc3db802f0cfa4ba4a87442d848608fc12083c3078220bcaf5438b848608fc1c5439f93ce029c4e442b985721a4a1a1c85f068509be137823f048256a41cf4343848608f41ca9383085a0d0a425c3870de7090c11f93468a33059cb4544d5847a007412080112e19106e2cb89d2873f0e7c137884b21ca14921cfc26f26260e7cb0a8a311506141487289da873f4c4c51c826f0836090c11f82412c2a53b497582f513821bcc414883113b6081c0ff83c9073e272411e8241139608944e183cd2206420c168897e883713540758a3904de08fc12094ed25d60bd441481ff0a3227f420d823d0caa0074331824100224dac1f880bb13ee1e1e374920c8a330e6439a44d5a62618d451c826f109608fc12089c509aa1e1c28c94ed05ea20dc37980c7291e4b5c522478789ae) (ReplayFast.packedGroup 6 0x1ee43df864313aa17b430385990bc6274429a89d28887014c1378443150a28744f882b10436029c6b694012845110e13780cd003a014c00880bb000a0f2c43a844313da298c50a885523e1110e00283cb04de253c2218a10929f00141e5826f05625a5c6b680a7119a4ebc4f44875800a09bc1f886fb13ea25ec51346fb84de09044f6973714291bce0558a8080a700141f78052883709bc111888f12520d649814053800a0f2c1378053139e275c4e5863b0df62154a4f93a9120a23f42f6892928763c2c24186f313ba18142f989d113aa066cba385e5139214d420d94f08de7001413783ed0e1e27244e1906113a9014e002826f00a60d0c3798aaf150a0fb452c8a1d05624eb46b68483119e1c3c47794ab15411bce13780cd000a0f2c42a86f3142a503c53b46f384de00141e58443a93e2414447893f12520d621a1c005079609bc5318a7507da293c50882b1275a35b424188cf0e1e23bca548a6880a70d0c2218053148208fc121817114ce1bcc2da839114e5014e00283cb04de527c9d4890511fa18242f9888f1252233449f8a7704de08f411f943b1e1635b49ab9539123a21d499a8052888700141e5826f048608fc5368a85149221240b89617152e24144948442868700141e5826f068629b454288492c2e241447e888f119a24fcb71806914060ea611e823f054d0d0e137800507960d0ca4f93a9120a18244478929127e29dc1acc46b1e150d0e1118005079609bc5318343149e5d1c5088a69297e53244a78953119a22346b682d728b90d0e13786fb1456211c1118635019a0ffc121823f04820d0c4fe825d2dc6430486583a906b10d0e42382230faa490c1a18642a48708f411f8953111a57bc981497b814e5b4224fc005047a195400e86630482004405d83f72e8e127c48d8c8114864834b9e897b143529961378005079621249f39617120a23fc4948973287a50ec50d84b309625d1c5328a0ea4574e544e4521784de508ca01888f14ba25f494451f59b5205fa57dc06515f547c605393e290b7216c3ba83f1101146a681e81dea323026c36582c6890b033c11080ab281e12140798813288a221a8c6c227267607728a2c0e5004544861c393a6a2370fd40cd86232d1144561ec93a8a227089c10281dd016e02e46d445cf8c42066c2e7499d831a4e1c8f8899ca1fb146c1119340811b0234b3150e5906e20a43d750cf8c124a4a34bc6972ce1109e21391909923109c64850c7884e5842854c427290d4296213922a81ef109c07b4109884e04223e4c4270f9135562138d5483ef109c0fb4d8f884e363a382c4270e0941ce213964ca0c7109c96c503d884e51527f2c4272dc11e2621387889f3b109c9fc475d884e1d727cbc4272d293d662138f589823109c6084f93884e47d2749c4271d253bd621396aa9d9f109cb3b4e75884e59120cbc427032d39ce21394669ce3109c9e64e6d884e4dd272ec42729a938ee21394d69c57109ca6d4e1b884e49526fec4272819054621381509be3109c9644de5884e3f926edc42726c536fe21393489b6f109c9614259884e09626d4c42724a51bc621386f080e7109c0394023884e008a334c4270cd10d7648088fd11c223b41ae4b379b5208f411f8da5000a36dc1978b369b6f08f411f8da5000a0cbc7fb4da99b5209bc1218db704ba36fc019828522564a848c34dbf848608f484490771be242326dbc26f048608f411f824120be436486590c121ba00cc39881191abe1e7c5558981056256626d4c23d047e0d5c6d24d338b7e287259bcfed050a405a555c7312a112a761f88a26941b212c50649b9937216fc2d98a9c93732aac2db8a968f6f00141e5826f056228fc4dc83e92e8e0f8c4f28a470f6e2902552c2d105ba3e1a4ddcf7505ae41724dcc005147e0fac52649b1936226e452289ba952343241678f928f6f08743008a4505ae1eda546c23d04823b3a543c24b1b8e0a246db4a558f1a09921b9c37314a92a0e104971a89931944264410f908a043a490c84912411f8e1ee87e294e30f6cbb1455f8ac2157a532c8492351297e37b96d894b700e495c4a57807e4afa522c3dd28c1290e11e94469473033c9e8444f81ca113a51ac02f207921fe33d92de8cff19fc43f4a2982c65c2250cc2212d39285e02a8da8941701546fe494180aa38ea462c0551ce521de02a8e709047015470d481f80aa376a3c1c0551b7d1cce02a8e748d33015472e469380aa39b226bc42705ca09bc9ae41bb87ae06ea264c659264508e611c88c487571844854435b8d324dda1abc33100090d0e3498a7485d308f412081eb966e420a06ac3ef14210016137824101aa0d0ca2181eb01aa0ba400283572d46287450989c32dfa1444a1a8a11275217b430181e5029a285a1abc00505d2198c00e849b0e1e03545098a15143612148a241eb89920d5c1748a2101aa0d6c5088a1d293e24144aa8225000a195433186eb1426207c30185f1142e286c9d981ea86e709bc5468a651522418450b41eb85d20014333802124a2188c0cd9325101a15f40f5435b95060d5e174800525f2035450c835b068609bc1ff8243047e09044e18a211422033437b822110a64ee487e90cf1bca23f41d483ab10ee0d5c4ae815906e628321adc34301aa09bc12094428687090c120800526960d0c50780d52dfa28a21a1c2430482))) (q (q (ReplayFast.packedGroup 6 0x106cb7e844300f21f546408005079609bc12084f50a22287415c8a6d0db63e9411094bb056228ea03cc7d51902008403c88610e4d01e6002826f00f2525428983ef0515110e3ea8c812dfa290a20dc4f3093e106cb7e93f3088513d600283cb09ea28445368a2b0db6088c9a744f5800a0f2c137884927ce0bbc15c44438faa320400283cb0cce08f432a86630cba09049068a43143e0bbc508441b80f20014221828b07de09bc37b80050796205c508841b14250a2e002828b07c613d2221c44304dd13d613789e1272a279a145c8171422284c14589e0893f1f5411e824113865bf4bb84483814e495a1f3c9f704de0014121823d047e090442589f907ce277c1f4814b13f60ac47ff906b218243e408c834f2b9243ec33e833122190f9e42589f9090628244fb89c1000a09bc121801d047e090400881a9014e02ec1f383e3072a27ec1588f991f0e0d3c7cd448393ee27041378005003a0904008976b07ea27ec05d973713bd10b643788af245d0f9e0d487d5000a27f41fb8a452e8e28021acc26f138209744e3434388ae3cd2177c5110c124ea215cca1d015629f2145c853000a0f2c137851301524f9a043cd33144501e640b8a2080a7089c9e2814d2e61009e300899c8043021c1378079019a009c002801d00220a2cbb583f5017600844f68a6314a6285410d80a70562527400e86630482126c53b84a51f3d008600e801100f2009c010801909f6284c5288a6100f2009c2828221000a0f2c1378053056220446b688cf11de502c0c589f08517021c03c8027000a0a2c1f482b900f2009c1778a850a2229da177c079004e008400c801d002213ec5308a51142608844248052857310b4544428b810e127a079cc811485021e03c8027000a007400883ef07c602ec28086fb14a501e64e7802709ea2732029c005079609bc1588d9500f1009e00283cb04de014c1a18483010e009ca4f89051206223c4bc893f0902297a043c223019a214437b892b124622444ba80f509021c6a013c48300a6009c079942f068609bc42886f7010e25f4a2740f3800a09bc5448a6307e60f9c50a89ed280e294a043c22304de0334002888f01e6021c5448a6307e6285405389ec810f088c066888f01ea11aca17402780a60d0c428863504de1bdc00283cb07fe009c4e780871466527c112897f0c0a17cc3eb890511fa27444ea895d12521dec78584410b2e4bec4e9408784de272c2cc89bf2842254c4bc92891385009e1a1822300a621441378027284e033437b871912fa223c07a8929013e1f54388823d0caa198c12086e9241a09bc1ac8a14804f009c36b826f0c1a033487e806904462144a1092d5047a08fc4f140278dae09bc37b8223219e03344288a150f0e4f0413780cd0dee088c867878711a60bbc97e86cf0da61b5c4288635047a08fc043892b112203d407980690516013c01382a71365021e234942e804f23d400283cb04de0ffc11980270516192ca8c87bd10fa257c04382b88f0f1b3c36b822312aa223c49494bf01ea03cc01393a5010a3c5a20dc6d52c4d0d0e20d80530686120c3c38a15144e28445328a128f0f1c4440b441b8686014c20d800507de1c4411e8655003a198c120801101761e1c4f04343883600141a183f313e10d0e1378483019a014c37b8005079608f4120834314c6589ca77892514290d0e1378483019a014c20d86f7000a0f2c1a189e910a6589ca779617120a24a49d284b313d50d0e3ea826f019a014c37b8005079608f4120834310a6589ca7796170d9a027c482920d12524e942598a128907120c0294599800a09bc1f2922b1385120e38888171385106e4eb841b00a6086c2418599014e485a2ccc48300a609bc51394951425120e029841b0906086c13780cd0b3203cc44388cd25fa1ee450882b1149d1ee61f880048b33029c525448384de033400283cb10a653bc8f88a4a883709bc029841b090603340d486f7000a0f2c00e80110176166451383e71422589ca7786cd0152290a2ccc0530836120c10d826f2e8e029ca11888712465dac5448aa7287a2a02241c1a9000a0f2c137823d003a090400889dd07ce02ec4e189cb123e268a20dd74700a6106c137805308871bdc0669495261a284a20dc845000a0f2c13789d513861eec30086d712ee4a22029c26f0886033420d8053000a0f2c2cc87b9090627844f48855281e27aa241c223000a0f2c13784830c86029ca11888d12a6240ca10949f14ea293c3e39658890700141e585f509064ea450847b9800a0f2c5428a1d14b229b4ba38aa1090a29f22ccc4430836014c002826f0b32287452c89f1014e5d1c1f3821b28462a845578889031a28c43c2c89b2dd9166600e8053002202ec221841b000a0f2c11e8241044616644f089e72e8e0f9c4f789f5123e53222ccc223000a09bc2cc8643014e508c446895328421e141f88a5c8f0b0014ba383e7154d190e507974714351666002848307c6283a241c223000a0f2c13780a7113a508a221c41b00a600144df89d713925d1c4ea85f507c600141e593a91395106e00e8053002202ec137848308861bec20d8a1d13e20ac4479941c883709bc119841b056227844da8784883709bc6b6841b11a5120e0298005079609bc4df89cf13ae270c10f818b05624eb46b6848311a6233c4aa89291a6a23bc785940b1022) (ReplayFast.packedGroup 6 0x840688079000a08f400e823f048200440ac83e901763de47c48fb905020cc4b03415984de08fc527884b147e31ac12e835721b9035608c807904de001411e801d046608fc0088731060e236c46e930501aa02ec0ed81a9026e04e4123856f210d03567bc8f890492097c45140a5800a26dc4de974707d226c2010c0d101a602b401084cb000a0f2c1218241144e283c32183e907c627840c88a11148a18040c68849075e02a4052945f120a23fc47d897327964e1c3f189a50aba06ac87c40d1848209bc03c80d301a2007400881a901765cdc00280ad074a0fdc11f80d504ba0e543be90cd06f6288a06ac24104de034c068801d002206a405d97371419034603c826f047a08fc12080d101aa0ac4860906b04ba0a0487d884b072a290206ac0d513c1034603c80d302b209bc066822102e2027c077888d111e240c176892101a10566137823d048201a40ac825d0506063a0acc00504de090c11e823f04824304865905f051a0ac41ab832f02b228320b8c005015a0e9420483f700f209bc121823d047e09040b890c12196417c158814b141a3fdc635830106ae5d5486e417180f209bc11e824104ba05c40c7d06b056228320b8c07904de09740698221015a00141e58281081623f44768005074a10241fb83cb04de08f4120884b0296283452682b1123e52ac0f48a470bda514a0acd0dd1fee0c04baa40d381a602b44ee8005079609bc11e801d048200444e182b113925d1c1f483e313aa26fc05d89cb0f76180448f885e81a701e413f823f04820562056c0ad00f20014137823f04825dac1fa89e113ce0ac4860825d10962792056c079000a0f2c11e801d047e00440d483f12ed602ecba280ad03161aec4e48a0f073e034ca4b8f89111a0a04b9c40ad80f209fc137823f04825dac05689c313920ac40acd0c110960d62056c7d5000a0fc4bb580ad111e00740d48011017601e4137823d047e090406680d32e6e292c7bc93df1f11034e13780cd003a06a400880bb00f208f411f8a0f073e525c90182831f1102b600e81a9002202ec03c8005079609bc11e823f120a02b406680d1292e029c2218f89149e0a0420540d1800a0f2c145840b06ee2832056c90511ea00141e5826f1386272c06889c880f300141e5826f00f2063c4ee83f12ed60fd44e589c9137e270c10e818b015a23d448280d1a72e502a056c18f00f22774bb589c9113e034405683011096271a068c18f00f227744e1826f2ed627241588243048243e2056c233031e01e44ee800513860fd44df8241047a090c1e589af003a004405d83f113960874137976b13920ac40c5815901a603440b881b9015a21bc46d88b310ca229c11f81bd04d2350c9578645060a0ae4888834f21910ae60c7800500f227744e1826f2ed6272415882410ffe4432134c18f00f227744e1826f2ed6272415885ca837b08f411f82410d9a0b7482e8a8d069e557c13441b99eee3e640dc8135006604647e288651f4a229c917417184de056406880d303ea063c002807913ba0fc44e183f5137e5dac4e4818b0562272c10e801d002202ec4d783e7079608f4119824106ea0cc41c2840b138e23fc1ae88c906020c0c0b88f77037a06e47d382e300664e2492f4171831e01e44ee800513860fd44df80af139905661f38399031e001403c89dd07ea26fcbb589c903160fc44e1844304de0ac44e5821d07fe090c11f824102b2271c0b890c31ba2443c1a981f882e309bc1ff823f048205c40fc835506a243120b8c23f0482372c1a78dd282b3063c002807913ba0fd44df976b1392062c1f889c30886272c10e826f07fe090c11f817106d6274c0ac863903f1063e03c826f019a0f9c00283cb003a00440c783f12ed60fd405d82b905c227841d489eb0a1a503a1d4c00507ea213c4f9839b28f50bb615880cd11a6241417642e187ce01e4002818f07e25dac1fa801d002202ec15c82e12ed6283c0c580050796199c32a86630cba287c42a8fd114250b861f38079000a063c1f8976b07ea007400880bb05720b8421683a9120910b600283cb293e29621d4c26f019a223c901806907510b860538005031e0fd400e8011017609bc12092668573064413780cd07fe090c11f824105161aec4f48a4f014e0ac42218d771f323e1c0fc835502b213fc52041918442086c4f4418f80f200140c78221043629d41f789f4831f01e41f38005031e2974ba383e907c62a9c4fa818d144e029c53a826f019a00141e582b9240601a41708905113e0642170c005079608f411f840b06ea0aa215ccaa713ea063451380a7000a0f2c444889b032323040de418f80f2289c13780cd07ce001415882b9031606440c789f507de29d41708887111a233448182ed85da204cb7342e1800a0fbc53a826f056226f406683cb04662abca4f88fd11fe233446482eb0de6527407782e10056013c21642b984de0ac40668443057218d455742b984de0ffc121823f03f2056415c84ff14990ae611f824105720d441aa83992189110e13782b1000a0f2c46988f508370bb440c940a857300141e5826f07fe090c11f8241075a430c47a81f906a60e64887428b800a2a7450840d581aa001203cc3e700f20a2c4ed87d504de001432a86630482270c37486d709aa442c1f482b113910a2e4e693f3139600141e589d70c1214249d4407987ce)) (q (ReplayFast.packedGroup 6 0x1dd40c68c7d16be326414582ed29f2337a145c82b10720a2cb098cde8517087431e8cd50f7e0fec3208cb90c7e333c319877f109e103c48288fd11f623b44ae85d129560ec426784d3188a0abc8f893ab15e5057e0ea81b90322063c1158ebb0a5618f466a86411972306c31f8ccf0422080c319828b19c2055c1f783e90f76326463e8849032653e466f877f05da0acc1c38c6114e2057c480890511fa24e447d94f10b3613442e842ed842220e41ba837906de31820c8c18f0bda080c10581911d560a2a0c8c83310565a0a0c7c5ed04160644722818e845717b4419882b041608ac17688090eea39140c842ed84560fd40c88153045617b41fa81910eea162a115c1d5037218f466a85ed0422080c10588390c820a2c0c78157045607840ef8c9925b6162c192876f0662337c1b78c6106f23884711418d831a064c5af83ed18f908560ab822a83ab06e42f6820b0c7a075410a81d502220bb441e882b0c820c1403e85210e510c161088f4885db07542f6820b278a04441088f49107a20ac17081010e510b8601c955500fd0ae65e785f3178d0ace1088203030109a600a807e842b39140d741d583aa16cc5b641d58b6633320c7c1b90c7a06bc66a8ce10bf23312088c18f029604420d7c1af0c0a17bc66d41af999617cc661418f8222054c0c84111837217b4101820b0c7a04440ef81d5042a09a40d78b6110660a2c41585ed03aa1bd415988090796201436681b9031e064441c82e112fe2d2c15c85b516c50b860dc828b032217b4419822510b62d2a15cc3a129b90ace1458775032106be2f6820b040604440ef8215031e18f40dc828b032217d40d787691db506be2f6820b040604440ef81d50c7a06e410a85f519ae1bd469c81b5035e09a41458191106620ac40286cd12fe216c64b42158bda082c101811103be0a2c69c81d5037220f410a863f0c7a190460d8cd519ba2d7c37a81b5035e06cc6be82b30d9a22fc1198d870b8a171c6c68ebb0a8e006c1f882bb1932264c63e93b712fe1c5c62284cd05fa096c6a042b38bda082c101811103be0a2c1708190851706e431e81bd19c233543008b5e837b0b8c5b285f316b9044669c81bd0bda0a2c15c82b30222384a159c5ed037a0a2c15c81b919a620ac41c82b30b6a0bb42f9961319cd0bb641588390c7a584c66c42e38bea183466d42b38c7e18f429f876f05650ae6419882b0c7e18f4b428804856718fc146c5b30b7e3342145c1bd0c7a190496d85ed106620ac14582b31cd20ae431e864125b606e4108811119ca0a3436b8cdb197e17d42818b6505da397a159c1bd05160acc0dc82110c7a19042e28cd719aa32dc60c850305c6336c30686d716ba39dc176c52502023d22171c5ed05c320cc41582b8856717b4419882b1cfe0acc15cc77510090ace0dc82110c7a19040888ce5051a1b5c66d8cbf0a0639bc2fa852502023d245b2428d983217cc610428b851618f40dc828d1c050a2e31e864125b637da0dec5ed106620ac37681bd10120fd4145428d8b8a155c661428b846606f42f6863f0c7a55f42a3858b032109a62818b610bea335a0c8c1b90c7a06441348607168509a65ae85ef16b108ce32f86510dd506f6376863d0c824b6c0dc85ed107a20cc10a863f0406082c34087ff0dd6078432f86c32afa0f1c2a38d392556096c17e81bd1c5237640da8268837b08cc419820b078e06e40de85c50bea3774134cb3f164e0ac459942339066082c1e381b90c7a2d7460c8c7b188606d41588dd483ab06e431e8641196e32e42fa8b56837b06e431e8cd516be17140da8e2c837306e40de86410466128c254904503aa06e411981bd0c82147c25884a3051507560dc81bd0c82147c0ea41b98c7a190446181b9092d08ce0de8641046638e425a8ff4846706f4320851f03aa397c77684bd1b0d07a634186ea837b20f44158723107a20ac39481e90c8218f40de849704d208cc71c426983d2190431e81bd092e38342618d870a42040423c8d5883d312a425884a3107a20ac3918deb0c823bb41198d88837b06f40f48269094612c42548e3d05173bb46c44269837a1b040f48e5f097a361c25a8eed1c71097e005955483d306f43608df7037a190425881e9112e08ce6b8852083d306f47768e0d0cae12a431f864108a2148471a810108da353a0dec82b037907560ea84bb095e397a0eace69094639da0dec64f0cc6197c6aa41b98c9e18f432092db09324a440dc8e49098e36020dcc4c10986365a0c8c63d03222da45af85f716e5064631e85fb075633120c7cccd16d905c603e87b3055a0cfc0c14159887210dc00592a481e7182491640e5aa9e2a1a06ac09702f6478a069c5050a0e3412068c33b065102ee3048766815b1db43af8668814b1cc433a87db0d6e1d644c09269030e423a03cc0e101ca0542010c67b0ad613043ec886d132d007618b832510e10066068807901a6001411e801d047e09040088021003202941f183ef13ce02ec1cf8395292e3e241409606803301e413f8019047a08fc1208011218241ac141807f1dc9029601080d3015a029404f80ab01e50296010818f04de0acc06880ad014a056406a8170831f01e41378243047e063c8654171804201e41378005047a007411f8241002205c405d81d51fee063e12e884b0f6d05c67bc8f891ece0a04197960682b3) (q (ReplayFast.packedGroup 6 0x8041098106937f275c71889bf0791275e1fb95872acd0446088845689f313e413a41df8452077a4eac25b04961fbc3fc95bf06520f9a4d9c7f11365274e08180fb042d138e271879a93a35a8415349cf8f260c12448c015112127360888452939702b4ad743898f1e0e24b72426f85ca09bc203830505f61e4c34e827a93933a6c23a8ea4843f0ca413d421b843e086c56449c78ada0d9a4e1c3670ae24d0a4e0c319079126fe35f87cb0cd122460058890937b50fc3ca8668936f1ddcbb947cf8f9e19a2281caf90a062bf24dac0432b4926ce3fd830493630ce42c849afad02410a4d3cf6b1ee212ac7b649a583fe4ab24d1c1db24ed26762b385690ac648124cbc4bd08a925f678e91d308da470a3cbc6851d391e4e3cb87930cd125ee6d4821692ef07dc2f449758cbe0c5a4b9c4751a491eae19e87b28f531ea43d583048b3307fc10685990301257e03e95da92bb1e6c18242f7a0da0bda4adc6c30cd1253e0c6834692730c141e4839f0f3524a61db8925812e264a491c3b7042d247e3f787f9060923fe3428b510ddd23ce34286ee8aa701942a948dd844e0772469c82d107e1c8a467c45d08ea479a464ceaf0279231e7f384791fa9230e22f91c89183217405687890f5d22f6ae394ea91672b8c1ea8aec9147226c41796e4913f4394a75489d800a2164608872286d3096c125839f06d212d4334489b8ed6215c4034897833a085a448c01720e5222610381ff03c122060e881c7042d0236081808c90fb036c05c8da906d50bc638191ef007241cc2038e5505e2067409494b5078921d6ac983d907b62c8a438c3ed073e0d221d2c3a5132521be77086ee811b01041ac808d09f121b6340964890bf1a043dc86ee90a3089c93247b98dca216425d87e90f71211634186ee90831fcc1f6483d808a569241cc27d07ce0664a60483382f605d41f8482b9196035604980d4903305ec40bc175042d204e34e81ac90230e14aa647e380725692189c03900b6412c047865706260b0a3ebc0ad21c90e3e42e9317071e1efe194827c8f770fc405f47b9865219a23dbc2650f661a043c44313800a008c13e819d06265d7a3c3c8590e451dfe81e82168ef71dec7c1866d1f011dee33986791fcd1db6846924523111bee37d95f88e4f5adc8b94721a8a2586a38dd0831f620b648a347198402084c08647178f92178a37dcad32be91bde88091628de719f4ac546e9986644f236bc6f10b491b4e16e86b519dd123e35a848e812b026404a83aa8bc3178454146cf8d6e22f2209d0eb082502d604281b3005a02d435ec88102711aee1a792a08d2f3dec84f81b31fdd198e0869575026638aa329c1a10c97067401145a1991e16fc9954501958a140428b8bd08aa71684a3241bf808205cc0bb83f10aa602f40df83548c8715e4a9b46418336429231fcfad22aa129c8a9463d88b6194c239463384ae1bba313c7251dda1a0cb9f45fb9fb217e6b57916b0942456a2fbc22700e238ec10b80d701f217be6fe81de8b970ddc12e8a9a8b8f07fc9fe45c5880a059410b459b90e2574a2ccc143029e135a2cbc22d01b6085a2aac3872855154e00c83f1008237f405e453f918e0612283d46926b113fe0b3818089f3018c02f821687770eec10b4391807a10d21b3c367072241442b590308723154c2aa903886cf413482a4169820a03f40b2839126b6085c738816906ce38ec04b81a684631c0c430840104624bbcab380db26a613e410b83630e72193432b83290fde1bba27cd3ab25de21841db8097298d13d604b821689ab0e6c3d944d3a11a13468c382911e11133e1c28ece86b3040c1ac44cd906e1a6c40e8454849b19e4126411182222bea25ec1110d2d035608880d489770444bae42f182220bc225ac1110d79128e08891f8893f0444ac6444382224e2a1b3c11106cd10b60889484881f0444b2e4169822205a21ffc1112de90fc6088967287df0444b7b43ed82225bba1f3c111246d0f1e0889392875f0444b8243ab82224a3a1d4c1112a890e860888f38835b04440d6439f822250da1b5c11129710d660888df0825704440954357822250e21aac11126510d4e088929c86a304444d3432982224cba183c111255104860888120860b044442042178222085a15bcf3f2c310a2e42c876b2dca20bc3c58fe5100d08460888afb08a906f65bb81bc831b0ecc18490be82233f6c08890e71fb636140888ef31c1a06342348e4c831b3f6c415818d10721eb441e8d850e42383432082110e263a3c3cf9761293613e2108cfdb022220ac0c688390f5a20f46c287211c1a3bcc3208cf90f3e396c74792e51cd63b5467885951d0102c60d882d90161080e2d98cfc831b0a2c7ed4111860a0c1c0888d731e8a54dc6a741118422080c0bf82b71a7e19f418381111ac6256c6ae872f0a9e06343ab898911623f6c15b8d3f0222358c62b8ee71a624a5c6b5418d8222358c4ad8d5d0a9e0632183c1111ac608441018f451a9e16040bf430589023832176c731069e4fa49389524856f3b347ed42b38afe540a145c1110c4e358a115c3a7056d082e017950883ab19f4b3c41b98d521ab45904191a51a00d4768418f86fa375a069c0d319d1063631f85bf02bf16dc67d4111837217b441982110406082c31e811103aa306c66a822b0a563aec0c781910796057c15d8e9110b6) (ReplayFast.packedGroup 6 0x1b94371885d020e0c143c4801124de5aca550c3f70612587a22cc06f15423bb422c96b2954301bc116845919625acc341843b02fd2a7654e8b170c062c6254ec6072cd92a5e5f085ff16390ade15b94d8944308b490c8bda942b0fb43bc49d18c2a2c721ffc6e50dc627841ff86690d431e54350416b82d6288240bd0e121320a148df462785120a3c83242798e0609e222cc06f06b2274408080ff01f228542e28627152e38c49988459107e205c9328a9b9b4a2f6a22cc9d101fe03e40808a1500de189c54b8e3100e200e4394882d042e27bc22c939a952f0404548c859151b1ca4380863c950f040452c49d180de2a1c38e919b13a12a1e0378a870e52216411691a713a92a2603b9265246229d2543c06f137e1c7c873851d00e2084e109939a811b5b747bc406f811a1c92015c02b00dd2a165908b1106f22c5222cc06502ce1162540ca9120d102b611e80ac82430484095858c94f70b1c04b926485a30b4416e8fa294ef446416890b494eb01c471d8a738ca60fda536c64d0cb21de250dca1b1f2d1f461fb83190fa129466d4802302420602524ca4914a22cf41ea8b5494d31b2418246f7ac1657521dbd12f20f20b6c89e408d876e023442e83590dee4b743448a688def0edc0818101011a217428e88d326e61c8c37f963119525ac469d846d0dee3f34ae18210876f0edc539832d0636267c536808d10ba0d64ad093f726e60f145304a73876e08f404687af90ba431ca7087230f5e1bf40564a6d811a21741ac839114d356bc39142d79f020b5c83a4a678ede54da532cd791c1e0b746da4a638c9a3732530c2c50586193c00680c494bf09dc53d827494bb054ca9f42318c1648b2046c359011a4bfc11896b2948f4bfcb594a0d9f5244f416f912e933f267cb56931a811b0edc118851d11a602346548d3b2d622834a60846d08f21bdc22a864d24fe28c6b46915a941b03ec08180b7017207144e99265137236a2046c3b711a608c404780fb020628c4046836b141a030a046c08f01f6040caac808d02fd28c604782411b52283602296b2936f373c70782d11b690ede118868f241a090465893ef045a024c06c8a31045a28349a642318a3a0d6411892ff007a03149c0939a8463041407e823108060404347920d076e085c1d98a47007e541421c8175136d291e080868f241a08c420183b7020a03f428e926510e64e6a118c101241a0d6407e81050d1e08c452388d30482276c1fb8a5d1c76085a118c3590462594c39c4a5d8d1e4834a708241273600fca8294cd1b52193432780df0589291e28e9703148d29461e683db1691293e6008c6f07aa3272526cecd08e529261ec83df07a631e243ece552942023c43e9092918309c4460435994920d62523c2c50586195cb2b484590b2201a1cfc68b24fd0d661cf8a4700fa0a9c1cf8359000a1c9469d80fb0206023cb3787232d6649fc022864f0186412c9ff826b06d648f40948022873f0d6403e810b0d1e0a9c0028a250d86041c42f871f0e3a5acc341843b108a49bc1a4800d073e232c1368dda93df03e407f93091e2654ec4f7939e862729348a342f185e20c4a526c4712281292e6e782cd1b692896a568a2505b20b4c83549d793ae0b6423d908893af11ec7da49d58c4e38c45b349d18c4e116a4dfd41b14a1257e8978fa905b241e2460c6e30dca09644e7468f8d1e41ec7d582dd229d09ce11e885d0556096c12588c10d0a1c741d08305075e1e245a8827287431fbc35f86ee84e70aac12d824b10ba293c005801500c609cc4658fe5074256fcad048c1847a2174a7590c7113e1a24460435986b24eac525807d045a257c11e80432b7e275c19c868524b60e644e8964f1cda27544df49d7808656fc11e872511a64fdc4e981631b5202dc4ed89e513ad292e1ac93ab149601f411693f10216036406b871f149a0a9c156838d149d0e8671893ab055609f4b2783a1137d296642c80130e51294e42c86e50e0929466e794af1af1293e12d824b04fa46b43df44a18c7e12e42508fae949b08f41cc82551ce9292e1ac920d149301f441c4929a1f644f416b8fa886b30d644948a4780fa291677696b2925324a41ac4a0f88f64562494c07d045a4fc465880db125120e676696b286b30e6441c9353141e2de4047826b01b6101c1208725055a0d640218f58941f20e406d93f09073283c1cc95150766412c32b9523045a01f4a7082ab27d620e2521ccc5245a3252520c6791d8d01ce07f8072947f33242df8cc494770e641a34a33acce0fda518c32f02fd28ae04b95ba832315c40c84a278b3a0c124e0c9c107ed288e04b82c8944314e42d24a1fac7a05fa50ecbb10f7a2faa2e3c5c726e1286e02081828b8f036406b8a0d0b8d2856ae6946a942738ac9b8407381f2048403947cf87921f2c3e74a11812213c2507c39900fa5b3a506c14f1ce927e61f683ef0b1927d625a86ea93e71e34b7248979b52225a4bdc0f901fe00e471d80b712f5248e491842c9253232c494941b01ae085a4f8c7890f59278642c89e1060927b6152805b13d902763778ea30d8202724f7c0b71902418a4f6c2a5071f099441d838e93d31e9469249e7aa52163a3e8c7d12b95279619083c90342067477a49e387e2030a460c6fd1181278625e84570f22376a4eec3ef2649276e42c97348427265c8d68454820f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9e5918b1316290ef630886151a110dbe18883c2865316f466f42a3877a0d2213ec6f10b4d09ce21391a10b2108a61148e9f09563a9a114c4c5095a3d32109d34313864d441b34133a99604ca101c58902564ada0ccc5b90b7e080a0b8c12b0945021e42e80868267263c302860716c9021e3eb872280df021cb25822d010e01f4109806f026651ec38d4133845a021c03e821300de1c6c0998213010e01f4151885d05560ab4139819929d6227c9b99691067e5202099c2130652021e03780871726021c03781332b7a01bc043822d10ba59ac114851d2df605c2114d37d045104ce03782132ace021c5c48133170a0de45cb85b314aa2e3a099c22d042601bc099827d00fa1c6a194c07d054608b42e3427d810e01bc5c9806f010e04ccade41718b6614645c74133842605c4099419980fa0aac12d824b055a08b471888ff04fa0f9c4058eac8267084c043806f17260ca409985b313e62e3a099c06f0426559c0438b8913ee2e6409983cb07a20f745c38b0f080606640a588dd2226274a194c06f0426021c194436b8dca21646ed8259287d041608280fd042d0ca642e872908e21cd44fb427b90b2096c125823f118109e64de83048453096c125937b2b1e0ca2109c39d010e01bc1cc8fa08267021c03784f301762e2a06fcc3d07a2301a061c73d026502b62068c0e810f021c116827f04f2037c15b80ad018653840b295dd064e0dba061c27f010e08b410993ab0e06036c9f792dd23de010c061421384ee298c13a40df870e09e4109808704fe01bc7f0827b01b64fbc11494e10e41030e06f80c284531c0c9d582291c62204c72a427b84f209fc12d824b045a021c13b84f90c9a568493f96b284f309fc0438a472c09084e109823f010e09fc1ce82b70f5e02b69bf80ac845309ec11494c0842721740439605047a0e7423880872c0a09fc53d8723015b32c4b6d80472699021e056885904fe01bc043823f29ea09e439487230a3a1b94371885f2df6084cb0d8721105e26f2109c789279d021e13f80ad04262164038806f1b4a05d40bc839d2c8e586c04383ff0e460dac873951287ff20dc8cd872086d7216439183ff21ce2e02109cc7513b505a63c489f10fd20c12056c16900de09fc056822d00e201dca7a821306d65224b0d436b84fe02b4116807100ee53d4109816900de09ec34e872082d309fc056827910ba09fc05694f5047e1ca43918e3126624f640b493aa84275bec34f89ee82d7591c8d2961a815b02b4037816b106e1bfc380919b04265704b0d421384fe369497f939a82d702b403b827f00de05ac1b58da50a3a31d410980c482d702b42d0923102d51686037883b105a234c394961b0a3a38c4ae0416b815a01dc13f806f02d631d406291b3042753849c0872082d702b403796472c3605ac0ba807700e208b432e87950b4e14e47158023042e068453a8e3b0b420bca0b5c22d00e201dc056806f2c36084cb2381752b821154a70909102d603f48738c81042e2a240118e3b034216844678ff88427084c4f7d1a713de46ca056caa70dfa1bfc1ce90e5015a3692553c85d04fe1c8c63a972a94f709fc391937f2c0929ce7f682851fed296605b80b90045292eaf68c1e86d709fc525872481bf193432780df2ba20dac1644a4b9b4a1a14b20422984524eac06d935301be57441b5899293af068493249d5965e0f7461e49cb879e302244bc39d2745202e1ce814b222650aa2d8c83110151036afe8c3884df213c2064103820609bc61b85b1185509be13785ad1859040e6148103184d053e0a78143004521f60ce8e5c8faf1bf437f89ca8e374864b0d46f797ee304c1bb8bfc8b6b40f453944718dfa1bfc3eb435984b609dc189c24b065109be2dd81038b6a309204ed643185101be1ac806f013a03fe97f8c752d6503ee63883d31699027638d86f700de03fc37286e310b211c404e800506b20c4c38e810301f6225c9d593ff10fa1f1c005826e912f3bb4a5096c3112e0b3487f84791dc9225e83e84791d951c6e238806f1dda1bdc04e8f2e8def01bc07f847102023bb4548431394b203fa178c039112e008a07fc47100de3bb4b5980ff05e2292c238806f1dda040401c8e3113aa116c02e89ee85e311c403780ff1dda0274b618101062503fe238810101fe027403794a105e24d4a238c06f08e2027451286c32bfd11c6037809d144a26fc23890e714f64e6a238c09d0e36275c04e806f08e2439c8a08859144a26fc8a686f7154e29ee07e81050a3a01bc361970314f621ca37bc06f0d864df437b4471813a01bc51286c30dde1a0c8a0914d08e21c6c28e9381154f117c8a1447188e245320f1c00503c6079401d903c950f17c43058b1a948b0f341ec8b3e93a318244e843bf877e04b418b49ff83ee5ca2331c349297a0c5a22ccb3713fd0e5eb1d8662813b027422c885d072d084e2269308820f368c128409d813a291404e806f020e416464084590202084a04ec06f045a0274341950508765b2a04ec45900de041c54389bf2d6608b4640807701fa29d410b81751b521ecc340809c950f1164037810720b23204109c85d0425109e2c8858d0392175c3164213a122580421341078426041c522ca4500dd084e5438107820e01bc3ff845900e2084c84893ce842701bc873845910ba14744df8212820f01bc3f784592d8e) (ReplayFast.packedGroup 6 0x2c940548ace90eb22cc1ed8aed079a2b9a3d5ca4f2b45147643a87ab0982147243ad1c123ba12a48e8477190064f223b0c7610ee219a2409c58d0b3e2d9a3d5d1bd095e46e237bc3f10179181e3fe86ec8b77552cb594451a4b21b1a20cd25903050f3e37b8bb687931ab461d4381a67a0d5c98f43538702239c957422f845e02bc0558ab6845f2d640538af083770f8c5304185adf611420b4c183026a291c1a986cd045e2e943d9874b0f5605a45c98b8910aa0894a3d8b9902962c3c1ee860d152a06ec5c8832b2eda2e1a0b4cba50f661dac1e48ba50f66060c19e818302960d4c5d287b30d02060c19f95c7030a106400c83cf02d110661178a4710ea45342408ef8879f1b0c0608a24879301bc1e4422f845e106440983c98dda0d4e0c1814b03060d4c3d9833d06a61df45de860726162eb498b81830f660cac1e4833f148e00142dd8b93172a2c3c5c48b87079e1d3c5c5460786a6060c3d9833d06a61df45de801903061ecc19f8a470b76228c55e45bb9a76286c3474353944216ec523818306a62e345cb4353971e2ef400c81830b760ce41e58b85148e04d498583530c0e171410c89e917d22efc5908bed159a0f0c42a949f14c6029c48281f12c7d27a65d48a1b13d12ea63d296b08c0f0f2c5d48a852d32054c19e86c7177e2b345eb860727d90d4e37483532cf52e3619e86c68b77291c0c1930b171a2f142dd4a21948e28825e2c415133e34ec04f833f064e054c36383c117d22f5c5df8b211766181c0c59432971b00145de8a4703062eb450d8bc50b772e4c5cb81530b762e325e2c4150d1e0cfc0a986c717d22b345eb8bbf16422fb430383d927d9286e5c2818306a6023c1168a1a8aa7154c2784bbda9c209945d245ad97922f142d68bc2957b2e4c5c48b95157a2c3cb838b98977301bc57741858402083c0c24baf80de14825d6c241170a060c9f792c10082023c6d44ba58306291c0a9941286a70904020808f2a4636a41a94b8f948e49345ed4b8583fe4de255fcabf1599291e52382b688a3196c2288f470d360dc25bbc70d16ed2db622b801516d92dfe3c6845696f301bc0604b7781ce0bf25b6c06f1b62115a5b4d42d0cd12d9e2c685910b3a4cfa5a3c305097a1e6a5a2c68925b919c6338867723bd1d6e10382fc8eab04a418b46ab8eb619143aa464badbe47cca1743e7a50e3f842d185a50d3a57420b7ce4304ea172413b816f29190f0e5f4851b15990b061e183c50582192a0fec3e7168a2d1c35581fc9517177c2c541fd83fa31dc1eb8cb2885348cc545856308512d769af8808968f0f9c5a286ab168d2d563b287771bc92ce6606922d184d2b1e5638bd917720bbc5e941fd968e2d4a0dbc1b7036240ca0e9c20503f907260e981c9042d2a9e28490e88e3745c4234915e838b544c096c1cf038a085a094c12902590d9e03786ec8427084c1b3856f0e35077e0cd81de935f2a9c59c41df8c42077a4d3c9a7135e12cc262902e96a3197c24b4b4daada197c7874b498b1a1644af185d31da51aa6b5d8bcb0d522f325a1c62d256d2cfe90683b30d1d1b26364973c95972f2c28a8bc88a83174c2a04aab9a5214442878aca903b21cca9d870910390ebe14290dc843f0ebc10f4a0f9556432a503ca07141e4552503c46f0fcf11d48b84125824a1f9a4fac6c7140d1eb6376885713ea1eb2253cb3f1686129c7db4b43897e12947d74b3f9f6245942599172894f129c8b54b3d967a46fc22e91c6967b11a423a91b685470a8c10f4aa78d5e2a9c6574b39954e2ef2599d39b164f13646c1959a939f10144e74b1faeda1b7a364c6c928823eda364c4ab0d912c6eaf294b08d9312cc7d643b9a71a4c7c40742a38d920ee415182c896333ed480b9187225645640d887db0f95118e23d8462962f32ec8454b15983a5d3c60d4b138dbe5db46a847178a761c5a588d13f201615c48984afb975e2ee41e88bd888c7118c8b04ae3998a2bc428d8cc695a72b4c8c1416990ae05a2569c5650ac2455a562d0d722fe0a148434a89951245620dcc1b916fe1abc58f46c78d8e44ec3cf913e955f379417d4aa78d5a1aa45df49f58d021fcc4fa4a89a1a20a1483e4a7ba9ea016ca7980db05f129d632f963287374564a089088810f01bc00c808683fb07f40ee428b87360a2a531c3d923e1121627d848493e307fcba049ef938e32424edc0051b1d1cfe34d927285c7182c171401d8e7e00724e9d4ed21511f2e2b896748993197c2644747938e36da1b7c7cb06dd165e20385968aab05942aa43bf8e8e0efa4e3d6150031270e2e985730c9e127400d86510a8926f637286e300de0064334431384b60c4a4cec55d2a390db61b68e1a8c7f3fb47ff82cf1ecd0ef609983bd16d11286250863f22ca12b47d848ff93aa304a469d07d22b60b747d648cf9fda406416e8f668a0b331465a850515e123064ce9196831f063c62c837b1941204e43093189017024c04b83aa8faf166493e47af8b1a1644310854684d3003413440c38e7e030a39ac0051bfa237238dc557138e47fa37fc6ff1f6e4e747d846ff8dfe455426291728dff12fc25c915a8c2b0db47ce46059d9a0ab22e3c3bd16fa183c5b445a197ae2e945dc451d89564732096c12d042d11c670784c51af1057e0af8d06881b001471543ff96a60dec59c43e787ce2eb41ee83cf1769)) (q (ReplayFast.packedGroup 6 0x90e18c8387073a009c2a482430ff6004c3f895050c9a19444d6895c84870e541218c4306320e54013857302ea0fdc03b8071045a0bc41cb887d0209090e32a9504804f01dc0ba8585045a162c1c38027000a14ac29c8e2b1cba090ca9589d72a5114ae2c2858b0372090e7668348837354ac1214027870e0e541ce85850b1614ac03e817506ea152419683190bea14d429c802707d606e459b8a0513be28044fd8a030a2a17320dcc9ad00ee38ac72e81b90b6926b64d6824a837301f4116806f24ca0fc404b90e7241a06e4844912b202e2f047da91850232411a0dcd5b716f606e22daca2322fe421c8948d2d2029009e03e8027037a16d24d6cdb51bbe366cbab8e088b6b26b42da4027966e277c4fe8a01004e28224d6c24b1b8638746d697571d0516d603b8e2b00e208b42da92648beb0c641968387073a16142c5817518661f541f58a7b135a26e42fa49ad905a20d4402961b1dda26fa2fac07d0a9201bc4d685f48b2f01f42cb45f58bea2dc48c39089225630d480b4a7b80fa2f6c511c07d158a165ea79933114f6165c32b8a2298670e546198c4388060fda619c32d070e0e541ce85850b1605d462189b9135a30ca621c9b900fa01dc0388bdb0b6a165c13a8ac4986b075408c8987260a54c2595d7471359090e1218935135b08b429e89ad1cb90bc607c83f105e1140e595850290fb068443e4311ac6a35941884c339a42533c2db8d172516343a5b8cbdb0d5a344c2db8d228b0b161461945f58b7e30d42fa8b70986b16cc6884c338d0e49fca8296cc8f271e4c43d4c2d97ce2f2436a8bea9633461458c914c976b0f341ed8bb498173b0c4cf4afb8ca21eba4fcc9f915f52fde7b184c11eb92f3e26084ab207d2ef67a08f3709663a6a5ccd75920fa19cc8ac4b89a59e422213ec01b0a7209f25bec0c103a21eea5bdcc370bea30c25bad14117ee43fa591c71d2e9626f205dcb89173202ec5c9453f840214fa57fc58d0c3e291c09285468fa31f443164afb9026164457f858c95f31a0450a4a6d82a61324bb945a1a2e2420c147913489f7274457d8b2285c729b4a9785a0837b0b8c0de8b5f16fa17f45b944f789ee2bf427d8ce889ef13dc2888af895ff18b42ea8b4695f7182c5f5480b90160542563d09706952abe5e18afb158d1ee62f886091a050b3637187b884570b341154661aa8e2f3a171c2e30cc11c264e38aae8517001414540a585aa0292350c7090d411d1635f874495532124b744a65937e29924adc24112b529d600c806f1551281600c806f14090bc620182f09273100c49c485f847e217a415d41b10551ee611f87b886d3090c1b44a53ad8a5a62431ca530e490c4653a945710c62572160c3110581140e61c8c2f0c022cb2069caff01a6140a5a0c3cd1681034e28d80d2962b51dca454a45948a302a56ecbb72eda0ee2331d21b0cc52b5eaab80c128960c5a289cb150a265d3c2888ad68a272b542898c34950b209c54245ff96f617fc68e4ab3a6ce1aaa45ac22315651e4e30585f116e915de0b287931d2515362bb854c86f70df41bd8adc8cc319845de44eb916a13ac384845698573c648b64c279dfa11a47824c2580b647f25c3cfe1101e2e1a60ccb7f1ce622d2608d1750fba45ba606c1dd09e1302691c8dfa816b12c405a4ba9adf613b45d44c07a29a2d9e23491428daf049c36b467f96ce19fc858866f2159166e2a4859a980307dc2d04bfd80ba3f323a1c69b0e852fde83e9153201e3af48914bd988ea3eb25e7c0192aa604225e5c4bd2a752736a9989cc972b2e54aa64bc5978a11dcb7c4bc59df611ac8a84b95a71a2e523a3d5b501c6039c22943158e8e0c5417a4b95972a5bec32695d8977b33842ff8d1e89af52fc68c42f589ae0bd2306cbef17d21834590412182421eba29fc20f0a7d15361f7854c976f4e3436f880e975b1e7c3a94811902217225d4c449250e55325d2cff703623e225cad38d2df61d1caca82f483bb081c0ff81dc9723420c8b882911e012e3e26b926a971b421c8bf82911e052e1e2e4827527222e1602f84f096ff03848a24b69aa0e1aaa54bce730d41291e18e84c8825304a42074a27950e2a5a208c827082122fe9dd88be8b5f16f42d78d148d43113435047d38bb6291a0e6c17f038707340e182168e8b1fb43a287d28a9b5c642ea8a270a99166e1a4859b22f92d9e33f867d0ce648222a6c3ef0a85152e2a5854c931f059c2d3855f904e2d9a2a6c55f240a1534913475b833617921e0c00506de0f046f2875a877b0ef44c74b67905e20dc13c412f825e3fc259dc0a901e12a164178837107609e20afc19902bd166e2cd95288f93574c8cc8544839712b4262921c82ab03040aa81cb0f7516863e485ea85530aa40b443ff87fe2a120c7c18f0b41291652296a716952bb6a7093da95872b0c473851717910ffe1ff837d06ee2cea056caed01592c9656a80a916592c3e57980a716bd2bb65768cad07be2d3a576c3db07b22df2241c2230905184e099861319c12b9e64f8c6506f2341a55eccdf0b6e333a55bc6db0eb12a563c993da89eb024c27a4a698a12143456a435786ae2da24e4c9c908ee12047e94a638eea4ac2527c78b16fd291e26e82169423022c5084a219f5243ec169912e9437548c53493fe93d30aac0b448e78a1a1424564484190821fa425e89bc9167) (ReplayFast.packedGroup 6 0x1f41c5810100ee077c013806f10e61124a9d84d90c9a10e470c80c50d9236942d6438b848601dc01384392735090e0ef802702d20ab4a9096b283bf009c0ef9469004e077ca02822d0485077e1ca83992d66040407e8175020a05e40388027045a01bc1ce838727363f8458481df000a21f4216838b06f206e48a6901722b2159cb5f438b872231d4097c31b025d077e19683310632248c5cc907103be422480b90d91f6a44ac8848119059e2feca8843798d1e24945124311abd22e5a168c4bd08ad090e6588506845308a45de423f954e2b2a0b0c23f02c1080e7be920c83bf342ca364161847a36944fb414da6ca10fc906864f2c1504be60581b91631035e3f487f3168d02de62f8cc906f2325204cc099093502c619287ce804f08b4058814d01ae13fc05b8071004e077c080818102c204ba0efc0d7016205341169361016e01c411680b1029a01dc4ed80d709fe01f4013818102c2077c19d8afb0189077e05880d7212a02dc11680b1029a035c27f805300de01c403b89db254e06040b28161040a009c238876f14da1eba0e2c747176d035e05b81750162009c06b80f9038a0014a89897a81af02dc0ba807d00ee01c4058814d004e08b403781df13b60cb410195750e3204349e29533018e035c31286ed09fa12643938c8b1716307460b8c1b0d5a47ec220845a840702c405b817501fa01c4116814d00ee276c19680270a92176418c8591135a07220f3c163088e115c32e8f92837736a40c041519dc605449048675240d0546336866f2415036693a82d08163054c05880d90202009c503412f88b60404a9d881d0cba042206cc1830162009c11680b702ea01dca8989e2816f009cb5940b1845a04bc05b80050162083406b80d902a102c6097822d234a04bc11681e7025e02dc20a80b127de01f403b96db016e04bc116806f02a6225cad68181041e06ea058c12f045a02c40f3c16529ed02c69f7807d00ee04bc013822d01620e4406281530b1a19340c09693273502c609780b7082a4fbc03e8077016e00140978027045a01bc075868f02a6225c0c081b9079e36a476290a11f92409c8da8081016106ee3408775062105164f38344816f125403b8243025e133405b822d02ca0e2c2e28145030102de097822d1f9e13340f38243099a100424a810500ee01bc03e877d025e08b407e9265137236a4ad9882502c20eac833802716860e5c2f582031f2615d40dd80b72ee5133624a8243099a10140b281050a711336013806f0a72133495386ed0ffe4b8229cc12f045a3f3a266c12f27461254121812f004e11c6037807d01fa01dc1168471020a49949cd84470222586c364864d0d52031469244719bce37842388ba2892b04bcb674145828a38aa121c205025e08b4a7b41b98372090a1e4c28121d906e6adb83c8825f12540ba812f099a06e419a823d00fa01dc0bc8027045a0c6cb6d85391bce11d458c45398b1a085c0828e2b0a72273422d412f892a06e411e8179004e0cd42c6887d025e1334037802700ee01f4b6d831b073a0cd40bc86c90d522c62266c32d03730e541c384cd092a05e42a481b9063e26b424a8175004e16140828a068b0b1334002849503721ddc3b28775073a01dc038817502f208b4103887d03ee165c384842d144a14ac31689948a572cb4285c5bf165d06e6002807702ea05e4013822d069216345238125062e06e4a958e2b10fa4992266c49502ea05e401383310b221634266862d07ee100c59544cd82f2009c198858d0b220c64038854900261fec3f889ad13664e6c25e859d08ad12560a996cc872f147c24a8b4285f31dd41a48aff0b21080e2f4820284fb1a2ca8240279d9a009c2c2806f04fa01f43d983971dda040407c807700e208b41d98153224206041078da9011e0be46d286c7172e2fb45e6850b03d50ece3d9823f1b4a27d21cbc27d1d9a009c2c28153068e5414328864d21ce01f4116926d2242060499881611b4a0c5c59f86c7172d05460a8818086df476c81381b31f9109f613e839f004e05a401382ac84fb08b40139726817327541ed83d9170502de1d989752bed009e2c28027016e05d40388077017203e4776927f093e3b34327865527fe25ec52c883b29f626dc13e961a817302dc03b8071004e053411689db063202e405b8077045a009c0a680712a0a19548d48573072d02e605b8077045a009c0a6807102ea1614a828ecd0caa38ec8d481050ae620eca7d8a65262a586a05bc02706de02dc05c814d045a47d432a927e86df009c0a696cc804f054c01342d79482422c336908884571adc11542c9a9be4c7c16487cd0bc50b461b78668848756dc5cb417f9fba090c16b4027845a009c0bf94e505a2058c93f864d08ae0bc6613846b09024582168c0272d99090e1688fdc83fb304c5978c3b183e1d3c61b40dd83661872013cecd0486009c2b9807702ea1614a8290e701ba561498a82f1105a20d440340dd86920e1c1ca839d000a01f40388175045a01bc0fe84cd262a2ab4413882f106e265ca9980dd10fa04a20fec4031bc607f470444cd80ee05d4178c22d13c60e74347961a84870cb41e5806f00fa009c2b985ed00ee01c40ba83750b0a08b41ce839504864c545568827105e20ec4cb95332a0a439c327865513fe13342798a57145648347d09639135e1abc35687671a45))) (q (q (ReplayFast.packedGroup 6 0x22021c1c2a118e90dce2b3957306cb4a0c09c4357807257141348957078d0cbe1978f6108ea3d0a197c4770902482218ac27905a1042e08587868623209c49e4309a0a62f3c81984af205d0be681084ab20390bde01c8101078d0b064868432838300bcaa181c084e721849b9422f841a154a10cca25033b26541214125804e0494294412f8076060204bc09710f50496092814b024a0bdc34086e500de1a0c0a9812f0c622b4a097c0c1025e08bc160412f8f661b1c61441258d061a040ce858d0d0a0bdc3d986e50e3e1c74328864d06960d1c092952b04320c2409783050f321ebcaf883f684330d2c21383470b221634a9495d707d20ed48c782731271067634282f7033a01a434087b30dca1c7c037868309e60be418890711602343466480ab01e222344a98903147a3284999841d1a0e0ef410c941e862341c461442f985ee1a0436342f780de0412160cbd91f6906761568168813b1a1404e965105ed036e89c900b1f5244c488f898b227d027606d803d013a0cb44f4409d81b600f44f48685063602741e040db8d0a0c5436180db0e061baa06dc685062a1b0cb6d89d3033a036c15d863285471a144e3937f00860be41518e550d86023c3e383eb05823dfc05f42c184d609b4160866885f3010c34282f923de1bb4183c06f017d0be638196348547010c34293b12aae59445c74277872205a212cd59b08e5093e5d7851e8487090c59688970a15090e59485b9165908b62038859060a06b412c826d2de1084e082872284231cc408c88c8840721344238c3c83fb1b04b1441e78d6e0af20f1d4a32849077e41485b083931a8c3a94199802a003403fc02700fd057e0af81990b5d0706017824e82831d1c407409d8d861e5c342840700de02744374105813a04148738683087655da082d513013b02ec0a08521013a0c7c1988387073207049c694830e1a1b0c7f08104838302ec8738395013a0cc419a8337063e070441587fd10da1acc360927516ea11d48a692990f55005e007801700fd07060f2839d105628944ca852a83731c741b5409d8176439c0dc8387073a0e640bc8c7503820fd43f787710ff20c1c838809d282608bc04641c1817606e4290839918ea09a40ba817902f60d240e0938d01ce0eec4c941c1a1ce14840bc839918ea0d241ce8387105653cc5129071013a0be426485290d4226f20dcc5290176439c1cc8c750cfe0e540ba817902f60e7429083870e3e1c74718905920b6520c4159071037207042c89413013a2b140468a890c7e06cc8118eb883831f440e484e1273506e68388a250cc602744fc939a82830e64170412196ba0d22074c05701d102ee05d814129ce5aca05dc0bb02820cd41538121059a14a2090c0bb02820cd415383850a521c7c25d871d0d02006471886ef0a42256c74686bf271a2e545c287be8177050405d87f30eea14a438e884127aa2f1205dc1410a5212ec38f8681066a0c7c198839509e60dd471886ef0a42256c93a84b5271a289409096052b4e02ea0b0c44d0b5105062dd838707324f740a085292d661c7c9378ecd14be002c00682a3271d05062dd852900325acc9ee927d0e3a1c7c9888399072a0e741c3868324de3b34006800f2c0a232c0a083a1060a0584371827917b505869888e3120b2138c4e04141869221c418b8357264238c2097c5910e8a1632090c36504ed04367bc8e9705223ed2082c521020a2b74b0541058a4213c456e8b12817702ec5c540fd8a6a06f207ccf51123502e605c8cb307be2d4a06dc01b061e264a04bc7930bfd01f62c888810de20482025c04b24dd01de5ff8c1480e3167434d87410f35009e04b814b00e2009c03b94692a2501deabb8071804e06e4038810128d2281a038c1b900ee01c404b8027045a01f406d8173028204bc0f185f70382197432a9533042210f422d40db845a01f406d936080fb025c0a581b901fa036c03e807700e2025c116806f13b603e4a5e83f5021a38ec08285c524ca4e6ca9d8fe1161233ac0f3414d9fc22c22086c241047a080c0b040f9804e51a206dc1b9012e05d406d80f912f604b400240db83be06e40bc807700e2025c11689db073a0cb403b8027045a043406d8a07029a591a0efc1b902ea05e403e807700e2025c013822d020203f408289db093e07240cd8e3b0c82195421e81df2eca084c22c41df812e009c97c842906e506e601381b9280a5aca0dcc09702965b32097c1d9081a070a085c8291062201a04bc10b004e51a404b8a068217042c04b965e821706e40028097021604bc0208143142506e61168097065e287a097c097045a287a091c679278e318a04bc09700de048c03e81011c1204bca8681b914ca4bfca89412f880e3824201812f14ca0e740dc412f82f20e4463a92ff065a29841ce812e8247025c6a284811c11025e12180fd020201f40ef8027045a0e2c5fe839702ce49940fe812307661ecc36380971ce221f48338383192618ac5119412824708b40b3818124ca01f401385d90656001448b8e7110fa4a7ca7f83791b4a5c2c1884097845a0604091807d00ee28a403783b30f661b1c5288e7110fa025c5c785c91b4a2f8c5cb8bbf17da2eccb328b9c83fb077c116839702ce060412180fd24ca01f40808077145201bc11e839118ea0ce4528887d0f661b1c20a80972656267c0fe43978486) (ReplayFast.packedGroup 6 0x131c00180f9017a01940ea80a324424e142c0868b138642d490f872f0a9e4a5c45388ad125a258c927815923d1075600184c7097e03e405e806524224e142c0868b138642cc907854f252e1cbc2639211114e22b44968963249e479c0acc1d906460094ab892b503a902f605e84c7000615a411580a32422483c92e85d30ae60564859422b897e131c0019221243e49742e98573216a0566ae995910232009207cd2250146485205ec55d023612fc00195911d9a42d405190b280cb4124051903a80c3270c2b9843f001a003c5a6404d8cf208aa015c44b0c8e497a001c6cd01f209140018d2522d212ac25980031fa6171407c86b5005655047b7402b8056139c7f4402b930a15dc45388af1fc62454982857328d23a9494d800702323ef4ae985c30922132c23581591fad000e8b484ab22b245a425285c52a5a000c912804501f20914a0285810ae6412490f80330aee261495d8a7723d2023c95940158b2a16ba001c5c501f219e4001952d2a82501480d85732452154408d80152a2254b42684015aa5a3a2c0229469020217642a48573203648a408d801523c205ec0ba86f7038e0bdc13f9510802b544413f8281184a43da001c5c501f2000c00a94692a0a15cc326804d0b5e00ac2c9953a809b04042e640158006171400a802b009a16147aa404d88d650142b9920e805703e42d7859522c10056001856901f200cc02285c50cf208d48b4842324fe501432685730be2112422b804d002a0184032802b0b2e046c2bb848710d626144b186db289900ae73d8f5521e2220414180bd01d600aa2f8c5c5280a15cc00180f90b2616bc01385cd8ad2173401992bb2b6247aa2d7c5690cf2046c39785770a62261449686db130216ba001c6cd01f21714aa08003280a15242b9904f0be23b0401385f7257a17d22fbc72f115a258c92785f5ab6240b22f8d27f0c9a50141c6c38d2a75000e07c86790b8a5504022823522d21ad4211903b0be23b04a3481010a9215cc827872f0b2a000c45388ad114a258c34a8ffb184a0a7ca93902680071cbc33c86cd0bea40b495d8003249d17d6080824514b6268c13496b12e3917c62e2954108d640ea2ecc101037d0b86a88827f05c1173645793050b6204e22e2d169095e45fa07cd169095612bc07c92011d9a42e22dac1190e623aca07cc0f90b6916ee31286232ba516d68b484ab22b116c60d480c08b47046439888d681f345a425280f91d9a42d207cd169096616c407c8ecd0b4615cc2c085492a5a1b347f98ed9217a42dc080950502361cbc326838d2a7642cc2ca8531125a260491d95b1214d0e36080838d0a51168ea9094691db103e6aa0916901f23b347f940f9896616c42da868b08d642cca9690bd280a15cc85b872f023615a46e380f90b26168a07cc04501f201940308881298116d6259927f0b633b347c045af8a9e51322d6c7f50c6116a60eb84c88b4714c479089368b2f19d4397855d0e7624dc49688b113022adc4c245858ae650122bbc8af00664a02039c4bd00e5101e0028406824719e4091456d909615da0aac4bd02a9157e30187b88a5719642954553804e47f213bc33504ed08be41b822e82c31e540b040e181c25af229fc0272b4914e61128027116914ae32887168a4319bc5d6450b90b2210223fc7692d71084e109872888cf1c0412742c789ea0b1a232c465238e119c78f446588ca11fc78d4507824a3a7222ac5a70b4a1a6c22a447d88fa11ec78243c9879242b224cc039074601fa22fc039081b0e6403f4393829e0d2a0e0c3472bae54a2095d53d0ba6197c076854523da04aa091c4b3010a318c24786b509660b740e0860102450e362b994e28627024400c80390cc236a4440428b8072573a0a2d6090da213c4417973a827f56bc09f406384b6092caa3805f00c622020a0c1411d9a1b94a82806f055a04147669505054e0ab448d800b10b21ca4770838d2cd10506037814510060a2c42c86e30dca2a3400c87ed0e3a14840a08313072645347978de32282117c13c8bcb22850e4e08283930c4a1ff4363932a862721640378019139e0a2c20181ad264e09e43a1939a828b0e6418987c10f8e1fa43f786e500de0064371849902a60512189c775062621644d8880886272a4438e86e50dc621640378019054a096c189824b137a1d841f7840c8433079410c44e39836145c5684369922e0da432d44cda28211d48a641bf897a06fa264c027018112f6013814b097a20fc9f285292e2e302225ec06f0937052c06040e5867e14fc07281791bc1039624d832b06ea039424fc33d0296092c20184050802377c6f1834f173e2e8224dc3372c06092a24cc66904e22a520dac1b50ada125601a813d260210ca22cc18308b25cca238c0452b9d116e113814b073a4c5c9238183297a116601387e285730ae45f585fd17910ae62f882b8888f0214a8d443d80860d2a216c627102d109e33d875883d31b040f444078ca64c821f5cbb52b4d0ee6397924a8703009c294426da62e571c10f422d83fe083409741a5841a05543dd803927b9050620386e30dca01bc00c871d045a157c3a3871f271a520c0e28141077209b40d283eb0701096612c845a881b5c8c2c343c18abe168a1ddc1b104850ed62b181b502710ece014829111bd0e5e01c807e86cf56c440183668717174c36f438582ea)) (q (ReplayFast.packedGroup 6 0x1584aa08e04809738241ba820f040202946ef818106ea092c12d8405080212f4193832b054a299402540a58186029412582ff05120dd412d833f054a127a061c0a5097a092c1a7828906ea544c12d84030402082420284011c2a1ec43d08bab054a0ce4a908de30e164caa052c37529f902060378212809f01d403d802280971ec41e740258cbe36a416589d305f6081c0614021804a008417280ed1ade008423b9159014a0b9402587db0cea03b40128021005254842a485b48097047417280a5004a0084076804b0456013c1d38d6f2239013e02795210a9203b41728025004200a40d5404f823a010c17280ed004a04ac0278081027a565c46d93052aba253209ec11d01da0294010804b074e08ac23c911c809f0b9401280a5004200a407681190096118409e804f02a2061c9f49597069a0e9c115911703ce43220a8c5710052057209ec41f023208ec432886b1126260446c81d48257012c07682e5004204f4012411d809604ac01281c901da008405282e51d9a0cd40a8811d027b35bc903411d918e06c408c8571092a04747a584791fbe072c395911c8257012c19a8ecd02a203b417280a5039200944e487db0ad204aa088c4b30535029676681c9065a3cba010c02501da04640e4804b065a0c6c19a8ecd04520294799813d1e4615c4010807d1d320a7416a8f27035212ac24a407d823213140c8402183923b3419680a51e460cd4799802501da04640c88229065a02940e48ee90d6e3b3479183351e66009401a80ed0e620084796804b027a12dc26284ab1e523a64793804300fa3cac9cf8f331e4615c420f87311a9608ec0d481d1038e2534449892d114a542c3468593088a0444792407d80860724052832d1d9a3c8c11483351e66009401a80ed0e6200847968d4b066608f403e939e814b08a401280ed03920cb419a8333036a3c2476687310cea1f6c0d780350ae21f2c052812b084e06a474a898700862444aef939f1ddd06be3ed8eeb035e02941d385a30a9215bc2ad82a11e6e3cf42e981a90c5106d61148ecd004a03b408c81c900960cb419a8333036e06d43ed82f70f9608e217bc1a905aa4d120dacf431eba2fdc33b81b4836f06dc172c1c9066a3b3419741b7845203b401287310cea1f6c0db89810ad21d620dbc2291d9a03b40e4804b004a061c4969597045606dc74d91f705ca3cea0dbc7db0e6215c421381b70f96260c1e9896b2ade3a7c36f838b0b861cec75042299d9a03b40e4804b004a0cb419a8f631e623d0417c8ef105ee1f2c4a687dd112622547ad892d121e4a3411582290dbe0e2c2e1873b1ead0be619a804b03923d8c0128ecd1e8215c40768731065a3cc41d3811d2b2e3a9c46d818700864c144c0894d084e06a41ef85a3273e3d3217bc1a903620b5475342e5871608a414d8f3684731f6c33a80ed0392009479e856f04710b560218b30825700b40d8821081db3b3418d81c901da3c5423b918a81db0c6c0e4848108ea3c3203ec1d10122174ca9e812b01da197c03e42a1aaca565a14dc2df0d6a0214976897119e5079e14d8fe081130b541d3808903cd07562b881d484731f2c10880291df508d608d8532827b19d433d91e4823b06c401681190e620e9c08e813c83ab19ec08c87312af1072601382a125fe00f4074d4992735012e1c18ecd08e6009c08240258666009480c802701d2012c07cc10508e503a6766802506660e0c82b8475206d009619a8333203608d43ed802501f203a42b281b78cea1d649b689a881d30ccc0748f6681f303e419980e91d9a3daa07cc3331d9a40d41998335065a1b3411a901b0fb603a476680f90636407401281c90a422604934892d2a2e400c365809b2ada1b7c818917d232503e60f2880d118206dc2c88b6a804b03a419a8333203608d43ed81d50cea0c6c32487311ed20094370896d12c603e4355879f204903e619a833320360c6c398854901f2548480e41c981d20cd4199901b046a1f6c0ea86750d9a0c6c76689a70392192439886e11ed2408480e896f00622444af041c986661b340748ecd134e0cd480d82350fb6075433a81c90eb2261c4c1891112d61b8435a8f6d135240ba0e4c3331d9a403c07cc33506660bda074c3350666406c11a831b01d21a2c91a822b0a9203e2074c44b066a0ccc80d823503aa0c6c074800305f208ac39887db0cea0b94817900312ca0e9c243823912d226040e486dc85cb12ac80840e98612112c19a8333203608d43ed81d50cea0c6c11584910aa229fc26889691b3e4074934891508f23ac481088d51b22009c41982e50996524c07483848aa340048029003083e1cc411d87db0cea1ad4ab792a312da258c352875289a31f6c33a86b714fe25a4243d269030e121a248d0252082401c1d386ce890f1cc48474309865a0cd42258333046a07541cf86cd101a406c3ed83091841112e0488043004e02fa17bc565203503e607c9008853b1b2c58f93fe846b0ccc1968235054200f414e902900fe017422e902a853b09f411a428380ba01fa11ac32d06663ad4766902906660cb423c902c83ab0ccc196900d06660b7c0ea8f670457009c4da41d5865a0ccc80682d51ffd06be79182d51dd505662af81ae81f302947ff40bd804e0a72032cfb5098e019405e84e7242102f60018fb5097e019426380a309ce4882032cfb5097e) (q (ReplayFast.packedGroup 6 0x12c40542d5809615320e1c04b03850b36025898e8253012c09442cb80961f4a163c04b0a150af602589dc825b012c09642b380961eb210fc04b043d05c602581708543012c1b5429d8096247a13cc04b04f10a6e0258a148527012c4f0428780961ea2142c04b09f1092e02582cc847b012c428423b8096217a11cc04b097508ae02584b48453012c25142178096110a107c04b081d082e02583f08413012c1f7420180960fb20fec04b078d075602592648397012c1d541c980960ea20dbc04b06a906c60258350835f012c18241918096085a0bec46512f9055602e839680ef292403b41378096089c1f8818e824b052cb9940778486272c03b4113977213f2074c8ed2779039609286ee811b012c113877e80c71e2413240378d3a1ed200ac04b004a09fc00a91690006461401b9159253212a48bf8063072e03a201bc0150006461487382b70096439c05d4015811a461401b9159004a09fc61282b7002a405c21d95410c9a2e341b184c702aa3ed200ac03722b2009413f8c25011a46140519161211203948bf806109ce45e400a84d281cb00dc8ac808d230a131c2388fb4811b012c01b915921ce03a201bc02504fe02348c28113051603947da9187098645fc09b8037202d04de02586c102e605dc04a8190806f422401b857104d21b04a39956d0b8608d48bc4113809602348c280e981760ada072c04b0d82217c0fe408d885e13147da96b3012210bc5994025809609fc0be802701d236940bc817b01aa04dc8c2802500060394837818715121314260808d158a20cc52d8112830f012c01f950528d209a41e3864f0d0e12742ed8a8a81cb035409b9185004a03a425f80e50119009601280d5026e03a484496b1036e061c54485672821061e012817d007e09fc013801705ea035407481372d6243646d28bf104ba0e1c5fc413782fa035409b90e722b104de074827f02fa009c1348113026e2b140d5808d0986061a0d5c04b06ad061e074975902fa36940db856701aa4224019843312262214012910902f202345c48bc10e6d04de0be827f004e03a41348113036e159c06a9089004a0d9c5c49411009603a40be827f004e3694217826902260d9c04680d502ea05ec25c9299035e41ba089c0e902fa06dc06a9089004a009c17996c306e606a40d894930119035606a80e908ea2a2206ac113036e03a4072808d005a009406a8137158a06cc0c3920d162e131c35e9518826f05f4873804b01d209fc0be8da5007e0a0c0bd8027026e154c1e3950500ae193c2ed824f018613c209bc0e901ca009458b920d011a41bc3928713097e3072089c1b701d205f42a485690ace044ca818a8881cb012c0be8039004e03a46d28833017d0356860828520d5009602580e902fa009401c8da5004e035405f4025809603a40be8da5036e0094089856901aa02340168137211203940d5831905e606c41b28a34835744ac1d281aa81cb03a409b9089011a06dc01281130ad203948c281d5039104de0db80e9011a00b401281130ad21e7c33781cb01ca2c5c0ea813720ee540408c951e83ab03a46d2817d070e02340db817b02f20c643a482f30d1e198c1dd41cb81d23694013810508f641ba0e4d6d5225504de14282dd141d044e074908d075e461a072c1b701d20234016802505ae044c072918722f234944cc40e5850a437407290d482274224846908501cb1e7c4ce4025836e0394019802481cb03a413f817d211211d4234907d20fe034e01f8282804b012c069802501d20724179817d1b4a0354142813702262e6487380e4826f0b6c4659184822703a40e482f3036e05f412988af260a0ed456282b3036e03a40be8a890ace0dcc09d81b12736044c8ca808c81a7012c01280e903920bcc0be8da501aa06dc82f90d9006619cc09b8253115e4c140698119063e432a09bc2db1196436a069c1b701d2417c019817d1b4a05e41da813b026e2b142b38ba52a5a4342012c0e91b4a0e7402580e9039209fc0be8da501aa009406988910aa60752069c0e9036e2b142b19483004e00643818b550a4e034a012d483004e0064012870303962d54074817d036e2a242b380d303cf2ff49cd40d381d2009c069906e83970acc0be4025809603a46d2831f039205f401380d502f2006417d82070396084c41287f5078a075401f86870afe00943bc41d585f6081c0be889101d20bcc0db8da5004e2a24503847508be1cd40828d2507763ed20e5c17d112209fc2a99483004e148c50341c981d20cc46d241b782fa03a46d2817914e6405a074c17d04fa05f413f803d004e03a20dac04b0f7506be36081918fa635220c7c22713b5061e873817dac0a061c0be8293050e43620c3d6051dbe3c14144817d80423d4a0aec2df25d900061d386790fbe1adc1f088f711f249a445682bd0002094a058c0b107ed05461a48021068904f67b988a682572c3c60d412380960b1a08ec07502f903b60c78bd718ce2a8c62740e58cf219cc8c240c388ce14a2052c8ad12c60ee2025c04b1bc200841258db5014a0a1470440a59b6a029470a95130d0e3824234848108f637b46a28dfb0146439c93f84e71be6383c6bc81231c0902967048db5014a366c019824b050a0944456857712c637fc6af952b1bbd02960728e151b6a12f45328e091af2012c6f0831d1bbe544c398879f0416) (ReplayFast.packedGroup 6 0x10e401580510ae602442408e17005601442b9809108d21e7c06e802b00a215cc50583651c2e028c07f8d611aae04446b440ff805649fc32680450c6e18d4141953b09aa14d468e40dd94160d9470b86370c6a354c7288e5902021f640888e4b0cc21aac0d4822f130d0246505802b06ca385c7448e85022239940518e5708d603fc6b3405180a2385c31b8091090236cc73e802904690246028858b141600ac1b280911cfa356c23495051c9e19341c6409180a2282c0158e170a5a24bc496893b1302024413e81012a0a19ac06e8db31b92046c17040dd8c7218d43cf85c08123385c39780511ace047c69b4051941600ac2ec80dd0af602440288d5a81bb501401540918902382a028ce170e5e00ac1b28d671ad2153c3cf852d125a2604aa087511ac100ae70b814700560144b92402b8056014623b80908057009c0a3803106ca385c31b86351afe391c72087d90056250c028402b806235fc70b83651c8e051c72087d9004e18dc31a802b00a316c430d402b806235fc0138949130e126c70b886714160d9472381471c82044471b80910c7618d46d0802b1c6613642c88ce8805718ec31c805100550246013814700620d9470b80911afe391c7208d4d01ba04441458e36822312bcb8740dd8122051c0e140919c2e159406e8027028e05746b08091093636ba048c365028e3a1c50580350222398c0488b2705e505761b28e17040200d40ae83ae8403009c06e8475093636ca0e1d7251c2d057633d84c1058251f20a3cde90386385c0a38a0b02ba159423a8e65141604040df8db306ca00d40888e8882bb040417b84dd049d051e018813d874a35fa088c1471216577a06ec3a50063044470b83650e6600c4349813d10ee1f641b5894101ba285c2bd82010f061a2cb9640dd8ade0e0c34c87d9098e18d406e894712da3b5c40f809b0d9625244c381b3005a19d492f82110c92208c0ae8f85138908062b08200827b044470b83650e6604f41b98940827b00c434980610ae61a6416595210f0500c60188941027a21dc1b18581142e5624766878286c700c44a0854f0a5a24dc4589521252e1e0a09ec4c70c2d00c601883c68223385c1d98111006213142ac8e011c2e0ecc09e8111006219d42628433121e251c1d583a91c2e0ecc09e81110cea13141b18df50c6e18d42e98cd4875311d4742420187561a9c4a541119c2e0ecc09e81111bd23b341dc83bb078208041d480a307910ea609e83b30c6a131c1d442019b7a398c6d383ab04021be21e0c57b2a7d0eee030857328d239942408d56877337a4088813d0766385c1dc8e610a5a24dc49888b1128a0eac73195411d9a369c37c8dbc877337a41d986390c6a028c1dd83c1155a333c26383b907930f2472843b98c7218d4310861f07710f06a348ebf1cfa0f046ad43c988d23a121ddc6370c7218d468780a315590ee668b8b6f0daa02a4689806f16050ea61d48cc4822304f470b83b3022237a21d4c6370c7218d4667853519a9044631d848d123224cc296891d1162044494b8ecd1b8215cca348dc9090234f2088c4b30c76123448c894728fa24cc29689630cea39e41658dc52a4215ec6d781111c5e0c840108e1f1c4a1e8ca8042cb8c760eea09ece170a920ee409e85652e3e54fc720413d8a920ecc70b82cb0aca04f4aa08127079238dcabd83a90a821d04a2843c98c761ad4259848d122a25a41dd8db90672057471343bb891a1a9c48e413d8a9215942b4863b1b4254840308d9928d25d4c6d382dd2e4204f472942cb8776159416543c7898a15621ddc5492a8215a41dd43c58c7218d466743c188da393a1ddcebf1b550ee62b08e168707021431d863709625c441c143b386ca38421d7c4751d110eae263947c87531364ba68b512af50e9623a8d9287171c74b16438588ea39921c1c6370c6a12c4b89437388ea23121b5c6370c6a21fc261856b21550d967058475090237a48738d4686c712b4245890b1db90bce22e8e508597153c71f422f9292186a100c8b11295070e6a384791c15051e255848881ff040414540d7859603fc37186e500de006438081af0f12273c13c81470402035c6dd93fb1422095405f4147835e20249aa822f028e052c0e94147835e08bc00c814709ba176c0e188dc828f06bc3c489cf04f2051c005804705e630320a3c363247e051c5bf436383ba05443a184f0845f4b4c021822f05bd0b2e3f6819701fd05160cd822702ce075416584e102890d5e3d08da31e9d0d5601995ab04a50d464b988d2869300e40e381fc868b009c00c807b00ea023219ac75d035d0cbe197839d066a51ec1974335989631445f9832f004e2b6c1a28c4d24c62cd422d8c3f004e2b6c1118c5107aa145c19a4345865e16cc132878d189104be0b38227011a04bc90c43358f7a4f5c6204333812a03da197d1a3189d0cb60b385a513e213c2195c4092d7e0f645a0431d88ea461218dd1851e0e40648bd908b0766462218ac2a710220ab2189c817085a0f22184c30905020a3c87a4305860a0a041478f90861342ec1449068860b3e041448f748097012c40c42f980961d5217bc04b06250256025809485eb012c27a41a580960692179c04b06290b9602583c084db012c13641b9809606e205dc04b01750b4602582d081af012c06b41cd8096073216fc04b16f90b6e0258af885af))))) (q (q (q (ReplayFast.packedGroup 6 0xfd408540ed87ea052c0a880e30c4a037401083750122009c97c80eb0bda0544ad28d3b15ae144c332859b1671038e1fa814b02a203740108091004e5c0407180eb8a7e08cc56b40e390b2555c09040e1a106404c615917481bb052c04883f5004e4be40a8834b26fe5c04a188ec9136a071c0e885bb2a42512c06e812924d6215c142917d0d8e03b206ec3f506964dfcb808027041a0b7a048c3f5004e0064048820703fe083406e838701c20b7c0f040e181160fd40eb8dfd0822017c30a40dd80721552048c3f5070e0244020843c8123009c00c8091013305940464091804e097a031c6c100de006437287290e0236fc24b86c501324b44006843f0c7900de0cd82148063009c56a402b88aa114a014c02b00521a0442e806f00321d7c382402b9dda01bc082806f006e06fc01489e9049600c49bf871d0d0201bc12f86ef0d7e00aa01bd23100520244018871d047221740378063030600e4a4c8519006e0094b358b230182555c113845b034a04a49bf876f06820af45578367085100de018885d006e4f62048c98d0d8608ec4f4406390ba49ac97580e304d900c6037825f0e3a00c402182a3017e0084132838f0556467c02aca11049d00c6037955704be1c740148031007226345c7849913d900c638e82a7055a08ec35f828680572174156821f13d100a6037813f020a1eca005c00b08ea382a005c00b1bd1004e00c814e802317a441880e10a3d002e015868724fe002c04880dd0051002e31d8635001632e431c8ccf01d600c42f68091002200a4015874b00aa208440d8815023e004c26f806327ea31f4093861f19c20f5c3f289a112f21dbc66f95fb19ba01bc09541278056004404880310c7218d40058ccf002618ec65c84df00c6047c66286310b5a5d0c3e281271505018e2ba85d50b3a16b40d740138c6a002c0188091002200ac03185750baa331431885ad027a004c061413d8c6a18e466781af024f1e3419440638016018a08fc635001618ec65c80310022174c26c8062801703ac04880290c6a02bc005806f1649002e008824f0052002c2628031002200ac08f849309b2407c0a3411f805204f400540eb812218d40758111804e2ae2075c0290c6a02445af80eb01562c92018c091001600a431a803103862d7a018c029006206cc70340318062367207fcb251835024601886370c6a03fc088809128a63352088c03101fe079401586370c6a1a043ff86ef07421b049e9821081ff00ac08887fd0d9a17b4005874b00aa208440d8637102a18d407f8cd51a3e1f844d08979023e346c23a8714823f18d431b802900de2c1c0558c2e81ff00ac088811f0022002c31080ff0c0e1ff4340806f0e3e1c0414d810514a9044608f8011001604440cd862101fe049c6f784e10479049e22e800a8223004400580290c6e18d466a84ad098a399c26c8146806308bc018811102ba00ac014800b095a131473387fd14f218c410080ff0ffa1a040ec800505c61e3419b82650565044601581450e7a08bc2a182010062004431d86351972331411a811127320814093873d0a8620dcb1b4127840e18ec31a8cb909e216742f088570651044631a8201006208d49df8c7d045e331409a802b0e96206c0f981ed102a3384088802b028a1cf41178543024e18ec31a8cb914fa08040cd8148846b00ac0a2873d045e150c093863b0c6a32e453e82010bae08d43188149847a05245bf4235828a080431a8a7d0c7632e4015873d006200a43fe87f510021c3c11a82d52cfa04aa11ad5831ce505161178201006204d40158635078a331411a81450fd617ac10286351e220ca20a2c1350062080431a822f198a08d431d8cb9078a004443c86310f9a051211ad3f50c6a31f4015874b103607cc0f688151d521d6c670811182222d7a117c201006200ac31c86350b0615f40ae85e30bca20bc1029491199d0806018802b0c6e18d410085830423057466a42018c6e18d467f800b086233520aec00b005212b42618e62827b12b41c24031827a00c4048863b0c6a32e400884d909ba002c217802b02ba53fc2ef81cb1789057600884d9027a00c40488063955a0f12018c13d002200ac34086c100c615f40ae806f0032080401882e48403002c01486390c6a333c0e1c4c30751057601586c12d1e1dd4015406380560044360815d0d02018c39e854329fe0cf42ee800504f236fcb16406380560044360806302bb1a043f9871f0dcd018e0058011005604f40ae84db01fe1b0434080630ffe1fa4002827880c70044015813d02ba136c36086810c6a1b9c388871f14ea0b6c19b806282bb1b0434088bf0ddd051e22e8e58827b00ac2c1800b01fe004408f84d90056099c556411f849e0042088c3d7114103fe31c8635199e10c467d4091801600a426284c31d0d00461b9800b805637a434392592a0a060c0158de90d0e10dc2bf9259005218e431a800b199e04445b780a9004e2c0a005cde900561a1c48d8011001610dc2bf864324b200a4048882f150a03fc06e81118662079207fc5e70bc60814249845481bb18dc31a8cd516e602a40138b06812337a401586432629014631982a4806313641274029805600a46ba83a524b235fa014c13d0062152401585790d0e362c08d852f126e2264a828d2f005204ea018c13d2a6e00ae0188d7b00560114b8a802b008a) (ReplayFast.packedGroup 6 0x2afc1bd8044826329148a5410987d65674ad3410187fa0fe41fd8c54810321749b987030202195c327865f13de166442e8080820301bc00c885d04261eda05ac3dd145d02ce4f8972e809b2a945404045959a2bac1bb8ae080230044a9a913e8023439c805874b002201340228ecd01461ba405a404d8e960132022c74b0022439c80594690ae63b34a8286e90cd60114080803304a6229c45788ab0aee2454441896b1f8e476405991ca8203428c84e84b31ef502d6a8294690ae619ac76680b5213611a485040b58066094c2bb91c508d2475a022c01121ce44fc805804504fa5414026907913863ea405a913c808b439c89e8011227e402c02294690ae63b3483c8fa9016b562489b4045a27e19d4008900b1f5244e4899802d03661f64022404d802251a489f858b0f66009c0264053929e0fda026d5050caa51a42a48ecd007e439c029804d1b52060412780c303fe040405a84f104fe034a080d0e70a525384a8286550c9e51a4766803f01461274a28853d0046016c03a8a9a809b51a42a490e71d9a1ba4134827f016a028c121869706de013492040b58dd2402c83c804d23ba3f2c05a91d0809b402c019922f115e22b4982896302720dbc3cf86ab0fb244e2008c03f21ce09f493f94050202195409f804d14ae0a940a283470202162c09381310212008c0458011028e1122008c3470262008c0458127002224d40a3c23d0181004600893f712ed051608095b1027f09f41a54137826e0ab209ec06f00321d943bb8dbe826f3b345e2400d91960034b6d412d83360642095c18b0562106a077c0cd04ba0d7c47288e3111e22e446880ef052a0b3c1754129825604a41ce8b6282532d8c094877d169504a65af8b630b6604a45ad412b8b7e2d7a094c78d04ca2d841ce8b5f025625644838027156a1464220812916ae27ac3c688530812585c522812d10ae1f1c19a96fe825b08845b28aa9048504ae0138ab516be1e3497885b916b25024a6e81bc8253146c1108853019e1bd4a17864b124e24ac4838a192c2e0dd43ef89f316c9049e0fd973081ef009c00c816724324c540c0805d04d203da02cc60917c10136aa38059009900a601488bc824300a4043411f8f1e0d6206ac06f01a9046e08d847708ea3d7a08dd20709023d02081cfbf08ea3f2207cc9bd100903ae2408e9680af015c27840e3ac46169c106972e81c30a3455e40d580020302026c0570259010665185bf1949003e03780191b7d0006071800f0ec60fd40708027044e052c0008341009a0354020845915ad03560a5822707ea512499c8889153e4cb410582f900720db402d8370809b0fd40a58001044e038c00780270ffa4ce4996803903690006071800f0eea009c000946f020a281a000c00f063e58ac1c3911b0296089c071877507ea038406a81a9009a1fd499c8889032a082c3e4800127fe556432b933108550136007831f2c56446c0a5822701c61dd41fa80e1035203ac0ef9449111205c450d80019a76013407c9085229245ec8938001220903e669d811b01f23fb483d906b020641da08dd019229e44b488581038aae0e9c60140f98cf203e4804900d00023ffa07cc11b06a9013684391772302441c8a5804d225103ae0718027070e035411380e107ea003c3b58775063e58ac0e387eb039206940ea95b92a2a34ec08140e3801e1dd43b583f501c2089c0a588dd26de0de4b2340e181aa09dc00740dda65a4ce444483448017002c0fc40d78016258206ac3f5032e052c06a800f1002089c0e981dd01c103561cc80d50072534206ac027044e189400781b502ce1dac0af4091a01e40442559018801f052c06b8091001e0fd407c82572c5e009c97c80d701c6189404880f92a420fd40a885bb22fa003c12a85ed01aa215c3fb80dd104e003c04880f904aa0fd4013801902da133c0b2813681bb037429485fb2b9e1bfa06ecae3016e290a06ac3f5012203544518027001e024406b80d507ea05441c480f904ae095474e80eb28960774113812881ab0354007809101f2095c1fa80d701c6189406e88070f8615b206ece1906d2057a06ac02725f2035c0718625012203e4a9083f502a216ec8be800f04aa0354b4f80eb0d8214a457a84a1016e44d206ac02707ea054406a8807041e0efcaab88dc81af038c312809110b20fd407c810b01ba035c39440dd812203e407186252a420fd4085885901b903e61fa834a81c7038c00740d781ae093a076c5072719038e1fa819681c30d140e640dd8e3a2a3206ac7c72c1902461cc800e808b111c93c4041abba059401c82de801f010400783f5024901060a583f50082042c020800f0042009c08286e310b20fd40a881e50b76009c00c87d503521ca44318ee10e021dcc16280e1144a1bea020c3f502a2003c0f285bb0042009c3ea81a90082041457a80e080830fd40a8800f03ca16ec01080270faa06a434785130a520382007c3f5004e024406e800f00720114020804302a20d2c9af80e301f25c0444d85bb004e4be48be85ed062250c41ba87d503520c6c98a81031a7651d406a85f915c503560708a430a4a1b640018b8701aa2f52071c09101ba003c1fa804102a24d7c021834b008a009c42c8845020a2a3206ec09107ea009c06e814b02a2038c31281d101da047c082853f28de2b5c16f825f0cb20d240b38342823f)) (q (ReplayFast.packedGroup 6 0x2da044c25700de555c0e393f700865694923801904be02fc0458099062e003c39195f3000206a4ae7839f093616ac19d8549011202443d5900c811304e44499269039a43fc8a99123228202248ad41cd863a00d409c8895121e577c23a9168839300040d49131226644f4805911f0ce212ac08c87ab092a44bc19d8b10838f000409e8121008601bc00c871f26fe38c482c863304be02fc115903d0116089c0ea80990f35008e011826b13a504f63928685073e003c021813c82c74564807915d21a20bb4891413d8e52216403787252b9e0064aab8e3120b2306412c400f873e1bf45bc8001001e23cc392400f80de04f45bc81630e0658c424d802102a2003c0e380dd25b9071e4449339004220c4a5b87030ca2095c1138b152659003e037849b027a058c0a888310e0658c45bc94b700860b7c0e8820d001e19440b282f8801f01bc0218b7903a2587424d813d02c60544010870325ba003c186835b03ce0aaa09ecb790002058c418804300de126c3448b45001e008409e873d2b9e21e406e4163808601bc380883110522de409095cf2b624f4c0e7849b067656c4aa883cb004210743638591185234046768ca116021214664411d82c6047206cc02701b1070e32e81c2838b199c29541a5861228b206cc1ff0349001600280d88387193454b41ab804e06aa0dac24105ad06ce80581b3051e0a247f541b39fe60a047fd4197ad363ea20c6c8e71585060e17c815082fb54ec22489e8815f05f456c80af1575032e5f48b97019606343068bef1642065c5f6806f159a060c241942103e21e144a84197831a2fbc0658b21172e0f7c9798bcc831b2e5c0658b21031a182c5e6418d831a2fb40658b21004e0f0c88a9383177d06563e2861f10b506360378acd179a14445cb80cb1642182c88a9231177d032e0ca8bbf172e032c566800117de0f6c0c640cb832a2efc5cb80cb00022fbc1ed90af275106561ca931d179a2e5c1e583e507e62ecc5f787bd032a009c5664195844614449eb418d85de2f320c1c0cb159a14445e640cb80de2fb42878bcc80d701ac06593b4822f14a4003408f811e221a05dc0bb1d9a060a05dc0bb031a1c9400381172a0a1a1c3638ce30a2a337a0c6ca5d1d9a045c0c195050c9a1a1c36383470696009c57b83cb05fe01a427989a5032e326c1108195120a23f444788ed260603d449f8cbd03e2311c386889105f64e340c682af075a31fa0cbd2310a510656a4f8cde8307045c0c18451055a0adc5e641498c260ef208bca670f6502ee08b86830876439c01380bb030504ae0108314822f001c873847c822b1dd40ab83f502a1036e23d91d4815b149c91c8006814b067c5e2408f919a23b409540638d821bbc37587f900c5020e27b8504805b13cc57a84e915dd003651096070672402c006913b067644fc190911f01b635bc0088ef6801b3ea4494800d22762884b0390fb0d0a0ce404186ef20161acc360802d2266108c342833920160cec89f866f0642447c6af8d6f13023bdc11b9285219902160088b3c80f317249c884ee80e701cc01f914d12364e045b34073a8d2054c01395050d0e3b341a58073073209a2039d5050d0e3b341a5864f00f201cc01f8005010a05ec013803f09ba061c24e804b00ea07da042c049081901e603984df180d01ce003847b229901c605286f280c302e42df80ac80af20dc03884f08093017402b4047807a011c0c1400b80f22692003c195000e45d4a9a81b2800f281c03080730b4201248098061210600cc03991350cfa1e8c4ce916d0e960d1c17f85691bf21bcc1a99511114e22bc4568007022e0454934930512c623a409c86ab0eae0dfc0f1821d284a1924396834d120224140e088e10016440c1b082e7057d01ce03090830cfa0124809807304fe1bcc2bb916d115a258c01985690e9645c43cf81b50d56451c3ed8c112de645ca039c1971e02034c38d4061949a018405e90d280c301248098061006a00b48aa839f1f6101860249013004244d43d186bb224a0c848a3814922de0184930916d24ba06ca030c0492026008489a87a300c23c042b49305130e1aac3ed917321ce281a030c06914990126030804904fa281a030ca4d0093281caa58a0700c2012484191710ce645cc04291750f3e070c8929501131222c4631862f244611a47d88f0105d251640f5915f01a6451c0478073258d070e8b8808522ea1e7c8b980610092420c191914728b21f6c5b4824c810b49645034061972205e42d04049940e1524024806122de1584a0c917480c307148b681c30b42420c77380612ea21944b8c85c30b5245948b98fb1094e318c042848e838b153c92c91748387065c0bc8f0081f703ecb5f41b584a222b44b19501063244920d9c7e722a9065e2409170832b45c42408f0083171524aa893370a9505f605480ab0485035629c9749169d003600680d502e25bcc3418ecd2a0a07a41548ba902f905c6924846f08f646fa06ac00d0fee4bd408991d3090211d478e90e7237500360b88803000a093c1c086e50e3a1b8c06a8217150a057cb0d861f0282257c51081c5001905c63fe87b282db5524008415d879605420a7c167285100ae270802a829315a41da87dd1565051e25f8fb480b30ae45e3805917c905168ce8beb0c1e2f4a09fd5050c9a54ea07dc32b01f502e605c88fe808b) (q (ReplayFast.packedGroup 6 0x6402c805d050609a40b39231008e00ec0c08127134a089c04582c7064a245c0a688cb0d0238c4058408b8e3a01bc00c80590d8e032c012869f0372014a028c08b0b3a1c7c115808d00b20142045c59d011a38c4045408d80b20a748cd89e8811701642ce82650b3e01bc00c808b02d231d407b959b03fe5cbc5608030811701bc00c805901be0ce4ac789e927e601d40238127134a0274acd808d011628ca06fc0590549035e2ce806f0032016434f80672df61c0414e80cf282a27c4b97812f15820ab41998052819f1c7c04140c98ce6041a018c2a5006101c633e8070817f009c0bd8186816f5484a3482ac812f17b46739399012d02ae02c81688153096ca418c44814342041488efe805303f4014409fadae4612026ca81009a26ea049c42900c502463d98030811f009ca53822d09dd022e36191912c165cba044c65904e2070a041c22b01c9020602e82d080f30634037823e80d7052c113811d231a01ec4ed406380c601ac51f885d074633142d987b50f1a3302035cbc300d601b40138af080d728fc662806310ba01ac51f877d192a01bc5788bc30b660204660832f0a3224fc2e485cb2cd6317a035c4f300de4bd4041406380c60e040034063998e1454662405f8126026c2784059804e041402f8399004e001c0c68025070e2c6c02c405f8226001a02cc27500be01e202ad1071f660b4c8a540438f66032a020c529183100de9838b3a805304cc2e381488003010c0008145008600a42f6803700b100a602a8609004e010c2f6805900c601041ce80291211018e0ab8bbb15922f9c6168aab1092088411389090b9e2a7c04f83cb143a2ec408794ef2c2e25fc5cd80e911f9015602185ed00b22fac03585b317bd010e27d808900aa010c2f68a270c222f4c0138ac901525b24060808b1f5603043e28a0301421b94047809100c614040e28e7328f102863e28a6281231f14003808f8dc61b943ff8859071606bc3c480cb020a065a045cb9317762b240548be715561b6442994a5259a001c7db8bd101da2e6a044c0550086289c308819517a5015658e80438c1617b45438a9d004e2ac428880430083010406540438f8a1da423f80430b0e552c2c540438a76009c3e288570ed25b043c580f9022d010601388e70bda1e742df8bdb1592010451389d1163a14d4a04814f17d6086c054927b29be0f9c41b820717622e4c16483d305fa2e6c066808f284501063ce8bdb0bda01ac00080588037006c36b4031804a1b1c065400987320e1c1ce8021072a0dd40a58227004e00c404480b700d205d402a8269008200242df814b070e089c1cc92c5008501ae0cd814e80870e641ce8025019500260a5822700d2009c02a826900824b1400480cb161632ac6468221079a102c482888f147224fc67b948318a500260a5822700d2009c02a82690082164c08080170b7a010c5dd8c9f18e6316c3578537062e04544218cad001206240c98ca70c42053a004ca6b14de009c57481a900120a6445d888f01e202ac64c40098f7a0f5403588b700120a5a035c88b11e24f0c078400984c2091c12487bd07aa1e0447089910f4e1d3403582b5076223d447688ef111e23ec4cd80d701e202ac05082dd0012098ca74893712961ae430c85310ba101ae180815b2965010e2de814b044e01a4013805504d2010496281a9109e022ca098afd151e2a4c6328c830d5e5da403583cd2dce010c0f881f5019224041fa835d116e403418082990066556a045c84f004e089c0a58055002e01a429b8317022a022c0848beb159228745d8826f153228dc47e81f1019a2f4447683b117360abc5bb408b822a213c134805500d20064357804313b22b7c43a8ae5161a1e0413787bd120223f40f788b7132223b4180830305320a5c3d38249048e1d2c0a881ab056a0ec49f08189160e06dc31085ee80870884bb49563018e07c4480890511fa064445b888f11da066c14c80f1059e0b640558c7d07624f843de8d1e8083089c0138bdb0082022c02186af0b6e02446518c851202241447e9769079a22dc44788ed018e0a640788191059e066c9f08d0e808734546558c6d191a088407783cd18a6102c480890511c2223c1af80f504b6031c383404182be16cc2df804118d2321c0218b0525960f34bb38905018e07c40fa895503220d740cd82ff1a22045426b40b78296089c01394e526222f6c07080b70b6616fc02080f3245a34642f68e44816f057c045806d015603c4445888d11c2240c0488d15195631b41108a7128fe102c69382ff0eea0572048c5b719460884ab14089873a052c113802701125394070850d0a12022e58585b7160502262798399140e034c23140318296089c01396472c36152429b960f258a005c02a8317022a00c427985130df629a423d844f23fa0e6a018d6472c36583c0348167044e009c04480311872303c6028a9912420f443de81f1019e033447e8c2317ea23b49738b768113080c2df8c1315b230f406f93a9276a17cc063812d1861015654f83492979010e112822315d5003e03780c100de010c05f808b0032097c81e800f027a089c0ea80890cb22db402a4089808601bc00c825f017e022c04c8227207a07540e393f72b4a491caab95f30042573c090839f09360c5c0e4809101122d12048c00102a2076c9e9818b0a8e163c573815922ce) (ReplayFast.packedGroup 6 0x89c0b5400d803a004400680170676227a00bc02f003600ca006c051001a00c49f9827f005e00441e58017003a013419d8047230a43648c386c709e60c848958731069e0dfc62e8c6d11d64ea42dc89890ea101360268031802e003400e94e1004a48c49ed80cb0b7e294a017c081001a00bc008801700620c8419c80311d9a41c423a8162808b520c041402f8102004419d801b003a4834008802f00de014c134833b00a2006c00b800d0fae0b0c1f183e9008a525c1ff405380220cec026c017054900be008801b003a0914017804d067a233a026c02f048a006c00e88cf001a014c122801b00de006400e817302ee054c0a1804d009e0bd452e8066809b1ecc147941280670074692402f848a006c00e8d25048a005c00e804d05ba06941678033026a014400687110ce600bc8c487a106ae01c434890f303824322017c245026a00ba026c135048a014400d8017001a0074182805d1f2201340178135048a3e540e087a100e23e3a02ec01d003609143bd800d002e0c14029958b115221a438886910841014e00e801b048a3492017c011064a006c00b800d003a00bc019805d0a92159ca818ec50626562c45688e900fa0b7403590ef00a6481a03ecf8d1fa63eec029c7a529a500be00e8711036600bc3bd8f651ed23dbc348834f0f4a0dfc35888e912cd00be00e871105ba00bc7fe805320ad017600e803300ba0b740d2806b1a5a046487a951102760d3c322956080d7007438890df00a646c202ec033003a1c44182877b2a2204647c58fbd00a71a443d280c880a3005c00e8aec8023005c00e8aed00360074008803d0d1d004600d801d0d1e0044028814b067e0174266405180360144113806b26de077406283910ca2060a028c41700a2014c02ec417003a227c085806080a701bc00c801d072201d49fb889d00aa2922028c4cd00233b34008801b801e005c00e801b054a06ac69d401b80de1f8a00bc06f002e00e400d95a5017a0074b5884751461006e02d8017072e011c01c80bd00de006441e940524fe020c060955701862e3c005864d013259fa00bc05b017a01bc00c801d002e00fc61293f3008e1a3c9068083018610e4a828787036a002c32686510d0e014caeb8a3b044e026417c4017817a00741a84011803a1a3a006c06f001a06fc00e801700ea022c040828b2b62011c02880110a3a038200bc00d0356022a006c01b003a01bc040801702ee017400680110e4900360818171001a1cac7e18129161e029cab5405d802e05dc0ff80830e020214277401781061c04037801900fa005c02e807b011a017c0dd405d802e01f404187010102007409389a5011e01740088cf4802f020400b407d8102005c00e807d007a1ba203ec08100de006400e808d09fe04fc0be865700fa08141068da900ba026c7e1407d8e8e048a02ec1d501c1006e00d827d0296402c00e808b1f5244f4898833b064244fc03e911e80370074374401780de05cc0bb81bf002e017404682f50025005e03781bf02a605dc01d806f003607f400b81730032057ca2885a5106e1e442a285df065a020a00dc17700de05cc01d801900ea023417a81b5009e006c0af408d803a24a2045c01d076e003c50640898b12024a041c24f008d020600e808680cf34ac23a817e80b309943904057804e005a02ac65301a1011e00e87248057322400ec02b21ce00749cd402b803a016409b80aa803b00ac0378059008e05a463a9499002e00ec02a8a5500ae0d2c3408ac70a6e0d040339471003a502434d895a80cf01bc015804700b205a402b8155293200ecb998c7506965dbc361862d0431015e02a8059008e05a403794990076005c8cd80d300ba006437288590dc60a4c3e28b8104520b3202ac02b00b201bc0238169293200ec8cd8c752a7638c4163834a80a3006406080d9025d011e02c8051030a1c04023865b0f32015413d80ce808f1124023405580b201440c2802b00de00640449287122e1d2402a86690d8202ca02ac05906164a1c03780190d0a1a04b1089f1009e0d2c04a972e80a300ac037801900a21a7c03384492df655345ca870101ce1b0c15080e52e5e026c361801900b241643778e8d0d0a0e4a028c05900de006415282ab0d0a466c02380510d8641b454281ad0c6501460238059055601bc00c80510cae1b04acd8055212202cc071405580b20a940288ecd0556195cacd86c10d7e1b8c0238a550056003c092919b00ba01bc01e868500321c7c27081af00ae300431681bd00aa020414d833f0b110206970964680a3011c02c82ab23360a94037868500320b34028871f041219a4226824e80a30164152806f00320aac8cd805d2b1e0a4c319404780b201bc00c82ab00ba115c32b87b71c6205040af402b808e01640b480d30056281a023c02b008e014422480d721224c52028c0df008f00ac023919b00ba01bc00c80590d0a4a14ac7909105260144718817c808f00ac02c8a4d055900ae02c802b008e020422482aa81031c7ca9d91ad0101011e015871f00b202ac2248081004a4c5c5ed402b808e1c7c38e802b053a020a028c051262900ae02c806f00321e543cc81b901ca1b0c0158b95055500ae3ca806f00321e440dc80e50d86016452a87990e7e1674417805d00562e5415289e527e604bc1fb404780b202ac02e8047149e0992023c71d00de)))) (q (q (ReplayFast.packedGroup 5 0xc00782ac8007000c00596b28007000c009829f0089004e019800b80060e64005802b0e06014c00980831d9a02dc135938d00be0ab401f8011036a006421295e70695002e766800b0559000e02c8075003a000c783407580f601dc03a805904fe1c440018eff09661b4c7668eca80071204001407b80b203ac001407780ea011c02c80a305e101d603a805902562f1203ac05910720ab202cc3990036002c006805880070e64001406f803a11ac02380a3242501ae5e2819f08e5000e035801d0006181408d400380d618140378003008e01ac05282aa80d70034008808109923ed403585bf00b901ceb4391df2742000a037c06f00c302040068a4a8063145c0184007a26201cc003807500ee018423d91ce80c301d4030847b028e02ea03bc4a5017501d677b90e723be036c039c16d1ded01c600b8081235501be05d96b2809f06c4027401f803a007a033c01d26e5013600e93f6804f013429c802700cd01ae0358129183e029c0184013854a004c1554053803a09ca013c2210221008e0298022802f009c00b4023804e138a00cc019004500b6013802c80d7009c0574067804e0352030c02708e1017601380fe802b009c00a4055804e030a029c02714d1014601388b2809f00643b0404d804e5d22020c027159d00f60138ad8806b009c5794031804e2bda00fc7010e71006601380188027008401e80bd002610d40484013802600d40108031082a00f4013801900ea013c028947b003e4cac36387750b7a03ea00fc021004e006401e8013006a02f4018807504ae013c093804d001601444d28b090576101c00f830f2322010405640518042105403b8061262e01543d9404f80ea26940138019002203740c7812f015a0bdc29484ea809b09f49cd4043803a53aa01ac021017a0c8419d801304fa59848388163008600d423a9016808711d480b90d9230e1aec895403380164e6a009c339067e02f4012817900261b1c0214013829605e420a807500621ecc3638177004e05cc009832705ea02e49a5932a806301cc266402f90ba0074132931726e6047a00dc01d29c1005e57a8116801700348cd8081002e002cb0d4017803a1e1a005c083003a002c26c8724801701ec03a801100de006400586310c5a07dca04882f25c5002e041844d002e01ec00d95050d0e020c03780190872002c7668167003a5384b3f85a7271e0f040e0401b80f601d4008806f003200749fb8977037a455c23a917e802f020c8cd93f3001a00440378019003a5d6c8d78787008e138426c830b009e05940608aa1002e068c0d085030c5a01dc09880731355005e06081cb267e0672008c00d0102) (ReplayFast.packedGroup 4 0x14040800f0026003400c85bf0a1221540138069048600f4305803680330014040800d000630dc1be8b9280270184002c00f002200fc01d80030332015c0418013004a0064272804b0052001424e85db0bbe0222002c6570c9e124c3658331063e00140d34029a0e2018c5a488130b1a578c2ce81b0803300642798013073a4244a2880e08033003c008803b007e004c1ce923100e204a4013837500d2006491694630bda038404480630b221dd40144025873a0094009802b005a16fc018402d8106009401584f309da000c03c9231002601c4007802706ea01a466f8c450d5e213c209825d070e3182015d231002601c4007802706ea01a400c802b2459006603880830006337c5e4803500321abc42780cd0152104a015c5ed2462004c038800f0252020c0ba8375002200fc01d946301c2022403181610b3a00a40278590804b48c40098071001e04a4041870106ea01a401684f1018e081c1ce8019245a02d42df80968033337cbb480348027004401f800b003a1b24008803f0006066459980468023000c03f805b0506007402380250022020c02a80870092032c9cd86c702f202fa008c003050610949cd400b8006002c01c8199060d003e00480108017004c0b48003801e000c008800a8007000c009c0090991003e26480028017)) (q (ReplayFast.packedGroup 3 0xc00f80111d9a02ec0048ef7001e3adc02384d9002610643d9401397b6032ca448ba6801f001400380111d9a000c007802f0026019c41382b721c5004e0028007000600bc0b7962502bd004603589e8801f020c26c8046800f020c3808043000d0026005848108d601940374007800e292c0038009048648c4011800306ea00140058001001e08c402e8c370d5e3ed2007c0411826014403686af1d49000600096d2800f011c003800d800600140b44007800e00740058c0a800f1cac17880058016000c00e80690332003c008803f000a004c006800717ba3f0c59380731f821314461400da4620014040800d2b02) (q (ReplayFast.packedGroup 2 0xc0108375000e002c00e804709e6002442e886110b200043478d2506621db43cf80cb013e0434007807119be339c3ec922c80030024430804709e600341ba8003002200045c54011801a011c004885d0042001c005801d013e0434525800f802a12cc0504009803601340d787010105001e0038083000a) (ReplayFast.packedGroup 0 0xb8005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30677 : (runProg 6 (evenMask 217) (s30677,get4 s30677 0) p30677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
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
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3222,Z7069,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4234,(R Z7763 u116 116),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5354 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2358,(R (R Z6379 u24 24) u88 88),Z2358,Z2358⟩⟩,⟨⟨Z194,Z3376,(R (R Z7207 u24 24) u88 88),Z194⟩,⟨Z972,(R Z4618 u102 102),Z972,Z972⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5679 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2572 113),Z6672,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z392,Z3616,(R (R Z7402 u24 24) u88 88),Z392⟩,⟨Z1247,Z4887,Z1247,Z1247⟩,⟨(R u36 Z2037 36),Z5845,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2840 127),(R (R Z6799 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3842,(R (R Z7562 u24 24) u88 88),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5191,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2180,Z6064,Z2180,Z2180⟩,⟨(R u63 Z3025 63),(R Z6914 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3244 63),Z7099,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4302 u86 86),(R Z7827 u116 116),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5389 u86 86) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2381,Z6464,Z2381,Z2381⟩⟩,⟨⟨Z250,Z3458,(R Z7235 u116 116),Z250⟩,⟨Z1010,(R Z4694 u112 112),Z1010,Z1010⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R Z2645 u116 116),Z6725,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R (R Z7490 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),Z5071,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5868,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2906 u116 116),Z6828,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z3877,Z7612,(R u79 Z658 79)⟩,⟨(R u76 Z1439 76),Z5236,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2235,Z6131,Z2235,Z2235⟩,⟨Z3086,Z6939,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3263 127),(R Z7149 u116 116),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4426,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R Z5474 u102 102),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6555,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3522,(R (R Z7293 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1063,Z4773,Z1063,Z1063⟩,⟨Z1941,(R Z5796 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2732 113),(R Z6745 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3741,(R (R Z7512 u24 24) u88 88),(R u76 Z486 76)⟩,⟨(R u90 Z1335 90),Z5131,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2131,Z5968,Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6846,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z703,Z3982,Z7650,Z703⟩,⟨Z1494,Z5267,Z1494,Z1494⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6211,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u127 Z3151 127),Z6973,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3299 127),Z7176,(R u65 Z127 65)⟩,⟨Z925,(R Z4520 u102 102),Z925,Z925⟩,⟨(R u36 Z1822 36),(R (R Z5621 u102 102) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2535 113),Z6607,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3575,Z7333,(R u79 Z341 79)⟩,⟨(R Z1097 u24 24),Z4836,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2010,(R (R Z5813 u102 102) u112 112),Z2010,Z2010⟩,⟨Z2778,Z6767,Z2778,Z2778⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3773,(R (R (R Z7536 u24 24) u88 88) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1367,(R Z5162 u102 102),Z1367,Z1367⟩,⟨(R u44 Z2148 44),Z6015,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2997,(R Z6882 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z720,(R Z4126 u86 86),(R Z7686 u116 116),Z720⟩,⟨(R Z1525 u26 26),(R Z5303 u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2340,(R (R Z6354 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3198,Z7020,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3226,(R (R Z7082 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4250,(R Z7767 u116 116),(R u79 Z749 79)⟩,⟨Z1606,(R Z5362 u86 86),Z1606,Z1606⟩,⟨Z2362,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2362,Z2362⟩⟩,⟨⟨(R u1 Z213 1),Z3393,(R (R (R Z7212 u24 24) u88 88) u116 116),(R u1 Z213 1)⟩,⟨Z979,Z4646,Z979,Z979⟩,⟨Z1892,(R Z5698 u112 112),Z1892,Z1892⟩,⟨(R u113 Z2576 113),(R Z6703 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z401,Z3620,(R (R (R Z7408 u24 24) u88 88) u116 116),Z401⟩,⟨(R u90 Z1262 90),(R Z4898 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2041 36),(R Z5849 u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2849 127),(R (R Z6805 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z618,Z3849,(R (R Z7566 u24 24) u88 88),Z618⟩,⟨(R u90 Z1424 90),(R Z5197 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2184 u108 108),Z6076,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3250 127),Z7118,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4318,(R Z7841 u116 116),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5401 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6504,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩⟩,⟨⟨Z262,Z3489,Z7250,Z262⟩,⟨(R Z1020 u116 116),(R Z4710 u112 112),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1929,(R Z5747 u112 112),Z1929,Z1929⟩,⟨(R u36 Z2664 36),Z6730,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z446 65),Z3686,(R (R Z7497 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R u90 Z1323 90),(R Z5081 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5915,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6832,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z671,Z3882,(R Z7620 u116 116),Z671⟩,⟨Z1464,Z5244,Z1464,Z1464⟩,⟨(R Z2240 u108 108),Z6143,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,(R (R Z6947 u24 24) u88 88),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3268 63),(R Z7155 u116 116),(R u65 Z70 65)⟩,⟨Z877,(R Z4454 u112 112),Z877,Z877⟩,⟨Z1785,Z5488,Z1785,Z1785⟩,⟨(R u49 Z2518 49),Z6564,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3528,Z7305,(R u15 Z302 15)⟩,⟨(R Z1074 u86 86),(R Z4780 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1946,(R Z5800 u102 102),Z1946,Z1946⟩,⟨(R u113 Z2744 113),Z6749,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3747,(R (R Z7516 u24 24) u88 88),(R u76 Z496 76)⟩,⟨(R u90 Z1339 90),Z5137,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨(R u113 Z2958 113),(R Z6853 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z707,Z4002,Z7658,Z707⟩,⟨Z1499,(R (R Z5281 u102 102) u112 112),Z1499,Z1499⟩,⟨Z2304,(R Z6223 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R Z6979 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z7186,Z141⟩,⟨Z941,Z4534,Z941,Z941⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5641,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2540 113),Z6624,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z349,Z3585,Z7355,Z349⟩,⟨Z1142,(R Z4855 u112 112),Z1142,Z1142⟩,⟨Z2024,(R Z5819 u112 112),Z2024,Z2024⟩,⟨(R Z2801 u86 86),Z6782,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z550 79),Z3810,(R (R (R Z7543 u24 24) u88 88) u116 116),(R u79 Z550 79)⟩,⟨Z1382,(R Z5174 u112 112),Z1382,Z1382⟩,⟨(R u44 Z2152 44),Z6023,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3003,Z6888,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z726 15),Z4146,(R Z7715 u116 116),(R u15 Z726 15)⟩,⟨(R u90 Z1532 90),(R Z5308 u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2345,(R (R Z6363 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3208,(R Z7035 u116 116),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3232 63),(R (R Z7087 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4270 u86 86),(R Z7791 u116 116),(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),(R Z5370 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2366,(R (R Z6395 u24 24) u88 88),Z2366,Z2366⟩⟩,⟨⟨(R u65 Z227 65),Z3399,Z7219,(R u65 Z227 65)⟩,⟨Z986,(R Z4658 u112 112),Z986,Z986⟩,⟨Z1897,Z5706,Z1897,Z1897⟩,⟨(R u49 Z2598 49),Z6713,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3639,Z7432,(R Z405 u88 88)⟩,⟨(R u90 Z1268 90),Z5060,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2045,Z5855,Z2045,Z2045⟩,⟨Z2859,Z6812,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z632 15),Z3860,Z7601,(R u15 Z632 15)⟩,⟨(R u76 Z1430 76),(R Z5203 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2188 u108 108),(R Z6090 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6929 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3254 127),Z7131,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4338,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1723 36),(R Z5410 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6534,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩⟩,⟨⟨Z268,Z3496,Z7256,Z268⟩,⟨Z1025,Z4751,Z1025,Z1025⟩,⟨Z1933,Z5751,Z1933,Z1933⟩,⟨Z2669,Z6735,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z452 65),Z3701,(R (R Z7502 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1327 90),(R Z5087 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2107,Z5956,Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6837,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z688,Z3903,(R Z7630 u116 116),Z688⟩,⟨Z1471,(R Z5254 u112 112),Z1471,Z1471⟩,⟨(R u44 Z2245 44),(R Z6158 u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3120 u108 108),(R (R Z6952 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3272 63),Z7162,(R u1 Z92 1)⟩,⟨(R Z888 u26 26),(R Z4478 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1812 u100 100),Z5493,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2527 113),Z6587,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3540,(R (R Z7310 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1083,(R (R Z4790 u86 86) u102 102),Z1083,Z1083⟩,⟨Z1989,(R Z5805 u102 102),Z1989,Z1989⟩,⟨Z2762,Z6753,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z500 76),Z3759,(R (R Z7522 u24 24) u88 88),(R u76 Z500 76)⟩,⟨Z1344,Z5145,Z1344,Z1344⟩,⟨(R u44 Z2140 44),Z5994,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,(R Z6866 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z712,Z4022,Z7665,Z712⟩,⟨Z1504,(R Z5288 u112 112),Z1504,Z1504⟩,⟨Z2321,Z6299,Z2321,Z2321⟩,⟨(R u127 Z3166 127),Z6997,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3326,Z7192,(R u76 Z172 76)⟩,⟨Z952,Z4542,Z952,Z952⟩,⟨(R u36 Z1830 36),Z5656,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2544 49),Z6639,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3593,(R Z7385 u116 116),(R Z376 u24 24)⟩,⟨Z1167,(R Z4869 u102 102),Z1167,Z1167⟩,⟨Z2029,Z5825,Z2029,Z2029⟩,⟨(R (R Z2805 u86 86) u102 102),Z6791,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z557 79),Z3817,(R (R (R Z7549 u24 24) u88 88) u116 116),(R u79 Z557 79)⟩,⟨Z1392,Z5181,Z1392,Z1392⟩,⟨Z2156,Z6027,Z2156,Z2156⟩,⟨Z3008,Z6899,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z732 15),(R Z4174 u112 112),Z7739,(R u15 Z732 15)⟩,⟨(R u90 Z1539 90),(R (R Z5318 u86 86) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2350,(R (R Z6368 u24 24) u88 88),Z2350,Z2350⟩,⟨Z3213,Z7043,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3238 63),(R (R Z7093 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z758,(R Z4290 u86 86),Z7801,Z758⟩,⟨Z1655,(R (R Z5385 u86 86) u102 102),Z1655,Z1655⟩,⟨Z2370,Z6414,Z2370,Z2370⟩⟩,⟨⟨(R u65 Z238 65),Z3420,Z7228,(R u65 Z238 65)⟩,⟨(R Z996 u24 24),(R Z4680 u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1919 u102 102),(R (R Z5721 u102 102) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),Z6720,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3666,(R Z7471 u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1315 90),Z5066,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u36 Z2049 36),Z5862,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2883 u24 24),Z6817,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z647 79),Z3868,Z7606,(R u79 Z647 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5207 u86 86),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u44 Z2198 44),Z6103,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3063 127),Z6933,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3258 127),Z7136,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4358,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5414 u86 86) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6540,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z284,Z3512,(R Z7287 u116 116),Z284⟩,⟨Z1038,(R Z4764 u112 112),Z1038,Z1038⟩,⟨Z1937,(R (R Z5792 u102 102) u112 112),Z1937,Z1937⟩,⟨(R u49 Z2712 49),Z6739,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3719,(R (R Z7508 u24 24) u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1331 90),Z5116,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2113,Z5960,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z6841,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z692,Z3931,Z7644,Z692⟩,⟨Z1482,Z5261,Z1482,Z1482⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6195,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3124,(R (R Z6958 u24 24) u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3292 127),(R Z7171 u116 116),(R u65 Z116 65)⟩,⟨(R Z913 u86 86),(R Z4498 u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1817,Z5601,Z1817,Z1817⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3559,(R (R (R Z7317 u24 24) u88 88) u116 116),(R u79 Z331 79)⟩,⟨Z1093,(R Z4797 u86 86),Z1093,Z1093⟩,⟨Z2004,(R Z5809 u102 102),Z2004,Z2004⟩,⟨Z2769,(R Z6761 u116 116),Z2769,Z2769⟩⟩,⟨⟨Z512,Z3764,(R (R (R Z7528 u24 24) u88 88) u116 116),Z512⟩,⟨Z1357,(R Z5158 u102 102),Z1357,Z1357⟩,⟨Z2144,Z6000,Z2144,Z2144⟩,⟨(R Z2990 u26 26),Z6873,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z716,(R Z4035 u112 112),Z7676,Z716⟩,⟨Z1514,Z5297,Z1514,Z1514⟩,⟨Z2329,Z6320,Z2329,Z2329⟩,⟨Z3194,Z7009,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z179,Z3345,(R (R Z7203 u24 24) u88 88),Z179⟩,⟨Z966,(R Z4593 u102 102),Z966,Z966⟩,⟨(R u36 Z1834 36),Z5662,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2548 49),Z6659,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z380,Z3602,(R (R Z7398 u24 24) u88 88),Z380⟩,⟨(R Z1179 u88 88),Z4876,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2033,Z5835,Z2033,Z2033⟩,⟨(R u63 Z2824 63),(R (R Z6795 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z605 76),Z3829,(R (R (R Z7554 u24 24) u88 88) u116 116),(R u76 Z605 76)⟩,⟨Z1401,(R Z5187 u112 112),Z1401,Z1401⟩,⟨Z2170,(R (R Z6046 u24 24) u88 88),Z2170,Z2170⟩,⟨Z3012,(R (R Z6903 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z741 15),Z4202,(R Z7751 u116 116),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5343 u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2354,(R (R Z6373 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3218,Z7058,Z3218,Z3218⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3223,Z7072,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4238 u112 112),Z7764,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5356 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2359,(R (R Z6380 u24 24) u88 88),Z2359,Z2359⟩⟩,⟨⟨(R u1 Z200 1),Z3378,(R (R Z7208 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z973,Z4630,Z973,Z973⟩,⟨Z1871,(R Z5689 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2573 113),(R Z6690 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z394,Z3617,(R (R Z7404 u24 24) u88 88),Z394⟩,⟨Z1248,(R Z4890 u112 112),Z1248,Z1248⟩,⟨Z2038,Z5846,Z2038,Z2038⟩,⟨(R u127 Z2841 127),(R (R Z6802 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3845,(R (R Z7563 u24 24) u88 88),(R (R u76 Z615 76) u108 108)⟩,⟨(R u90 Z1421 90),Z5192,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2181,Z6066,Z2181,Z2181⟩,⟨(R u63 Z3035 63),Z6915,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3247 63),Z7100,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R Z4306 u86 86),(R Z7830 u116 116),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5393 u86 86) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2384,Z6472,Z2384,Z2384⟩⟩,⟨⟨Z256,Z3460,Z7236,Z256⟩,⟨(R Z1017 u88 88),(R Z4696 u112 112),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1926,(R Z5739 u112 112),Z1926,Z1926⟩,⟨Z2652,Z6727,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z437 65),Z3680,(R (R Z7491 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5072,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5869 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6829,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z659 79),Z3879,Z7614,(R u79 Z659 79)⟩,⟨(R u76 Z1440 76),(R Z5238 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2236 u108 108),Z6134,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3087 44),(R Z6943 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3265 63),Z7150,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4434 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5476 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2478,(R Z6558 u116 116),Z2478,Z2478⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3524,Z7294,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),(R Z4775 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1942,(R Z5797 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2733 113),Z6746,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3742,(R (R Z7513 u24 24) u88 88),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1336 90),(R Z5134 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2133,Z5970,Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z6847,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z704,(R Z3986 u86 86),Z7653,Z704⟩,⟨Z1495,(R Z5278 u102 102),Z1495,Z1495⟩,⟨Z2295,Z6218,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6974,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3316 u112 112),Z7177,(R u65 Z128 65)⟩,⟨Z926,Z4522,Z926,Z926⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5623 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2536 113),Z6615,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3577,(R Z7340 u116 116),(R u79 Z343 79)⟩,⟨(R Z1100 u24 24),Z4838,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2015,(R Z5814 u102 102),Z2015,Z2015⟩,⟨Z2781,(R Z6776 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3774,(R (R Z7537 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,(R Z5163 u102 102),Z1375,Z1375⟩,⟨(R u44 Z2149 44),Z6016,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2998 90),Z6883,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z721,Z4130,(R Z7694 u116 116),Z721⟩,⟨(R u90 Z1527 90),Z5305,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2342,(R (R Z6358 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3199,(R Z7024 u116 116),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3227,(R (R Z7083 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4254 u86 86),Z7768,(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),(R (R Z5364 u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2363,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2363,Z2363⟩⟩,⟨⟨(R u65 Z221 65),Z3394,(R (R Z7213 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z980,Z4652,Z980,Z980⟩,⟨Z1893,(R Z5702 u112 112),Z1893,Z1893⟩,⟨(R u113 Z2577 113),(R Z6706 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3632,(R (R Z7409 u24 24) u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1264 90),(R Z4899 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2042 36),Z5850,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2850 127),Z6807,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3854,(R Z7594 u116 116),(R u15 Z621 15)⟩,⟨(R u76 Z1426 76),(R (R Z5199 u86 86) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2185 u108 108),Z6079,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3049 127),Z6919,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3251 127),Z7119,(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4322,(R Z7852 u116 116),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5404 u86 86) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2397 u112 112),Z6507,(R Z2397 u112 112),(R Z2397 u112 112)⟩⟩,⟨⟨Z263,Z3491,Z7253,Z263⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4714 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1930,(R Z5748 u112 112),Z1930,Z1930⟩,⟨Z2665,Z6731,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z447 65),Z3688,(R (R (R Z7498 u24 24) u88 88) u116 116),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),(R Z5083 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2083,Z5947,Z2083,Z2083⟩,⟨(R (R Z2911 u88 88) u116 116),Z6833,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z676,Z3884,Z7622,Z676⟩,⟨Z1465,Z5245,Z1465,Z1465⟩,⟨Z2241,Z6147,Z2241,Z2241⟩,⟨Z3110,(R (R Z6948 u24 24) u88 88),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3269 63),Z7157,(R u65 Z71 65)⟩,⟨(R Z885 u26 26),Z4458,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1791,(R Z5490 u112 112),Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3531,(R (R Z7307 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1075,Z4781,Z1075,Z1075⟩,⟨Z1977,(R Z5801 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3749,(R (R Z7518 u24 24) u88 88),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1340 90),(R Z5139 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 Z2137 44),Z5986,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2965,Z6854,Z2965,Z2965⟩⟩,⟨⟨Z708,Z4006,Z7661,Z708⟩,⟨Z1500,(R Z5282 u102 102),Z1500,Z1500⟩,⟨Z2316,Z6235,Z2316,Z2316⟩,⟨(R u127 Z3163 127),Z6980,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3323,(R (R Z7188 u24 24) u88 88),(R u36 Z148 36)⟩,⟨Z949,(R Z4537 u112 112),Z949,Z949⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5643 u112 112),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2541,Z6628,Z2541,Z2541⟩⟩,⟨⟨Z353,Z3587,Z7358,Z353⟩,⟨(R Z1150 u24 24),Z4857,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2025,Z5820,Z2025,Z2025⟩,⟨(R (R Z2802 u86 86) u102 102),Z6783,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z551 79),Z3813,(R (R Z7544 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1388,Z5177,Z1388,Z1388⟩,⟨Z2153,Z6024,Z2153,Z2153⟩,⟨(R u90 Z3004 90),Z6891,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4154 u102 102),(R Z7720 u116 116),(R u15 Z728 15)⟩,⟨(R u90 Z1533 90),(R Z5309 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2347,(R (R Z6364 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3209,Z7037,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3234 63),(R (R Z7088 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R (R Z4278 u86 86) u102 102),(R Z7794 u116 116),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),(R Z5371 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2367,(R (R Z6396 u24 24) u88 88),Z2367,Z2367⟩⟩,⟨⟨(R u65 Z232 65),Z3412,Z7220,(R u65 Z232 65)⟩,⟨Z990,(R Z4659 u112 112),Z990,Z990⟩,⟨Z1911,Z5707,Z1911,Z1911⟩,⟨(R u49 Z2609 49),Z6714,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z406,Z3641,Z7445,Z406⟩,⟨Z1273,Z5061,Z1273,Z1273⟩,⟨Z2046,(R Z5857 u112 112),Z2046,Z2046⟩,⟨Z2871,Z6814,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z634 15),Z3861,(R Z7602 u116 116),(R u15 Z634 15)⟩,⟨(R u90 Z1431 90),(R (R Z5204 u86 86) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2189,(R Z6091 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6930,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z7133,(R u1 Z43 1)⟩,⟨Z811,Z4342,Z811,Z811⟩,⟨Z1737,(R Z5411 u86 86),Z1737,Z1737⟩,⟨Z2401,Z6535,Z2401,Z2401⟩⟩,⟨⟨Z270,Z3505,(R Z7262 u116 116),Z270⟩,⟨Z1027,Z4757,Z1027,Z1027⟩,⟨Z1934,Z5752,Z1934,Z1934⟩,⟨Z2700,Z6736,Z2700,Z2700⟩⟩,⟨⟨Z455,Z3703,(R (R Z7504 u24 24) u88 88),Z455⟩,⟨(R u90 Z1328 90),(R Z5093 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2108,Z5957,Z2108,Z2108⟩,⟨(R u49 Z2927 49),Z6838,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z689,Z3907,(R Z7631 u116 116),Z689⟩,⟨Z1478,Z5256,Z1478,Z1478⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6159 u116 116),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6955 u24 24) u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3273 63),Z7168,(R u1 Z104 1)⟩,⟨(R Z889 u26 26),Z4482,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1813 u100 100),(R Z5504 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2528 113),Z6588,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3542,(R (R Z7313 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1084,(R Z4791 u86 86),Z1084,Z1084⟩,⟨Z1993,(R Z5806 u102 102),Z1993,Z1993⟩,⟨Z2764,Z6755,Z2764,Z2764⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3761,(R (R Z7523 u24 24) u88 88),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1349,Z5146,Z1349,Z1349⟩,⟨Z2141,Z5995,Z2141,Z2141⟩,⟨(R Z2987 u26 26),Z6868,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z713,Z4026,(R Z7670 u116 116),Z713⟩,⟨Z1508,(R Z5294 u112 112),Z1508,Z1508⟩,⟨Z2326,Z6303,Z2326,Z2326⟩,⟨Z3175,(R Z6998 u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z173,Z3327,Z7195,Z173⟩,⟨Z953,Z4546,Z953,Z953⟩,⟨(R u36 Z1831 36),(R Z5659 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2545 49),(R Z6643 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3594,Z7386,(R Z377 u24 24)⟩,⟨Z1168,(R (R Z4872 u102 102) u112 112),Z1168,Z1168⟩,⟨Z2030,(R Z5828 u112 112),Z2030,Z2030⟩,⟨Z2806,Z6792,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z593 76),Z3823,(R (R Z7550 u24 24) u88 88),(R u76 Z593 76)⟩,⟨Z1393,(R Z5183 u112 112),Z1393,Z1393⟩,⟨Z2167,Z6028,Z2167,Z2167⟩,⟨(R u90 Z3009 90),Z6900,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z734 15),Z4182,Z7741,(R u15 Z734 15)⟩,⟨Z1542,(R Z5320 u86 86),Z1542,Z1542⟩,⟨Z2351,(R (R Z6370 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3214,(R Z7050 u116 116),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3239 63),(R (R Z7094 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4294 u86 86),Z7813,(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z5386 u86 86) u102 102) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2371,Z6423,Z2371,Z2371⟩⟩,⟨⟨(R u65 Z239 65),Z3452,Z7229,(R u65 Z239 65)⟩,⟨Z998,Z4682,Z998,Z998⟩,⟨(R Z1920 u102 102),(R Z5723 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),Z6721,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3668,Z7472,(R u1 Z415 1)⟩,⟨(R u90 Z1316 90),Z5068,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2050,(R Z5863 u112 112),Z2050,Z2050⟩,⟨(R Z2884 u24 24),Z6820,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z648 79),Z3873,Z7608,(R u79 Z648 79)⟩,⟨(R u90 Z1435 90),(R Z5218 u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2215,(R (R Z6114 u24 24) u88 88),Z2215,Z2215⟩,⟨Z3068,Z6934,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3259 127),(R Z7142 u116 116),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4362,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5415 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6543,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3514,(R Z7290 u116 116),(R Z294 u86 86)⟩,⟨Z1046,Z4766,Z1046,Z1046⟩,⟨Z1938,(R Z5793 u102 102),Z1938,Z1938⟩,⟨(R u49 Z2719 49),Z6740,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3726,(R (R (R Z7509 u24 24) u88 88) u116 116),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1332 90),Z5125,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2115,Z5962,Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z6842,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z694,Z3955,Z7645,Z694⟩,⟨Z1490,(R Z5264 u112 112),Z1490,Z1490⟩,⟨(R u44 Z2254 44),Z6198,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3127 63),Z6961,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3294 127),Z7172,(R u65 Z117 65)⟩,⟨Z917,Z4502,Z917,Z917⟩,⟨(R u36 Z1819 36),(R Z5604 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2532 113),Z6600,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3560,(R (R Z7318 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1094,Z4806,Z1094,Z1094⟩,⟨Z2006,(R Z5810 u102 102),Z2006,Z2006⟩,⟨Z2773,Z6762,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z524 15),Z3765,(R (R Z7529 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1363,(R Z5159 u102 102),Z1363,Z1363⟩,⟨Z2145,Z6007,Z2145,Z2145⟩,⟨(R Z2991 u26 26),Z6879,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z717,Z4038,(R Z7682 u116 116),Z717⟩,⟨Z1515,(R Z5299 u112 112),Z1515,Z1515⟩,⟨Z2330,Z6323,Z2330,Z2330⟩,⟨Z3195,Z7012,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3352,(R (R Z7204 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z967,(R Z4597 u102 102),Z967,Z967⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5675 u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2549 49),(R Z6662 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z383,Z3613,(R (R Z7399 u24 24) u88 88),Z383⟩,⟨(R Z1180 u88 88),(R Z4879 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2034,(R Z5839 u112 112),Z2034,Z2034⟩,⟨(R u63 Z2826 63),(R (R Z6796 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z608 76),Z3830,(R (R Z7555 u24 24) u88 88),(R u76 Z608 76)⟩,⟨Z1403,(R Z5188 u112 112),Z1403,Z1403⟩,⟨Z2171,(R (R Z6047 u24 24) u88 88),Z2171,Z2171⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z742 79),Z4206,Z7752,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5345 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2355,(R (R Z6374 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3219,(R Z7065 u116 116),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3224,Z7074,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4242,Z7765,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5359 u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2360,(R (R Z6386 u24 24) u88 88),Z2360,Z2360⟩⟩,⟨⟨(R u1 Z201 1),Z3380,(R (R Z7209 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z974,(R Z4634 u112 112),Z974,Z974⟩,⟨Z1873,(R Z5694 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2574 113),(R Z6691 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z397,Z3618,(R (R Z7405 u24 24) u88 88),Z397⟩,⟨(R Z1259 u26 26),Z4892,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2039,(R Z5847 u112 112),Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3847,(R (R (R Z7564 u24 24) u88 88) u116 116),(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 Z1422 90),(R Z5195 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨(R u63 Z3036 63),Z6916,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3248 127),(R Z7104 u116 116),Z35⟩,⟨(R u15 Z768 15),(R Z4308 u86 86),(R Z7831 u116 116),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5397 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2393,Z6479,Z2393,Z2393⟩⟩,⟨⟨Z258,Z3465,Z7238,Z258⟩,⟨(R (R Z1018 u88 88) u116 116),Z4698,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1927,Z5741,Z1927,Z1927⟩,⟨(R u36 Z2655 36),(R Z6728 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z440 65),Z3682,(R (R Z7494 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),(R Z5077 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5870 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6830,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z3880,(R Z7615 u116 116),(R u79 Z660 79)⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨(R Z2237 u108 108),Z6136,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3091 44),Z6944,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3266 63),Z7151,(R u65 Z68 65)⟩,⟨Z864,Z4438,Z864,Z864⟩,⟨(R u36 Z1773 36),(R (R Z5477 u102 102) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2511 49),(R Z6559 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3525,Z7295,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),Z4776,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1943,(R (R Z5798 u102 102) u112 112),Z1943,Z1943⟩,⟨(R u113 Z2738 113),Z6747,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3745,(R (R Z7514 u24 24) u88 88),(R u76 Z489 76)⟩,⟨(R u90 Z1337 90),Z5135,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2134,(R (R Z5974 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6848,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z705,Z3990,Z7654,Z705⟩,⟨Z1496,(R Z5279 u102 102),Z1496,Z1496⟩,⟨Z2300,Z6219,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6975,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,Z7178,(R u65 Z129 65)⟩,⟨Z936,Z4526,Z936,Z936⟩,⟨(R u36 Z1824 36),(R Z5634 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2537 113),(R Z6619 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3578,Z7341,(R u79 Z344 79)⟩,⟨Z1129,(R Z4845 u112 112),Z1129,Z1129⟩,⟨Z2016,(R Z5815 u102 102),Z2016,Z2016⟩,⟨Z2790,(R (R Z6779 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3794,(R (R Z7539 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1376,(R Z5164 u102 102),Z1376,Z1376⟩,⟨(R u44 Z2150 44),(R Z6018 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3001 90),Z6885,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z722,Z4138,Z7695,Z722⟩,⟨Z1529,Z5306,Z1529,Z1529⟩,⟨Z2343,(R (R Z6359 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3200,Z7032,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3228,(R (R Z7084 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4262 u86 86),(R Z7779 u116 116),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R Z5366 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2364,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2364,Z2364⟩⟩,⟨⟨(R u65 Z225 65),Z3395,(R (R Z7214 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z984,Z4654,Z984,Z984⟩,⟨Z1894,(R Z5703 u112 112),Z1894,Z1894⟩,⟨Z2594,(R Z6707 u116 116),Z2594,Z2594⟩⟩,⟨⟨(R Z403 u88 88),Z3635,(R (R Z7410 u24 24) u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1265 90),(R Z4900 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2043 36),Z5852,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2852 127),Z6808,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3858,Z7595,(R u15 Z622 15)⟩,⟨(R u76 Z1428 76),(R Z5201 u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2186 u108 108),Z6080,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3050 127),Z6922,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3252 127),(R Z7125 u116 116),(R u1 Z40 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4326,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5406 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6512,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨Z264,Z3493,(R Z7254 u116 116),Z264⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4716 u112 112),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1931,(R Z5749 u112 112),Z1931,Z1931⟩,⟨(R u36 Z2666 36),Z6733,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z449 65),Z3697,(R (R Z7499 u24 24) u88 88),(R u65 Z449 65)⟩,⟨(R u90 Z1325 90),(R (R Z5084 u86 86) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2104,Z5954,Z2104,Z2104⟩,⟨(R u49 Z2914 49),Z6835,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z682,Z3885,(R Z7627 u116 116),Z682⟩,⟨Z1468,Z5247,Z1468,Z1468⟩,⟨(R u44 Z2243 44),Z6154,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6949 u24 24) u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3270 63),Z7159,Z88⟩,⟨(R Z886 u26 26),Z4466,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1808,Z5491,Z1808,Z1808⟩,⟨(R u113 Z2525 113),Z6576,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3536,(R (R Z7308 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1081,Z4782,Z1081,Z1081⟩,⟨Z1978,(R Z5802 u102 102),Z1978,Z1978⟩,⟨Z2753,Z6751,Z2753,Z2753⟩⟩,⟨⟨(R u76 Z498 76),Z3756,(R (R (R Z7519 u24 24) u88 88) u116 116),(R u76 Z498 76)⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨(R u44 Z2138 44),Z5991,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2966,Z6861,Z2966,Z2966⟩⟩,⟨⟨Z710,(R Z4014 u102 102),Z7663,Z710⟩,⟨Z1502,(R Z5283 u102 102),Z1502,Z1502⟩,⟨Z2318,(R (R Z6238 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6993,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3324,Z7189,(R u36 Z160 36)⟩,⟨Z950,(R Z4538 u112 112),Z950,Z950⟩,⟨(R u36 Z1828 36),(R Z5648 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2542 49),Z6631,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z366,Z3589,(R Z7359 u116 116),Z366⟩,⟨(R Z1153 u24 24),Z4858,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2027,Z5821,Z2027,Z2027⟩,⟨(R (R Z2803 u86 86) u102 102),Z6784,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z555 79),Z3814,(R (R Z7546 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1389,Z5178,Z1389,Z1389⟩,⟨Z2154,Z6025,Z2154,Z2154⟩,⟨(R u90 Z3006 90),Z6893,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z730 15),Z4158,Z7734,(R u15 Z730 15)⟩,⟨Z1536,Z5310,Z1536,Z1536⟩,⟨Z2348,(R (R Z6366 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3211,(R (R Z7039 u24 24) u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3235 63),(R (R Z7091 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R Z4282 u86 86),(R Z7795 u116 116),(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),(R Z5372 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2368,(R (R Z6398 u24 24) u88 88),Z2368,Z2368⟩⟩,⟨⟨(R u65 Z233 65),Z3417,Z7221,(R u65 Z233 65)⟩,⟨(R Z991 u24 24),(R Z4660 u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1912,(R Z5718 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2610 49),Z6716,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3642,Z7451,(R u1 Z408 1)⟩,⟨Z1280,Z5062,Z1280,Z1280⟩,⟨(R u36 Z2047 36),(R Z5858 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2880,(R Z6815 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z645 79),Z3864,Z7604,(R u79 Z645 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5205 u86 86),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u44 Z2191 44),(R Z6092 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),Z6931,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3256 127),(R Z7134 u116 116),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4350,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1758,(R (R Z5412 u86 86) u112 112),Z1758,Z1758⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6536,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z272,Z3506,(R Z7275 u116 116),Z272⟩,⟨Z1031,(R Z4759 u102 102),Z1031,Z1031⟩,⟨Z1935,(R Z5789 u102 102),Z1935,Z1935⟩,⟨(R u49 Z2706 49),Z6737,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z459,Z3704,(R (R Z7505 u24 24) u88 88),Z459⟩,⟨(R u90 Z1329 90),Z5095,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2110,Z5958,Z2110,Z2110⟩,⟨(R u49 Z2929 49),Z6839,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z690,(R Z3911 u86 86),(R Z7640 u116 116),Z690⟩,⟨Z1480,Z5257,Z1480,Z1480⟩,⟨(R u44 Z2248 44),(R (R Z6178 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z6956 u24 24) u88 88) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z113,(R u63 Z3274 63),Z7169,Z113⟩,⟨(R u90 Z904 90),Z4486,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1814 u100 100),Z5587,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2529 113),(R Z6590 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3553,(R (R Z7314 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1085,(R (R Z4795 u86 86) u112 112),Z1085,Z1085⟩,⟨Z2001,(R (R Z5807 u102 102) u112 112),Z2001,Z2001⟩,⟨Z2767,Z6756,Z2767,Z2767⟩⟩,⟨⟨(R u90 Z502 90),Z3762,(R (R Z7524 u24 24) u88 88),(R u90 Z502 90)⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨Z2142,Z5996,Z2142,Z2142⟩,⟨(R Z2988 u26 26),(R Z6871 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z714,Z4030,Z7671,Z714⟩,⟨Z1509,Z5295,Z1509,Z1509⟩,⟨Z2327,Z6308,Z2327,Z2327⟩,⟨Z3177,Z6999,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3328,(R Z7199 u116 116),(R u76 Z175 76)⟩,⟨Z964,Z4550,Z964,Z964⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5660,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2546 49),Z6647,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3595,(R Z7395 u116 116),(R Z378 u24 24)⟩,⟨(R Z1176 u88 88),(R Z4873 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2031 36),(R Z5832 u112 112),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2814 63),(R (R Z6793 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3826,(R (R Z7551 u24 24) u88 88),(R u76 Z599 76)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2168,Z6031,Z2168,Z2168⟩,⟨(R u90 Z3010 90),Z6901,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z735 15),Z4186,Z7744,(R u15 Z735 15)⟩,⟨(R u90 Z1545 90),(R (R Z5323 u86 86) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2352,(R (R Z6371 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3215,Z7052,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u63 Z3241 63),Z7097,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R (R Z4298 u86 86) u112 112),(R Z7815 u116 116),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),(R (R Z5387 u86 86) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2374,Z6434,Z2374,Z2374⟩⟩,⟨⟨Z244,Z3455,Z7230,Z244⟩,⟨Z999,Z4686,Z999,Z999⟩,⟨(R Z1922 u102 102),(R Z5724 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),Z6722,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3670,(R Z7486 u116 116),(R u1 Z424 1)⟩,⟨(R u90 Z1317 90),(R Z5069 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2066,(R Z5864 u112 112),Z2066,Z2066⟩,⟨Z2888,Z6822,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z656 79),Z3874,(R Z7609 u116 116),(R u79 Z656 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5220,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2229,(R (R Z6115 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3071,Z6936,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3260 127),Z7144,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4366,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5417 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6544,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3517,(R Z7291 u116 116),(R Z295 u102 102)⟩,⟨Z1048,(R Z4768 u86 86),Z1048,Z1048⟩,⟨Z1939,(R Z5794 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2727 113),Z6742,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3735,(R (R Z7510 u24 24) u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1333 90),Z5127,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2116,Z5963,Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z6844,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z695,Z3971,Z7648,Z695⟩,⟨Z1491,Z5265,Z1491,Z1491⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6203,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3128 63),(R Z6968 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3295 127),Z7173,(R u65 Z118 65)⟩,⟨Z922,Z4510,Z922,Z922⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5606,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2533 113),Z6603,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3561,(R (R Z7319 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1095,Z4827,Z1095,Z1095⟩,⟨Z2007,(R (R Z5811 u102 102) u112 112),Z2007,Z2007⟩,⟨Z2775,Z6763,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z530 15),Z3769,(R (R Z7530 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1364,(R Z5160 u102 102),Z1364,Z1364⟩,⟨Z2146,Z6008,Z2146,Z2146⟩,⟨Z2992,Z6880,Z2992,Z2992⟩⟩,⟨⟨Z718,Z4046,Z7683,Z718⟩,⟨Z1516,Z5301,Z1516,Z1516⟩,⟨Z2338,Z6328,Z2338,Z2338⟩,⟨Z3196,Z7014,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3372,(R (R Z7205 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z969,(R (R Z4606 u102 102) u112 112),Z969,Z969⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5676 u102 102) u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2550 49),(R Z6663 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z386,Z3614,(R (R Z7400 u24 24) u88 88),Z386⟩,⟨Z1181,(R Z4885 u112 112),Z1181,Z1181⟩,⟨(R u36 Z2035 36),Z5841,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2834 127),(R (R Z6797 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z612 76),Z3831,(R (R Z7556 u24 24) u88 88),(R u76 Z612 76)⟩,⟨Z1412,(R Z5189 u112 112),Z1412,Z1412⟩,⟨Z2172,Z6060,Z2172,Z2172⟩,⟨(R u63 Z3023 63),Z6907,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4210,Z7755,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2356,(R (R Z6375 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3220,Z7066,Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3225,(R Z7079 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4246,(R Z7766 u116 116),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2361,(R (R Z6387 u24 24) u88 88),Z2361,Z2361⟩⟩,⟨⟨(R u1 Z211 1),Z3392,(R (R Z7211 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z978,Z4638,Z978,Z978⟩,⟨Z1880,Z5696,Z1880,Z1880⟩,⟨(R u113 Z2575 113),Z6695,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3619,(R (R Z7407 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R Z1260 u26 26),(R Z4894 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2040,(R Z5848 u112 112),Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R (R Z6804 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3848,(R (R (R Z7565 u24 24) u88 88) u116 116),(R (R u76 Z617 76) u108 108)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5196 u86 86),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2183 u108 108),Z6072,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),Z6917,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3249 127),(R Z7115 u116 116),(R u1 Z36 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4310 u86 86),Z7839,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5399 u86 86) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6495,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨Z261,Z3488,(R Z7245 u116 116),Z261⟩,⟨(R (R Z1019 u88 88) u116 116),Z4706,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1928,(R Z5743 u112 112),Z1928,Z1928⟩,⟨Z2656,Z6729,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z3684,(R (R Z7495 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1322 90),(R (R Z5079 u86 86) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5871 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2909 u88 88),Z6831,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z669,Z3881,Z7617,Z669⟩,⟨Z1452,(R Z5243 u112 112),Z1452,Z1452⟩,⟨(R Z2238 u108 108),Z6139,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z6945,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3267 63),Z7154,(R u65 Z69 65)⟩,⟨Z876,Z4450,Z876,Z876⟩,⟨(R u36 Z1774 36),(R Z5479 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2515 49),Z6563,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z300,Z3527,Z7296,Z300⟩,⟨(R Z1072 u86 86),Z4777,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1944,(R Z5799 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2739 113),Z6748,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3746,(R (R Z7515 u24 24) u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1338 90),Z5136,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2135,(R (R Z5975 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6849,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z706,Z3998,(R Z7657 u116 116),Z706⟩,⟨Z1497,(R Z5280 u102 102),Z1497,Z1497⟩,⟨Z2303,(R Z6222 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z6976,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,(R Z7185 u116 116),(R u65 Z130 65)⟩,⟨Z937,Z4530,Z937,Z937⟩,⟨(R u36 Z1825 36),Z5636,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2538 113),Z6623,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3582,Z7343,(R u79 Z346 79)⟩,⟨Z1141,Z4848,Z1141,Z1141⟩,⟨Z2019,(R Z5816 u102 102),Z2019,Z2019⟩,⟨(R Z2800 u102 102),Z6780,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3797,(R (R Z7542 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1381,Z5169,Z1381,Z1381⟩,⟨(R u44 Z2151 44),(R Z6019 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3002,(R (R Z6887 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z723,Z4142,(R Z7702 u116 116),Z723⟩,⟨Z1530,(R Z5307 u112 112),Z1530,Z1530⟩,⟨Z2344,(R (R Z6362 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3201,(R Z7034 u116 116),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3229,(R (R Z7085 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R Z4266 u86 86),(R Z7784 u116 116),(R u79 Z752 79)⟩,⟨Z1629,(R (R Z5369 u86 86) u112 112),Z1629,Z1629⟩,⟨Z2365,(R (R Z6394 u24 24) u88 88),Z2365,Z2365⟩⟩,⟨⟨(R u65 Z226 65),Z3397,Z7218,(R u65 Z226 65)⟩,⟨Z985,(R Z4657 u112 112),Z985,Z985⟩,⟨Z1896,(R Z5704 u112 112),Z1896,Z1896⟩,⟨(R u49 Z2597 49),Z6712,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3637,Z7411,(R Z404 u88 88)⟩,⟨(R u90 Z1267 90),(R Z5057 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2044,(R Z5853 u112 112),Z2044,Z2044⟩,⟨Z2855,Z6810,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z630 15),Z3859,Z7599,(R u15 Z630 15)⟩,⟨Z1429,(R Z5202 u86 86),Z1429,Z1429⟩,⟨Z2187,Z6087,Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z6926,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3253 127),Z7129,(R u1 Z41 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4334 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1712,(R (R Z5408 u86 86) u112 112),Z1712,Z1712⟩,⟨(R Z2399 u102 102),Z6519,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z267,Z3495,Z7255,Z267⟩,⟨Z1023,(R Z4718 u112 112),Z1023,Z1023⟩,⟨Z1932,Z5750,Z1932,Z1932⟩,⟨(R u36 Z2667 36),(R (R Z6734 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3699,(R (R Z7501 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u90 Z1326 90),(R Z5086 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2105,Z5955,Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R Z6836 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z684,Z3895,Z7629,Z684⟩,⟨Z1470,Z5251,Z1470,Z1470⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6155,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z3119 u116 116),(R (R Z6951 u24 24) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3271 63),(R Z7160 u116 116),(R u1 Z91 1)⟩,⟨Z887,Z4470,Z887,Z887⟩,⟨Z1809,Z5492,Z1809,Z1809⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3538,(R (R Z7309 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1082,(R Z4788 u86 86),Z1082,Z1082⟩,⟨Z1980,(R (R Z5803 u102 102) u112 112),Z1980,Z1980⟩,⟨Z2755,Z6752,Z2755,Z2755⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3758,(R (R Z7520 u24 24) u88 88),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1343,(R Z5144 u112 112),Z1343,Z1343⟩,⟨(R u44 Z2139 44),Z5992,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z6862,Z2977,Z2977⟩⟩,⟨⟨Z711,Z4018,(R Z7664 u116 116),Z711⟩,⟨Z1503,(R Z5284 u102 102),Z1503,Z1503⟩,⟨Z2319,(R (R Z6294 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6994,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3325,Z7190,(R Z162 u12 12)⟩,⟨Z951,(R Z4539 u112 112),Z951,Z951⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5654 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2543 49),Z6632,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3591,Z7360,(R Z374 u24 24)⟩,⟨(R Z1154 u24 24),(R Z4868 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2028,(R Z5824 u112 112),Z2028,Z2028⟩,⟨(R (R Z2804 u86 86) u102 102),Z6785,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z556 79),Z3816,(R (R Z7548 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1390,(R Z5179 u112 112),Z1390,Z1390⟩,⟨Z2155,Z6026,Z2155,Z2155⟩,⟨(R u90 Z3007 90),(R Z6898 u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z731 15),Z4170,(R Z7738 u116 116),(R u15 Z731 15)⟩,⟨(R u90 Z1538 90),Z5312,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2349,(R (R Z6367 u24 24) u88 88),Z2349,Z2349⟩,⟨Z3212,Z7041,Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3237 63),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4286 u86 86),Z7799,(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),(R (R Z5382 u86 86) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2369,(R (R Z6399 u24 24) u88 88),Z2369,Z2369⟩⟩,⟨⟨(R u65 Z237 65),Z3418,(R Z7224 u116 116),(R u65 Z237 65)⟩,⟨(R Z995 u24 24),(R Z4678 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1918 u102 102),(R Z5720 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3661,Z7459,(R u1 Z411 1)⟩,⟨Z1287,(R Z5064 u102 102),Z1287,Z1287⟩,⟨(R u36 Z2048 36),(R Z5859 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2881 u24 24),Z6816,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z646 79),Z3866,Z7605,(R u79 Z646 79)⟩,⟨(R u90 Z1433 90),(R Z5206 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2197 44),Z6096,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3062 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3257 127),Z7135,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4354 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5413 u86 86) u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6539,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z275,Z3510,(R Z7280 u116 116),Z275⟩,⟨Z1032,Z4761,Z1032,Z1032⟩,⟨Z1936,(R Z5791 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2707 49),Z6738,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3706,(R (R Z7506 u24 24) u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1330 90),(R Z5098 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2112,Z5959,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z6840,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z691,Z3927,Z7643,Z691⟩,⟨Z1481,(R Z5259 u102 102),Z1481,Z1481⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6186,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6957 u24 24) u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3291 127),(R Z7170 u116 116),(R u65 Z115 65)⟩,⟨(R u90 Z905 90),Z4494,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1815 u100 100),(R Z5599 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2530 113),(R Z6591 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3557,(R (R Z7316 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1086,(R Z4796 u86 86),Z1086,Z1086⟩,⟨Z2002,(R Z5808 u102 102),Z2002,Z2002⟩,⟨Z2768,Z6760,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z504 90),Z3763,(R (R Z7527 u24 24) u88 88),(R u90 Z504 90)⟩,⟨Z1356,(R Z5157 u102 102),Z1356,Z1356⟩,⟨Z2143,Z5999,Z2143,Z2143⟩,⟨(R Z2989 u26 26),Z6872,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z715,(R Z4034 u112 112),(R Z7675 u116 116),Z715⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨Z2328,Z6314,Z2328,Z2328⟩,⟨Z3185,(R Z7006 u116 116),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3342,(R (R Z7202 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z965,(R Z4590 u102 102),Z965,Z965⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5661,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2547 49),Z6648,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3598,(R Z7396 u116 116),(R Z379 u24 24)⟩,⟨(R Z1177 u88 88),(R Z4874 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2032,(R Z5833 u112 112),Z2032,Z2032⟩,⟨(R u63 Z2815 63),(R (R Z6794 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z602 76),Z3827,(R (R Z7553 u24 24) u88 88),(R u76 Z602 76)⟩,⟨Z1399,Z5186,Z1399,Z1399⟩,⟨Z2169,Z6043,Z2169,Z2169⟩,⟨(R u90 Z3011 90),Z6902,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4190 u86 86),Z7746,(R u15 Z737 15)⟩,⟨(R Z1550 u86 86),(R Z5341 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2353,(R (R Z6372 u24 24) u88 88),Z2353,Z2353⟩,⟨Z3217,(R (R Z7054 u24 24) u88 88),Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u63 Z3242 63),Z7098,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R (R Z4300 u86 86) u112 112),(R Z7820 u116 116),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5388 u86 86) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2380,Z6435,Z2380,Z2380⟩⟩,⟨⟨Z247,Z3456,Z7234,Z247⟩,⟨Z1004,Z4688,Z1004,Z1004⟩,⟨Z1923,(R Z5734 u112 112),Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6723,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3671,(R (R Z7489 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),Z5070,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5865 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2899,(R Z6826 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z657 79),Z3875,Z7611,(R u79 Z657 79)⟩,⟨(R u76 Z1437 76),Z5235,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u44 Z3085 44),Z6938,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3261 127),Z7148,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4422,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),Z5447,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6547,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3521,Z7292,(R (R Z296 u86 86) u102 102)⟩,⟨Z1049,Z4771,Z1049,Z1049⟩,⟨Z1940,(R Z5795 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2731 113),Z6744,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3739,(R (R Z7511 u24 24) u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1334 90),(R Z5129 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2130,Z5964,Z2130,Z2130⟩,⟨(R u113 Z2947 113),(R Z6845 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z702,Z3978,(R Z7649 u116 116),Z702⟩,⟨Z1492,Z5266,Z1492,Z1492⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6207,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3140 63),Z6972,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3297 127),(R (R Z7174 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z924,(R Z4518 u102 102),Z924,Z924⟩,⟨(R u36 Z1821 36),(R Z5618 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2534 113),Z6604,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3572,Z7330,(R u79 Z340 79)⟩,⟨Z1096,(R Z4834 u112 112),Z1096,Z1096⟩,⟨Z2009,(R (R Z5812 u102 102) u112 112),Z2009,Z2009⟩,⟨Z2776,(R (R Z6765 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u15 Z531 15),Z3771,(R (R Z7532 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1366,(R (R Z5161 u102 102) u112 112),Z1366,Z1366⟩,⟨(R u44 Z2147 44),Z6014,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2995 90),(R Z6881 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z719,Z4122,(R Z7685 u116 116),Z719⟩,⟨Z1520,Z5302,Z1520,Z1520⟩,⟨Z2339,(R (R Z6350 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3197,(R Z7019 u116 116),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3375,(R (R Z7206 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z970,(R Z4610 u102 102),Z970,Z970⟩,⟨(R u36 Z1837 36),(R Z5678 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2551 49),Z6668,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z390,Z3615,(R (R Z7401 u24 24) u88 88),Z390⟩,⟨Z1235,Z4886,Z1235,Z1235⟩,⟨(R u36 Z2036 36),(R Z5843 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2837 127),(R (R Z6798 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3832,(R (R (R Z7561 u24 24) u88 88) u116 116),(R (R u76 Z613 76) u108 108)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5190,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2179,Z6063,Z2179,Z2179⟩,⟨(R u63 Z3024 63),Z6910,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4226,Z7758,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2357,(R (R Z6378 u24 24) u88 88),Z2357,Z2357⟩,⟨Z3221,(R (R Z7068 u24 24) u88 88),Z3221,Z3221⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30677 ok30677)
